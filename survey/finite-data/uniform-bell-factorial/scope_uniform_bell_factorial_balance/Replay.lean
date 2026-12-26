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
* 83 6
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 14 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 24 6
s 101
+ 102 2
s 24
* 104 0
s 105
= 103 106
imp 107 10
all 108
imp 109 10
* 2 106
+ 111 101
= 4 112
imp 113 10
all 114
imp 115 10
imp 116 10
imp 110 117
imp 118 10
imp 64 119
imp 30 120
all 121
all 122
imp 23 10
imp 123 124
imp 125 10
imp 126 10
imp 100 127
imp 128 10
imp 129 10
all 130
imp 131 10
imp 132 10
all 133
imp 134 10
imp 135 10
all 136
imp 137 10
all 138
* 6 33
s 140
+ 141 2
= 142 106
imp 143 10
all 144
imp 145 10
+ 111 140
= 4 147
imp 148 10
all 149
imp 150 10
imp 151 10
imp 146 152
imp 153 10
imp 64 154
imp 30 155
all 156
all 157
imp 158 124
imp 159 10
imp 160 10
imp 100 161
imp 162 10
imp 163 10
all 164
imp 165 10
imp 166 10
all 167
imp 168 10
imp 169 10
all 170
imp 171 10
all 172
all 173
= 6 82
imp 175 10
* 83 4
s 177
= 85 178
imp 179 10
all 180
imp 181 10
v n5
* 2 178
+ 184 83
= 183 185
imp 186 10
all 187
imp 188 10
imp 189 10
imp 182 190
imp 191 10
s 183
+ 193 2
= 194 40
imp 195 10
all 196
imp 197 10
+ 83 2
* 183 33
+ 200 33
= 199 201
imp 202 10
all 203
imp 204 10
+ 83 0
* 4 26
+ 207 26
= 206 208
imp 205 209
+ 201 2
= 211 83
imp 212 10
all 213
imp 214 10
= 0 82
imp 215 216
imp 217 10
imp 210 218
imp 219 10
= 199 33
imp 221 10
all 222
imp 223 10
+ 83 14
= 225 26
imp 224 226
+ 33 2
= 228 83
imp 229 10
all 230
imp 231 10
= 14 82
imp 232 233
imp 234 10
imp 227 235
imp 236 10
+ 5 2
= 238 0
imp 239 10
all 240
imp 241 10
= 2 82
imp 242 243
+ 0 2
= 245 4
imp 246 10
all 247
imp 248 10
+ 26 0
= 250 33
v n12
= 25 252
imp 253 10
all 254
imp 255 10
imp 256 120
all 257
all 258
v n10
s 260
* 261 6
s 262
= 194 263
imp 264 10
all 265
imp 266 10
* 2 263
+ 268 183
= 14 269
imp 270 10
all 271
imp 272 10
imp 273 10
imp 267 274
imp 275 10
imp 276 10
imp 259 277
imp 278 10
imp 279 10
imp 100 280
imp 281 10
imp 282 10
all 283
imp 284 10
imp 285 10
all 286
imp 287 10
v n11
= 25 289
imp 290 10
all 291
imp 292 10
imp 293 120
all 294
all 295
v n9
s 297
* 298 6
s 299
= 238 300
imp 301 10
all 302
imp 303 10
* 2 300
+ 305 4
= 14 306
imp 307 10
all 308
imp 309 10
imp 310 10
imp 304 311
imp 312 10
imp 313 10
imp 296 314
imp 315 10
imp 316 10
imp 100 317
imp 318 10
imp 319 10
all 320
imp 321 10
imp 322 10
all 323
imp 324 10
= 25 40
imp 326 10
all 327
imp 328 10
imp 329 120
all 330
all 331
s 26
* 333 6
s 334
= 3 335
imp 336 10
all 337
imp 338 10
* 2 335
+ 340 0
= 14 341
imp 342 10
all 343
imp 344 10
imp 345 10
imp 339 346
imp 347 10
imp 348 10
imp 332 349
imp 350 10
imp 351 10
imp 100 352
imp 353 10
imp 354 10
all 355
imp 356 10
imp 357 10
all 358
imp 359 10
* 6 2
* 361 4
= 362 14
imp 363 10
imp 360 364
imp 365 10
imp 366 10
imp 325 367
imp 368 10
imp 369 10
imp 288 370
imp 371 10
imp 372 10
imp 251 373
imp 374 10
imp 375 10
all 376
imp 377 10
imp 378 10
all 379
imp 380 10
imp 381 10
all 382
imp 383 10
imp 384 10
all 385
imp 386 10
imp 249 387
imp 388 10
imp 244 389
imp 390 10
* 193 297
s 392
= 25 393
imp 394 10
all 395
imp 396 10
* 2 393
+ 398 14
= 260 399
imp 400 10
all 401
imp 402 10
imp 403 10
imp 397 404
imp 405 10
* 14 6
s 407
+ 408 2
s 193
* 410 297
s 411
= 409 412
imp 413 10
all 414
imp 415 10
* 2 412
+ 417 407
= 260 418
imp 419 10
all 420
imp 421 10
imp 422 10
imp 416 423
imp 424 10
imp 406 425
imp 391 426
imp 237 427
imp 220 428
imp 198 429
all 430
all 431
all 432
all 433
all 434
+ 6 2
= 436 4
imp 437 10
all 438
imp 439 10
= 238 393
imp 441 10
all 442
imp 443 10
+ 398 4
= 260 445
imp 446 10
all 447
imp 448 10
imp 449 10
imp 444 450
imp 451 10
= 25 297
imp 453 10
all 454
imp 455 10
* 6 260
s 457
+ 458 2
= 459 106
imp 460 10
all 461
imp 462 10
+ 111 457
= 4 464
imp 465 10
all 466
imp 467 10
imp 468 10
imp 463 469
imp 470 10
imp 64 471
imp 456 472
all 473
all 474
s 33
* 476 6
s 477
= 194 478
imp 479 10
all 480
imp 481 10
* 2 478
+ 483 183
= 14 484
imp 485 10
all 486
imp 487 10
imp 488 10
imp 482 489
imp 490 10
imp 491 10
imp 475 492
imp 493 10
imp 494 10
imp 100 495
imp 496 10
imp 497 10
all 498
imp 499 10
imp 500 10
all 501
imp 502 10
imp 456 120
all 504
all 505
= 238 478
imp 507 10
all 508
imp 509 10
+ 483 4
= 14 511
imp 512 10
all 513
imp 514 10
imp 515 10
imp 510 516
imp 517 10
imp 518 10
imp 506 519
imp 520 10
imp 521 10
imp 100 522
imp 523 10
imp 524 10
all 525
imp 526 10
imp 527 10
all 528
imp 529 10
* 297 289
= 25 531
imp 532 10
all 533
imp 534 10
imp 535 120
all 536
all 537
* 33 297
s 539
* 540 6
s 541
= 3 542
imp 543 10
all 544
imp 545 10
* 2 542
+ 547 0
= 14 548
imp 549 10
all 550
imp 551 10
imp 552 10
imp 546 553
imp 554 10
imp 555 10
imp 538 556
imp 557 10
imp 558 10
imp 100 559
imp 560 10
imp 561 10
all 562
imp 563 10
imp 564 10
all 565
imp 566 10
* 0 14
* 568 6
= 569 2
imp 567 570
imp 530 571
imp 503 572
imp 452 573
all 574
all 575
all 576
all 577
imp 440 578
all 579
imp 435 580
imp 192 581
imp 135 582
imp 176 583
all 584
all 585
all 586
all 587
all 588
s 40
+ 590 2
= 591 263
imp 592 10
all 593
imp 594 10
+ 268 40
= 14 596
imp 597 10
all 598
imp 599 10
imp 600 10
imp 595 601
imp 602 10
imp 603 10
imp 259 604
imp 605 10
imp 606 10
imp 100 607
imp 608 10
imp 609 10
all 610
imp 611 10
imp 612 10
all 613
imp 614 10
imp 293 472
all 616
all 617
+ 333 2
= 619 300
imp 620 10
all 621
imp 622 10
+ 305 26
= 14 624
imp 625 10
all 626
imp 627 10
imp 628 10
imp 623 629
imp 630 10
imp 631 10
imp 618 632
imp 633 10
imp 634 10
imp 100 635
imp 636 10
imp 637 10
all 638
imp 639 10
imp 640 10
all 641
imp 642 10
= 194 300
imp 644 10
all 645
imp 646 10
+ 305 183
= 14 648
imp 649 10
all 650
imp 651 10
imp 652 10
imp 647 653
imp 654 10
imp 655 10
imp 296 656
imp 657 10
imp 658 10
imp 100 659
imp 660 10
imp 661 10
all 662
imp 663 10
imp 664 10
all 665
imp 666 10
* 4 0
* 668 14
= 669 6
= 568 82
imp 671 243
= 199 668
imp 673 10
all 674
imp 675 10
* 183 4
= 32 677
imp 678 10
all 679
imp 680 10
* 668 6
+ 682 2
= 683 14
imp 684 10
imp 681 685
imp 686 10
imp 687 10
all 688
imp 689 10
imp 676 690
imp 691 10
imp 672 692
imp 693 10
= 4 2
imp 694 695
imp 670 696
imp 667 697
imp 643 698
imp 615 699
all 700
all 701
all 702
all 703
all 704
all 705
all 706
all 707
imp 708 10
imp 589 709
imp 710 10
imp 711 10
imp 174 712
imp 713 10
imp 714 10
imp 139 715
imp 716 10
imp 717 10
imp 81 718
imp 719 10"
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
* 51 5
s 734
= 733 735
imp 736 89
all 737
imp 738 89
* 1 735
+ 740 51
= 17 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 739 746
imp 747 89
= 169 0
imp 749 89
all 750
imp 751 89
* 168 5
s 753
+ 754 1
s 168
* 756 112
s 757
= 755 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 753
= 127 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 340 771
imp 752 772
all 773
all 774
imp 748 89
imp 775 776
imp 777 89
imp 778 89
imp 748 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
* 168 705
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 543
imp 526 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 379 658
imp 812 89
all 813
imp 814 89
imp 815 89
imp 656 816
imp 817 89
imp 818 543
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 698 772
all 829
all 830
imp 694 89
imp 831 832
imp 833 89
imp 834 89
imp 748 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 527
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 772
all 849
all 850
* 576 112
s 852
+ 853 1
s 576
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 748 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
* 5 379
s 890
+ 891 1
= 892 758
imp 893 89
all 894
imp 895 89
+ 763 890
= 127 897
imp 898 89
all 899
imp 900 89
imp 901 89
imp 896 902
imp 903 89
imp 340 904
imp 752 905
all 906
all 907
imp 908 776
imp 909 89
imp 910 89
imp 748 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
all 919
* 5 534
s 921
+ 922 1
= 923 758
imp 924 89
all 925
imp 926 89
+ 763 921
= 127 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 927 933
imp 934 89
imp 340 935
imp 698 936
all 937
all 938
imp 939 832
imp 940 89
imp 941 89
imp 748 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 848 936
all 951
all 952
* 112 379
s 954
+ 955 1
= 956 857
imp 957 89
all 958
imp 959 89
+ 862 954
= 17 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 960 966
imp 967 89
imp 968 89
imp 953 969
imp 970 89
imp 971 89
imp 748 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 950 980
all 981
all 982
all 983
imp 950 89
all 985
imp 986 89
all 987
all 988
* 5 527
s 990
+ 991 1
= 992 758
imp 993 89
all 994
imp 995 89
+ 763 990
= 127 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 340 1004
imp 752 1005
all 1006
all 1007
= 680 735
imp 1009 89
all 1010
imp 1011 89
+ 740 112
= 17 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1012 1018
imp 1019 89
imp 1020 89
imp 1008 1021
imp 1022 89
imp 1023 89
imp 748 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
= 1 51
imp 1032 1033
all 1034
all 1035
imp 775 1021
imp 1037 89
imp 1038 89
imp 748 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 1033
all 1048
imp 390 201
imp 117 191
imp 1051 89
imp 1050 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
all 1057
all 1058
= 0 0
imp 186 1060
+ 127 112
= 1062 379
v n10
= 169 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 772
all 1069
all 1070
+ 578 1
s 705
* 1073 5
s 1074
= 1072 1075
imp 1076 89
all 1077
imp 1078 89
* 1 1075
+ 1080 379
= 17 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
imp 1079 1086
imp 1087 89
imp 1088 89
imp 1071 1089
imp 1090 89
imp 1091 89
imp 748 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
= 169 794
imp 1101 89
all 1102
imp 1103 89
imp 1104 772
all 1105
all 1106
s 534
* 1108 5
s 1109
= 577 1110
imp 1111 89
all 1112
imp 1113 89
* 1 1110
+ 1115 127
= 17 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1114 1121
imp 1122 89
imp 1123 89
imp 1107 1124
imp 1125 89
imp 1126 89
imp 748 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
= 169 705
imp 1136 89
all 1137
imp 1138 89
imp 1139 772
all 1140
all 1141
* 844 5
s 1143
= 680 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 112
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 1157 89
imp 1142 1158
imp 1159 89
imp 1160 89
imp 748 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
* 59 0
= 1170 17
imp 1171 89
imp 1169 1172
imp 1173 89
imp 1174 89
imp 1135 1175
imp 1176 89
imp 1177 89
imp 1100 1178
imp 1179 89
imp 1180 89
imp 1063 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 204 1195
imp 1196 89
imp 1061 1197
imp 1198 89
imp 186 1199
all 1200
all 1201
+ 379 112
= 1203 527
v n11
= 169 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 772
all 1210
all 1211
s 794
* 1213 5
s 1214
= 1072 1215
imp 1216 89
all 1217
imp 1218 89
* 1 1215
+ 1220 379
= 17 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
imp 1219 1226
imp 1227 89
imp 1228 89
imp 1212 1229
imp 1230 89
imp 1231 89
imp 748 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
= 577 1075
imp 1241 89
all 1242
imp 1243 89
+ 1080 127
= 17 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1244 1250
imp 1251 89
imp 1252 89
imp 1071 1253
imp 1254 89
imp 1255 89
imp 748 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
* 59 127
= 1265 17
+ 1108 1
= 1267 527
imp 1268 89
all 1269
imp 1270 89
= 127 0
imp 1271 1272
+ 527 1
= 1274 534
imp 1275 89
all 1276
imp 1277 89
+ 794 112
= 1279 1064
v n15
= 169 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 772
all 1286
all 1287
v n13
s 1289
* 1290 5
s 1291
= 1072 1292
imp 1293 89
all 1294
imp 1295 89
* 1 1292
+ 1297 379
= 17 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1296 1303
imp 1304 89
imp 1305 89
imp 1288 1306
imp 1307 89
imp 1308 89
imp 748 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
v n14
= 169 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 772
all 1323
all 1324
v n12
s 1326
* 1327 5
s 1328
= 577 1329
imp 1330 89
all 1331
imp 1332 89
* 1 1329
+ 1334 127
= 17 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1333 1340
imp 1341 89
imp 1342 89
imp 1325 1343
imp 1344 89
imp 1345 89
imp 748 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
* 59 705
= 1355 17
imp 1356 89
imp 1169 1357
imp 1358 89
imp 1359 89
imp 1354 1360
imp 1361 89
imp 1362 89
imp 1317 1363
imp 1364 89
imp 1365 89
imp 1280 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1278 1380
imp 1381 89
imp 1273 1382
imp 1383 89
imp 1266 1384
imp 1169 1385
imp 1264 1386
imp 1240 1387
imp 1204 1388
all 1389
all 1390
all 1391
all 1392
all 1393
all 1394
all 1395
= 7 0
imp 1397 89
all 1398
imp 1399 89
= 51 0
imp 1400 1401
+ 0 112
= 1403 127
= 1072 1110
imp 1405 89
all 1406
imp 1407 89
+ 1115 379
= 17 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1408 1414
imp 1415 89
imp 1416 89
imp 1107 1417
imp 1418 89
imp 1419 89
imp 748 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
= 577 735
imp 1429 89
all 1430
imp 1431 89
+ 740 127
= 17 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1432 1438
imp 1439 89
imp 1440 89
imp 775 1441
imp 1442 89
imp 1443 89
imp 748 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
* 59 51
= 1453 17
imp 1454 89
imp 1169 1455
imp 1456 89
imp 1457 89
imp 1452 1458
imp 1459 89
imp 1460 89
imp 1428 1461
imp 1462 89
imp 1463 89
imp 1404 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 97 1478
imp 1479 89
imp 1402 1480
imp 1481 89
all 1482
imp 186 89
imp 1484 204
all 1485
all 1486
= 680 857
imp 1488 89
all 1489
imp 1490 89
+ 862 112
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 851 1500
imp 1501 89
imp 1502 89
imp 748 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
= 169 534
imp 1512 89
all 1513
imp 1514 89
imp 1515 772
all 1516
all 1517
* 578 5
s 1519
= 680 1520
imp 1521 89
all 1522
imp 1523 89
* 1 1520
+ 1525 112
= 17 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1524 1531
imp 1532 89
imp 1533 89
imp 1518 1534
imp 1535 89
imp 1536 89
imp 748 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
* 168 1
= 5 1546
imp 1547 89
imp 1545 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1511 1553
all 1554
all 1555
= 577 1520
imp 1557 89
all 1558
imp 1559 89
+ 1525 127
= 17 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1560 1566
imp 1567 89
imp 1568 89
imp 1518 1569
imp 1570 89
imp 1571 89
imp 748 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1545 104
imp 1580 1581
all 1582
all 1583
all 1584
imp 1169 1266
imp 1264 1586
imp 1240 1587
imp 1204 1588
imp 1384 1589
all 1590
all 1591
all 1592
all 1593
all 1594
all 1595
all 1596
+ 298 17
= 1598 127
= 1072 127
imp 1600 89
all 1601
imp 1602 89
= 5 0
imp 1603 1604
= 128 379
imp 1606 89
all 1607
imp 1608 89
+ 534 112
= 1610 705
= 169 1289
imp 1612 89
all 1613
imp 1614 89
imp 1615 772
all 1616
all 1617
s 1205
* 1619 5
s 1620
= 1072 1621
imp 1622 89
all 1623
imp 1624 89
* 1 1621
+ 1626 379
= 17 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1625 1632
imp 1633 89
imp 1634 89
imp 1618 1635
imp 1636 89
imp 1637 89
imp 748 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
= 169 1326
imp 1647 89
all 1648
imp 1649 89
imp 1650 772
all 1651
all 1652
s 1064
* 1654 5
s 1655
= 577 1656
imp 1657 89
all 1658
imp 1659 89
* 1 1656
+ 1661 127
= 17 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1660 1667
imp 1668 89
imp 1669 89
imp 1653 1670
imp 1671 89
imp 1672 89
imp 748 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
* 59 379
= 1682 17
imp 1683 89
imp 1169 1684
imp 1685 89
imp 1686 89
imp 1681 1687
imp 1688 89
imp 1689 89
imp 1646 1690
imp 1691 89
imp 1692 89
imp 1611 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1609 1707
imp 1708 89
imp 1605 1709
imp 1710 89
= 1072 576
imp 1712 89
all 1713
imp 1714 89
imp 1715 191
= 577 379
imp 1717 89
all 1718
imp 1719 89
+ 1108 112
= 1721 705
= 169 1327
imp 1723 89
all 1724
imp 1725 89
imp 1726 772
all 1727
all 1728
s 1654
* 1730 5
s 1731
= 577 1732
imp 1733 89
all 1734
imp 1735 89
* 1 1732
+ 1737 127
= 17 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1736 1743
imp 1744 89
imp 1745 89
imp 1729 1746
imp 1747 89
imp 1748 89
imp 748 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1266 89
imp 1169 1758
imp 1759 89
imp 1760 89
imp 1757 1761
imp 1762 89
imp 1763 89
imp 1646 1764
imp 1765 89
imp 1766 89
imp 1722 1767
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
imp 1720 1781
imp 1782 89
imp 1716 1783
imp 1784 89
s 578
+ 1786 1
= 1787 576
imp 1788 89
all 1789
imp 1790 89
imp 1791 216
= 1721 1073
= 169 1290
imp 1794 89
all 1795
imp 1796 89
imp 1797 772
all 1798
all 1799
s 1619
* 1801 5
s 1802
= 1072 1803
imp 1804 89
all 1805
imp 1806 89
* 1 1803
+ 1808 379
= 17 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1807 1814
imp 1815 89
imp 1816 89
imp 1800 1817
imp 1818 89
imp 1819 89
imp 748 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
+ 379 127
* 59 1829
= 1830 17
imp 1831 89
imp 1169 1832
imp 1833 89
imp 1834 89
imp 1757 1835
imp 1836 89
imp 1837 89
imp 1828 1838
imp 1839 89
imp 1840 89
imp 1793 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 582 1855
imp 1856 89
imp 1792 1857
imp 1858 89
imp 1785 1859
imp 1711 1860
imp 1599 1861
all 1862
all 1863
all 1864
all 1865
all 1866
imp 843 244
all 1868
all 1869
= 680 17
imp 1871 89
all 1872
imp 1873 89
imp 1874 191
imp 1264 1761
imp 1876 89
imp 1877 89
imp 1240 1878
imp 1879 89
imp 1880 89
imp 1204 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 390 1895
imp 1896 89
imp 1875 1897
imp 1898 89
imp 1899 191
imp 1874 1900
all 1901
all 1902
all 1903
= 577 112
imp 1905 89
all 1906
imp 1907 89
imp 1908 1604
= 113 127
imp 1910 89
all 1911
imp 1912 89
+ 527 112
= 1914 534
= 1072 1656
imp 1916 89
all 1917
imp 1918 89
+ 1661 379
= 17 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1919 1925
imp 1926 89
imp 1927 89
imp 1653 1928
imp 1929 89
imp 1930 89
imp 748 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
= 577 1215
imp 1940 89
all 1941
imp 1942 89
+ 1220 127
= 17 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1943 1949
imp 1950 89
imp 1951 89
imp 1212 1952
imp 1953 89
imp 1954 89
imp 748 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 1687
imp 1964 89
imp 1965 89
imp 1939 1966
imp 1967 89
imp 1968 89
imp 1915 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1913 1983
imp 1984 89
imp 1909 1985
imp 1986 89
imp 1908 191
imp 1963 1761
imp 1989 89
imp 1990 89
imp 1939 1991
imp 1992 89
imp 1993 89
imp 1915 1994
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
imp 1913 2008
imp 2009 89
imp 1988 2010
imp 2011 89
imp 2012 104
imp 1987 2013
all 2014
all 2015
all 2016
all 2017
imp 180 1401
= 1062 127
imp 1135 1458
imp 2021 89
imp 2022 89
imp 1428 2023
imp 2024 89
imp 2025 89
imp 2020 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 92 2040
imp 2041 89
imp 2019 2042
imp 2043 89
all 2044
= 577 298
imp 2046 89
all 2047
imp 2048 89
imp 2049 191
= 680 127
imp 2051 89
all 2052
imp 2053 89
+ 844 112
= 2055 534
= 169 1619
imp 2057 89
all 2058
imp 2059 89
imp 2060 772
all 2061
all 2062
s 1213
* 2064 5
s 2065
= 577 2066
imp 2067 89
all 2068
imp 2069 89
* 1 2066
+ 2071 127
= 17 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2070 2077
imp 2078 89
imp 2079 89
imp 2063 2080
imp 2081 89
imp 2082 89
imp 748 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 1761
imp 2092 89
imp 2093 89
imp 1939 2094
imp 2095 89
imp 2096 89
imp 2056 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2054 2111
imp 2112 89
imp 2050 2113
imp 2114 89
+ 855 1
= 2116 298
imp 2117 89
all 2118
imp 2119 89
imp 2120 216
= 680 576
imp 2122 89
all 2123
imp 2124 89
= 2055 1108
= 1072 1732
imp 2127 89
all 2128
imp 2129 89
+ 1737 379
= 17 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2130 2136
imp 2137 89
imp 2138 89
imp 1729 2139
imp 2140 89
imp 2141 89
imp 748 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2091 1835
imp 2151 89
imp 2152 89
imp 2150 2153
imp 2154 89
imp 2155 89
imp 2126 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2125 2170
imp 2171 89
imp 2121 2172
imp 2173 89
imp 2115 2174
imp 1987 2175
all 2176
all 2177
all 2178
all 2179
imp 1899 89
all 2181
imp 2182 89
all 2183
all 2184
imp 953 1500
imp 2186 89
imp 2187 89
imp 748 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
* 5 705
s 2197
+ 2198 1
= 2199 758
imp 2200 89
all 2201
imp 2202 89
+ 763 2197
= 127 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2203 2209
imp 2210 89
imp 340 2211
imp 1515 2212
all 2213
all 2214
imp 2215 1534
imp 2216 89
imp 2217 89
imp 748 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
* 1 112
= 5 2227
imp 2228 89
imp 2226 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2196 2234
all 2235
all 2236
all 2237
imp 2215 1569
imp 2239 89
imp 2240 89
imp 748 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2226 104
imp 2249 2250
all 2251
all 2252
all 2253
all 2254
= 169 1108
imp 2256 89
all 2257
imp 2258 89
imp 2259 2212
all 2260
all 2261
* 1786 5
s 2263
= 680 2264
imp 2265 89
all 2266
imp 2267 89
* 1 2264
+ 2269 112
= 17 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2268 2275
imp 2276 89
imp 2277 89
imp 2262 2278
imp 2279 89
imp 2280 89
imp 748 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
* 5 112
= 1 2290
imp 2289 2291
imp 2249 2292
all 2293
all 2294
all 2295
all 2296
imp 2259 772
all 2298
all 2299
imp 2300 2278
imp 2301 89
imp 2302 89
imp 748 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
= 1 753
imp 2311 2312
imp 1580 2313
all 2314
all 2315
all 2316
imp 2120 191
imp 2150 2094
imp 2319 89
imp 2320 89
imp 2126 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2125 2335
imp 2336 89
imp 2318 2337
imp 2338 89
* 298 5
* 1 168
= 2340 2341
imp 2339 2342
imp 1987 2343
all 2344
all 2345
all 2346
all 2347
imp 1272 89
* 527 379
s 2350
+ 2351 1
= 2352 379
imp 2353 89
all 2354
imp 2355 89
= 112 0
imp 2356 2357
+ 379 1
= 2359 2350
imp 2360 89
all 2361
imp 2362 89
+ 705 112
* 794 705
= 2364 2365
* 1318 1289
= 169 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 772
all 2372
all 2373
* 1326 1205
s 2375
* 2376 5
s 2377
= 1072 2378
imp 2379 89
all 2380
imp 2381 89
* 1 2378
+ 2383 379
= 17 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2382 2389
imp 2390 89
imp 2391 89
imp 2374 2392
imp 2393 89
imp 2394 89
imp 748 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
= 577 1621
imp 2404 89
all 2405
imp 2406 89
+ 1626 127
= 17 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2407 2413
imp 2414 89
imp 2415 89
imp 1618 2416
imp 2417 89
imp 2418 89
imp 748 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
* 59 534
= 2428 17
imp 2429 89
imp 1169 2430
imp 2431 89
imp 2432 89
imp 2427 2433
imp 2434 89
imp 2435 89
imp 2403 2436
imp 2437 89
imp 2438 89
imp 2366 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2363 2453
imp 2454 89
imp 2358 2455
imp 2456 89
= 231 2350
imp 2458 89
all 2459
imp 2460 89
+ 51 17
* 379 127
= 2462 2463
imp 2461 2464
+ 2350 1
= 2466 51
imp 2467 89
all 2468
imp 2469 89
= 17 0
imp 2470 2471
imp 2472 89
imp 2465 2473
imp 2474 89
= 231 379
imp 2476 89
all 2477
imp 2478 89
+ 51 5
= 2480 127
imp 2479 2481
= 2359 51
imp 2483 89
all 2484
imp 2485 89
imp 2486 1604
imp 2487 89
imp 2482 2488
imp 2489 89
* 379 1
= 112 2491
imp 1899 2492
imp 2490 2493
imp 2475 2494
imp 2457 2495
imp 2349 2496
all 2497
all 2498
all 2499
all 2500
all 2501
all 2502
+ 2350 379
s 2504
+ 2505 1
= 2506 379
imp 2507 89
all 2508
imp 2509 89
imp 2510 2357
= 2359 2504
imp 2512 89
all 2513
imp 2514 89
+ 2365 705
= 2364 2516
+ 2367 1289
= 169 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 772
all 2523
all 2524
+ 2375 1205
s 2526
* 2527 5
s 2528
= 1072 2529
imp 2530 89
all 2531
imp 2532 89
* 1 2529
+ 2534 379
= 17 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2533 2540
imp 2541 89
imp 2542 89
imp 2525 2543
imp 2544 89
imp 2545 89
imp 748 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 2436
imp 2555 89
imp 2556 89
imp 2517 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2515 2571
imp 2572 89
imp 2511 2573
imp 2574 89
= 231 2504
imp 2576 89
all 2577
imp 2578 89
+ 2463 127
= 2462 2580
imp 2579 2581
+ 2504 1
= 2583 51
imp 2584 89
all 2585
imp 2586 89
imp 2587 2471
imp 2588 89
imp 2582 2589
imp 2590 89
+ 379 51
* 2592 1
= 112 2593
imp 1899 2594
imp 2490 2595
imp 2591 2596
imp 2575 2597
all 2598
all 2599
all 2600
all 2601
imp 192 2602
all 2603
all 2604
+ 527 379
s 2606
+ 2607 1
= 2608 379
imp 2609 89
all 2610
imp 2611 89
imp 2612 2357
= 2359 2606
imp 2614 89
all 2615
imp 2616 89
+ 794 705
= 2364 2618
+ 1318 1289
= 169 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 772
all 2625
all 2626
+ 1326 1205
s 2628
* 2629 5
s 2630
= 1072 2631
imp 2632 89
all 2633
imp 2634 89
* 1 2631
+ 2636 379
= 17 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 2635 2642
imp 2643 89
imp 2644 89
imp 2627 2645
imp 2646 89
imp 2647 89
imp 748 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 2436
imp 2657 89
imp 2658 89
imp 2619 2659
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
imp 2617 2673
imp 2674 89
imp 2613 2675
imp 2676 89
+ 1064 794
= 169 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 772
all 2683
all 2684
+ 705 534
s 2686
* 2687 5
s 2688
= 680 2689
imp 2690 89
all 2691
imp 2692 89
* 1 2689
+ 2694 112
= 17 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2693 2700
imp 2701 89
imp 2702 89
imp 2685 2703
imp 2704 89
imp 2705 89
imp 748 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
* 363 5
= 2715 1
imp 2714 2716
imp 1135 2717
imp 1100 2718
imp 2677 2719
all 2720
all 2721
all 2722
all 2723
all 2724
all 2725
imp 1604 89
* 51 127
s 2728
= 733 2729
imp 2730 89
all 2731
imp 2732 89
* 1 2729
+ 2734 51
= 379 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2733 2740
imp 2741 89
= 1072 705
imp 2743 89
all 2744
imp 2745 89
* 379 534
+ 2747 534
= 231 2748
imp 2749 89
all 2750
imp 2751 89
+ 51 112
* 127 527
+ 2754 527
= 2753 2755
imp 2752 2756
+ 2748 1
= 2758 51
imp 2759 89
all 2760
imp 2761 89
imp 2762 2357
imp 2763 89
imp 2757 2764
imp 2765 89
= 231 534
imp 2767 89
all 2768
imp 2769 89
= 2462 527
imp 2770 2771
+ 534 1
= 2773 51
imp 2774 89
all 2775
imp 2776 89
imp 2777 2471
imp 2778 89
imp 2772 2779
imp 2780 89
* 578 794
s 2782
= 169 2783
imp 2784 89
all 2785
imp 2786 89
* 1 2783
+ 2788 17
= 1064 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2787 2794
imp 2795 89
+ 422 1
* 1786 794
s 2798
= 2797 2799
imp 2800 89
all 2801
imp 2802 89
* 1 2799
+ 2804 69
= 1064 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2803 2810
imp 2811 89
imp 2796 2812
imp 2012 2813
imp 2781 2814
imp 2766 2815
imp 2746 2816
all 2817
all 2818
all 2819
all 2820
all 2821
= 577 2783
imp 2823 89
all 2824
imp 2825 89
+ 2788 127
= 1064 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2826 2832
imp 2833 89
* 5 1064
s 2835
+ 2836 1
= 2837 758
imp 2838 89
all 2839
imp 2840 89
+ 763 2835
= 127 2842
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 2841 2847
imp 2848 89
imp 340 2849
imp 1104 2850
all 2851
all 2852
imp 2853 1417
imp 2854 89
imp 2855 89
imp 748 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
* 794 1205
= 169 2865
imp 2866 89
all 2867
imp 2868 89
imp 2869 772
all 2870
all 2871
* 534 794
s 2873
* 2874 5
s 2875
= 680 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 112
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
imp 2889 89
imp 2872 2890
imp 2891 89
imp 2892 89
imp 748 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 2716
imp 1135 2902
imp 2864 2903
imp 2834 2904
all 2905
all 2906
all 2907
all 2908
imp 378 2909
all 2910
imp 2822 2911
imp 2742 2912
imp 843 2913
imp 2727 2914
all 2915
all 2916
all 2917
all 2918
all 2919
imp 950 244
all 2921
all 2922
imp 244 2923
all 2924
= 680 379
imp 2926 89
all 2927
imp 2928 89
* 127 112
+ 2930 17
= 2931 379
imp 2932 89
imp 2929 2933
imp 2934 89
= 7 379
imp 2936 89
all 2937
imp 2938 89
* 127 5
+ 2940 1
= 2941 379
imp 2942 89
imp 2939 2943
imp 2944 89
= 112 5
= 17 1
imp 2947 89
imp 2946 2948
imp 2949 89
imp 2945 2950
imp 2935 2951
all 2952
all 2953
all 2954
all 2955
all 2956
all 2957
imp 2471 1604
= 7 127
imp 2960 89
all 2961
imp 2962 89
+ 363 1
= 2964 127
imp 2965 89
imp 2963 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 508 2971
imp 2972 89
imp 2959 2973
imp 2974 89
imp 2471 191
+ 148 1
= 2977 127
imp 2978 89
imp 2963 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 508 2984
imp 2985 89
imp 2976 2986
imp 2987 89
imp 2988 104
imp 2975 2989
all 2990
all 2991
all 2992
all 2993
+ 69 1
= 2995 112
imp 2996 89
imp 438 2997
imp 2998 89
imp 2999 2975
all 3000
all 3001
all 3002
all 3003
= 2977 17
imp 3005 89
imp 2963 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 508 3011
imp 3012 89
imp 2976 3013
imp 3014 89
= 70 5
imp 3015 3016
imp 257 3017
all 3018
all 3019
all 3020
+ 1073 1
= 3022 1656
imp 3023 89
all 3024
imp 3025 89
+ 1661 705
= 17 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3026 3032
imp 3033 89
imp 3034 89
imp 1653 3035
imp 3036 89
imp 3037 89
imp 748 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 1209 2850
all 3047
all 3048
+ 844 1
= 3050 1215
imp 3051 89
all 3052
imp 3053 89
+ 1220 527
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3054 3060
imp 3061 89
imp 3062 89
imp 3049 3063
imp 3064 89
imp 3065 89
imp 748 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
* 2930 17
= 3075 5
= 363 0
imp 3077 191
= 231 2930
imp 3079 89
all 3080
imp 3081 89
= 7 2463
imp 3083 89
all 3084
imp 3085 89
* 2930 5
+ 3087 1
= 3088 17
imp 3089 89
imp 3086 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3082 3095
imp 3096 89
imp 3078 3097
imp 3098 89
= 127 1
imp 3099 3100
imp 3076 3101
imp 1240 3102
imp 3074 3103
imp 3046 3104
all 3105
all 3106
all 3107
all 3108
all 3109
all 3110
all 3111
all 3112
imp 3113 89
imp 2920 3114
imp 3115 89
imp 3116 89
imp 989 3117
imp 3118 89
imp 3119 89
imp 889 3120
imp 3121 89
hyp
mp 731 3123 3123
mp 889 3123 3123
mp 989 3123 3123
mp 2920 3123 3123
mp 3113 3127 3123
intro 3128
mp 3116 3126 3129
intro 3130
mp 3119 3125 3131
intro 3132
mp 3122 3124 3133
intro 3134
intro 3135
= 2930 193
imp 3137 89
all 3138
imp 3077 89
spec 198 363 3123
= 0 363
= 0 1
imp 3143 89
imp 244 3144
spec 189 0 3123
spec 3145 363 3146
* 379 5
= 231 3148
imp 3149 89
all 3150
imp 3151 89
imp 244 3152
imp 2479 3153
spec 251 112 3123
spec 3154 17 3155
* 5 1205
s 3157
+ 3158 1
= 3159 758
imp 3160 89
all 3161
imp 3162 89
+ 763 3157
= 127 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3163 3169
imp 3170 89
imp 340 3171
imp 1650 3172
all 3173
all 3174
= 680 1656
imp 3176 89
all 3177
imp 3178 89
+ 1661 112
= 17 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3179 3185
imp 3186 89
imp 3187 89
imp 3175 3188
imp 3189 89
imp 3190 89
imp 748 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 244
* 5 1326
s 3201
+ 3202 1
= 3203 758
imp 3204 89
all 3205
imp 3206 89
+ 763 3201
= 127 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 3207 3213
imp 3214 89
imp 340 3215
imp 698 3216
all 3217
all 3218
imp 3219 832
imp 3220 89
imp 3221 89
imp 748 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 244
all 3231
= 231 527
imp 3233 89
all 3234
imp 3235 89
spec 2924 379 3123
= 680 1621
imp 3238 89
all 3239
imp 3240 89
+ 1626 112
= 17 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3241 3247
imp 3248 89
imp 3249 89
imp 1618 3250
imp 3251 89
imp 3252 89
imp 748 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 244
spec 1869 534 3123
spec 3262 379 3263
mp 3046 3264 3123
mp 3236 3237 3265
spec 3232 527 3266
spec 3200 112 3267
mp 3074 3268 3123
mp 374 3156 3269
imp 1653 3188
imp 3271 89
imp 3272 89
imp 748 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 244
spec 1869 527 3123
spec 3282 17 3283
mp 1240 3284 3123
mp 508 3270 3285
mp 3082 3147 3286
= 1 2930
refl 363
law 3289
subst 3288 363 0 3123 3290
mp 3142 3287 3291
intro 3292
mp 3140 3141 3293
= 379 5
* 379 193
= 3296 221
* 527 193
= 3298 220
= 527 17
imp 3299 3300
* 534 193
= 3302 221
= 534 5
imp 3303 3304
all 3305
spec 229 379 3123
spec 3306 5 3307
spec 3301 1 3308
* 527 1
= 3310 70
* 527 2463
= 3312 1
* 5 2930
= 112 1
* 2463 17
= 3316 1
* 112 127
* 5 3318
* 17 2463
= 1 3320
= 3320 70
* 1 379
= 2491 3323
spec 66 127 3123
spec 3324 112 3325
refl 3314
law 3327
subst 3322 2930 3318 3326 3328
subst 3321 3314 3319 3329 3328
* 3318 5
* 127 379
* 3332 17
= 3333 1
* 5 127
* 112 3335
* 17 379
* 127 3337
= 3338 1
* 2290 127
* 17 127
* 3341 1
* 127 1
* 17 3343
= 3342 3344
* 148 1
* 112 59
= 3346 3347
all 3348
spec 86 5 3123
spec 3349 112 3350
spec 3345 127 3351
* 148 127
* 146 379
= 3354 3323
* 1 127
= 3343 3356
spec 66 112 3123
spec 3357 5 3358
refl 3353
law 3360
subst 3355 148 2290 3359 3361
= 1 3354
* 146 1
* 127 70
= 3364 3365
* 3148 1
* 379 59
= 3367 3368
all 3369
spec 86 112 3123
spec 3370 5 3371
spec 3366 127 3372
subst 3363 3353 3336 3373 3361
subst 3339 3353 3340 3362 3374
subst 3339 3340 3319 3352 3375
* 112 2940
* 379 17
* 127 3378
= 3379 3343
spec 3324 5 3325
refl 3377
law 3382
subst 3380 2940 3335 3381 3383
* 3332 1
* 127 2491
= 3385 3386
spec 3370 127 3371
spec 3387 5 3388
subst 3334 3377 3336 3384 3389
subst 3334 3336 3319 3376 3390
* 1 17
= 3316 3392
refl 3087
law 3394
subst 3393 2930 3318 3326 3395
subst 3317 3331 3319 3391 3396
subst 3317 3319 3314 3330 3397
= 1 3316
= 2930 0
imp 3400 1604
= 231 2463
imp 3402 89
all 3403
imp 3404 89
= 7 2350
imp 3406 89
all 3407
imp 3408 89
+ 3316 1
= 3410 112
imp 3411 89
imp 3409 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3405 3417
imp 3418 89
imp 3401 3419
imp 3420 89
* 2463 1
= 3422 112
imp 3423 89
all 3424
imp 3425 89
* 2350 1
= 3427 127
imp 3428 89
all 3429
imp 3430 89
= 2463 0
imp 3432 191
* 534 527
= 7 3434
imp 3435 89
all 3436
imp 3437 89
* 2350 5
+ 3439 1
= 3440 127
imp 3441 89
imp 3438 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 2461 3447
imp 3448 89
imp 3433 3449
imp 3450 89
imp 3451 3423
imp 3431 3452
* 3434 1
= 3454 17
imp 3455 89
all 3456
imp 3457 89
= 2350 0
imp 3459 191
= 231 3434
imp 3461 89
all 3462
imp 3463 89
* 705 534
= 7 3465
imp 3466 89
all 3467
imp 3468 89
* 3434 5
+ 3470 1
= 3471 17
imp 3472 89
imp 3469 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3464 3478
imp 3479 89
imp 3460 3480
imp 3481 89
= 3427 5
imp 3482 3483
imp 3458 3484
all 3485
spec 3020 2930 3123
spec 3486 17 3487
spec 3453 5 3488
* 2930 379
= 3490 17
spec 3424 379 3123
* 2463 527
= 3493 1
* 2463 112
* 112 3332
* 2350 127
= 1 3497
= 3497 1
* 3332 112
* 379 527
* 3501 127
= 3502 1
* 127 954
* 379 2754
= 3505 1
* 3318 379
spec 3387 379 3388
* 1 527
= 3493 3509
refl 3490
law 3511
subst 3510 2930 3318 3326 3512
= 1 3493
* 379 3343
= 3422 3515
* 527 5
* 3517 1
* 527 59
= 3518 3519
all 3520
spec 86 127 3123
spec 3521 112 3522
spec 3516 379 3523
subst 3514 3490 3504 3524 3512
subst 3506 3490 3507 3513 3525
subst 3506 3507 3496 3508 3526
* 379 112
* 127 3528
* 527 127
* 379 3530
= 3531 2491
= 3310 3509
spec 66 379 3123
spec 3533 112 3534
refl 3529
law 3536
subst 3532 3528 954 3535 3537
* 3501 1
* 379 3310
= 3539 3540
spec 3521 379 3522
spec 3541 112 3542
subst 3503 3529 3504 3538 3543
subst 3503 3504 3496 3527 3544
= 3497 3356
spec 3533 127 3534
refl 3495
law 3548
subst 3546 2463 3332 3547 3549
subst 3499 3500 3496 3545 3550
subst 3498 3495 3496 3551 3549
subst 3494 3507 3496 3508 3513
subst 3494 3496 3495 3552 3553
subst 3494 3495 17 3123 3554
mp 3491 3492 3555
intro 3556
mp 3426 3489 3557
mp 3421 3558 3123
subst 3399 3087 17 3559 3395
subst 3315 3087 3314 3398 3560
* 379 3318
* 527 3332
= 3563 1
* 112 2463
* 127 2350
= 3566 3343
refl 3565
law 3568
subst 3567 2463 3332 3547 3569
* 954 127
* 2754 1
* 127 3310
= 3572 3573
spec 3370 379 3371
spec 3574 127 3575
* 3528 127
* 3530 379
= 3578 3323
refl 3577
law 3580
subst 3579 3528 954 3535 3581
= 1 3578
* 3530 1
* 527 3343
= 3584 3585
* 534 5
* 3587 1
* 534 59
= 3588 3589
all 3590
spec 86 379 3123
spec 3591 112 3592
spec 3586 127 3593
subst 3583 3577 3562 3594 3581
subst 3564 3577 3571 3582 3595
subst 3564 3571 3565 3576 3596
subst 3564 3565 3496 3570 3597
= 3312 3310
* 379 2930
refl 3600
law 3601
subst 3599 2930 3318 3326 3602
subst 3313 3562 3496 3598 3603
subst 3313 3496 3495 3552 3604
subst 3313 3495 17 3123 3605
subst 3313 17 3314 3561 3606
subst 3311 2930 193 3123 3607
mp 3297 3309 3608
mp 3295 3123 3609
intro 3610
gen 3611
mp 3139 3294 3612
intro 3613
dne 3614
intro 3615
intro 3616
intro 3617
intro 3618
intro 3619
gen 3620
gen 3621
gen 3622
gen 3623
gen 3624
gen 3625
gen 3626
gen 3627
mp 3113 3136 3628
intro 3629
= 148 17
imp 2357 89
= 146 1
= 146 3343
imp 2357 191
= 2941 112
imp 3636 89
imp 2939 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 374 3642
imp 3643 89
imp 3635 3644
imp 3645 89
imp 2357 1604
= 147 112
imp 3648 89
imp 2939 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 374 3654
imp 3655 89
imp 3647 3656
imp 3657 89
imp 1272 2471
= 7 527
imp 3660 89
all 3661
imp 3662 89
+ 3528 1
= 3664 127
imp 3665 89
imp 3663 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 2479 3671
imp 3672 89
imp 3659 3673
imp 3674 89
imp 1272 191
+ 3148 1
= 3677 127
imp 3678 89
imp 3663 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 2479 3684
imp 3685 89
imp 3676 3686
imp 3687 89
imp 3688 2947
imp 3675 3689
= 379 0
imp 3691 1604
= 7 534
imp 3693 89
all 3694
imp 3695 89
* 527 17
+ 3697 1
= 3698 379
imp 3699 89
imp 3696 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3236 3705
imp 3706 89
imp 3692 3707
imp 3708 89
imp 3691 191
+ 3517 1
= 3711 379
imp 3712 89
imp 3696 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3236 3718
imp 3719 89
imp 3710 3720
imp 3721 89
imp 3722 104
imp 3709 3723
all 3724
= 2964 527
imp 3726 89
imp 2963 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 508 3732
imp 3733 89
imp 2959 3734
imp 3735 89
= 2977 527
imp 3737 89
imp 2963 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 508 3743
imp 3744 89
imp 2976 3745
imp 3746 89
imp 3747 104
imp 3736 3748
all 3749
all 3750
spec 2993 17 3123
spec 3751 112 3752
spec 3725 5 3753
spec 3690 1 3754
mp 3658 3755 3123
+ 253 0
= 3757 17
imp 3758 89
imp 374 3759
imp 3760 89
imp 1272 1604
+ 3378 1
= 3763 127
imp 3764 89
imp 3663 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 2479 3770
imp 3771 89
imp 3762 3772
imp 3773 89
imp 3639 3774
imp 3681 3709
all 3776
= 2995 379
imp 3778 89
imp 438 3779
imp 3780 89
imp 3781 3736
all 3782
all 3783
spec 3003 17 3123
spec 3784 112 3785
spec 3777 1 3786
spec 3775 0 3787
= 0 112
imp 3789 89
= 2 127
imp 3791 89
all 3792
imp 3793 89
imp 3144 244
imp 97 3795
spec 210 0 3123
spec 3796 112 3797
spec 97 112 3123
mp 3794 3798 3799
refl 0
law 3801
subst 191 0 112 3123 3802
mp 2357 3123 3803
intro 3804
mp 3790 3800 3805
mp 374 3123 3806
+ 2940 0
= 3808 1
= 1 2940
spec 3357 1 3358
refl 253
law 3812
subst 3810 253 2227 3811 3813
+ 2227 0
add0 2227
law 3816
+ 1 0
= 3808 3818
refl 3757
law 3820
subst 3819 253 2227 3811 3821
subst 3809 3815 2227 3817 3822
subst 3809 2227 253 3814 3823
subst 3809 253 17 3123 3824
mp 3758 3807 3825
intro 3826
mp 3761 3788 3827
mp 3646 3756 3828
refl 148
law 3830
subst 3634 5 1 3829 3831
subst 3633 253 17 3123 3832
mp 3631 3123 3833
intro 3834
* 0 5
* 0 17
= 3837 1
= 3836 1
= 3836 64
= 1 127
refl 112
law 3842
subst 3841 112 0 3123 3843
refl 48
law 3845
subst 3840 0 112 3844 3846
subst 3839 253 17 3123 3847
= 1 3836
spec 49 1 3123
subst 3849 48 0 3850 3846
spec 49 5 3123
subst 3838 0 48 3851 3852
subst 3838 48 17 3848 3853
= 146 3392
subst 3855 112 0 3123 3831
subst 3633 3836 17 3854 3856
mp 3631 3123 3857
intro 3858
mp 3632 3835 3859
intro 3860
dne 3861
mp 3631 3123 3862
intro 3863
gen 3864
mp 256 3123 3865
intro 3866
dne 3867
intro 3868
intro 3869
gen 3870
gen 3871
gen 3872
mp 3021 3630 3873
intro 3874
= 0 17
spec 3145 17 3146
= 231 168
imp 3878 89
all 3879
imp 3880 89
imp 186 244
imp 3881 3882
imp 108 244
imp 240 3884
all 3885
spec 125 51 3123
spec 3886 193 3887
spec 3883 17 3888
imp 97 235
spec 175 0 3123
spec 3890 1 3891
spec 97 1 3123
mp 97 3892 3893
mp 235 3889 3894
mp 438 3123 3123
intro 3896
intro 3897
mp 2998 3123 3898
intro 3899
dne 3900
mp 438 3895 3901
mp 508 3877 3902
= 1 112
refl 17
law 3905
subst 3904 17 0 3123 3906
mp 3876 3903 3907
intro 3908
dne 3909
intro 3910
mp 2959 3123 3911
spec 2969 1 3123
mp 2999 3913 3123
intro 3914
intro 3915
mp 2972 3912 3916
intro 3917
intro 3918
gen 3919
gen 3920
gen 3921
gen 3922
mp 3004 3875 3923
intro 3924
imp 2471 89
mp 2972 3123 3123
intro 3927
intro 3928
mp 2974 3123 3929
intro 3930
dne 3931
imp 3876 89
= 2 112
imp 3934 89
all 3935
imp 3936 89
spec 3796 17 3797
spec 97 17 3123
mp 3937 3938 3939
subst 191 0 17 3123 3802
mp 2471 3123 3941
intro 3942
mp 3933 3940 3943
mp 508 3932 3944
= 147 379
imp 3946 89
imp 2939 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 374 3952
imp 3953 89
imp 3647 3954
mp 3953 3123 3123
intro 3956
intro 3957
mp 3955 3123 3958
intro 3959
dne 3960
mp 374 3961 3806
= 112 17
imp 3963 187
+ 2930 5
= 3965 379
imp 3966 89
imp 526 3967
imp 3968 89
= 680 527
imp 3970 89
all 3971
imp 3972 89
+ 2463 17
= 3974 527
imp 3975 89
imp 3973 3976
imp 3977 89
= 3664 527
imp 3979 89
imp 3663 3980
imp 3981 89
= 127 112
imp 3983 2948
imp 3984 89
imp 3982 3985
imp 3978 3986
= 577 534
imp 3988 89
all 3989
imp 3990 89
+ 2350 112
= 3992 534
imp 3993 89
imp 3991 3994
imp 3995 89
= 3711 534
imp 3997 89
imp 3696 3998
imp 3999 89
imp 3315 89
imp 3295 4001
imp 4002 89
imp 4000 4003
imp 3996 4004
all 4005
= 680 705
imp 4007 89
all 4008
imp 4009 89
+ 3434 17
= 4011 705
imp 4012 89
imp 4010 4013
imp 4014 89
= 7 705
imp 4016 89
all 4017
imp 4018 89
+ 3587 1
= 4020 705
imp 4021 89
imp 4019 4022
imp 4023 89
= 527 5
imp 4025 2948
imp 4026 89
imp 4024 4027
imp 4015 4028
all 4029
all 4030
= 680 794
imp 4032 89
all 4033
imp 4034 89
* 705 112
+ 4036 17
= 4037 794
imp 4038 89
imp 4035 4039
imp 4040 89
= 7 794
imp 4042 89
all 4043
imp 4044 89
* 705 5
+ 4046 1
= 4047 794
imp 4048 89
imp 4045 4049
imp 4050 89
imp 4051 2950
imp 4041 4052
all 4053
all 4054
all 4055
= 2931 1064
imp 4057 89
imp 2929 4058
imp 4059 89
= 2941 1064
imp 4061 89
imp 2939 4062
imp 4063 89
imp 4064 2950
imp 4060 4065
all 4066
all 4067
all 4068
all 4069
spec 2957 379 3123
spec 4070 127 4071
spec 4056 112 4072
spec 4031 5 4073
spec 4006 17 4074
spec 3987 1 4075
mp 3969 4076 3123
mp 3949 4077 3123
mp 3963 3123 3123
intro 4079
intro 4080
mp 3964 4078 4081
intro 4082
dne 4083
intro 4084
mp 3946 3123 3123
intro 4086
intro 4087
mp 3948 3123 4088
intro 4089
dne 4090
mp 3946 4085 4091
intro 4092
mp 2939 3123 3123
intro 4094
intro 4095
mp 3948 3123 4096
intro 4097
dne 4098
mp 2939 4093 4099
intro 4100
mp 3949 4101 3123
mp 3963 3123 4102
intro 4103
gen 4104
mp 3951 3962 4105
intro 4106
dne 4107
intro 4108
mp 2965 3123 3123
intro 4110
intro 4111
mp 2967 3123 4112
intro 4113
dne 4114
mp 2965 4109 4115
intro 4116
mp 2963 3123 3123
intro 4118
intro 4119
mp 2967 3123 4120
intro 4121
dne 4122
mp 2963 4117 4123
intro 4124
mp 2968 4125 3123
mp 37 3123 4126
intro 4127
gen 4128
mp 2970 3945 4129
intro 4130
dne 4131
mp 104 3123 4132
intro 4133
= 1 5
mp 2976 3123 3123
intro 4136
intro 4137
mp 2987 3123 4138
intro 4139
dne 4140
mp 2471 4141 3123
refl 1
law 4143
subst 4135 1 0 4142 4144
mp 2959 3123 3123
intro 4146
intro 4147
mp 2974 3123 4148
intro 4149
dne 4150
mp 2471 4151 3123
subst 2947 0 1 4145 4152
mp 104 3123 4153
intro 4154
mp 3926 4134 4155
intro 4156
dne 4157
intro 4158
intro 4159
gen 4160
gen 4161
gen 4162
gen 4163
mp 2994 3925 4164
intro 4165
= 379 193
imp 4167 89
all 4168
spec 352 127 3123
= 231 298
imp 4171 89
all 4172
imp 4173 89
= 231 576
imp 4175 89
all 4176
imp 4177 89
= 577 5
imp 4179 89
all 4180
imp 4181 89
imp 4182 244
imp 4178 4183
spec 3886 168 3887
spec 4184 127 4185
spec 3890 17 3891
mp 3937 4187 3939
mp 4174 4186 4188
mp 2929 3123 3123
intro 4190
intro 4191
mp 2934 3123 4192
intro 4193
dne 4194
mp 2929 4189 4195
mp 2479 4170 4196
= 127 17
imp 2946 89
imp 4198 4199
imp 4200 89
= 577 6
imp 4202 89
all 4203
imp 4204 89
* 193 127
+ 4206 112
= 4207 527
imp 4208 89
imp 4205 4209
imp 4210 89
* 193 17
+ 4212 5
= 4213 527
imp 4214 89
imp 173 4215
imp 4216 89
= 113 379
imp 4218 89
all 4219
imp 4220 89
= 2359 112
imp 4222 89
all 4223
imp 4224 89
= 1274 5
imp 4226 89
all 4227
imp 4228 89
= 8 527
imp 4230 89
all 4231
imp 4232 89
= 379 1
imp 4233 4234
imp 4229 4235
spec 214 127 3123
spec 4236 17 4237
= 680 168
imp 4239 89
all 4240
imp 4241 89
* 6 112
+ 4243 17
= 4244 534
+ 58 127
= 4246 534
imp 4247 378
imp 4245 4248
imp 4242 4249
+ 753 112
= 4251 705
+ 1546 379
= 4253 705
imp 4254 204
imp 4252 4255
imp 2049 4256
all 4257
+ 2340 127
= 4259 794
= 602 794
imp 4261 204
imp 4260 4262
imp 1715 4263
all 4264
all 4265
= 584 1064
= 587 1064
imp 4268 204
imp 4267 4269
imp 582 4270
all 4271
all 4272
all 4273
= 584 1205
= 587 1205
imp 4276 204
imp 4275 4277
imp 582 4278
all 4279
all 4280
all 4281
all 4282
spec 596 527 3123
spec 4283 1 4284
spec 4274 5 4285
spec 4266 112 4286
spec 4258 17 4287
spec 4250 127 4288
mp 173 4289 3123
mp 4214 4290 3123
mp 4208 4291 3123
mp 4225 4238 4292
= 1072 168
imp 4294 89
all 4295
imp 4296 89
* 6 379
+ 4298 127
= 4299 534
+ 58 17
= 4301 534
imp 4302 4233
imp 4300 4303
imp 4297 4304
= 3050 298
imp 4306 89
all 4307
imp 4308 89
+ 753 379
= 4310 705
+ 1546 112
= 4312 705
imp 4313 204
imp 4311 4314
imp 4309 4315
all 4316
= 1267 576
imp 4318 89
all 4319
imp 4320 89
+ 2340 527
= 4322 794
imp 4323 4262
imp 4321 4324
all 4325
all 4326
spec 4274 112 4285
spec 4327 5 4328
spec 4317 127 4329
spec 4305 17 4330
mp 4205 4331 3123
mp 4208 4332 3123
mp 4214 4333 3123
mp 4221 4293 4334
mp 4198 3123 4335
+ 4206 5
= 4207 4337
+ 1 127
= 4339 42
imp 4340 4198
+ 1 379
= 4342 13
imp 4343 3295
all 4344
spec 46 112 3123
spec 4345 5 4346
spec 4341 4206 4347
= 4299 1
= 534 1
= 4244 4301
= 1 379
refl 127
law 4353
subst 4352 127 17 4335 4354
refl 4213
law 4356
subst 4351 17 127 4355 4357
= 1 4244
subst 4359 4213 527 3123 4357
subst 4350 4213 4337 4358 4360
subst 4349 527 4337 4361 3123
mp 4338 4348 4362
mp 2946 4336 4363
intro 4364
intro 4365
mp 4214 3123 3123
intro 4367
intro 4368
mp 4216 3123 4369
intro 4370
dne 4371
mp 4214 4366 4372
intro 4373
mp 173 3123 3123
intro 4375
intro 4376
mp 4216 3123 4377
intro 4378
dne 4379
mp 173 4374 4380
intro 4381
= 680 5
imp 4383 89
all 4384
imp 4385 89
+ 2227 17
= 4387 534
imp 4388 89
imp 4386 4389
imp 4390 89
subst 4391 379 193 3123 3123
mp 4217 4382 4392
intro 4393
mp 4208 3123 3123
intro 4395
intro 4396
mp 4210 3123 4397
intro 4398
dne 4399
mp 4208 4394 4400
intro 4401
mp 4205 3123 3123
intro 4403
intro 4404
mp 4210 3123 4405
intro 4406
dne 4407
mp 4205 4402 4408
intro 4409
= 1072 5
imp 4411 89
all 4412
imp 4413 89
+ 3323 127
= 4415 534
imp 4416 89
imp 4414 4417
imp 4418 89
subst 4419 379 193 3123 3123
mp 4211 4410 4420
mp 4201 3123 4421
intro 4422
gen 4423
mp 4169 4197 4424
intro 4425
dne 4426
intro 4427
intro 4428
gen 4429
gen 4430
gen 4431
gen 4432
gen 4433
gen 4434
mp 2958 4166 4435
intro 4436
imp 2196 244
all 4438
imp 2922 4439
all 4440
imp 1032 244
all 4442
ind 2922
imp 752 936
all 4445
all 4446
imp 4447 1021
imp 4448 89
imp 4449 89
imp 748 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 1033
spec 1035 5 3123
spec 4459 1 4460
mp 1032 4461 3123
subst 4135 1 51 4462 4144
spec 92 51 3123
subst 244 51 1 4463 4464
intro 4465
gen 4466
mp 4443 4444 4467
* 5 794
s 4469
+ 4470 1
= 4471 758
imp 4472 89
all 4473
imp 4474 89
+ 763 4469
= 127 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4475 4481
imp 4482 89
imp 340 4483
imp 1139 4484
all 4485
all 4486
imp 4487 1158
imp 4488 89
imp 4489 89
imp 748 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
= 5 3356
imp 4499 89
imp 4498 4500
imp 4501 89
imp 4502 89
all 4503
imp 4504 89
imp 2289 4505
imp 848 4484
all 4507
all 4508
imp 4509 1500
imp 4510 89
imp 4511 89
imp 748 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 1515 2850
all 4521
all 4522
imp 4523 1534
imp 4524 89
imp 4525 89
imp 748 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
= 5 3323
imp 4535 89
imp 4534 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4520 4541
all 4542
spec 2237 17 3123
spec 4543 5 4544
spec 4506 1 4545
mp 2196 4546 3123
= 1 17
mp 2228 3123 3123
intro 4549
intro 4550
mp 2230 3123 4551
intro 4552
dne 4553
refl 5
law 4555
subst 4548 5 2227 4554 4556
spec 251 1 3123
spec 250 112 4558
imp 4498 244
spec 4560 1 3123
mp 2226 3123 3123
intro 4562
intro 4563
mp 2230 3123 4564
intro 4565
dne 4566
mp 2226 4561 4567
mp 244 4559 4568
mp 374 4569 3123
subst 244 2227 5 4557 4570
mp 240 3123 4571
intro 4572
gen 4573
mp 2233 4547 4574
intro 4575
dne 4576
intro 4577
gen 4578
intro 4579
gen 4580
mp 4441 4468 4581
intro 4582
gen 4583
mp 2925 4437 4584
intro 4585
= 577 2799
imp 4587 89
all 4588
imp 4589 89
+ 2804 127
= 1064 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4590 4596
imp 4597 89
= 169 1213
imp 4599 89
all 4600
imp 4601 89
imp 4602 2850
all 4603
all 4604
s 1108
* 4606 5
s 4607
= 1072 4608
imp 4609 89
all 4610
imp 4611 89
* 1 4608
+ 4613 379
= 17 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4612 4619
imp 4620 89
imp 4621 89
imp 4605 4622
imp 4623 89
imp 4624 89
imp 748 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4602 772
all 4634
all 4635
= 577 4608
imp 4637 89
all 4638
imp 4639 89
+ 4613 127
= 17 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 4640 4646
imp 4647 89
imp 4648 89
imp 4636 4649
imp 4650 89
imp 4651 89
imp 748 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
* 1213 1205
= 169 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 772
all 4666
all 4667
* 1108 794
s 4669
* 4670 5
s 4671
= 680 4672
imp 4673 89
all 4674
imp 4675 89
* 1 4672
+ 4677 112
= 17 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4676 4683
imp 4684 89
imp 4685 89
imp 4668 4686
imp 4687 89
imp 4688 89
imp 748 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 2716
imp 4660 4698
imp 4633 4699
imp 4598 4700
all 4701
all 4702
all 4703
all 4704
imp 2963 4705
imp 2910 4706
all 4707
* 51 705
s 4709
= 577 4710
imp 4711 89
all 4712
imp 4713 89
* 1 4710
+ 4715 127
= 794 4716
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 4714 4721
imp 4722 89
imp 752 4484
all 4724
all 4725
= 1072 735
imp 4727 89
all 4728
imp 4729 89
+ 740 379
= 17 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 4730 4736
imp 4737 89
imp 4738 89
imp 4726 4739
imp 4740 89
imp 4741 89
imp 748 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
* 0 1064
= 169 4751
imp 4752 89
all 4753
imp 4754 89
imp 4755 772
all 4756
all 4757
* 0 705
s 4759
* 4760 5
s 4761
= 680 4762
imp 4763 89
all 4764
imp 4765 89
* 1 4762
+ 4767 112
= 17 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4766 4773
imp 4774 89
imp 4775 89
imp 4758 4776
imp 4777 89
imp 4778 89
imp 748 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 2716
imp 1452 4788
imp 4750 4789
imp 4723 4790
all 4791
all 4792
all 4793
all 4794
imp 3937 4795
ind 2910
* 2227 17
= 4798 5
= 733 4710
imp 4800 89
all 4801
imp 4802 89
+ 4715 51
= 794 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4803 4809
imp 4810 89
* 51 794
s 4812
= 1072 4813
imp 4814 89
all 4815
imp 4816 89
* 1 4813
+ 4818 379
= 1064 4819
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 4817 4824
imp 4825 89
= 7 4813
imp 4827 89
all 4828
imp 4829 89
+ 4818 5
= 1064 4831
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
imp 4830 4836
imp 4837 89
imp 4838 3100
imp 4826 4839
* 51 1064
s 4841
= 169 4842
imp 4843 89
all 4844
imp 4845 89
* 1 4842
+ 4847 17
= 1205 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4846 4853
imp 4854 89
= 7 4842
imp 4856 89
all 4857
imp 4858 89
+ 4847 5
= 1205 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4859 4865
imp 4866 89
imp 4867 104
imp 4855 4868
all 4869
* 298 1205
s 4871
= 169 4872
imp 4873 89
all 4874
imp 4875 89
* 1 4872
+ 4877 17
= 1326 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
imp 4876 4883
imp 4884 89
= 7 4872
imp 4886 89
all 4887
imp 4888 89
+ 4877 5
= 1326 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4889 4895
imp 4896 89
imp 4897 104
imp 4885 4898
all 4899
all 4900
= 1289 477
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
imp 475 4906
imp 4907 89
= 1289 632
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 631 4913
imp 4914 89
imp 4915 104
imp 4908 4916
all 4917
all 4918
all 4919
spec 645 705 3123
spec 4920 534 4921
spec 4901 0 4922
spec 4870 112 4923
spec 4840 51 4924
mp 4723 4925 3123
mp 4811 4926 3123
subst 3841 112 51 4927 3843
* 55 17
= 4929 5
imp 752 2850
all 4931
all 4932
imp 4933 1021
imp 4934 89
imp 4935 89
imp 748 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 1033
spec 1035 127 3123
spec 4945 17 4946
mp 4750 4947 3123
subst 3904 17 51 4948 3906
* 51 51
* 4950 1
= 4951 5
spec 1048 5 3123
mp 1452 4953 3123
subst 4548 5 51 4954 4556
* 4950 51
= 4956 1
spec 1048 1 3123
imp 526 772
all 4959
all 4960
s 2340
= 577 4962
imp 4963 89
all 4964
imp 4965 89
* 1 4962
+ 4967 127
= 17 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 4966 4973
imp 4974 89
imp 4975 89
imp 4961 4976
imp 4977 89
imp 4978 89
imp 748 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
* 0 379
spec 49 379 3123
subst 4987 4988 0 4989 3123
mp 1047 4958 4990
subst 4135 1 51 4991 4144
spec 56 51 3123
= 4956 52
refl 4956
law 4995
subst 4994 4950 51 4993 4996
subst 4957 4950 51 4993 4997
subst 4957 51 1 4992 4998
subst 4952 51 5 4955 4999
subst 4930 51 17 4949 5000
subst 4799 51 112 4928 5001
intro 5002
intro 5003
intro 5004
intro 5005
gen 5006
gen 5007
gen 5008
gen 5009
intro 5010
mp 4796 4797 5011
* 844 1064
s 5013
= 7 5014
imp 5015 89
all 5016
imp 5017 89
* 1 5014
+ 5019 5
= 1205 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 5018 5025
imp 5026 89
imp 5027 89
all 5028
* 168 1205
s 5030
= 7 5031
imp 5032 89
all 5033
imp 5034 89
* 1 5031
+ 5036 5
= 1326 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5035 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
= 1289 333
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 322 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
all 5057
spec 350 794 3123
spec 5058 705 5059
spec 5047 127 5060
imp 1209 3216
all 5062
all 5063
= 680 1215
imp 5065 89
all 5066
imp 5067 89
+ 1220 112
= 17 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5068 5074
imp 5075 89
imp 5076 89
imp 5064 5077
imp 5078 89
imp 5079 89
imp 748 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
* 5 1289
s 5091
+ 5092 1
= 5093 758
imp 5094 89
all 5095
imp 5096 89
+ 763 5091
= 127 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5097 5103
imp 5104 89
imp 340 5105
imp 698 5106
all 5107
all 5108
imp 5109 832
imp 5110 89
imp 5111 89
imp 748 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
spec 988 527 3123
spec 5123 379 5124
= 3495 17
imp 3281 89
all 5127
spec 888 527 3123
= 3497 112
* 1289 1281
= 169 5131
imp 5132 89
all 5133
imp 5134 89
imp 5135 772
all 5136
all 5137
* 1205 1289
s 5139
* 5140 5
s 5141
= 680 5142
imp 5143 89
all 5144
imp 5145 89
* 1 5142
+ 5147 112
= 17 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 5146 5153
imp 5154 89
imp 5155 89
imp 5138 5156
imp 5157 89
imp 5158 89
imp 748 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
spec 888 2873 3123
* 3434 379
= 5171 127
* 1064 1326
+ 5173 1326
= 231 5174
imp 5175 89
all 5176
imp 5177 89
+ 2865 1205
= 231 5179
imp 5178 5180
+ 5174 1
= 5182 51
imp 5183 89
all 5184
imp 5185 89
imp 5186 191
imp 5187 89
imp 5181 5188
imp 5189 89
imp 5190 89
all 5191
+ 5139 1289
= 25 5193
imp 5194 89
all 5195
imp 5196 89
= 8 5174
imp 5197 5198
+ 5193 1
= 5200 17
imp 5201 89
all 5202
imp 5203 89
imp 5204 191
imp 5205 89
imp 5199 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
* 705 1064
+ 5212 1064
spec 1058 5213 3123
spec 5211 51 5214
* 3465 527
= 5216 379
= 231 1289
imp 5218 89
all 5219
imp 5220 89
= 231 1326
imp 5221 5222
+ 1289 1
= 5224 51
imp 5225 89
all 5226
imp 5227 89
imp 5228 191
imp 5229 89
imp 5223 5230
imp 5231 89
imp 5232 89
all 5233
= 25 1318
imp 5235 89
all 5236
imp 5237 89
= 8 1289
imp 5238 5239
+ 1318 1
= 5241 17
imp 5242 89
all 5243
imp 5244 89
imp 5245 191
imp 5246 89
imp 5240 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
spec 1058 1205 3123
spec 5252 51 5253
* 2365 534
= 5255 527
= 577 17
imp 5257 89
all 5258
imp 5259 89
imp 5260 191
= 25 127
imp 5262 89
all 5263
imp 5264 89
= 1203 534
imp 1939 1878
imp 5267 89
imp 5268 89
imp 5266 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5265 5283
imp 5284 89
imp 5261 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
spec 2184 5 3123
spec 5290 1 5291
* 1064 794
* 5293 705
= 5294 534
+ 5131 1281
s 5296
+ 5297 1
= 5298 1281
imp 5299 89
all 5300
imp 5301 89
imp 5302 191
+ 1281 1
= 5304 5296
imp 5305 89
all 5306
imp 5307 89
v n18
+ 5309 112
v n16
* 5311 5309
+ 5312 5309
= 5310 5313
v n21
v n23
* 5315 5316
+ 5317 5316
= 169 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 772
all 5323
all 5324
v n19
* 5326 5315
+ 5327 5315
s 5328
* 5329 5
s 5330
= 1072 5331
imp 5332 89
all 5333
imp 5334 89
* 1 5331
+ 5336 379
= 17 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5335 5342
imp 5343 89
imp 5344 89
imp 5325 5345
imp 5346 89
imp 5347 89
imp 748 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
= 169 5316
imp 5357 89
all 5358
imp 5359 89
imp 5360 772
all 5361
all 5362
s 5315
* 5364 5
s 5365
= 577 5366
imp 5367 89
all 5368
imp 5369 89
* 1 5366
+ 5371 127
= 17 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5370 5377
imp 5378 89
imp 5379 89
imp 5363 5380
imp 5381 89
imp 5382 89
imp 748 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 1761
imp 5392 89
imp 5393 89
imp 5356 5394
imp 5395 89
imp 5396 89
imp 5314 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5308 5411
imp 5412 89
imp 5303 5413
imp 5414 89
imp 5415 89
all 5416
* 1318 5311
+ 5418 5311
s 5419
+ 5420 1
= 5421 17
imp 5422 89
all 5423
imp 5424 89
imp 5425 191
= 25 5419
imp 5427 89
all 5428
imp 5429 89
v n17
* 5431 5326
+ 5432 5326
= 1203 5433
v n22
v n24
* 5435 5436
+ 5437 5436
= 169 5438
imp 5439 89
all 5440
imp 5441 89
imp 5442 772
all 5443
all 5444
v n20
* 5446 5435
+ 5447 5435
s 5448
* 5449 5
s 5450
= 1072 5451
imp 5452 89
all 5453
imp 5454 89
* 1 5451
+ 5456 379
= 17 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5455 5462
imp 5463 89
imp 5464 89
imp 5445 5465
imp 5466 89
imp 5467 89
imp 748 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 1878
imp 5477 89
imp 5478 89
imp 5434 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5430 5493
imp 5494 89
imp 5426 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
spec 2184 5193 3123
spec 5500 1289 5501
* 1205 1064
* 5503 794
= 5504 705
* 2375 1064
= 5506 1
* 527 1289
* 3587 5508
* 1327 379
* 5509 5510
* 705 17
* 534 1318
* 5512 5513
* 1290 527
* 5514 5515
= 5516 1
* 3356 1289
= 169 5433
imp 5519 89
all 5520
imp 5521 89
imp 5522 772
all 5523
all 5524
+ 1619 1
* 1281 5431
+ 5527 5431
s 5528
* 5529 5
s 5530
= 5526 5531
imp 5532 89
all 5533
imp 5534 89
* 1 5531
+ 5536 1205
= 17 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5535 5542
imp 5543 89
imp 5544 89
imp 5525 5545
imp 5546 89
imp 5547 89
imp 748 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
= 169 5326
imp 5557 89
all 5558
imp 5559 89
imp 5560 772
all 5561
all 5562
s 5311
+ 5564 1
s 5431
* 5566 5
s 5567
= 5565 5568
imp 5569 89
all 5570
imp 5571 89
* 1 5568
+ 5573 5311
= 17 5574
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 5572 5579
imp 5580 89
imp 5581 89
imp 5563 5582
imp 5583 89
imp 5584 89
imp 748 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
= 169 5432
imp 5594 89
all 5595
imp 5596 89
imp 5597 772
all 5598
all 5599
s 5527
* 5601 5
s 5602
= 1267 5603
imp 5604 89
all 5605
imp 5606 89
* 1 5603
+ 5608 534
= 17 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5607 5614
imp 5615 89
imp 5616 89
imp 5600 5617
imp 5618 89
imp 5619 89
imp 748 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
= 5421 5311
imp 5629 89
all 5630
imp 5631 89
imp 5632 1604
+ 5311 1
= 5634 5419
imp 5635 89
all 5636
imp 5637 89
+ 5326 112
= 5639 5433
= 169 5436
imp 5641 89
all 5642
imp 5643 89
imp 5644 772
all 5645
all 5646
s 5435
* 5648 5
s 5649
= 577 5650
imp 5651 89
all 5652
imp 5653 89
* 1 5650
+ 5655 127
= 17 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5654 5661
imp 5662 89
imp 5663 89
imp 5647 5664
imp 5665 89
imp 5666 89
imp 748 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 1687
imp 5676 89
imp 5677 89
imp 5476 5678
imp 5679 89
imp 5680 89
imp 5640 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5638 5695
imp 5696 89
imp 5633 5697
imp 5698 89
* 5309 5446
= 169 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 772
all 5705
all 5706
s 5312
* 5708 5
s 5709
= 3022 5710
imp 5711 89
all 5712
imp 5713 89
* 1 5710
+ 5715 705
= 17 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5714 5721
imp 5722 89
imp 5723 89
imp 5707 5724
imp 5725 89
imp 5726 89
imp 748 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
= 169 5446
imp 5736 89
all 5737
imp 5738 89
imp 5739 772
all 5740
all 5741
+ 5566 1
s 5309
* 5744 5
s 5745
= 5743 5746
imp 5747 89
all 5748
imp 5749 89
* 1 5746
+ 5751 5431
= 17 5752
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
imp 5750 5757
imp 5758 89
imp 5759 89
imp 5742 5760
imp 5761 89
imp 5762 89
imp 748 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
+ 5700 5446
= 169 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 772
all 5777
all 5778
s 5313
* 5780 5
s 5781
= 680 5782
imp 5783 89
all 5784
imp 5785 89
* 1 5782
+ 5787 112
= 17 5788
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 5786 5793
imp 5794 89
imp 5795 89
imp 5779 5796
imp 5797 89
imp 5798 89
imp 748 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
* 890 1318
= 5808 1
imp 5807 5809
imp 5771 5810
imp 5735 5811
imp 5699 5812
+ 5529 1
= 5814 5431
imp 5815 89
all 5816
imp 5817 89
imp 5818 2471
+ 5431 1
= 5820 5528
imp 5821 89
all 5822
imp 5823 89
+ 5446 112
= 5825 5772
v n25
* 5316 5827
+ 5828 5827
= 169 5829
imp 5830 89
all 5831
imp 5832 89
imp 5833 772
all 5834
all 5835
s 5318
* 5837 5
s 5838
= 1072 5839
imp 5840 89
all 5841
imp 5842 89
* 1 5839
+ 5844 379
= 17 5845
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 5843 5850
imp 5851 89
imp 5852 89
imp 5836 5853
imp 5854 89
imp 5855 89
imp 748 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
= 169 5827
imp 5865 89
all 5866
imp 5867 89
imp 5868 772
all 5869
all 5870
s 5316
* 5872 5
s 5873
= 577 5874
imp 5875 89
all 5876
imp 5877 89
* 1 5874
+ 5879 127
= 17 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5878 5885
imp 5886 89
imp 5887 89
imp 5871 5888
imp 5889 89
imp 5890 89
imp 748 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
* 59 527
= 5900 17
imp 5901 89
imp 1169 5902
imp 5903 89
imp 5904 89
imp 5899 5905
imp 5906 89
imp 5907 89
imp 5864 5908
imp 5909 89
imp 5910 89
imp 5826 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5824 5925
imp 5926 89
imp 5819 5927
imp 5928 89
= 169 5327
imp 5930 89
all 5931
imp 5932 89
imp 5933 772
all 5934
all 5935
+ 1213 1
s 5432
* 5938 5
s 5939
= 5937 5940
imp 5941 89
all 5942
imp 5943 89
* 1 5940
+ 5945 794
= 17 5946
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 5944 5951
imp 5952 89
imp 5953 89
imp 5936 5954
imp 5955 89
imp 5956 89
imp 748 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
= 169 5315
imp 5966 89
all 5967
imp 5968 89
imp 5969 772
all 5970
all 5971
s 5326
* 5973 5
s 5974
= 577 5975
imp 5976 89
all 5977
imp 5978 89
* 1 5975
+ 5980 127
= 17 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5979 5986
imp 5987 89
imp 5988 89
imp 5972 5989
imp 5990 89
imp 5991 89
imp 748 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
= 169 5328
imp 6001 89
all 6002
imp 6003 89
imp 6004 772
all 6005
all 6006
s 5433
* 6008 5
s 6009
= 680 6010
imp 6011 89
all 6012
imp 6013 89
* 1 6010
+ 6015 112
= 17 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6014 6021
imp 6022 89
imp 6023 89
imp 6007 6024
imp 6025 89
imp 6026 89
imp 748 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
* 17 527
* 6036 5
= 6037 1
imp 6035 6038
imp 6000 6039
imp 5965 6040
imp 5929 6041
all 6042
+ 5780 1
= 6044 5309
imp 6045 89
all 6046
imp 6047 89
imp 6048 2357
+ 5309 1
= 6050 5313
imp 6051 89
all 6052
imp 6053 89
+ 5315 112
= 6055 5328
v n26
* 5436 6057
+ 6058 6057
= 169 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 772
all 6064
all 6065
s 5438
* 6067 5
s 6068
= 1072 6069
imp 6070 89
all 6071
imp 6072 89
* 1 6069
+ 6074 379
= 17 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6073 6080
imp 6081 89
imp 6082 89
imp 6066 6083
imp 6084 89
imp 6085 89
imp 748 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
= 169 6057
imp 6095 89
all 6096
imp 6097 89
imp 6098 772
all 6099
all 6100
s 5436
* 6102 5
s 6103
= 577 6104
imp 6105 89
all 6106
imp 6107 89
* 1 6104
+ 6109 127
= 17 6110
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
imp 6108 6115
imp 6116 89
imp 6117 89
imp 6101 6118
imp 6119 89
imp 6120 89
imp 748 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 2433
imp 6130 89
imp 6131 89
imp 6094 6132
imp 6133 89
imp 6134 89
imp 6056 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6054 6149
imp 6150 89
imp 6049 6151
imp 6152 89
= 169 5447
imp 6154 89
all 6155
imp 6156 89
imp 6157 772
all 6158
all 6159
s 5700
* 6161 5
s 6162
= 1072 6163
imp 6164 89
all 6165
imp 6166 89
* 1 6163
+ 6168 379
= 17 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6167 6174
imp 6175 89
imp 6176 89
imp 6160 6177
imp 6178 89
imp 6179 89
imp 748 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
= 169 5435
imp 6189 89
all 6190
imp 6191 89
imp 6192 772
all 6193
all 6194
s 5446
* 6196 5
s 6197
= 577 6198
imp 6199 89
all 6200
imp 6201 89
* 1 6198
+ 6203 127
= 17 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 6202 6209
imp 6210 89
imp 6211 89
imp 6195 6212
imp 6213 89
imp 6214 89
imp 748 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
= 169 5448
imp 6224 89
all 6225
imp 6226 89
imp 6227 772
all 6228
all 6229
s 5772
* 6231 5
s 6232
= 680 6233
imp 6234 89
all 6235
imp 6236 89
* 1 6233
+ 6238 112
= 17 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6237 6244
imp 6245 89
imp 6246 89
imp 6230 6247
imp 6248 89
imp 6249 89
imp 748 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 2716
imp 6223 6259
imp 6188 6260
imp 6153 6261
all 6262
all 6263
+ 6008 1
= 6265 5326
imp 6266 89
all 6267
imp 6268 89
imp 6269 2357
+ 5326 1
= 6271 5433
imp 6272 89
all 6273
imp 6274 89
+ 5435 112
= 6276 5448
v n27
* 5827 6278
+ 6279 6278
= 169 6280
imp 6281 89
all 6282
imp 6283 89
imp 6284 772
all 6285
all 6286
s 5829
* 6288 5
s 6289
= 1072 6290
imp 6291 89
all 6292
imp 6293 89
* 1 6290
+ 6295 379
= 17 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6294 6301
imp 6302 89
imp 6303 89
imp 6287 6304
imp 6305 89
imp 6306 89
imp 748 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
= 169 6278
imp 6316 89
all 6317
imp 6318 89
imp 6319 772
all 6320
all 6321
s 5827
* 6323 5
s 6324
= 577 6325
imp 6326 89
all 6327
imp 6328 89
* 1 6325
+ 6330 127
= 17 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 6329 6336
imp 6337 89
imp 6338 89
imp 6322 6339
imp 6340 89
imp 6341 89
imp 748 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 2433
imp 6351 89
imp 6352 89
imp 6315 6353
imp 6354 89
imp 6355 89
imp 6277 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6275 6370
imp 6371 89
imp 6270 6372
imp 6373 89
= 169 5317
imp 6375 89
all 6376
imp 6377 89
imp 6378 772
all 6379
all 6380
s 5327
* 6382 5
s 6383
= 1072 6384
imp 6385 89
all 6386
imp 6387 89
* 1 6384
+ 6389 379
= 17 6390
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
imp 6388 6395
imp 6396 89
imp 6397 89
imp 6381 6398
imp 6399 89
imp 6400 89
imp 748 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
= 680 5331
imp 6410 89
all 6411
imp 6412 89
+ 5336 112
= 17 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6413 6419
imp 6420 89
imp 6421 89
imp 5325 6422
imp 6423 89
imp 6424 89
imp 748 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 2716
imp 5391 6434
imp 6409 6435
imp 6374 6436
all 6437
all 6438
all 6439
+ 5700 379
s 6441
+ 6442 1
= 6443 379
imp 6444 89
all 6445
imp 6446 89
imp 6447 2357
= 2359 6441
imp 6449 89
all 6450
imp 6451 89
+ 5317 705
= 2364 6453
v n28
* 6057 6455
+ 6456 1289
= 169 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 772
all 6462
all 6463
+ 6058 1205
s 6465
* 6466 5
s 6467
= 1072 6468
imp 6469 89
all 6470
imp 6471 89
* 1 6468
+ 6473 379
= 17 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6472 6479
imp 6480 89
imp 6481 89
imp 6464 6482
imp 6483 89
imp 6484 89
imp 748 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 2436
imp 6494 89
imp 6495 89
imp 6454 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6452 6510
imp 6511 89
imp 6448 6512
imp 6513 89
= 169 5437
imp 6515 89
all 6516
imp 6517 89
imp 6518 772
all 6519
all 6520
s 5447
* 6522 5
s 6523
= 1072 6524
imp 6525 89
all 6526
imp 6527 89
* 1 6524
+ 6529 379
= 17 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6528 6535
imp 6536 89
imp 6537 89
imp 6521 6538
imp 6539 89
imp 6540 89
imp 748 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
+ 5437 794
= 169 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 772
all 6555
all 6556
+ 5447 534
s 6558
* 6559 5
s 6560
= 680 6561
imp 6562 89
all 6563
imp 6564 89
* 1 6561
+ 6566 112
= 17 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6565 6572
imp 6573 89
imp 6574 89
imp 6557 6575
imp 6576 89
imp 6577 89
imp 748 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 2716
imp 1135 6587
imp 6549 6588
imp 6514 6589
all 6590
all 6591
all 6592
all 6593
* 1326 1318
spec 2725 6595 3123
spec 6594 1318 6596
spec 6440 1 6597
spec 6264 127 6598
spec 6043 1289 6599
spec 5813 705 6600
mp 5415 6601 3123
mp 5628 6602 3123
mp 5593 6603 3123
+ 1327 1
= 6605 4962
imp 6606 89
all 6607
imp 6608 89
+ 4967 1326
= 17 6610
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
imp 6609 6615
imp 6616 89
imp 6617 89
imp 4961 6618
imp 6619 89
imp 6620 89
imp 748 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
* 1327 1318
+ 6595 1318
* 1290 1281
= 6632 1
+ 51 1326
* 6634 1318
+ 51 1289
* 6636 1281
= 6637 1
+ 1318 6595
+ 1 1281
= 5304 6640
spec 15 1318 3123
spec 6641 6595 6642
* 51 1318
+ 6644 6595
* 51 1281
+ 6646 5131
+ 1 5131
= 6647 6648
spec 56 1318 3123
refl 6645
law 6651
subst 6649 6644 1318 6650 6652
* 6636 1
* 1289 1
+ 55 6655
= 6654 6656
* 2480 1
+ 55 59
= 6658 6659
all 6660
spec 80 51 3123
spec 6661 1326 6662
spec 6657 1318 6663
subst 6638 6645 6639 6653 6664
subst 6638 6639 6631 6643 6665
* 1 1281
= 6632 6667
= 1290 1
+ 1326 51
+ 1 1289
= 5224 6671
spec 15 1326 3123
spec 6672 51 6673
+ 1289 51
= 1 6675
= 6675 1
+ 1326 0
s 6678
+ 1289 0
s 6680
= 6681 193
add0 1326
law 6683
refl 6679
law 6685
subst 6682 6678 1326 6684 6686
addS 1326 0
law 6688
subst 6677 6679 1327 6687 6689
refl 6670
law 6691
subst 6676 6670 1327 6690 6692
subst 6669 6670 6634 6674 6693
refl 6630
law 6695
subst 6668 1327 6634 6694 6696
subst 6633 6635 6631 6666 6697
subst 6629 6630 6631 6698 3123
mp 5556 6604 6699
* 1328 5171
* 6701 1289
* 1 5216
* 6703 1318
= 6704 5808
* 1290 17
= 1 6706
* 6670 5
* 6675 17
= 6709 1
+ 5 3201
= 6706 1
* 6634 5
* 6636 17
= 6714 1
* 1326 5
+ 734 6716
* 51 17
* 1289 17
+ 6718 6719
= 6720 1
+ 5 6716
+ 17 6719
= 6723 25
* 1 1289
= 6655 6725
spec 66 1326 3123
spec 6726 5 6727
refl 6722
law 6729
subst 6724 6716 3201 6728 6730
+ 1 6719
= 6720 6732
spec 56 5 3123
refl 6717
law 6735
subst 6733 734 5 6734 6736
subst 6721 6722 6711 6731 6737
spec 6657 5 6663
subst 6715 6717 6711 6738 6739
= 6706 3392
refl 1328
law 6742
subst 6741 1327 6634 6694 6743
subst 6712 6713 6711 6740 6744
subst 6707 1328 6711 6745 6743
= 6709 3392
refl 6708
law 6748
subst 6747 6670 6634 6674 6749
subst 6710 6713 6711 6740 6750
subst 6710 6711 1328 6746 6751
= 231 1281
imp 6753 89
all 6754
imp 6755 89
= 2462 1318
imp 6756 6757
= 5304 51
imp 6759 89
all 6760
imp 6761 89
imp 6762 2471
imp 6763 89
imp 6758 6764
imp 6765 89
= 231 5296
imp 6767 89
all 6768
imp 6769 89
= 2753 6631
imp 6770 6771
+ 5296 1
= 6773 51
imp 6774 89
all 6775
imp 6776 89
imp 6777 2357
imp 6778 89
imp 6772 6779
imp 6780 89
= 231 5419
imp 6782 89
all 6783
imp 6784 89
+ 51 127
= 6786 5296
imp 6785 6787
+ 5419 1
= 6789 51
imp 6790 89
all 6791
imp 6792 89
imp 6793 1272
imp 6794 89
imp 6788 6795
imp 6796 89
= 231 5311
imp 6798 89
all 6799
imp 6800 89
= 2753 1281
imp 6801 6802
= 5634 51
imp 6804 89
all 6805
imp 6806 89
imp 6807 2357
imp 6808 89
imp 6803 6809
imp 6810 89
imp 1603 191
imp 1681 1761
imp 6813 89
imp 6814 89
imp 1646 6815
imp 6816 89
imp 6817 89
imp 1611 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 1609 6832
imp 6833 89
imp 6812 6834
imp 6835 89
* 6675 1
= 5 6837
imp 6836 6838
imp 6811 6839
imp 6797 6840
imp 5699 6841
= 231 5528
imp 6843 89
all 6844
imp 6845 89
+ 51 379
= 6847 5419
imp 6846 6848
+ 5528 1
= 6850 51
imp 6851 89
all 6852
imp 6853 89
imp 6854 3691
imp 6855 89
imp 6849 6856
imp 6857 89
= 231 5431
imp 6859 89
all 6860
imp 6861 89
= 2480 5311
imp 6862 6863
= 5820 51
imp 6865 89
all 6866
imp 6867 89
imp 6868 1604
imp 6869 89
imp 6864 6870
imp 6871 89
= 3050 17
imp 6873 89
all 6874
imp 6875 89
imp 6876 191
= 25 527
imp 6878 89
all 6879
imp 6880 89
= 1203 794
= 1072 1329
imp 6883 89
all 6884
imp 6885 89
+ 1334 379
= 17 6887
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
imp 6886 6892
imp 6893 89
imp 6894 89
imp 1325 6895
imp 6896 89
imp 6897 89
imp 748 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 1878
imp 6907 89
imp 6908 89
imp 6882 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6881 6923
imp 6924 89
imp 6877 6925
imp 6926 89
+ 1318 51
* 6928 1
= 17 6929
imp 6927 6930
imp 6872 6931
imp 6858 6932
imp 5929 6933
all 6934
= 231 5313
imp 6936 89
all 6937
imp 6938 89
= 2462 5528
imp 6939 6940
+ 5313 1
= 6942 51
imp 6943 89
all 6944
imp 6945 89
imp 6946 2471
imp 6947 89
imp 6941 6948
imp 6949 89
= 231 5309
imp 6951 89
all 6952
imp 6953 89
= 2480 5431
imp 6954 6955
= 6050 51
imp 6957 89
all 6958
imp 6959 89
imp 6960 1604
imp 6961 89
imp 6956 6962
imp 6963 89
+ 1281 51
* 6965 1
= 112 6966
imp 1899 6967
imp 6964 6968
imp 6950 6969
imp 6153 6970
all 6971
all 6972
= 231 5433
imp 6974 89
all 6975
imp 6976 89
= 2462 5313
imp 6977 6978
+ 5433 1
= 6980 51
imp 6981 89
all 6982
imp 6983 89
imp 6984 2471
imp 6985 89
imp 6979 6986
imp 6987 89
= 231 5326
imp 6989 89
all 6990
imp 6991 89
= 2480 5309
imp 6992 6993
= 6271 51
imp 6995 89
all 6996
imp 6997 89
imp 6998 1604
imp 6999 89
imp 6994 7000
imp 7001 89
+ 5311 51
* 7003 1
= 112 7004
imp 1899 7005
imp 7002 7006
imp 6988 7007
imp 6374 7008
all 7009
all 7010
all 7011
= 1318 0
imp 7013 89
* 5309 379
+ 7015 379
s 7016
+ 7017 1
= 7018 379
imp 7019 89
all 7020
imp 7021 89
imp 7022 2357
= 2359 7016
imp 7024 89
all 7025
imp 7026 89
* 5315 705
+ 7028 705
= 2364 7029
* 6057 1289
+ 7031 1289
= 169 7032
imp 7033 89
all 7034
imp 7035 89
imp 7036 772
all 7037
all 7038
* 5436 1205
+ 7040 1205
s 7041
* 7042 5
s 7043
= 1072 7044
imp 7045 89
all 7046
imp 7047 89
* 1 7044
+ 7049 379
= 17 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7048 7055
imp 7056 89
imp 7057 89
imp 7039 7058
imp 7059 89
imp 7060 89
imp 748 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 2436
imp 7070 89
imp 7071 89
imp 7030 7072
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
imp 7027 7086
imp 7087 89
imp 7023 7088
imp 7089 89
= 231 7016
imp 7091 89
all 7092
imp 7093 89
* 5431 127
+ 7095 127
= 2462 7096
imp 7094 7097
+ 7016 1
= 7099 51
imp 7100 89
all 7101
imp 7102 89
imp 7103 2471
imp 7104 89
imp 7098 7105
imp 7106 89
+ 5431 51
* 7108 1
= 112 7109
imp 1899 7110
imp 2490 7111
imp 7107 7112
imp 7090 7113
all 7114
all 7115
all 7116
all 7117
imp 192 7118
spec 2604 1326 3123
spec 7119 1318 7120
mp 7014 7121 3123
spec 7012 1 7122
spec 6973 112 7123
spec 6935 17 7124
spec 6842 5 7125
mp 5415 7126 3123
mp 6781 7127 3123
mp 6766 7128 3123
mp 1987 7129 3123
subst 104 6708 1328 6752 7130
subst 4135 1 1328 7131 4144
subst 6707 1328 1 7132 6743
* 59 1318
= 7134 5808
= 1 5216
= 169 5431
imp 7137 89
all 7138
imp 7139 89
imp 7140 772
all 7141
all 7142
s 1281
* 7144 5
s 7145
= 3022 7146
imp 7147 89
all 7148
imp 7149 89
* 1 7146
+ 7151 705
= 17 7152
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 7150 7157
imp 7158 89
imp 7159 89
imp 7143 7160
imp 7161 89
imp 7162 89
imp 748 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
* 5 5309
s 7172
+ 7173 1
= 7174 758
imp 7175 89
all 7176
imp 7177 89
+ 763 7172
= 127 7179
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7178 7184
imp 7185 89
imp 340 7186
imp 7140 7187
all 7188
all 7189
= 5937 7146
imp 7191 89
all 7192
imp 7193 89
+ 7151 794
= 17 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
imp 7194 7200
imp 7201 89
imp 7202 89
imp 7190 7203
imp 7204 89
imp 7205 89
imp 748 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
* 1290 5431
s 7215
= 3022 7216
imp 7217 89
all 7218
imp 7219 89
* 1 7216
+ 7221 705
= 5309 7222
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 7220 7227
imp 7228 89
s 1318
* 7230 5309
s 7231
= 5937 7232
imp 7233 89
all 7234
imp 7235 89
* 1 7232
+ 7237 794
= 5326 7238
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 7236 7243
imp 7244 89
= 169 5309
imp 7246 89
all 7247
imp 7248 89
* 5 5326
s 7250
+ 7251 1
= 7252 758
imp 7253 89
all 7254
imp 7255 89
+ 763 7250
= 127 7257
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 7256 7262
imp 7263 89
imp 340 7264
imp 7249 7265
all 7266
all 7267
+ 1654 1
* 5564 5
s 7270
= 7269 7271
imp 7272 89
all 7273
imp 7274 89
* 1 7271
+ 7276 1064
= 17 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7275 7282
imp 7283 89
imp 7284 89
imp 7268 7285
imp 7286 89
imp 7287 89
imp 748 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7249 772
all 7297
all 7298
= 5937 7271
imp 7300 89
all 7301
imp 7302 89
+ 7276 794
= 17 7304
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
imp 7303 7309
imp 7310 89
imp 7311 89
imp 7299 7312
imp 7313 89
imp 7314 89
imp 748 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
= 680 5710
imp 7324 89
all 7325
imp 7326 89
+ 5715 112
= 17 7328
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
imp 7327 7333
imp 7334 89
imp 7335 89
imp 5707 7336
imp 7337 89
imp 7338 89
imp 748 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
= 5216 1
imp 7347 7348
imp 7323 7349
imp 7296 7350
imp 7245 7351
* 7144 5326
s 7353
= 7269 7354
imp 7355 89
all 7356
imp 7357 89
* 1 7354
+ 7359 1064
= 5446 7360
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 7358 7365
imp 7366 89
* 5 5446
s 7368
+ 7369 1
= 7370 758
imp 7371 89
all 7372
imp 7373 89
+ 763 7368
= 127 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7374 7380
imp 7381 89
imp 340 7382
imp 5560 7383
all 7384
all 7385
= 5526 5568
imp 7387 89
all 7388
imp 7389 89
+ 5573 1205
= 17 7391
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
imp 7390 7396
imp 7397 89
imp 7398 89
imp 7386 7399
imp 7400 89
imp 7401 89
imp 748 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
= 577 5568
imp 7411 89
all 7412
imp 7413 89
+ 5573 127
= 17 7415
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 7414 7420
imp 7421 89
imp 7422 89
imp 5563 7423
imp 7424 89
imp 7425 89
imp 748 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
= 680 5940
imp 7435 89
all 7436
imp 7437 89
+ 5945 112
= 17 7439
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
imp 7438 7444
imp 7445 89
imp 7446 89
imp 5936 7447
imp 7448 89
imp 7449 89
imp 748 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
* 2365 5
= 7459 1
imp 7458 7460
imp 7434 7461
imp 7410 7462
imp 7367 7463
all 7464
* 5564 5446
s 7466
= 5526 7467
imp 7468 89
all 7469
imp 7470 89
* 1 7467
+ 7472 1205
= 5315 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 7471 7478
imp 7479 89
* 5 5315
s 7481
+ 7482 1
= 7483 758
imp 7484 89
all 7485
imp 7486 89
+ 763 7481
= 127 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7487 7493
imp 7494 89
imp 340 7495
imp 5739 7496
all 7497
all 7498
= 1072 5746
imp 7500 89
all 7501
imp 7502 89
+ 5751 379
= 17 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7503 7509
imp 7510 89
imp 7511 89
imp 7499 7512
imp 7513 89
imp 7514 89
imp 748 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
= 577 5746
imp 7524 89
all 7525
imp 7526 89
+ 5751 127
= 17 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 7527 7533
imp 7534 89
imp 7535 89
imp 5742 7536
imp 7537 89
imp 7538 89
imp 748 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
= 680 6163
imp 7548 89
all 7549
imp 7550 89
+ 6168 112
= 17 7552
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7551 7557
imp 7558 89
imp 7559 89
imp 6160 7560
imp 7561 89
imp 7562 89
imp 748 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
* 1064 17
* 7572 5
= 7573 1
imp 7571 7574
imp 7547 7575
imp 7523 7576
imp 7480 7577
all 7578
all 7579
* 5566 5315
s 7581
= 577 7582
imp 7583 89
all 7584
imp 7585 89
* 1 7582
+ 7587 127
= 5435 7588
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 7586 7593
imp 7594 89
* 5 5435
s 7596
+ 7597 1
= 7598 758
imp 7599 89
all 7600
imp 7601 89
+ 763 7596
= 127 7603
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 7602 7608
imp 7609 89
imp 340 7610
imp 5969 7611
all 7612
all 7613
= 1072 5975
imp 7615 89
all 7616
imp 7617 89
+ 5980 379
= 17 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 7618 7624
imp 7625 89
imp 7626 89
imp 7614 7627
imp 7628 89
imp 7629 89
imp 748 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
= 680 6384
imp 7639 89
all 7640
imp 7641 89
+ 6389 112
= 17 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7642 7648
imp 7649 89
imp 7650 89
imp 6381 7651
imp 7652 89
imp 7653 89
imp 748 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 7662 2716
imp 6000 7663
imp 7638 7664
imp 7595 7665
all 7666
all 7667
all 7668
= 5224 5311
imp 7670 89
all 7671
imp 7672 89
+ 1290 1
= 7674 5311
imp 7675 89
all 7676
imp 7677 89
= 5224 1290
imp 7679 89
all 7680
imp 7681 89
= 5241 7230
imp 7683 89
all 7684
imp 7685 89
+ 7230 1
= 7687 5
imp 7688 89
all 7689
imp 7690 89
= 5241 5
imp 7692 89
all 7693
imp 7694 89
imp 7691 7695
imp 7686 7696
= 5304 17
imp 7698 89
all 7699
imp 7700 89
= 5304 5
imp 7702 89
all 7703
imp 7704 89
imp 108 7705
imp 7701 7706
all 7707
spec 125 1326 3123
spec 7708 1327 7709
spec 7697 1281 7710
spec 102 1326 3123
mp 7682 7711 7712
mp 7678 7713 3123
mp 7673 3123 7714
spec 7669 534 7715
spec 7580 527 7716
spec 7465 379 7717
spec 7352 127 7718
mp 7229 7719 3123
mp 7214 7720 3123
mp 7171 7721 3123
mp 5628 7722 3123
refl 5171
law 7724
subst 7136 5171 127 7723 7725
refl 5518
law 7727
subst 7135 127 5171 7726 7728
subst 6705 1 1328 7133 7729
* 1326 1289
* 534 7731
* 527 7732
* 379 7733
* 5 7734
* 534 1289
* 527 7736
* 379 7737
* 5 7738
+ 7735 7739
* 6706 5216
* 7741 1318
= 1 7742
= 7742 1
* 527 534
* 379 7745
* 5 7746
* 534 1326
* 527 7748
* 379 7749
* 5 7750
+ 7747 7751
* 7752 1289
* 534 705
* 527 7754
* 17 7755
* 705 1289
* 534 7757
* 527 7758
* 17 7759
+ 7756 7760
* 7761 1318
= 7762 1
+ 7739 7735
* 705 1318
* 534 7765
* 527 7766
* 17 7767
+ 7768 1
+ 1 7768
= 7769 7770
spec 15 7739 3123
spec 7771 7735 7772
* 7747 1289
* 7751 1289
+ 7774 7775
* 7756 1318
* 7760 1318
+ 7777 7778
= 7779 1
+ 7739 7775
+ 7768 7778
= 7782 7769
= 7778 1
* 7750 1289
* 5 7785
* 7759 1318
* 17 7787
= 7788 70
= 7787 1
* 7749 1289
* 379 7791
* 7758 1318
* 527 7793
= 7794 3310
= 7793 1
* 7748 1289
* 527 7797
* 7757 1318
* 534 7799
* 534 1
= 7800 7801
* 7757 1
* 705 6655
= 7803 7804
* 794 5
* 7806 1
* 794 59
= 7807 7808
all 7809
spec 86 534 3123
spec 7810 1326 7811
spec 7805 1289 7812
refl 7798
law 7814
subst 7802 7797 7732 7813 7815
* 7758 1
* 534 7803
= 7817 7818
* 4046 1
* 705 59
= 7820 7821
all 7822
spec 86 527 3123
spec 7823 7748 7824
spec 7819 1289 7825
subst 7796 7798 7733 7816 7826
refl 7792
law 7828
subst 7795 7791 7733 7827 7829
* 7759 1
* 527 7817
= 7831 7832
spec 3591 7749 3592
spec 7833 1289 7834
subst 7790 7792 7734 7830 7835
refl 7786
law 7837
subst 7789 7785 7734 7836 7838
* 7760 1
* 17 7831
= 7840 7841
spec 3349 7750 3350
spec 7842 1289 7843
subst 7784 7786 7735 7839 7844
refl 7781
law 7846
subst 7783 7775 7735 7845 7847
+ 1 7778
= 7779 7849
= 7777 1
* 7746 1289
* 5 7852
* 7755 1318
* 17 7854
= 7855 70
= 7854 1
* 7745 1289
* 379 7858
* 7754 1318
* 527 7860
= 7861 3310
* 7754 1
* 705 1
* 534 7864
= 7863 7865
spec 7823 534 7824
spec 7866 1289 7867
refl 7859
law 7869
subst 7862 7858 7737 7868 7870
* 7755 1
* 527 7863
= 7872 7873
spec 3591 7745 3592
spec 7874 1289 7875
subst 7857 7859 7738 7871 7876
refl 7853
law 7878
subst 7856 7852 7738 7877 7879
* 7756 1
* 17 7872
= 7881 7882
spec 3349 7746 3350
spec 7883 1289 7884
subst 7851 7853 7739 7880 7885
refl 7776
law 7887
subst 7850 7774 7739 7886 7888
subst 7780 7781 7764 7848 7889
* 7761 1
+ 7881 7840
= 7891 7892
* 705 794
* 534 7894
* 112 7895
+ 7896 5
* 7897 1
* 7896 1
+ 7899 59
= 7898 7900
all 7901
spec 80 7747 3123
spec 7902 7751 7903
spec 7893 1289 7904
subst 7763 7776 7764 7890 7905
subst 7763 7764 7740 7773 7906
* 1 1318
= 7742 7908
= 7741 1
* 6711 7746
* 17 1289
+ 17 7912
* 7913 7755
= 7914 1
* 3201 7746
+ 7747 7916
* 7912 7755
+ 7756 7918
+ 7756 1
= 7919 7920
= 7918 1
* 1326 7746
* 5 7923
* 1289 7755
* 17 7925
= 7926 70
= 7925 1
* 1326 7745
* 379 7929
* 1289 7754
* 527 7931
= 7932 3310
= 7931 1
* 1326 534
* 527 7935
* 1289 705
* 534 7937
= 7938 7801
spec 6726 534 6727
refl 7936
law 7941
subst 7939 7935 7748 7940 7942
* 527 1326
* 7944 534
* 7736 1
* 534 6655
= 7946 7947
spec 7823 1326 7824
spec 7948 534 7949
* 1326 527
* 7951 534
* 1289 534
* 7953 705
* 1 705
= 7954 7955
spec 6726 527 6727
refl 7952
law 7958
subst 7956 7951 7944 7957 7959
= 1 7954
* 7953 1
* 1289 7801
= 7962 7963
* 1318 5
* 7965 1
* 1318 59
= 7966 7967
all 7968
spec 86 1326 3123
spec 7969 527 7970
spec 7964 534 7971
subst 7961 7952 7929 7972 7959
subst 7934 7952 7945 7960 7973
subst 7934 7945 7936 7950 7974
subst 7934 7936 7749 7943 7975
refl 7930
law 7977
subst 7933 7929 7749 7976 7978
* 379 1326
* 7980 7745
* 5508 1
* 527 6655
= 7982 7983
spec 3591 1326 3592
spec 7984 7745 7985
* 1326 379
* 7987 7745
* 1289 527
* 7989 7754
* 1 7754
= 7990 7991
spec 6726 379 6727
refl 7988
law 7994
subst 7992 7987 7980 7993 7995
= 1 7990
* 7989 1
* 1289 3310
= 7998 7999
spec 7969 379 7970
spec 8000 7745 8001
subst 7997 7988 7923 8002 7995
subst 7928 7988 7981 7996 8003
subst 7928 7981 7930 7986 8004
subst 7928 7930 7750 7979 8005
refl 7924
law 8007
subst 7927 7923 7750 8006 8008
* 7912 1
* 17 6655
= 8010 8011
spec 3349 1326 3350
spec 8012 7746 8013
subst 7922 7924 7751 8009 8014
refl 7917
law 8016
subst 7921 7916 7751 8015 8017
* 7913 1
+ 70 8010
= 8019 8020
* 135 1
+ 253 59
= 8022 8023
all 8024
spec 80 5 3123
spec 8025 3201 8026
spec 8021 7746 8027
subst 7915 7917 7752 8018 8028
* 6711 5171
* 7913 5216
= 8031 8019
* 7745 379
* 7754 527
= 8034 1
* 527 2747
* 527 705
* 534 8037
= 8038 1
* 3501 534
* 7745 1
* 527 7801
= 8041 8042
spec 3591 527 3592
spec 8043 534 8044
* 2350 534
* 3434 705
= 8047 7955
* 1 534
= 7801 8049
spec 66 527 3123
spec 8050 379 8051
refl 8046
law 8053
subst 8048 2350 3501 8052 8054
= 1 8047
* 534 3310
= 3454 8057
spec 7823 379 7824
spec 8058 534 8059
subst 8056 8046 8036 8060 8054
subst 8039 8046 8040 8055 8061
subst 8039 8040 7746 8045 8062
* 534 379
* 527 8064
* 705 527
* 534 8066
= 8067 7801
= 7864 7955
spec 66 534 3123
spec 8069 379 8070
refl 8065
law 8072
subst 8068 8064 2747 8071 8073
spec 7866 379 7867
subst 8035 8065 8036 8074 8075
subst 8035 8036 7746 8063 8076
= 5216 3509
spec 8069 527 8070
subst 8078 3434 7745 8079 7725
subst 7348 8033 7746 8077 8080
refl 8030
law 8082
subst 8032 5171 7746 8081 8083
= 7741 6703
refl 6701
law 8086
subst 8085 1328 6711 6745 8087
subst 7910 8030 7911 8084 8088
subst 7910 7911 7752 8029 8089
refl 6702
law 8091
subst 7909 6701 7752 8090 8092
subst 7744 7753 7740 7907 8093
subst 7743 6702 7740 8094 8092
* 5 7737
+ 379 7980
* 8096 8097
* 17 7766
+ 527 5508
* 8099 8100
= 8101 1
* 8096 379
* 8096 7980
+ 8103 8104
* 8099 527
* 8099 5508
+ 8106 8107
= 8108 1
+ 7739 8104
+ 7768 8107
= 8111 7769
= 8107 1
* 7737 7980
* 5 8114
* 7766 5508
* 17 8116
= 8117 70
= 8116 1
* 379 7732
* 527 8120
* 1289 1318
* 705 8122
* 527 8123
* 534 8124
= 8125 1
* 3501 7732
spec 8043 7732 8044
* 2350 7732
* 3434 8123
* 1 8123
= 8130 8131
refl 8129
law 8133
subst 8132 2350 3501 8052 8134
= 1 8130
spec 8058 7732 8059
subst 8136 8129 8121 8137 8134
subst 8126 8129 8127 8135 8138
subst 8126 8127 7734 8128 8139
* 7736 7980
* 527 8141
* 7765 5508
* 534 8143
= 8144 7801
= 8143 1
* 379 7731
* 534 8147
* 527 8122
* 705 8149
= 8150 1
* 2747 7731
* 8037 1
* 527 7864
= 8153 8154
spec 3591 534 3592
spec 8155 7731 8156
* 8064 7731
* 8066 8122
* 1 8122
= 8159 8160
refl 8158
law 8162
subst 8161 8064 2747 8071 8163
= 1 8159
* 8066 1
* 705 3310
= 8166 8167
spec 7810 379 7811
spec 8168 7731 8169
subst 8165 8158 8148 8170 8163
subst 8151 8158 8152 8164 8171
subst 8151 8152 8120 8157 8172
* 1289 7980
* 534 8174
* 1318 5508
* 705 8176
= 8177 7864
= 8176 1
* 1289 1326
* 379 8180
* 527 2367
= 8182 3310
* 1318 1
= 8184 7908
spec 66 1289 3123
spec 8185 1326 8186
refl 8181
law 8188
subst 8183 8180 7731 8187 8189
* 379 1289
* 8191 1326
* 527 1318
* 8193 1
* 527 8184
= 8194 8195
spec 3591 1289 3592
spec 8196 1326 8197
* 1289 379
* 8199 1326
* 1318 527
* 8201 1289
= 8202 6725
spec 8185 379 8186
refl 8200
law 8205
subst 8203 8199 8191 8204 8206
= 1 8202
* 8201 1
* 1318 3310
= 8209 8210
* 1281 5
* 8212 1
* 1281 59
= 8213 8214
all 8215
spec 86 1289 3123
spec 8216 379 8217
spec 8211 1326 8218
subst 8208 8200 8174 8219 8206
subst 8179 8200 8192 8207 8220
subst 8179 8192 8181 8198 8221
subst 8179 8181 8147 8190 8222
refl 8175
law 8224
subst 8178 8174 8147 8223 8225
* 7765 1
* 705 8184
= 8227 8228
spec 7810 1289 7811
spec 8229 7980 8230
subst 8146 8175 8148 8226 8231
subst 8146 8148 8120 8173 8232
refl 8142
law 8234
subst 8145 8141 8120 8233 8235
* 7766 1
* 534 8227
= 8237 8238
spec 7823 7736 7824
spec 8239 7980 8240
subst 8119 8142 8121 8236 8241
subst 8119 8121 7734 8140 8242
refl 8115
law 8244
subst 8118 8114 7734 8243 8245
* 8099 1
* 17 8237
= 8247 8248
spec 3349 7737 3350
spec 8249 7980 8250
subst 8113 8115 7735 8246 8251
refl 8110
law 8253
subst 8112 8104 7735 8252 8254
+ 1 8107
= 8108 8256
= 8106 1
* 7737 379
* 5 8259
* 7766 527
* 17 8261
= 8262 70
= 8261 1
* 379 7736
* 527 8265
* 527 7765
* 534 8267
= 8268 1
* 3501 7736
spec 8043 7736 8044
* 2350 7736
* 3434 7765
* 1 7765
= 8273 8274
refl 8272
law 8276
subst 8275 2350 3501 8052 8277
= 1 8273
spec 8058 7736 8059
subst 8279 8272 8266 8280 8277
subst 8269 8272 8270 8278 8281
subst 8269 8270 7738 8271 8282
* 7736 379
* 527 8284
* 7765 527
* 534 8286
= 8287 7801
= 8286 1
* 534 8191
* 705 8193
= 8291 1
* 2747 1289
spec 8155 1289 8156
* 8064 1289
* 8066 1318
= 8296 7908
refl 8295
law 8298
subst 8297 8064 2747 8071 8299
= 1 8296
spec 8168 1289 8169
subst 8301 8295 8290 8302 8299
subst 8292 8295 8293 8300 8303
subst 8292 8293 8265 8294 8304
* 534 8199
* 705 8201
= 8307 7864
refl 8306
law 8309
subst 8308 8199 8191 8204 8310
spec 8229 379 8230
subst 8289 8306 8290 8311 8312
subst 8289 8290 8265 8305 8313
refl 8285
law 8315
subst 8288 8284 8265 8314 8316
spec 8239 379 8240
subst 8264 8285 8266 8317 8318
subst 8264 8266 7738 8283 8319
refl 8260
law 8321
subst 8263 8259 7738 8320 8322
spec 8249 379 8250
subst 8258 8260 7739 8323 8324
refl 8105
law 8326
subst 8257 8103 7739 8325 8327
subst 8109 8110 7764 8255 8328
* 8099 1274
+ 8106 8247
= 8330 8331
* 794 1281
* 705 8333
* 112 8334
* 8335 8
* 8335 5
* 8335 1
+ 8337 8338
= 8336 8339
all 8340
spec 74 8096 3123
spec 8341 379 8342
spec 8332 7980 8343
subst 8102 8105 7764 8329 8344
subst 8102 7764 7740 7773 8345
* 8096 5510
* 8099 5515
= 8348 8247
= 5515 1
* 6634 379
* 6636 527
= 8352 1
* 51 379
+ 8354 7987
* 51 527
+ 8356 7989
= 8357 1
+ 379 7987
+ 527 7989
= 8360 1274
refl 8359
law 8362
subst 8361 7987 7980 7993 8363
+ 1 7989
= 8357 8365
spec 56 379 3123
refl 8355
law 8368
subst 8366 8354 379 8367 8369
subst 8358 8359 8097 8364 8370
spec 6657 379 6663
subst 8353 8355 8097 8371 8372
= 5515 3509
refl 5510
law 8375
subst 8374 1327 6634 6694 8376
subst 8350 8351 8097 8373 8377
refl 8347
law 8379
subst 8349 5510 8097 8378 8380
* 1 5515
= 5516 8382
= 5514 1
* 921 5508
* 17 705
* 8386 5513
= 8387 1
* 534 5508
* 5 8389
* 705 5513
* 17 8391
= 8392 70
= 8391 1
* 3434 1289
* 3465 1318
= 8396 7908
refl 8395
law 8398
subst 8397 3434 7745 8079 8399
= 1 8396
* 3465 1
* 705 7801
= 8402 8403
spec 7810 527 7811
spec 8404 1289 8405
subst 8401 8395 8389 8406 8399
subst 8394 8395 7858 8400 8407
subst 8394 7858 7737 7868 8408
refl 8390
law 8410
subst 8393 8389 7737 8409 8411
* 8386 1
* 17 7864
= 8413 8414
spec 3349 534 3350
spec 8415 5508 8416
subst 8388 8390 8096 8412 8417
* 1 5513
= 5514 8419
spec 8069 5 8070
refl 5509
law 8422
subst 8420 3587 921 8421 8423
subst 8384 8385 8096 8418 8424
refl 5511
law 8426
subst 8383 5509 8096 8425 8427
subst 5517 8347 8098 8381 8428
subst 5517 8098 7740 8346 8429
subst 5517 7740 6702 8095 8430
subst 5517 6702 5518 7730 8431
subst 5517 5518 705 6700 8432
* 1 1205
* 8434 1064
= 8435 5516
= 1 1326
s 5512
+ 8438 1
s 1290
* 8440 5431
s 8441
= 8439 8442
imp 8443 89
all 8444
imp 8445 89
* 1 8442
+ 8447 5512
= 5309 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 8446 8453
imp 8454 89
= 6605 8442
imp 8456 89
all 8457
imp 8458 89
+ 8447 1326
= 5309 8460
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 8459 8465
imp 8466 89
s 7230
* 8468 5309
s 8469
= 7674 8470
imp 8471 89
all 8472
imp 8473 89
* 1 8470
+ 8475 1289
= 5326 8476
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
imp 8474 8481
imp 8482 89
= 7 8470
imp 8484 89
all 8485
imp 8486 89
+ 8475 5
= 5326 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 8487 8493
imp 8494 89
= 1326 1
imp 8495 8496
imp 8483 8497
s 7144
* 8499 5326
s 8500
= 169 8501
imp 8502 89
all 8503
imp 8504 89
* 1 8501
+ 8506 17
= 5446 8507
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 8505 8512
imp 8513 89
= 7 8501
imp 8515 89
all 8516
imp 8517 89
+ 8506 5
= 5446 8519
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
imp 8518 8524
imp 8525 89
imp 8526 104
imp 8514 8527
all 8528
* 298 5446
s 8530
= 169 8531
imp 8532 89
all 8533
imp 8534 89
* 1 8531
+ 8536 17
= 5315 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 8535 8542
imp 8543 89
= 7 8531
imp 8545 89
all 8546
imp 8547 89
+ 8536 5
= 5315 8549
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
imp 8548 8554
imp 8555 89
imp 8556 104
imp 8544 8557
all 8558
all 8559
= 5435 477
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
imp 475 8565
imp 8566 89
= 5435 632
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 631 8572
imp 8573 89
imp 8574 104
imp 8567 8575
all 8576
all 8577
all 8578
spec 645 5431 3123
spec 8579 5311 8580
spec 8560 1327 8581
spec 8529 1205 8582
spec 8498 3587 8583
mp 8467 8584 3123
= 7687 5431
imp 8586 89
all 8587
imp 8588 89
s 7806
+ 8590 1
= 8591 8470
imp 8592 89
all 8593
imp 8594 89
+ 8475 7806
= 5326 8596
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
imp 8595 8601
imp 8602 89
imp 7245 8603
imp 6836 8604
imp 6811 8605
imp 6797 8606
imp 8589 8607
+ 7144 1
= 8609 5309
imp 8610 89
all 8611
imp 8612 89
= 6786 5311
imp 6862 8614
imp 6868 1272
imp 8616 89
imp 8615 8617
imp 8618 89
= 3050 379
imp 8620 89
all 8621
imp 8622 89
imp 8623 191
= 2359 527
imp 8625 89
all 8626
imp 8627 89
= 2364 794
imp 2427 1761
imp 8630 89
imp 8631 89
imp 6906 8632
imp 8633 89
imp 8634 89
imp 8629 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8628 8649
imp 8650 89
imp 8624 8651
imp 8652 89
= 169 7354
imp 8654 89
all 8655
imp 8656 89
+ 7359 17
= 5446 8658
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
imp 8657 8663
imp 8664 89
= 2797 8501
imp 8666 89
all 8667
imp 8668 89
+ 8506 69
= 5446 8670
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 8669 8675
imp 8676 89
imp 8665 8677
imp 8653 8678
imp 8619 8679
imp 6858 8680
imp 8613 8681
all 8682
= 5565 5326
imp 8684 89
all 8685
imp 8686 89
+ 51 527
= 8688 5528
imp 6939 8689
= 527 0
imp 6946 8691
imp 8692 89
imp 8690 8693
imp 8694 89
= 2462 5431
imp 6954 8696
imp 6960 2471
imp 8698 89
imp 8697 8699
imp 8700 89
= 1267 112
imp 8702 89
all 8703
imp 8704 89
imp 8705 191
= 113 534
imp 8707 89
all 8708
imp 8709 89
= 1914 1064
imp 1317 1991
imp 8712 89
imp 8713 89
imp 8711 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8710 8728
imp 8729 89
imp 8706 8730
imp 8731 89
= 169 7467
imp 8733 89
all 8734
imp 8735 89
+ 7472 17
= 5315 8737
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
imp 8736 8742
imp 8743 89
s 5564
* 8745 5446
s 8746
= 2797 8747
imp 8748 89
all 8749
imp 8750 89
* 1 8747
+ 8752 69
= 5315 8753
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 8751 8758
imp 8759 89
imp 8744 8760
imp 8732 8761
imp 8701 8762
imp 8695 8763
imp 8687 8764
all 8765
all 8766
= 5743 5446
imp 8768 89
all 8769
imp 8770 89
= 2753 5313
imp 6977 8772
imp 6984 2357
imp 8774 89
imp 8773 8775
imp 8776 89
= 2462 5309
imp 6992 8778
imp 6998 2471
imp 8780 89
imp 8779 8781
imp 8782 89
= 169 7582
imp 8784 89
all 8785
imp 8786 89
+ 7587 17
= 5435 8788
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 8787 8793
imp 8794 89
s 5566
* 8796 5315
s 8797
= 2797 8798
imp 8799 89
all 8800
imp 8801 89
* 1 8798
+ 8803 69
= 5435 8804
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
imp 8802 8809
imp 8810 89
imp 8795 8811
imp 2012 8812
imp 8783 8813
imp 8777 8814
imp 8771 8815
all 8816
all 8817
all 8818
= 1072 5315
imp 8820 89
all 8821
imp 8822 89
* 379 5446
+ 8824 5446
= 231 8825
imp 8826 89
all 8827
imp 8828 89
* 127 5326
+ 8830 5326
= 2753 8831
imp 8829 8832
+ 8825 1
= 8834 51
imp 8835 89
all 8836
imp 8837 89
imp 8838 2357
imp 8839 89
imp 8833 8840
imp 8841 89
= 231 5446
imp 8843 89
all 8844
imp 8845 89
= 2462 5326
imp 8846 8847
+ 5446 1
= 8849 51
imp 8850 89
all 8851
imp 8852 89
imp 8853 2471
imp 8854 89
imp 8848 8855
imp 8856 89
* 578 5435
s 8858
= 169 8859
imp 8860 89
all 8861
imp 8862 89
* 1 8859
+ 8864 17
= 5316 8865
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
imp 8863 8870
imp 8871 89
* 1786 5435
s 8873
= 2797 8874
imp 8875 89
all 8876
imp 8877 89
* 1 8874
+ 8879 69
= 5316 8880
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
imp 8878 8885
imp 8886 89
imp 8872 8887
imp 2012 8888
imp 8857 8889
imp 8842 8890
imp 8823 8891
all 8892
all 8893
all 8894
all 8895
spec 8896 1326 3123
spec 8819 112 8897
spec 8767 17 8898
spec 8683 534 8899
spec 8608 5 8900
mp 7678 8901 3123
mp 6781 8902 3123
mp 6766 8903 3123
mp 1987 8904 3123
mp 7229 8905 3123
mp 8455 8585 8906
refl 1205
law 8908
subst 8437 1205 3587 8907 8909
* 5512 1
* 8911 1064
= 8912 5516
= 1 1205
= 169 5566
imp 8915 89
all 8916
imp 8917 89
imp 8918 7187
all 8919
all 8920
* 8499 5
s 8922
= 7674 8923
imp 8924 89
all 8925
imp 8926 89
* 1 8923
+ 8928 1289
= 17 8929
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
imp 8927 8934
imp 8935 89
imp 8936 89
imp 8921 8937
imp 8938 89
imp 8939 89
imp 748 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
= 169 5744
imp 8949 89
all 8950
imp 8951 89
imp 8952 7265
all 8953
all 8954
* 8745 5
s 8956
= 680 8957
imp 8958 89
all 8959
imp 8960 89
* 1 8957
+ 8962 112
= 17 8963
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
imp 8961 8968
imp 8969 89
imp 8970 89
imp 8955 8971
imp 8972 89
imp 8973 89
imp 748 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
= 1 5513
imp 8982 8983
imp 7296 8984
imp 7386 7423
imp 8986 89
imp 8987 89
imp 748 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
= 169 5973
imp 8997 89
all 8998
imp 8999 89
imp 9000 7383
all 9001
all 9002
* 8796 5
s 9004
= 680 9005
imp 9006 89
all 9007
imp 9008 89
* 1 9005
+ 9010 112
= 17 9011
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
imp 9009 9016
imp 9017 89
imp 9018 89
imp 9003 9019
imp 9020 89
imp 9021 89
imp 748 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
* 5 1281
= 1 9031
imp 9030 9032
imp 8996 9033
all 9034
imp 1515 7496
all 9036
all 9037
imp 9038 1569
imp 9039 89
imp 9040 89
imp 748 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 2259 7496
all 9050
all 9051
imp 9052 2278
imp 9053 89
imp 9054 89
imp 748 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
* 5 5311
= 1 9064
imp 9063 9065
imp 9049 9066
all 9067
all 9068
spec 2296 1289 3123
spec 9069 1326 9070
spec 9035 527 9071
spec 8985 1064 9072
mp 7214 9073 3123
mp 8948 9074 3123
refl 1064
law 9076
subst 8914 1064 5508 9075 9077
* 5514 1
= 9079 5516
= 1 1064
imp 8918 772
all 9082
all 9083
= 6605 8923
imp 9085 89
all 9086
imp 9087 89
+ 8928 1326
= 17 9089
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
imp 9088 9094
imp 9095 89
imp 9096 89
imp 9084 9097
imp 9098 89
imp 9099 89
imp 748 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 8952 772
all 9109
all 9110
imp 9111 8971
imp 9112 89
imp 9113 89
imp 748 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
= 1 5515
imp 9122 9123
imp 7323 9124
imp 9000 772
all 9126
all 9127
imp 9128 9019
imp 9129 89
imp 9130 89
imp 748 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
* 7230 5
= 1 9140
imp 9139 9141
imp 7434 9142
all 9143
spec 2316 1326 3123
spec 9144 379 9145
spec 9125 794 9146
mp 7171 9147 3123
mp 9108 9148 3123
refl 794
law 9150
subst 9081 794 5510 9149 9151
subst 9080 5510 794 9152 8427
subst 8913 5508 1064 9078 9153
subst 8436 3587 1205 8910 9154
subst 5507 5511 705 8433 9155
mp 5505 3123 9156
intro 9157
gen 9158
mp 5417 5502 9159
intro 9160
dne 9161
mp 5295 3123 9162
intro 9163
gen 9164
mp 2182 5292 9165
intro 9166
dne 9167
mp 5256 3123 9168
intro 9169
gen 9170
mp 5234 5254 9171
intro 9172
dne 9173
mp 5217 3123 9174
intro 9175
gen 9176
mp 5192 5215 9177
intro 9178
dne 9179
mp 5172 3123 9180
intro 9181
gen 9182
mp 5169 5170 9183
intro 9184
dne 9185
mp 5130 3123 9186
intro 9187
gen 9188
mp 5128 5129 9189
intro 9190
dne 9191
mp 5126 3123 9192
intro 9193
gen 9194
mp 5090 5125 9195
intro 9196
dne 9197
mp 3076 3123 9198
intro 9199
gen 9200
mp 5029 5061 9201
intro 9202
dne 9203
intro 9204
intro 9205
intro 9206
intro 9207
gen 9208
gen 9209
gen 9210
gen 9211
intro 9212
intro 9213
gen 9214
mp 4708 5012 9215
intro 9216
intro 9217
intro 9218
intro 9219
gen 9220
gen 9221
gen 9222
gen 9223
gen 9224
mp 2920 4586 9225
intro 9226
= 3075 1
* 69 112
* 363 127
= 9230 1
* 5 17
* 9232 112
+ 127 379
= 9234 1829
+ 534 527
s 9236
+ 9237 1
= 9238 527
imp 9239 89
all 9240
imp 9241 89
imp 9242 1272
= 1274 9236
imp 9244 89
all 9245
imp 9246 89
= 1279 2678
+ 1281 1318
= 169 9249
imp 9250 89
all 9251
imp 9252 89
imp 9253 772
all 9254
all 9255
+ 1289 1326
s 9257
* 9258 5
s 9259
= 1072 9260
imp 9261 89
all 9262
imp 9263 89
* 1 9260
+ 9265 379
= 17 9266
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 9264 9271
imp 9272 89
imp 9273 89
imp 9256 9274
imp 9275 89
imp 9276 89
imp 748 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9285 1363
imp 9286 89
imp 9287 89
imp 9248 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9247 9302
imp 9303 89
imp 9243 9304
imp 9305 89
+ 379 527
= 9307 2606
+ 1205 1064
= 169 9309
imp 9310 89
all 9311
imp 9312 89
imp 9313 772
all 9314
all 9315
s 2618
* 9317 5
s 9318
= 577 9319
imp 9320 89
all 9321
imp 9322 89
* 1 9319
+ 9324 127
= 17 9325
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
imp 9323 9330
imp 9331 89
imp 9332 89
imp 9316 9333
imp 9334 89
imp 9335 89
imp 748 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 1212 5077
imp 9345 89
imp 9346 89
imp 748 9347
imp 9348 89
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
* 70 127
= 9356 5
imp 9355 9357
imp 1100 9358
imp 9344 9359
imp 9308 9360
imp 9306 9361
+ 2687 1
= 9363 534
imp 9364 89
all 9365
imp 9366 89
imp 9367 3691
= 2773 2686
imp 9369 89
all 9370
imp 9371 89
+ 1064 112
= 9373 9309
+ 5311 1281
= 169 9375
imp 9376 89
all 9377
imp 9378 89
imp 9379 772
all 9380
all 9381
s 2620
* 9383 5
s 9384
= 1072 9385
imp 9386 89
all 9387
imp 9388 89
* 1 9385
+ 9390 379
= 17 9391
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
imp 9389 9396
imp 9397 89
imp 9398 89
imp 9382 9399
imp 9400 89
imp 9401 89
imp 748 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
= 577 1292
imp 9411 89
all 9412
imp 9413 89
+ 1297 127
= 17 9415
imp 9416 89
all 9417
imp 9418 89
imp 9419 89
imp 9414 9420
imp 9421 89
imp 9422 89
imp 1288 9423
imp 9424 89
imp 9425 89
imp 748 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
* 59 794
= 9435 17
imp 9436 89
imp 1169 9437
imp 9438 89
imp 9439 89
imp 9434 9440
imp 9441 89
imp 9442 89
imp 9410 9443
imp 9444 89
imp 9445 89
imp 9374 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9372 9460
imp 9461 89
imp 9368 9462
imp 9463 89
+ 527 534
= 9465 9236
= 169 2628
imp 9467 89
all 9468
imp 9469 89
imp 9470 772
all 9471
all 9472
s 2678
* 9474 5
s 9475
= 1072 9476
imp 9477 89
all 9478
imp 9479 89
* 1 9476
+ 9481 379
= 17 9482
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
imp 9480 9487
imp 9488 89
imp 9489 89
imp 9473 9490
imp 9491 89
imp 9492 89
imp 748 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 3281 1683
imp 1963 9502
imp 9501 9503
imp 9466 9504
imp 9464 9505
all 9506
+ 9317 1
= 9508 705
imp 9509 89
all 9510
imp 9511 89
imp 9512 8691
+ 705 1
= 9514 2618
imp 9515 89
all 9516
imp 9517 89
+ 1205 112
= 9519 2628
+ 5431 5311
= 169 9521
imp 9522 89
all 9523
imp 9524 89
imp 9525 772
all 9526
all 9527
s 9249
* 9529 5
s 9530
= 1072 9531
imp 9532 89
all 9533
imp 9534 89
* 1 9531
+ 9536 379
= 17 9537
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
imp 9535 9542
imp 9543 89
imp 9544 89
imp 9528 9545
imp 9546 89
imp 9547 89
imp 748 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
= 169 5311
imp 9557 89
all 9558
imp 9559 89
imp 9560 772
all 9561
all 9562
s 9140
= 577 9564
imp 9565 89
all 9566
imp 9567 89
* 1 9564
+ 9569 127
= 17 9570
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
imp 9568 9575
imp 9576 89
imp 9577 89
imp 9563 9578
imp 9579 89
imp 9580 89
imp 748 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
* 59 1064
= 9590 17
imp 9591 89
imp 1169 9592
imp 9593 89
imp 9594 89
imp 9589 9595
imp 9596 89
imp 9597 89
imp 9556 9598
imp 9599 89
imp 9600 89
imp 9520 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
all 9613
imp 9614 89
imp 9518 9615
imp 9616 89
imp 9513 9617
imp 9618 89
+ 534 705
= 9620 2686
= 169 9257
imp 9622 89
all 9623
imp 9624 89
imp 9625 772
all 9626
all 9627
s 9309
* 9629 5
s 9630
= 1072 9631
imp 9632 89
all 9633
imp 9634 89
* 1 9631
+ 9636 379
= 17 9637
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
imp 9635 9642
imp 9643 89
imp 9644 89
imp 9628 9645
imp 9646 89
imp 9647 89
imp 748 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 3261 5901
imp 1681 9657
imp 9656 9658
imp 9621 9659
imp 9619 9660
all 9661
all 9662
+ 9474 1
= 9664 794
imp 9665 89
all 9666
imp 9667 89
= 534 0
imp 9668 9669
+ 794 1
= 9671 2678
imp 9672 89
all 9673
imp 9674 89
+ 1326 112
= 9676 9257
+ 5309 5431
= 169 9678
imp 9679 89
all 9680
imp 9681 89
imp 9682 772
all 9683
all 9684
s 9375
* 9686 5
s 9687
= 1072 9688
imp 9689 89
all 9690
imp 9691 89
* 1 9688
+ 9693 379
= 17 9694
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
imp 9692 9699
imp 9700 89
imp 9701 89
imp 9685 9702
imp 9703 89
imp 9704 89
imp 748 9705
imp 9706 89
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
= 577 7146
imp 9714 89
all 9715
imp 9716 89
+ 7151 127
= 17 9718
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
imp 9717 9723
imp 9724 89
imp 9725 89
imp 7143 9726
imp 9727 89
imp 9728 89
imp 748 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
* 59 1205
= 9738 17
imp 9739 89
imp 1169 9740
imp 9741 89
imp 9742 89
imp 9737 9743
imp 9744 89
imp 9745 89
imp 9713 9746
imp 9747 89
imp 9748 89
imp 9677 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
imp 9675 9763
imp 9764 89
imp 9670 9765
imp 9766 89
imp 1169 2429
imp 2427 9768
imp 2656 9769
imp 2619 9770
imp 9767 9771
all 9772
all 9773
all 9774
+ 9629 1
= 9776 1064
imp 9777 89
all 9778
imp 9779 89
imp 9780 1272
+ 1064 1
= 9782 9309
imp 9783 89
all 9784
imp 9785 89
+ 1289 112
= 9787 2620
+ 5326 5309
= 169 9789
imp 9790 89
all 9791
imp 9792 89
imp 9793 772
all 9794
all 9795
s 9521
* 9797 5
s 9798
= 1072 9799
imp 9800 89
all 9801
imp 9802 89
* 1 9799
+ 9804 379
= 17 9805
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 9803 9810
imp 9811 89
imp 9812 89
imp 9796 9813
imp 9814 89
imp 9815 89
imp 748 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
= 577 7271
imp 9825 89
all 9826
imp 9827 89
+ 7276 127
= 17 9829
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 9828 9834
imp 9835 89
imp 9836 89
imp 7299 9837
imp 9838 89
imp 9839 89
imp 748 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 1360
imp 9849 89
imp 9850 89
imp 9824 9851
imp 9852 89
imp 9853 89
imp 9788 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9786 9868
imp 9869 89
imp 9781 9870
imp 9871 89
imp 1354 1586
imp 9285 9873
imp 9248 9874
imp 9872 9875
all 9876
all 9877
all 9878
all 9879
+ 2629 1
= 9881 527
imp 9882 89
all 9883
imp 9884 89
imp 9885 1272
= 1274 2628
imp 9887 89
all 9888
imp 9889 89
= 1279 9249
+ 5446 5326
= 169 9892
imp 9893 89
all 9894
imp 9895 89
imp 9896 772
all 9897
all 9898
s 9678
* 9900 5
s 9901
= 1072 9902
imp 9903 89
all 9904
imp 9905 89
* 1 9902
+ 9907 379
= 17 9908
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
imp 9906 9913
imp 9914 89
imp 9915 89
imp 9899 9916
imp 9917 89
imp 9918 89
imp 748 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 9927 1363
imp 9928 89
imp 9929 89
imp 9891 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9890 9944
imp 9945 89
imp 9886 9946
imp 9947 89
= 1203 9309
imp 9410 1587
imp 9949 9950
imp 9948 9951
all 9952
all 9953
all 9954
all 9955
all 9956
spec 1596 1829 3123
spec 9957 127 9958
spec 9880 112 9959
spec 9775 379 9960
spec 9663 1 9961
spec 9507 5 9962
spec 9362 17 9963
mp 2677 9964 3123
= 1 2606
+ 1 527
= 1274 9967
spec 15 379 3123
spec 9968 127 9969
refl 1829
law 9971
subst 9966 1829 9234 9970 9972
mp 9235 9965 9973
mp 2714 9974 3123
mp 1135 9975 3123
mp 1100 9976 3123
* 17 112
* 5 9978
* 9978 127
= 1 9980
* 9978 1
* 17 253
= 9982 9983
spec 3349 17 3350
spec 9984 112 9985
refl 9233
law 9987
subst 9981 9233 9979 9986 9988
= 9230 3356
= 253 2227
spec 66 17 3123
spec 9991 5 9992
refl 9229
law 9994
subst 9990 69 9232 9993 9995
subst 9231 9233 9979 9986 9996
subst 9231 9979 9233 9989 9997
subst 9231 9233 1 9977 9998
= 1 9230
subst 10000 9229 9979 9997 9995
* 9978 5
* 3318 17
= 10003 1
* 17 2290
* 112 3341
= 10006 1
* 363 1
* 112 70
= 10008 10009
* 2940 1
* 127 59
= 10011 10012
all 10013
spec 86 17 3123
spec 10014 5 10015
spec 10010 112 10016
subst 10000 9229 10005 10017 9995
subst 10007 9229 9233 9996 10018
subst 10007 9233 9979 9986 10019
* 17 148
* 112 146
= 10022 253
refl 10021
law 10024
subst 10023 148 2290 3359 10025
* 3318 1
* 112 3343
= 10027 10028
spec 10014 112 10015
spec 10029 5 10030
subst 10004 10021 10005 10026 10031
subst 10004 10005 9979 10020 10032
= 3075 3392
spec 3357 17 3358
refl 2715
law 10036
subst 10034 363 9978 10035 10037
subst 9228 10002 9979 10033 10038
subst 9228 9979 9229 10001 10039
subst 9228 9229 1 9999 10040
intro 10041
intro 10042
intro 10043
intro 10044
gen 10045
gen 10046
gen 10047
gen 10048
gen 10049
gen 10050
mp 2726 9227 10051
intro 10052
+ 527 51
* 10054 379
= 231 10055
imp 10056 89
all 10057
imp 10058 89
* 2592 127
= 2462 10060
imp 10059 10061
+ 10055 1
= 10063 51
imp 10064 89
all 10065
imp 10066 89
imp 10067 2471
imp 10068 89
imp 10062 10069
imp 10070 89
s 10055
+ 10072 1
= 10073 379
imp 10074 89
all 10075
imp 10076 89
imp 10077 2357
= 2359 10055
imp 10079 89
all 10080
imp 10081 89
+ 794 51
* 10083 705
= 2364 10084
* 6928 1289
= 169 10086
imp 10087 89
all 10088
imp 10089 89
imp 10090 772
all 10091
all 10092
* 6670 1205
s 10094
* 10095 5
s 10096
= 1072 10097
imp 10098 89
all 10099
imp 10100 89
* 1 10097
+ 10102 379
= 17 10103
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
imp 10101 10108
imp 10109 89
imp 10110 89
imp 10093 10111
imp 10112 89
imp 10113 89
imp 748 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
imp 10122 2436
imp 10123 89
imp 10124 89
imp 10085 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
imp 10082 10139
imp 10140 89
imp 10078 10141
imp 10142 89
imp 3691 89
+ 534 51
* 10145 527
s 10146
+ 10147 1
= 10148 527
imp 10149 89
all 10150
imp 10151 89
imp 10152 1272
= 1274 10146
imp 10154 89
all 10155
imp 10156 89
+ 1064 51
* 10158 794
= 1279 10159
* 6965 1318
= 169 10161
imp 10162 89
all 10163
imp 10164 89
imp 10165 772
all 10166
all 10167
* 6675 1326
s 10169
* 10170 5
s 10171
= 1072 10172
imp 10173 89
all 10174
imp 10175 89
* 1 10172
+ 10177 379
= 17 10178
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
imp 10176 10183
imp 10184 89
imp 10185 89
imp 10168 10186
imp 10187 89
imp 10188 89
imp 748 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 10197 1363
imp 10198 89
imp 10199 89
imp 10160 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 10157 10214
imp 10215 89
imp 10153 10216
imp 10217 89
= 231 10146
imp 10219 89
all 10220
imp 10221 89
= 2753 10055
imp 10222 10223
+ 10146 1
= 10225 51
imp 10226 89
all 10227
imp 10228 89
imp 10229 2357
imp 10230 89
imp 10224 10231
imp 10232 89
= 2462 379
imp 3236 10234
= 1274 51
imp 10236 89
all 10237
imp 10238 89
imp 10239 2471
imp 10240 89
imp 10235 10241
imp 10242 89
* 10054 1
= 127 10244
imp 2012 10245
imp 10243 10246
imp 10233 10247
imp 10218 10248
imp 10144 10249
imp 8691 89
+ 705 51
* 10252 534
s 10253
+ 10254 1
= 10255 534
imp 10256 89
all 10257
imp 10258 89
imp 10259 3691
= 2773 10253
imp 10261 89
all 10262
imp 10263 89
+ 1205 51
* 10265 1064
= 9373 10266
* 7003 1281
= 169 10268
imp 10269 89
all 10270
imp 10271 89
imp 10272 772
all 10273
all 10274
s 10086
* 10276 5
s 10277
= 1072 10278
imp 10279 89
all 10280
imp 10281 89
* 1 10278
+ 10283 379
= 17 10284
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
imp 10282 10289
imp 10290 89
imp 10291 89
imp 10275 10292
imp 10293 89
imp 10294 89
imp 748 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10303 9443
imp 10304 89
imp 10305 89
imp 10267 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
all 10318
imp 10319 89
imp 10264 10320
imp 10321 89
imp 10260 10322
imp 10323 89
= 231 10253
imp 10325 89
all 10326
imp 10327 89
= 6786 10146
imp 10328 10329
+ 10253 1
= 10331 51
imp 10332 89
all 10333
imp 10334 89
imp 10335 1272
imp 10336 89
imp 10330 10337
imp 10338 89
= 2480 527
imp 2770 10340
imp 2777 1604
imp 10342 89
imp 10341 10343
imp 10344 89
= 1072 17
imp 10346 89
all 10347
imp 10348 89
imp 10349 191
= 25 379
imp 10351 89
all 10352
imp 10353 89
= 1203 705
imp 1646 1878
imp 10356 89
imp 10357 89
imp 10355 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10354 10372
imp 10373 89
imp 10350 10374
imp 10375 89
* 10145 1
= 379 10377
imp 10376 10378
imp 10345 10379
imp 10339 10380
imp 10324 10381
imp 10251 10382
all 10383
imp 9669 89
s 10084
+ 10386 1
= 10387 705
imp 10388 89
all 10389
imp 10390 89
imp 10391 8691
= 9514 10084
imp 10393 89
all 10394
imp 10395 89
= 9519 10094
* 7108 5311
= 169 10398
imp 10399 89
all 10400
imp 10401 89
imp 10402 772
all 10403
all 10404
s 10161
* 10406 5
s 10407
= 1072 10408
imp 10409 89
all 10410
imp 10411 89
* 1 10408
+ 10413 379
= 17 10414
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 10412 10419
imp 10420 89
imp 10421 89
imp 10405 10422
imp 10423 89
imp 10424 89
imp 748 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10433 9598
imp 10434 89
imp 10435 89
imp 10397 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10396 10450
imp 10451 89
imp 10392 10452
imp 10453 89
= 231 10084
imp 10455 89
all 10456
imp 10457 89
= 2462 10253
imp 10458 10459
+ 10084 1
= 10461 51
imp 10462 89
all 10463
imp 10464 89
imp 10465 2471
imp 10466 89
imp 10460 10467
imp 10468 89
= 231 705
imp 10470 89
all 10471
imp 10472 89
= 2480 534
imp 10473 10474
= 9514 51
imp 10476 89
all 10477
imp 10478 89
imp 10479 1604
imp 10480 89
imp 10475 10481
imp 10482 89
* 10252 1
= 527 10484
imp 1899 10485
imp 10483 10486
imp 10469 10487
imp 10454 10488
imp 10385 10489
all 10490
all 10491
= 705 0
imp 10493 89
s 10159
+ 10495 1
= 10496 794
imp 10497 89
all 10498
imp 10499 89
imp 10500 2357
= 9671 10159
imp 10502 89
all 10503
imp 10504 89
= 9676 10169
+ 5309 51
* 10507 5431
= 169 10508
imp 10509 89
all 10510
imp 10511 89
imp 10512 772
all 10513
all 10514
s 10268
* 10516 5
s 10517
= 1072 10518
imp 10519 89
all 10520
imp 10521 89
* 1 10518
+ 10523 379
= 17 10524
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
imp 10522 10529
imp 10530 89
imp 10531 89
imp 10515 10532
imp 10533 89
imp 10534 89
imp 748 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 9737 2433
imp 10544 89
imp 10545 89
imp 10543 10546
imp 10547 89
imp 10548 89
imp 10506 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10505 10563
imp 10564 89
imp 10501 10565
imp 10566 89
= 231 10159
imp 10568 89
all 10569
imp 10570 89
= 2462 10084
imp 10571 10572
+ 10159 1
= 10574 51
imp 10575 89
all 10576
imp 10577 89
imp 10578 2471
imp 10579 89
imp 10573 10580
imp 10581 89
= 231 794
imp 10583 89
all 10584
imp 10585 89
= 2480 705
imp 10586 10587
= 9671 51
imp 10589 89
all 10590
imp 10591 89
imp 10592 1604
imp 10593 89
imp 10588 10594
imp 10595 89
* 10083 1
= 112 10597
imp 1899 10598
imp 10596 10599
imp 10582 10600
imp 10567 10601
imp 10494 10602
all 10603
all 10604
all 10605
* 10265 379
s 10607
+ 10608 1
= 10609 379
imp 10610 89
all 10611
imp 10612 89
imp 10613 2357
= 2359 10607
imp 10615 89
all 10616
imp 10617 89
* 6928 705
= 2364 10619
+ 5326 51
* 10621 1289
= 169 10622
imp 10623 89
all 10624
imp 10625 89
imp 10626 772
all 10627
all 10628
* 7108 1205
s 10630
* 10631 5
s 10632
= 1072 10633
imp 10634 89
all 10635
imp 10636 89
* 1 10633
+ 10638 379
= 17 10639
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
imp 10637 10644
imp 10645 89
imp 10646 89
imp 10629 10647
imp 10648 89
imp 10649 89
imp 748 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 10658 2436
imp 10659 89
imp 10660 89
imp 10620 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
imp 10618 10675
imp 10676 89
imp 10614 10677
imp 10678 89
= 231 10607
imp 10680 89
all 10681
imp 10682 89
* 10158 127
= 2462 10684
imp 10683 10685
+ 10607 1
= 10687 51
imp 10688 89
all 10689
imp 10690 89
imp 10691 2471
imp 10692 89
imp 10686 10693
imp 10694 89
* 10158 1
= 112 10696
imp 1899 10697
imp 2490 10698
imp 10695 10699
imp 10679 10700
imp 2349 10701
all 10702
all 10703
all 10704
all 10705
spec 2502 2592 3123
spec 10706 127 10707
spec 10606 112 10708
spec 10492 17 10709
spec 10384 5 10710
spec 10250 1 10711
mp 2349 10712 3123
imp 3663 1272
= 1279 127
imp 1428 1363
imp 10716 89
imp 10717 89
imp 10715 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 4229 10732
imp 10733 89
imp 10714 10734
imp 10735 89
= 2504 1
+ 127 3332
= 1 10055
= 10055 1
* 6847 127
* 8688 379
= 10742 1
+ 2728 2463
+ 8354 2350
= 10745 1
+ 127 2463
+ 379 2350
= 10748 2359
refl 10747
law 10750
subst 10749 2463 3332 3547 10751
+ 1 2350
= 10745 10753
spec 56 127 3123
refl 10744
law 10756
subst 10754 2728 127 10755 10757
subst 10746 10747 10738 10752 10758
* 8688 1
+ 55 3310
= 10760 10761
spec 6661 379 6662
spec 10762 127 10763
subst 10743 10744 10738 10759 10764
= 10055 3323
spec 9968 51 9969
refl 10060
law 10768
subst 10766 2592 6847 10767 10769
subst 10740 10741 10738 10765 10770
subst 10739 10060 10738 10771 10769
+ 3332 127
+ 3501 1
+ 1 3501
= 10774 10775
spec 15 3332 3123
spec 10776 127 10777
= 2504 4342
refl 2580
law 10780
subst 10779 2463 3332 3547 10781
subst 10737 10773 10738 10778 10782
subst 10737 10738 10060 10772 10783
subst 10736 2580 10060 10784 3123
mp 10143 10713 10785
= 2753 1
imp 244 10787
= 8 51
imp 10789 89
all 10790
imp 10791 89
imp 10792 2357
imp 10793 89
imp 10788 10794
imp 10795 89
subst 10796 2580 10060 10784 3123
mp 10071 10786 10797
mp 2490 10798 3123
mp 1899 10799 3123
intro 10800
intro 10801
intro 10802
intro 10803
gen 10804
gen 10805
gen 10806
gen 10807
intro 10808
gen 10809
gen 10810
mp 2605 10053 10811
intro 10812
spec 198 127 3123
mp 2349 10814 3123
= 127 3517
* 127 193
* 3517 193
= 10817 10818
* 534 17
* 10820 193
= 3296 10821
= 379 10820
imp 10822 10823
= 3298 221
imp 10825 4025
all 10826
spec 229 127 3123
spec 10827 3517 10828
spec 10824 1 10829
* 10820 1
= 2491 10831
= 3501 1
* 127 168
* 3517 379
* 379 298
= 10836 1
* 10820 527
= 3392 10838
= 1 576
= 576 1
= 2753 2350
imp 3464 10842
+ 3434 1
= 10844 51
imp 10845 89
all 10846
imp 10847 89
imp 10848 2357
imp 10849 89
imp 10843 10850
mp 10843 3123 3123
intro 10852
intro 10853
mp 10851 3123 10854
intro 10855
dne 10856
= 231 4046
imp 10858 89
all 10859
imp 10860 89
imp 244 10861
imp 10473 10862
spec 251 527 3123
spec 10863 379 10864
= 0 527
imp 10866 89
= 2 534
imp 10868 89
all 10869
imp 10870 89
spec 3796 527 3797
spec 97 527 3123
mp 10871 10872 10873
subst 191 0 527 3123 3802
mp 8691 3123 10875
intro 10876
mp 10867 10874 10877
mp 2770 10865 10878
= 0 379
imp 10880 89
= 2 527
imp 10882 89
all 10883
imp 10884 89
spec 3796 379 3797
spec 97 379 3123
mp 10885 10886 10887
subst 191 0 379 3123 3802
mp 3691 3123 10889
intro 10890
mp 10881 10888 10891
mp 3236 10879 10892
mp 3464 10857 10893
+ 112 51
= 128 4339
spec 15 112 3123
spec 10896 51 10897
+ 127 51
= 1 10899
= 10899 1
+ 112 0
s 10902
+ 127 0
s 10904
= 10905 193
add0 112
law 10907
refl 10903
law 10909
subst 10906 10902 112 10908 10910
addS 112 0
law 10912
subst 10901 10903 298 10911 10913
refl 10895
law 10915
subst 10900 10895 298 10914 10916
subst 10841 10895 2753 10898 10917
subst 10841 2753 2350 10894 10918
refl 298
law 10920
subst 10840 298 2350 10919 10921
* 3434 17
= 10923 1
* 5 3501
= 1 10838
= 10838 1
* 990 379
* 17 534
* 10929 527
= 10930 1
* 5 2350
* 17 3434
= 10933 70
refl 10932
law 10935
subst 10934 2350 3501 8052 10936
* 10929 1
* 17 7801
= 10938 10939
spec 3349 527 3350
spec 10940 379 10941
subst 10931 10932 10925 10937 10942
= 10838 3509
spec 8050 5 8051
refl 10835
law 10946
subst 10944 3517 990 10945 10947
subst 10927 10928 10925 10943 10948
subst 10926 10835 10925 10949 10947
* 3501 5
* 7745 17
= 10952 1
* 379 990
* 527 10929
= 10955 1
* 890 527
* 6036 1
* 17 3310
= 10958 10959
spec 3349 379 3350
spec 10960 527 10961
* 3148 527
* 3697 534
= 10964 8049
spec 3533 5 3534
refl 10963
law 10967
subst 10965 3148 890 10966 10968
= 1 10964
* 3697 1
* 527 70
= 10971 10972
spec 3591 5 3592
spec 10973 527 10974
subst 10970 10963 10954 10975 10968
subst 10956 10963 10957 10969 10976
subst 10956 10957 10925 10962 10977
* 379 3517
* 527 10820
= 10980 3310
refl 10979
law 10982
subst 10981 3517 990 10945 10983
spec 8043 5 8044
subst 10953 10979 10954 10984 10985
subst 10953 10954 10925 10978 10986
= 10923 3392
refl 3439
law 10989
subst 10988 2350 3501 8052 10990
subst 10924 10951 10925 10987 10991
subst 10924 10925 10835 10950 10992
subst 10839 2350 298 10922 10993
* 576 17
= 1 10995
imp 2120 1272
imp 2091 1360
imp 10998 89
imp 10999 89
imp 2150 11000
imp 11001 89
imp 11002 89
imp 2126 11003
imp 11004 89
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 2125 11017
imp 11018 89
imp 10997 11019
imp 11020 89
imp 1603 2471
imp 1681 5905
imp 11023 89
imp 11024 89
imp 1646 11025
imp 11026 89
imp 11027 89
imp 1611 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 1609 11042
imp 11043 89
imp 11022 11044
imp 11045 89
imp 1791 191
imp 1828 1764
imp 11048 89
imp 11049 89
imp 1793 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 582 11064
imp 11065 89
imp 11047 11066
imp 11067 89
* 1 298
= 10995 11069
imp 11068 11070
imp 11046 11071
imp 8623 1604
imp 2427 1687
imp 11074 89
imp 11075 89
imp 6906 11076
imp 11077 89
imp 11078 89
imp 8629 11079
imp 11080 89
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 8628 11093
imp 11094 89
imp 11073 11095
imp 11096 89
s 844
+ 11098 1
= 11099 578
imp 11100 89
all 11101
imp 11102 89
imp 11103 191
= 1072 844
imp 11105 89
all 11106
imp 11107 89
+ 1073 112
= 11109 1213
= 169 7230
imp 11111 89
all 11112
imp 11113 89
imp 11114 772
all 11115
all 11116
s 1327
* 11118 5
s 11119
= 1072 11120
imp 11121 89
all 11122
imp 11123 89
* 1 11120
+ 11125 379
= 17 11126
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 11124 11131
imp 11132 89
imp 11133 89
imp 11117 11134
imp 11135 89
imp 11136 89
imp 748 11137
imp 11138 89
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
= 577 1803
imp 11146 89
all 11147
imp 11148 89
+ 1808 127
= 17 11150
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
imp 11149 11155
imp 11156 89
imp 11157 89
imp 1800 11158
imp 11159 89
imp 11160 89
imp 748 11161
imp 11162 89
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
all 11167
imp 11168 89
imp 11169 1761
imp 11170 89
imp 11171 89
imp 11145 11172
imp 11173 89
imp 11174 89
imp 11110 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
all 11187
imp 11188 89
imp 11108 11189
imp 11190 89
imp 11104 11191
imp 11192 89
* 1 576
= 1519 11194
imp 11193 11195
imp 11097 11196
all 11197
imp 8705 1604
imp 1317 1966
imp 11200 89
imp 11201 89
imp 8711 11202
imp 11203 89
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 8710 11216
imp 11217 89
imp 11199 11218
imp 11219 89
+ 4606 1
= 11221 298
imp 11222 89
all 11223
imp 11224 89
imp 11225 191
= 680 1108
imp 11227 89
all 11228
imp 11229 89
= 2055 1654
= 169 7144
imp 11232 89
all 11233
imp 11234 89
imp 11235 772
all 11236
all 11237
* 8440 5
s 11239
= 1072 11240
imp 11241 89
all 11242
imp 11243 89
* 1 11240
+ 11245 379
= 17 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
imp 11244 11251
imp 11252 89
imp 11253 89
imp 11238 11254
imp 11255 89
imp 11256 89
imp 748 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 11265 2094
imp 11266 89
imp 11267 89
imp 11231 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11230 11282
imp 11283 89
imp 11226 11284
imp 11285 89
= 1143 2341
imp 11286 11287
imp 11220 11288
all 11289
all 11290
spec 2347 112 3123
spec 11291 17 11292
spec 11198 5 11293
spec 11072 127 11294
mp 1987 11295 3123
= 1787 5
imp 11297 89
all 11298
imp 11299 89
imp 11300 3691
= 8 578
imp 11302 89
all 11303
imp 11304 89
= 1062 1073
imp 1135 9440
imp 11307 89
imp 11308 89
imp 1828 11309
imp 11310 89
imp 11311 89
imp 11306 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
all 11324
imp 11325 89
imp 11305 11326
imp 11327 89
imp 11301 11328
imp 11329 89
= 1 298
= 298 1
mp 10235 3123 3123
intro 11333
intro 11334
mp 10242 3123 11335
intro 11336
dne 11337
mp 3236 11338 10892
+ 17 51
+ 1 112
= 113 11341
spec 15 17 3123
spec 11342 51 11343
= 1 10895
= 10895 1
+ 17 0
s 11347
= 10903 193
add0 17
law 11350
refl 11348
law 11352
subst 11349 11347 17 11351 11353
addS 17 0
law 11355
subst 11346 11348 168 11354 11356
refl 11340
law 11358
subst 11345 11340 168 11357 11359
subst 11332 11340 2462 11344 11360
subst 11332 2462 379 11339 11361
refl 168
law 11363
subst 11331 168 379 11362 11364
imp 3696 3691
= 2773 5
imp 11367 89
all 11368
imp 11369 89
= 9373 127
imp 1428 9443
imp 11372 89
imp 11373 89
imp 11371 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11370 11388
imp 11389 89
imp 11366 11390
imp 11391 89
subst 11392 2350 298 10922 3123
subst 11330 379 168 11365 11393
mp 11021 11296 11394
refl 2340
law 11396
subst 10996 2340 10834 11395 11397
subst 10837 2340 10835 10994 11398
= 3501 2491
refl 3332
law 11401
subst 11400 379 168 11365 11402
subst 10833 10834 10835 11399 11403
subst 10832 379 193 3123 11404
mp 10819 10830 11405
mp 10816 3123 11406
intro 11407
gen 11408
mp 4169 10815 11409
intro 11410
dne 11411
mp 2492 3123 11412
intro 11413
= 0 64
= 1 527
refl 379
law 11417
subst 11416 379 0 3123 11418
subst 11415 0 379 11419 3851
s 3434
+ 11421 1
= 11422 527
imp 11423 89
all 11424
imp 11425 89
imp 11426 191
= 1274 3434
imp 11428 89
all 11429
imp 11430 89
= 1279 5293
* 1281 1318
= 169 11433
imp 11434 89
all 11435
imp 11436 89
imp 11437 772
all 11438
all 11439
s 8180
* 11441 5
s 11442
= 1072 11443
imp 11444 89
all 11445
imp 11446 89
* 1 11443
+ 11448 379
= 17 11449
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
imp 11447 11454
imp 11455 89
imp 11456 89
imp 11440 11457
imp 11458 89
imp 11459 89
imp 748 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
imp 1354 1761
imp 11469 89
imp 11470 89
imp 11468 11471
imp 11472 89
imp 11473 89
imp 11432 11474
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
imp 11431 11488
imp 11489 89
imp 11427 11490
imp 11491 89
imp 11492 191
imp 11426 11493
s 3465
+ 11495 1
= 11496 17
imp 11497 89
all 11498
imp 11499 89
imp 11500 191
= 25 3465
imp 11502 89
all 11503
imp 11504 89
= 1203 5503
* 5311 1281
= 169 11507
imp 11508 89
all 11509
imp 11510 89
imp 11511 772
all 11512
all 11513
s 2367
* 11515 5
s 11516
= 1072 11517
imp 11518 89
all 11519
imp 11520 89
* 1 11517
+ 11522 379
= 17 11523
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
imp 11521 11528
imp 11529 89
imp 11530 89
imp 11514 11531
imp 11532 89
imp 11533 89
imp 748 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11542 1878
imp 11543 89
imp 11544 89
imp 11506 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
all 11557
imp 11558 89
imp 11505 11559
imp 11560 89
imp 11501 11561
imp 11562 89
imp 11563 191
imp 11500 11564
all 11565
spec 1903 2463 3123
spec 11566 127 11567
spec 11494 112 11568
= 1 2350
= 3323 0
spec 49 127 3123
subst 11571 0 379 11419 11572
refl 2463
law 11574
subst 11570 2463 0 11573 11575
= 0 127
imp 11577 89
= 2 379
imp 11579 89
all 11580
imp 11581 89
spec 3796 127 3797
spec 97 127 3123
mp 11582 11583 11584
subst 191 0 127 3123 3802
mp 1272 3123 11586
intro 11587
mp 11578 11585 11588
subst 3663 0 2463 11576 11589
mp 2356 11569 11590
mp 2457 11591 3123
subst 3100 0 2491 11420 11592
mp 2492 3123 11593
intro 11594
mp 10144 11414 11595
intro 11596
dne 11597
intro 11598
intro 11599
intro 11600
intro 11601
intro 11602
gen 11603
gen 11604
gen 11605
gen 11606
gen 11607
gen 11608
mp 2503 10813 11609
intro 11610
imp 1908 89
imp 4414 89
= 8 379
imp 11614 89
all 11615
imp 11616 89
imp 11613 11617
spec 1486 112 3123
spec 11618 17 11619
mp 11612 11620 3123
* 5 298
= 10995 11622
= 680 1075
imp 11624 89
all 11625
imp 11626 89
+ 1080 112
= 17 11628
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
imp 11627 11633
imp 11634 89
imp 11635 89
imp 1071 11636
imp 11637 89
imp 11638 89
imp 748 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
all 11648
spec 888 127 3123
* 578 112
* 17 576
= 11651 11652
* 844 127
* 112 578
= 11654 11655
imp 1169 89
all 11657
spec 888 17 3123
* 1108 379
* 127 844
= 11660 11661
= 69 193
imp 11663 89
all 11664
= 59 0
imp 11666 89
spec 198 59 3123
= 0 59
spec 3145 59 3146
= 231 148
imp 11671 89
all 11672
imp 11673 89
imp 244 11674
imp 508 11675
spec 251 5 3123
spec 11676 1 11677
spec 3282 5 3283
mp 1963 11679 3123
mp 240 11678 11680
= 680 1110
imp 11682 89
all 11683
imp 11684 89
+ 1115 112
= 17 11686
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 11685 11691
imp 11692 89
imp 11693 89
imp 1107 11694
imp 11695 89
imp 11696 89
imp 748 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
imp 11705 244
spec 1869 112 3123
spec 11706 1 11707
mp 1169 11708 3123
mp 244 11681 11709
mp 248 11670 11710
= 1 69
refl 59
law 11713
subst 11712 59 0 3123 11714
mp 11669 11711 11715
intro 11716
mp 11667 11668 11717
* 1073 527
* 379 1108
= 11719 11720
* 11719 193
* 11720 193
= 11722 11723
* 1213 534
* 11725 193
* 527 1073
* 11727 193
= 11726 11728
= 11725 11727
imp 11729 11730
* 1654 705
* 11732 193
= 11733 221
= 11732 5
imp 11734 11735
all 11736
spec 229 11719 3123
spec 11737 11720 11738
spec 11731 1 11739
* 11725 1
* 11727 1
= 11741 11742
* 11725 363
= 11744 1
* 69 527
* 1073 11746
* 11720 69
* 363 534
* 1213 11749
= 11750 1
* 1073 112
* 1213 127
= 11753 1
* 1108 17
* 11755 5
* 11756 379
* 11752 17
* 11758 527
= 11759 1
* 5 3337
* 17 2747
* 5 11762
+ 11761 11763
* 11727 363
= 1 11765
= 11765 1
+ 379 2747
* 11768 9232
+ 527 8037
* 11770 9978
= 11771 1
* 379 9232
* 2747 9232
+ 11773 11774
* 527 9978
* 8037 9978
+ 11776 11777
= 11778 1
+ 11761 11774
* 112 527
* 17 11781
+ 11782 11777
+ 11782 1
= 11783 11784
= 11777 1
* 5 10929
* 379 11787
* 112 705
* 17 11789
* 527 11790
= 11791 1
* 379 10929
* 5 11793
* 527 11789
* 17 11795
= 11796 70
= 11795 1
* 3337 534
* 11781 1
* 112 3310
= 11800 11801
spec 10014 379 10015
spec 11802 534 11803
* 3378 534
* 527 112
* 11806 705
= 11807 7955
spec 3533 17 3534
refl 11805
law 11810
subst 11808 3378 3337 11809 11811
= 1 11807
* 11806 1
* 527 253
= 11814 11815
spec 3591 17 3592
spec 11816 534 11817
subst 11813 11805 11793 11818 11811
subst 11798 11805 11799 11812 11819
subst 11798 11799 11762 11804 11820
refl 11794
law 11822
subst 11797 11793 11762 11821 11823
* 890 10929
spec 10960 10929 10961
* 3148 10929
* 3697 11789
* 1 11789
= 11828 11829
refl 11827
law 11831
subst 11830 3148 890 10966 11832
= 1 11828
spec 10973 10929 10974
subst 11834 11827 11788 11835 11832
subst 11792 11827 11825 11833 11836
subst 11792 11825 11794 11826 11837
subst 11792 11794 11763 11824 11838
* 534 9232
* 379 11840
* 705 9978
* 527 11842
= 11843 3310
= 11842 1
* 5 10820
* 17 4036
= 11847 70
spec 8069 17 8070
refl 11846
law 11850
subst 11848 10820 10929 11849 11851
* 921 17
spec 8415 17 8416
* 3587 17
* 5512 112
= 11856 2227
refl 11855
law 11858
subst 11857 3587 921 8421 11859
= 1 11856
* 705 70
= 8911 11862
spec 7810 5 7811
spec 11863 17 11864
subst 11861 11855 11840 11865 11859
subst 11845 11855 11853 11860 11866
subst 11845 11853 11846 11854 11867
subst 11845 11846 11787 11852 11868
refl 11841
law 11870
subst 11844 11840 11787 11869 11871
spec 8155 9232 8156
subst 11786 11841 11788 11872 11873
subst 11786 11788 11763 11839 11874
refl 11780
law 11876
subst 11785 11774 11763 11875 11877
+ 1 11777
= 11778 11879
= 11776 1
* 5 3378
* 17 11806
= 11883 70
refl 11882
law 11885
subst 11884 3378 3337 11809 11886
* 890 17
spec 10960 17 10961
* 3148 17
* 3697 112
= 11891 2227
refl 11890
law 11893
subst 11892 3148 890 10966 11894
= 1 11891
spec 10973 17 10974
subst 11896 11890 11773 11897 11894
subst 11881 11890 11888 11895 11898
subst 11881 11888 11882 11889 11899
subst 11881 11882 11761 11887 11900
refl 11775
law 11902
subst 11880 11773 11761 11901 11903
subst 11779 11780 11764 11878 11904
* 11770 1
+ 3310 8153
= 11906 11907
+ 534 5
* 11909 1
+ 7801 59
= 11910 11911
all 11912
spec 80 379 3123
spec 11913 2747 11914
spec 11908 9232 11915
subst 11772 11775 11764 11905 11916
* 11768 69
* 11770 363
= 11919 11906
refl 11918
law 11921
subst 11920 69 9232 9993 11922
* 1 363
= 11765 11924
= 11727 1
+ 51 534
* 379 11927
+ 51 705
* 527 11929
= 11930 1
* 379 51
+ 11932 2747
* 527 51
+ 11934 8037
+ 1 8037
= 11935 11936
spec 53 379 3123
refl 11933
law 11939
subst 11937 11932 379 11938 11940
* 527 231
+ 11934 3310
= 11942 11943
* 534 8
+ 3587 7801
= 11945 11946
all 11947
spec 74 379 3123
spec 11948 51 11949
spec 11944 534 11950
subst 11931 11933 11768 11941 11951
= 11727 3310
= 1073 1
+ 1 705
= 9514 11955
spec 15 534 3123
spec 11956 51 11957
= 1 10252
= 10252 1
+ 534 0
s 11961
+ 705 0
s 11963
= 11964 193
add0 534
law 11966
refl 11962
law 11968
subst 11965 11961 534 11967 11969
addS 534 0
law 11971
subst 11960 11962 1108 11970 11972
refl 10145
law 11974
subst 11959 10145 1108 11973 11975
subst 11954 10145 11927 11958 11976
refl 11720
law 11978
subst 11953 1108 11927 11977 11979
subst 11926 11928 11768 11952 11980
refl 11748
law 11982
subst 11925 11720 11768 11981 11983
subst 11767 11918 11769 11923 11984
subst 11767 11769 11764 11917 11985
subst 11766 11748 11764 11986 11983
+ 9232 11787
* 11988 379
+ 9978 11790
* 11990 527
= 11991 1
* 9232 379
* 11787 379
+ 11993 11994
* 9978 527
* 11790 527
+ 11996 11997
= 11998 1
+ 11761 11994
+ 11782 11997
= 12001 11784
= 11997 1
* 10929 379
* 5 12004
* 11789 527
* 17 12006
= 12007 70
= 12006 1
* 17 8064
* 112 8066
= 12011 253
refl 12010
law 12013
subst 12012 8064 2747 8071 12014
* 11789 1
* 112 7864
= 12016 12017
spec 10014 534 10015
spec 12018 379 12019
subst 12009 12010 11762 12015 12020
refl 12005
law 12022
subst 12008 12004 11762 12021 12023
* 11790 1
* 17 12016
= 12025 12026
spec 3349 10929 3350
spec 12027 379 12028
subst 12003 12005 11763 12024 12029
refl 12000
law 12031
subst 12002 11994 11763 12030 12032
+ 1 11997
= 11998 12034
spec 9984 379 9985
refl 11995
law 12037
subst 12035 11993 11761 12036 12038
subst 11999 12000 11764 12033 12039
* 11990 1
+ 9982 12025
= 12041 12042
+ 3318 5
* 12044 1
+ 10027 59
= 12045 12046
all 12047
spec 80 9232 3123
spec 12048 11787 12049
spec 12043 379 12050
subst 11992 11995 11764 12040 12051
= 11759 3509
= 11758 1
+ 17 10929
* 12055 5
+ 112 11789
* 12057 17
= 12058 1
* 10929 5
+ 69 12060
* 11789 17
+ 363 12062
= 12063 1
+ 9232 12060
+ 9978 12062
+ 9978 1
= 12066 12067
= 12062 1
* 17 921
* 112 8386
= 12071 1
* 9232 534
spec 9984 534 9985
* 69 534
* 363 705
= 12076 7955
refl 12075
law 12078
subst 12077 69 9232 9993 12079
= 1 12076
spec 10010 534 10016
subst 12081 12075 12070 12082 12079
subst 12072 12075 12073 12080 12083
subst 12072 12073 11787 12074 12084
* 17 3587
* 112 5512
= 12087 253
refl 12086
law 12089
subst 12088 3587 921 8421 12090
spec 12018 5 12019
subst 12069 12086 12070 12091 12092
subst 12069 12070 11787 12085 12093
refl 12065
law 12095
subst 12068 12060 11787 12094 12096
+ 1 12062
= 12063 12098
refl 12061
law 12100
subst 12099 69 9232 9993 12101
subst 12064 12065 11988 12097 12102
* 12057 1
+ 253 12016
= 12104 12105
+ 127 5
* 12107 1
+ 3343 59
= 12108 12109
all 12110
spec 80 17 3123
spec 12111 10929 12112
spec 12106 5 12113
subst 12059 12061 11988 12103 12114
= 11758 3392
= 11752 1
* 11927 17
* 11929 112
= 12119 1
+ 6718 10820
* 51 112
+ 12122 4036
= 12123 1
+ 17 10820
+ 112 4036
= 12126 113
refl 12125
law 12128
subst 12127 10820 10929 11849 12129
+ 1 4036
= 12123 12131
spec 56 17 3123
refl 12121
law 12134
subst 12132 6718 17 12133 12135
subst 12124 12125 12055 12130 12136
* 11929 1
+ 55 7864
= 12138 12139
spec 6661 534 6662
spec 12140 17 12141
subst 12120 12121 12055 12137 12142
= 11752 2227
refl 11755
law 12145
subst 12144 1108 11927 11977 12146
subst 12117 12118 12055 12143 12147
refl 11756
law 12149
subst 12116 11755 12055 12148 12150
subst 12054 12056 11988 12115 12151
refl 11757
law 12153
subst 12053 11756 11988 12152 12154
subst 11760 11989 11764 12052 12155
subst 11760 11764 11748 11987 12156
= 1 11759
* 1654 379
s 12159
+ 12160 1
= 12161 1732
imp 12162 89
all 12163
imp 12164 89
+ 1737 12159
= 17 12166
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
imp 12165 12171
imp 12172 89
imp 12173 89
imp 1729 12174
imp 12175 89
imp 12176 89
imp 748 12177
imp 12178 89
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
* 1619 527
s 12186
+ 12187 1
= 12188 1803
imp 12189 89
all 12190
imp 12191 89
+ 1808 12186
= 17 12193
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
imp 12192 12198
imp 12199 89
imp 12200 89
imp 1800 12201
imp 12202 89
imp 12203 89
imp 748 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
+ 1108 127
= 12213 1073
+ 2064 1
= 12215 1073
imp 12216 89
all 12217
imp 12218 89
imp 12219 3691
= 3022 1213
imp 12221 89
all 12222
imp 12223 89
+ 1619 112
= 12225 1327
= 1072 8923
imp 12227 89
all 12228
imp 12229 89
+ 8928 379
= 17 12231
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
imp 12230 12236
imp 12237 89
imp 12238 89
imp 9084 12239
imp 12240 89
imp 12241 89
imp 748 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
= 169 5564
imp 12251 89
all 12252
imp 12253 89
imp 12254 772
all 12255
all 12256
* 8468 5
s 12258
= 577 12259
imp 12260 89
all 12261
imp 12262 89
* 1 12259
+ 12264 127
= 17 12265
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
imp 12263 12270
imp 12271 89
imp 12272 89
imp 12257 12273
imp 12274 89
imp 12275 89
imp 748 12276
imp 12277 89
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12284 9440
imp 12285 89
imp 12286 89
imp 12250 12287
imp 12288 89
imp 12289 89
imp 12226 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
imp 12224 12304
imp 12305 89
imp 12220 12306
imp 12307 89
+ 1730 1
= 12309 1213
imp 12310 89
all 12311
imp 12312 89
imp 12313 8691
= 5937 1654
imp 12315 89
all 12316
imp 12317 89
+ 1327 112
= 12319 1290
= 1072 8957
imp 12321 89
all 12322
imp 12323 89
+ 8962 379
= 17 12325
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 12324 12330
imp 12331 89
imp 12332 89
imp 9111 12333
imp 12334 89
imp 12335 89
imp 748 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
= 577 8923
imp 12345 89
all 12346
imp 12347 89
+ 8928 127
= 17 12349
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
imp 12348 12354
imp 12355 89
imp 12356 89
imp 9084 12357
imp 12358 89
imp 12359 89
imp 748 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
imp 12368 9595
imp 12369 89
imp 12370 89
imp 12344 12371
imp 12372 89
imp 12373 89
imp 12320 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
all 12386
imp 12387 89
imp 12318 12388
imp 12389 89
imp 12314 12390
imp 12391 89
+ 1073 379
= 12393 1213
* 1327 534
s 12395
+ 12396 1
= 12397 11120
imp 12398 89
all 12399
imp 12400 89
+ 11125 12395
= 17 12402
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
imp 12401 12407
imp 12408 89
imp 12409 89
imp 11117 12410
imp 12411 89
imp 12412 89
imp 748 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
* 11752 1
* 12422 527
= 12423 11753
imp 11647 12424
imp 12212 12425
imp 12421 12426
imp 12394 12427
imp 12392 12428
+ 1801 1
= 12430 1654
imp 12431 89
all 12432
imp 12433 89
imp 12434 9669
= 7269 1619
imp 12436 89
all 12437
imp 12438 89
+ 1290 112
= 12440 7230
= 1072 9005
imp 12442 89
all 12443
imp 12444 89
+ 9010 379
= 17 12446
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
imp 12445 12451
imp 12452 89
imp 12453 89
imp 9128 12454
imp 12455 89
imp 12456 89
imp 748 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
= 577 8957
imp 12466 89
all 12467
imp 12468 89
+ 8962 127
= 17 12470
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 12469 12475
imp 12476 89
imp 12477 89
imp 9111 12478
imp 12479 89
imp 12480 89
imp 748 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
all 12487
imp 12488 89
imp 12489 9743
imp 12490 89
imp 12491 89
imp 12465 12492
imp 12493 89
imp 12494 89
imp 12441 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
imp 12439 12509
imp 12510 89
imp 12435 12511
imp 12512 89
+ 1213 527
= 12514 1654
* 1290 705
s 12516
+ 12517 1
= 12518 11240
imp 12519 89
all 12520
imp 12521 89
+ 11245 12516
= 17 12523
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
imp 12522 12528
imp 12529 89
imp 12530 89
imp 11238 12531
imp 12532 89
imp 12533 89
imp 748 12534
imp 12535 89
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
= 577 11120
imp 12543 89
all 12544
imp 12545 89
+ 11125 127
= 17 12547
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
imp 12546 12552
imp 12553 89
imp 12554 89
imp 11117 12555
imp 12556 89
imp 12557 89
imp 748 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
all 12564
imp 12565 89
= 2428 12159
imp 9355 12567
imp 12566 12568
imp 12542 12569
imp 12515 12570
imp 12513 12571
all 12572
+ 11118 1
= 12574 1619
imp 12575 89
all 12576
imp 12577 89
imp 12578 10493
= 5526 1327
imp 12580 89
all 12581
imp 12582 89
+ 7230 112
= 12584 7144
= 169 6196
imp 12586 89
all 12587
imp 12588 89
imp 12589 772
all 12590
all 12591
s 5744
* 12593 5
s 12594
= 1072 12595
imp 12596 89
all 12597
imp 12598 89
* 1 12595
+ 12600 379
= 17 12601
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
imp 12599 12606
imp 12607 89
imp 12608 89
imp 12592 12609
imp 12610 89
imp 12611 89
imp 748 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
all 12618
imp 12619 89
= 577 9005
imp 12621 89
all 12622
imp 12623 89
+ 9010 127
= 17 12625
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
imp 12624 12630
imp 12631 89
imp 12632 89
imp 9128 12633
imp 12634 89
imp 12635 89
imp 748 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
* 59 1326
= 12645 17
imp 12646 89
imp 1169 12647
imp 12648 89
imp 12649 89
imp 12644 12650
imp 12651 89
imp 12652 89
imp 12620 12653
imp 12654 89
imp 12655 89
imp 12585 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
all 12668
imp 12669 89
imp 12583 12670
imp 12671 89
imp 12579 12672
imp 12673 89
+ 1654 534
= 12675 1619
= 1072 12259
imp 12677 89
all 12678
imp 12679 89
+ 12264 379
= 17 12681
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
imp 12680 12686
imp 12687 89
imp 12688 89
imp 12257 12689
imp 12690 89
imp 12691 89
imp 748 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
= 577 11240
imp 12701 89
all 12702
imp 12703 89
+ 11245 127
= 17 12705
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 12704 12710
imp 12711 89
imp 12712 89
imp 11238 12713
imp 12714 89
imp 12715 89
imp 748 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 3281 1356
imp 12724 12725
imp 12700 12726
imp 12676 12727
imp 12674 12728
all 12729
all 12730
+ 8440 1
= 12732 1327
imp 12733 89
all 12734
imp 12735 89
= 794 0
imp 12736 12737
= 6605 1290
imp 12739 89
all 12740
imp 12741 89
+ 7144 112
= 12743 5564
= 169 5364
imp 12745 89
all 12746
imp 12747 89
imp 12748 772
all 12749
all 12750
s 5973
* 12752 5
s 12753
= 1072 12754
imp 12755 89
all 12756
imp 12757 89
* 1 12754
+ 12759 379
= 17 12760
imp 12761 89
all 12762
imp 12763 89
imp 12764 89
imp 12758 12765
imp 12766 89
imp 12767 89
imp 12751 12768
imp 12769 89
imp 12770 89
imp 748 12771
imp 12772 89
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
= 577 12595
imp 12780 89
all 12781
imp 12782 89
+ 12600 127
= 17 12784
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 12783 12789
imp 12790 89
imp 12791 89
imp 12592 12792
imp 12793 89
imp 12794 89
imp 748 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
* 59 1289
= 12804 17
imp 12805 89
imp 1169 12806
imp 12807 89
imp 12808 89
imp 12803 12809
imp 12810 89
imp 12811 89
imp 12779 12812
imp 12813 89
imp 12814 89
imp 12744 12815
imp 12816 89
imp 12817 89
all 12818
imp 12819 89
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 12742 12829
imp 12830 89
imp 12738 12831
imp 12832 89
imp 1169 9436
imp 12284 12834
imp 12250 12835
imp 12226 12836
imp 12833 12837
all 12838
all 12839
all 12840
+ 8468 1
= 12842 1290
imp 12843 89
all 12844
imp 12845 89
imp 12846 1272
= 7674 7230
imp 12848 89
all 12849
imp 12850 89
+ 5564 112
= 12852 5566
= 169 5648
imp 12854 89
all 12855
imp 12856 89
imp 12857 772
all 12858
all 12859
s 6196
* 12861 5
s 12862
= 1072 12863
imp 12864 89
all 12865
imp 12866 89
* 1 12863
+ 12868 379
= 17 12869
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
imp 12867 12874
imp 12875 89
imp 12876 89
imp 12860 12877
imp 12878 89
imp 12879 89
imp 748 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
= 577 12754
imp 12889 89
all 12890
imp 12891 89
+ 12759 127
= 17 12893
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
imp 12892 12898
imp 12899 89
imp 12900 89
imp 12751 12901
imp 12902 89
imp 12903 89
imp 748 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 12912 1360
imp 12913 89
imp 12914 89
imp 12888 12915
imp 12916 89
imp 12917 89
imp 12853 12918
imp 12919 89
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
all 12930
imp 12931 89
imp 12851 12932
imp 12933 89
imp 12847 12934
imp 12935 89
imp 12368 1586
imp 12344 12937
imp 12320 12938
imp 12936 12939
all 12940
all 12941
all 12942
all 12943
+ 8499 1
= 12945 527
imp 12946 89
all 12947
imp 12948 89
imp 12949 1272
= 1274 7144
imp 12951 89
all 12952
imp 12953 89
= 1279 5744
= 169 5872
imp 12956 89
all 12957
imp 12958 89
imp 12959 772
all 12960
all 12961
s 5364
* 12963 5
s 12964
= 1072 12965
imp 12966 89
all 12967
imp 12968 89
* 1 12965
+ 12970 379
= 17 12971
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
imp 12969 12976
imp 12977 89
imp 12978 89
imp 12962 12979
imp 12980 89
imp 12981 89
imp 748 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 12990 1363
imp 12991 89
imp 12992 89
imp 12955 12993
imp 12994 89
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 12954 13007
imp 13008 89
imp 12950 13009
imp 13010 89
= 1203 7230
imp 12465 1587
imp 13012 13013
imp 13011 13014
all 13015
all 13016
all 13017
all 13018
all 13019
spec 1596 1073 3123
spec 13020 1108 13021
spec 12944 379 13022
spec 12841 127 13023
spec 12731 11752 13024
spec 12573 11755 13025
spec 12429 5 13026
mp 12308 13027 3123
= 12393 1
+ 534 127
s 13030
+ 705 379
s 13032
= 13033 193
refl 13031
law 13035
subst 13034 13030 705 3123 13036
+ 127 534
+ 51 13038
= 1 13033
= 13033 1
+ 13038 51
+ 379 705
+ 13043 51
= 13044 1
+ 127 11927
+ 379 231
+ 51 2359
= 13047 13048
+ 527 8
+ 5 1274
= 13050 13051
all 13052
spec 34 127 3123
spec 13053 51 13054
spec 13049 534 13055
+ 127 10145
+ 379 10252
= 13058 2359
refl 13057
law 13060
subst 13059 10145 11927 11958 13061
+ 13043 1
+ 379 9514
= 13063 13064
+ 527 5
+ 13066 1
= 13067 13050
all 13068
spec 23 127 3123
spec 13069 534 13070
spec 13065 51 13071
subst 13045 13057 13046 13062 13072
subst 13045 13046 13039 13056 13073
s 13038
= 1 13044
+ 13038 0
s 13077
+ 13043 0
s 13079
= 13080 193
add0 13038
law 13082
refl 13078
law 13084
subst 13081 13077 13038 13083 13085
addS 13038 0
law 13087
subst 13045 13078 13075 13086 13088
refl 13042
law 13090
subst 13076 13042 13075 13089 13091
spec 11956 127 11957
subst 13034 13030 13038 13093 13036
subst 13041 13075 13042 13092 13094
subst 13041 13042 13039 13074 13095
subst 13040 13031 13039 13096 13036
+ 11927 127
+ 11929 379
= 13099 1
+ 51 13030
+ 51 13032
= 13102 231
refl 13101
law 13104
subst 13103 13030 13038 13093 13105
+ 11929 1
+ 51 9514
= 13107 13108
+ 2480 1
+ 51 8
= 13110 13111
all 13112
spec 23 51 3123
spec 13113 534 13114
spec 13109 127 13115
subst 13100 13101 13039 13106 13116
= 12393 4342
refl 12213
law 13119
subst 13118 1108 11927 11977 13120
subst 13029 13098 13039 13117 13121
subst 13029 13039 13031 13097 13122
subst 13029 13031 1073 13037 13123
mp 12214 13028 13124
= 3050 1621
imp 13126 89
all 13127
imp 13128 89
+ 1626 527
= 17 13130
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
imp 13129 13135
imp 13136 89
imp 13137 89
imp 1618 13138
imp 13139 89
imp 13140 89
imp 748 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
= 680 1329
imp 13150 89
all 13151
imp 13152 89
+ 1334 112
= 17 13154
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
imp 13153 13159
imp 13160 89
imp 13161 89
imp 1325 13162
imp 13163 89
imp 13164 89
imp 748 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
* 1327 112
s 13174
+ 13175 1
= 13176 11120
imp 13177 89
all 13178
imp 13179 89
+ 11125 13174
= 17 13181
imp 13182 89
all 13183
imp 13184 89
imp 13185 89
imp 13180 13186
imp 13187 89
imp 13188 89
imp 11117 13189
imp 13190 89
imp 13191 89
imp 748 13192
imp 13193 89
imp 13194 89
all 13195
imp 13196 89
imp 13197 89
all 13198
imp 13199 89
imp 13173 13200
spec 884 705 3123
spec 13201 112 13202
mp 13149 13203 3123
mp 12212 13125 13204
* 1619 112
s 13206
+ 13207 1
= 13208 1803
imp 13209 89
all 13210
imp 13211 89
+ 1808 13206
= 17 13213
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
imp 13212 13218
imp 13219 89
imp 13220 89
imp 1800 13221
imp 13222 89
imp 13223 89
imp 748 13224
imp 13225 89
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
all 13230
imp 13231 89
imp 3261 13232
spec 884 534 3123
spec 13233 17 13234
mp 1939 13235 3123
mp 12185 13205 13236
mp 1135 13237 3123
subst 12158 11757 11752 13238 12154
subst 11754 11757 11748 12157 13239
* 1213 1
= 11750 13241
= 13030 705
= 5937 705
imp 13244 89
all 13245
imp 13246 89
imp 13247 8691
= 9514 794
imp 13249 89
all 13250
imp 13251 89
= 9519 1326
= 1072 7146
imp 13254 89
all 13255
imp 13256 89
+ 7151 379
= 17 13258
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
imp 13257 13263
imp 13264 89
imp 13265 89
imp 7143 13266
imp 13267 89
imp 13268 89
imp 748 13269
imp 13270 89
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 13277 9598
imp 13278 89
imp 13279 89
imp 13253 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13252 13294
imp 13295 89
imp 13248 13296
imp 13297 89
= 7269 794
imp 13299 89
all 13300
imp 13301 89
imp 13302 9669
= 9671 1064
imp 13304 89
all 13305
imp 13306 89
= 9676 1289
= 1072 7271
imp 13309 89
all 13310
imp 13311 89
+ 7276 379
= 17 13313
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
imp 13312 13318
imp 13319 89
imp 13320 89
imp 7299 13321
imp 13322 89
imp 13323 89
imp 748 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 13332 9746
imp 13333 89
imp 13334 89
imp 13308 13335
imp 13336 89
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
all 13347
imp 13348 89
imp 13307 13349
imp 13350 89
imp 13303 13351
imp 13352 89
= 13032 794
= 1267 1329
imp 13355 89
all 13356
imp 13357 89
+ 1334 534
= 17 13359
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
imp 13358 13364
imp 13365 89
imp 13366 89
imp 1325 13367
imp 13368 89
imp 13369 89
imp 748 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
* 253 534
= 13379 127
imp 11647 13380
imp 13149 13381
imp 13378 13382
imp 13354 13383
imp 13353 13384
= 5526 1064
imp 13386 89
all 13387
imp 13388 89
imp 13389 10493
= 9782 1205
imp 13391 89
all 13392
imp 13393 89
= 9787 1318
= 1072 5568
imp 13396 89
all 13397
imp 13398 89
+ 5573 379
= 17 13400
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
imp 13399 13405
imp 13406 89
imp 13407 89
imp 5563 13408
imp 13409 89
imp 13410 89
imp 748 13411
imp 13412 89
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
all 13417
imp 13418 89
imp 9848 12650
imp 13420 89
imp 13421 89
imp 13419 13422
imp 13423 89
imp 13424 89
imp 13395 13425
imp 13426 89
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
all 13437
imp 13438 89
imp 13394 13439
imp 13440 89
imp 13390 13441
imp 13442 89
+ 794 527
= 13444 1064
= 3022 1292
imp 13446 89
all 13447
imp 13448 89
+ 1297 705
= 17 13450
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
imp 13449 13455
imp 13456 89
imp 13457 89
imp 1288 13458
imp 13459 89
imp 13460 89
imp 748 13461
imp 13462 89
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
all 13467
imp 13468 89
= 1355 379
imp 9355 13470
imp 1354 13471
imp 13469 13472
imp 13445 13473
imp 13443 13474
all 13475
= 6605 1205
imp 13477 89
all 13478
imp 13479 89
imp 13480 12737
+ 1205 1
= 13482 1326
imp 13483 89
all 13484
imp 13485 89
+ 1318 112
= 13487 1281
imp 5742 7512
imp 13489 89
imp 13490 89
imp 748 13491
imp 13492 89
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
all 13497
imp 13498 89
imp 7434 12809
imp 13500 89
imp 13501 89
imp 13499 13502
imp 13503 89
imp 13504 89
imp 13488 13505
imp 13506 89
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 13486 13519
imp 13520 89
imp 13481 13521
imp 13522 89
+ 1064 534
= 13524 1205
= 1072 9564
imp 13526 89
all 13527
imp 13528 89
+ 9569 379
= 17 13530
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
imp 13529 13535
imp 13536 89
imp 13537 89
imp 9563 13538
imp 13539 89
imp 13540 89
imp 748 13541
imp 13542 89
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
imp 3281 9436
imp 9434 13550
imp 13549 13551
imp 13525 13552
imp 13523 13553
all 13554
all 13555
= 7674 1326
imp 13557 89
all 13558
imp 13559 89
= 1064 0
imp 13560 13561
+ 1326 1
= 13563 1289
imp 13564 89
all 13565
imp 13566 89
+ 1281 112
= 13568 5311
imp 5972 7627
imp 13570 89
imp 13571 89
imp 748 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
= 7134 17
imp 13581 89
imp 1169 13582
imp 13583 89
imp 13584 89
imp 7547 13585
imp 13586 89
imp 13587 89
imp 13580 13588
imp 13589 89
imp 13590 89
imp 13569 13591
imp 13592 89
imp 13593 89
all 13594
imp 13595 89
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 13567 13605
imp 13606 89
imp 13562 13607
imp 13608 89
imp 1169 9591
imp 9589 13610
imp 13277 13611
imp 13253 13612
imp 13609 13613
all 13614
all 13615
all 13616
= 7687 1289
imp 13618 89
all 13619
imp 13620 89
imp 13621 1272
= 5224 1318
imp 13623 89
all 13624
imp 13625 89
+ 5311 112
= 13627 5431
= 1072 6198
imp 13629 89
all 13630
imp 13631 89
+ 6203 379
= 17 13633
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
imp 13632 13638
imp 13639 89
imp 13640 89
imp 6195 13641
imp 13642 89
imp 13643 89
imp 748 13644
imp 13645 89
imp 13646 89
all 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
imp 6000 1360
imp 13653 89
imp 13654 89
imp 13652 13655
imp 13656 89
imp 13657 89
imp 13628 13658
imp 13659 89
imp 13660 89
all 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
imp 13626 13672
imp 13673 89
imp 13622 13674
imp 13675 89
imp 9737 1586
imp 13332 13677
imp 13308 13678
imp 13676 13679
all 13680
all 13681
all 13682
all 13683
= 8609 527
imp 13685 89
all 13686
imp 13687 89
imp 13688 1272
= 1274 1281
imp 13690 89
all 13691
imp 13692 89
= 1279 5309
= 1072 5366
imp 13695 89
all 13696
imp 13697 89
+ 5371 379
= 17 13699
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 13698 13704
imp 13705 89
imp 13706 89
imp 5363 13707
imp 13708 89
imp 13709 89
imp 748 13710
imp 13711 89
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
all 13716
imp 13717 89
imp 13718 1363
imp 13719 89
imp 13720 89
imp 13694 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
all 13733
imp 13734 89
imp 13693 13735
imp 13736 89
imp 13689 13737
imp 13738 89
= 1203 1318
imp 13419 1587
imp 13740 13741
imp 13739 13742
all 13743
all 13744
all 13745
all 13746
all 13747
spec 1596 705 3123
spec 13748 534 13749
spec 13684 527 13750
spec 13617 127 13751
spec 13556 112 13752
spec 13476 17 13753
spec 13385 5 13754
mp 13298 13755 3123
mp 13243 13756 3123
mp 13149 13757 3123
mp 1939 13758 3123
mp 1135 13759 3123
refl 11747
law 13761
subst 13242 11746 112 13760 13762
subst 11751 11752 11748 13240 13763
* 5 6036
* 17 8037
* 5 13766
+ 13765 13767
= 1 11750
* 11929 13765
+ 51 794
* 112 534
* 17 13772
* 13771 13773
= 13774 1
* 51 13765
* 705 13765
+ 13776 13777
* 51 13773
* 794 13773
+ 13779 13780
= 13781 1
+ 13765 13777
+ 13773 13780
+ 13773 1
= 13784 13785
= 13780 1
* 705 6036
* 5 13788
* 794 13772
* 17 13790
= 13791 70
= 13790 1
* 17 8066
* 794 534
* 112 13795
= 13796 253
* 794 1
* 1 794
= 13798 13799
spec 66 705 3123
spec 13800 527 13801
refl 13794
law 13803
subst 13797 8066 8037 13802 13804
* 8386 527
* 112 794
* 13807 1
* 112 13798
= 13808 13809
spec 10014 705 10015
spec 13810 527 13811
* 5512 527
* 794 112
* 13814 534
= 13815 8049
spec 13800 17 13801
refl 13813
law 13818
subst 13816 5512 8386 13817 13819
= 1 13815
* 13814 1
* 794 253
= 13822 13823
* 1064 5
* 13825 1
* 1064 59
= 13826 13827
all 13828
spec 86 705 3123
spec 13829 17 13830
spec 13824 527 13831
subst 13821 13813 13788 13832 13819
subst 13793 13813 13806 13820 13833
subst 13793 13806 13794 13812 13834
subst 13793 13794 13766 13805 13835
refl 13789
law 13837
subst 13792 13788 13766 13836 13838
* 2197 6036
* 17 794
* 13841 1
* 17 13798
= 13842 13843
spec 3349 705 3350
spec 13844 6036 13845
* 4046 6036
* 794 17
* 13848 13772
* 1 13772
= 13849 13850
spec 13800 5 13801
refl 13847
law 13853
subst 13851 4046 2197 13852 13854
= 1 13849
* 13848 1
* 794 70
= 13857 13858
spec 13829 5 13830
spec 13859 6036 13860
subst 13856 13847 13777 13861 13854
subst 13787 13847 13840 13855 13862
subst 13787 13840 13789 13846 13863
subst 13787 13789 13767 13839 13864
refl 13783
law 13866
subst 13786 13777 13767 13865 13867
+ 1 13780
= 13781 13869
spec 56 13765 3123
refl 13778
law 13872
subst 13870 13776 13765 13871 13873
subst 13782 13783 13768 13868 13874
* 13771 1
+ 55 13798
= 13876 13877
spec 6661 705 6662
spec 13878 13765 13879
subst 13775 13778 13768 13875 13880
* 11929 11746
* 13771 11749
= 13883 13876
= 11749 1
* 9232 527
spec 9984 527 9985
= 11749 8049
refl 11746
law 13889
subst 13888 69 9232 9993 13890
subst 13885 13886 13765 13887 13891
refl 13882
law 13893
subst 13884 11746 13765 13892 13894
* 1 11749
= 11750 13896
= 1213 1
+ 1 794
= 9671 13899
spec 15 705 3123
spec 13900 51 13901
= 1 10083
= 10083 1
+ 794 0
s 13905
= 13906 193
add0 705
law 13908
refl 11964
law 13910
subst 13907 11963 705 13909 13911
addS 705 0
law 13913
subst 13904 11964 1073 13912 13914
refl 10252
law 13916
subst 13903 10252 1073 13915 13917
subst 13898 10252 11929 13902 13918
subst 13897 1073 11929 13919 13762
subst 11751 13882 13770 13895 13920
subst 11751 13770 13768 13881 13921
subst 13769 11747 13768 13922 13762
* 11770 9232
+ 534 2873
* 13925 9978
= 13926 1
* 527 9232
* 8037 9232
+ 13928 13929
* 534 9978
* 2873 9978
+ 13931 13932
= 13933 1
+ 13765 13929
+ 13773 13932
= 13936 13785
= 13932 1
* 5 8386
* 527 13939
* 17 13807
* 534 13941
= 13942 1
* 527 8386
* 5 13944
* 534 13807
* 17 13946
= 13947 70
= 13946 1
* 6036 705
* 13772 1
* 112 7801
= 13951 13952
spec 10014 527 10015
spec 13953 705 13954
* 3697 705
* 534 112
* 13957 794
= 13958 13799
spec 8050 17 8051
refl 13956
law 13961
subst 13959 3697 6036 13960 13962
= 1 13958
* 13957 1
* 534 253
= 13965 13966
spec 7823 17 7824
spec 13967 705 13968
subst 13964 13956 13944 13969 13962
subst 13949 13956 13950 13963 13970
subst 13949 13950 13766 13955 13971
refl 13945
law 13973
subst 13948 13944 13766 13972 13974
* 990 8386
spec 10940 8386 10941
* 3517 8386
* 10820 13807
* 1 13807
= 13979 13980
refl 13978
law 13982
subst 13981 3517 990 10945 13983
= 1 13979
* 534 70
= 10831 13986
spec 7823 5 7824
spec 13987 8386 13988
subst 13985 13978 13940 13989 13983
subst 13943 13978 13976 13984 13990
subst 13943 13976 13945 13977 13991
subst 13943 13945 13767 13975 13992
* 705 9232
* 527 13994
* 794 9978
* 534 13996
= 13997 7801
= 13996 1
* 5 5512
* 17 13814
= 14001 70
refl 14000
law 14003
subst 14002 5512 8386 13817 14004
* 2197 17
spec 13844 17 13845
* 4046 17
* 13848 112
= 14009 2227
refl 14008
law 14011
subst 14010 4046 2197 13852 14012
= 1 14009
spec 13859 17 13860
subst 14014 14008 13994 14015 14012
subst 13999 14008 14006 14013 14016
subst 13999 14006 14000 14007 14017
subst 13999 14000 13939 14005 14018
refl 13995
law 14020
subst 13998 13994 13939 14019 14021
* 2873 1
* 534 13798
= 14023 14024
spec 7823 705 7824
spec 14025 9232 14026
subst 13938 13995 13940 14022 14027
subst 13938 13940 13767 13993 14028
refl 13935
law 14030
subst 13937 13929 13767 14029 14031
+ 1 13932
= 13933 14033
= 13931 1
* 5 3697
* 17 13957
= 14037 70
refl 14036
law 14039
subst 14038 3697 6036 13960 14040
* 990 17
spec 10940 17 10941
* 3517 17
* 10820 112
= 14045 2227
refl 14044
law 14047
subst 14046 3517 990 10945 14048
= 1 14045
spec 13987 17 13988
subst 14050 14044 13928 14051 14048
subst 14035 14044 14042 14049 14052
subst 14035 14042 14036 14043 14053
subst 14035 14036 13765 14041 14054
refl 13930
law 14056
subst 14034 13928 13765 14055 14057
subst 13934 13935 13768 14032 14058
* 13925 1
+ 7801 14023
= 14060 14061
+ 705 5
* 14063 1
+ 7864 59
= 14064 14065
all 14066
spec 80 527 3123
spec 14067 8037 14068
spec 14062 9232 14069
subst 13927 13930 13768 14059 14070
* 11770 69
* 13925 363
= 14073 14060
refl 14072
law 14075
subst 14074 69 9232 9993 14076
= 11744 11924
= 11725 1
* 11929 527
* 13771 534
= 14081 1
+ 8356 8066
* 51 534
+ 14084 13795
= 14085 1
+ 527 8066
+ 534 13795
= 14088 2773
refl 14087
law 14090
subst 14089 8066 8037 13802 14091
+ 1 13795
= 14085 14093
spec 56 527 3123
refl 14083
law 14096
subst 14094 8356 527 14095 14097
subst 14086 14087 11770 14092 14098
spec 13878 527 13879
subst 14082 14083 11770 14099 14100
= 11725 8049
refl 11719
law 14103
subst 14102 1073 11929 13919 14104
subst 14079 14080 11770 14101 14105
* 11719 69
refl 14107
law 14108
subst 14078 11719 11770 14106 14109
subst 11745 14072 13924 14077 14110
subst 11745 13924 13768 14071 14111
subst 11745 13768 11747 13923 14112
subst 11745 11747 11748 13764 14113
subst 11743 69 193 3123 14114
mp 11724 11740 14115
mp 11721 3123 14116
intro 14117
gen 14118
mp 11665 11718 14119
intro 14120
dne 14121
mp 11662 3123 14122
intro 14123
gen 14124
mp 11658 11659 14125
intro 14126
dne 14127
mp 11656 3123 14128
intro 14129
gen 14130
mp 11649 11650 14131
intro 14132
dne 14133
mp 11653 3123 14134
intro 14135
gen 14136
mp 11649 11650 14137
intro 14138
dne 14139
mp 11623 3123 14140
intro 14141
gen 14142
mp 1912 11621 14143
intro 14144
dne 14145
mp 2342 3123 14146
intro 14147
= 586 11622
imp 6836 191
imp 1603 14150
imp 6927 191
imp 6876 14152
all 14153
spec 1903 112 3123
spec 14154 17 14155
spec 14151 5 14156
mp 1908 14157 3123
mp 1987 14158 3123
subst 4548 5 0 14159 4556
* 576 0
= 14161 11069
imp 11068 191
imp 1791 14163
= 11099 17
imp 14165 89
all 14166
imp 14167 89
imp 14168 191
= 25 844
imp 14170 89
all 14171
imp 14172 89
= 1203 1213
imp 11145 1878
imp 14175 89
imp 14176 89
imp 14174 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 14173 14191
imp 14192 89
imp 14169 14193
imp 14194 89
imp 14195 191
imp 14168 14196
all 14197
spec 1903 298 3123
spec 14198 168 14199
spec 14164 1 14200
= 1787 6
imp 14202 89
all 14203
imp 14204 89
imp 4414 14205
spec 175 298 3123
spec 14206 17 14207
mp 1908 14208 3123
mp 2120 14201 14209
mp 2339 14210 3123
subst 4135 1 0 14211 4144
= 14161 1
* 0 168
* 0 298
= 1 14215
= 14215 1
* 0 2462
spec 49 2462 3123
= 14215 48
refl 14214
law 14221
subst 14220 168 2462 11361 14222
subst 14217 14218 0 14219 14223
subst 14216 14214 0 14224 14222
* 2753 0
mul0 2753
law 14227
* 1 0
= 14161 14229
* 298 0
refl 14231
law 14232
subst 14230 298 2753 10918 14233
subst 14213 14226 0 14228 14234
subst 14213 0 14214 14225 14235
subst 14162 0 1 14212 14236
subst 14149 0 5 14160 14237
mp 2342 3123 14238
intro 14239
mp 11612 14148 14240
intro 14241
dne 14242
intro 14243
intro 14244
gen 14245
gen 14246
gen 14247
gen 14248
mp 2348 11611 14249
intro 14250
* 578 127
s 14252
+ 14253 1
= 14254 2264
imp 14255 89
all 14256
imp 14257 89
+ 2269 14252
= 17 14259
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
imp 14258 14264
imp 14265 89
imp 14266 89
imp 2300 14267
imp 14268 89
imp 14269 89
imp 748 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
= 169 1073
imp 14279 89
all 14280
imp 14281 89
imp 14282 772
all 14283
all 14284
* 11098 5
s 14286
= 577 14287
imp 14288 89
all 14289
imp 14290 89
* 1 14287
+ 14292 127
= 17 14293
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
imp 14291 14298
imp 14299 89
imp 14300 89
imp 14285 14301
imp 14302 89
imp 14303 89
imp 748 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
= 680 14287
imp 14313 89
all 14314
imp 14315 89
+ 14292 112
= 17 14317
imp 14318 89
all 14319
imp 14320 89
imp 14321 89
imp 14316 14322
imp 14323 89
imp 14324 89
imp 14285 14325
imp 14326 89
imp 14327 89
imp 748 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14336 104
imp 14312 14337
= 680 4608
imp 14339 89
all 14340
imp 14341 89
+ 4613 112
= 17 14343
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
imp 14342 14348
imp 14349 89
imp 14350 89
imp 4636 14351
imp 14352 89
imp 14353 89
imp 748 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
imp 14362 104
imp 4660 14363
all 14364
spec 1584 168 3123
spec 14365 1 14366
spec 14338 753 14367
mp 2311 14368 3123
* 844 112
s 14370
+ 14371 1
= 14372 14287
imp 14373 89
all 14374
imp 14375 89
+ 14292 14370
= 17 14377
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
imp 14376 14382
imp 14383 89
imp 14384 89
imp 14285 14385
imp 14386 89
imp 14387 89
imp 748 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
imp 1169 14396
spec 884 17 3123
spec 14397 5 14398
mp 1580 14399 3123
mp 14278 14369 14400
intro 14401
intro 14402
gen 14403
gen 14404
gen 14405
mp 2317 14251 14406
intro 14407
s 2754
+ 14409 1
= 14410 2264
imp 14411 89
all 14412
imp 14413 89
+ 2269 2754
= 17 14415
imp 14416 89
all 14417
imp 14418 89
imp 14419 89
imp 14414 14420
imp 14421 89
imp 14422 89
imp 2262 14423
imp 14424 89
imp 14425 89
imp 748 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 14282 4484
all 14435
all 14436
imp 14437 14301
imp 14438 89
imp 14439 89
imp 748 14440
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
imp 14437 14325
imp 14449 89
imp 14450 89
imp 748 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
imp 14459 104
imp 14448 14460
imp 4605 4649
imp 14462 89
imp 14463 89
imp 748 14464
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
imp 4605 14351
imp 14473 89
imp 14474 89
imp 748 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
imp 14483 104
imp 14472 14484
all 14485
imp 1515 3172
all 14487
all 14488
imp 14489 1569
imp 14490 89
imp 14491 89
imp 748 14492
imp 14493 89
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
all 14498
imp 14499 89
imp 14489 1534
imp 14501 89
imp 14502 89
imp 748 14503
imp 14504 89
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
imp 14511 104
imp 14500 14512
all 14513
all 14514
spec 2254 112 3123
spec 14515 168 14516
spec 14486 1 14517
spec 14461 2290 14518
mp 2289 14519 3123
s 13772
+ 14521 1
= 14522 14287
imp 14523 89
all 14524
imp 14525 89
+ 14292 13772
= 17 14527
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 14526 14532
imp 14533 89
imp 14534 89
imp 14437 14535
imp 14536 89
imp 14537 89
imp 748 14538
imp 14539 89
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
all 14544
imp 14545 89
imp 4498 14546
imp 698 2850
all 14548
all 14549
imp 14550 832
imp 14551 89
imp 14552 89
imp 748 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
imp 848 2850
all 14562
all 14563
s 11789
+ 14565 1
= 14566 857
imp 14567 89
all 14568
imp 14569 89
+ 862 11789
= 17 14571
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 14570 14576
imp 14577 89
imp 14578 89
imp 14564 14579
imp 14580 89
imp 14581 89
imp 748 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
all 14588
imp 14589 89
imp 14561 14590
all 14591
spec 983 112 3123
spec 14592 17 14593
spec 14547 5 14594
mp 2249 14595 3123
mp 14434 14520 14596
intro 14597
intro 14598
gen 14599
gen 14600
gen 14601
gen 14602
mp 2297 14408 14603
intro 14604
= 577 2264
imp 14606 89
all 14607
imp 14608 89
+ 2269 127
= 17 14610
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 14609 14615
imp 14616 89
imp 14617 89
imp 2262 14618
imp 14619 89
imp 14620 89
imp 748 14621
imp 14622 89
imp 14623 89
all 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
imp 2289 104
imp 14629 14630
all 14631
all 14632
imp 2253 14633
all 14634
imp 4447 1441
imp 14636 89
imp 14637 89
imp 748 14638
imp 14639 89
imp 14640 89
all 14641
imp 14642 89
imp 14643 89
all 14644
imp 14645 89
imp 4458 104
imp 14646 14647
all 14648
all 14649
ind 2253
imp 752 2212
all 14652
all 14653
imp 14654 1021
imp 14655 89
imp 14656 89
imp 748 14657
imp 14658 89
imp 14659 89
all 14660
imp 14661 89
imp 14662 89
all 14663
imp 14664 89
imp 14665 1033
spec 1035 17 3123
spec 14666 1 14667
mp 4458 14668 3123
subst 4135 1 51 14669 4144
spec 14666 5 14667
mp 14646 14671 3123
subst 2947 51 1 14670 14672
intro 14673
intro 14674
gen 14675
gen 14676
mp 14650 14651 14677
= 17 3356
imp 14679 89
imp 4498 14680
imp 14681 89
imp 14682 89
all 14683
imp 2853 11694
imp 14685 89
imp 14686 89
imp 748 14687
imp 14688 89
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
all 14693
imp 14694 89
imp 14695 4536
imp 14696 89
imp 14697 89
all 14698
imp 14699 89
imp 14459 14700
imp 14564 1500
imp 14702 89
imp 14703 89
imp 748 14704
imp 14705 89
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
all 14710
imp 14711 89
= 5 3509
imp 14713 89
imp 14511 14714
imp 14715 89
imp 14716 89
all 14717
imp 14718 89
imp 14712 14719
all 14720
spec 2237 112 3123
spec 14721 17 14722
spec 14701 5 14723
mp 14629 14724 3123
= 17 3323
imp 14726 89
imp 14695 14727
imp 14728 89
imp 14729 89
all 14730
imp 1068 3172
all 14732
all 14733
imp 14734 11636
imp 14735 89
imp 14736 89
imp 748 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
all 14743
imp 14744 89
imp 14745 14714
imp 14746 89
imp 14747 89
all 14748
imp 14749 89
imp 14483 14750
imp 848 3172
all 14752
all 14753
imp 14754 1500
imp 14755 89
imp 14756 89
imp 748 14757
imp 14758 89
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 1515 3216
all 14766
all 14767
imp 14768 1534
imp 14769 89
imp 14770 89
imp 748 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
= 5 8049
imp 14780 89
imp 14779 14781
imp 14782 89
imp 14783 89
all 14784
imp 14785 89
imp 14765 14786
all 14787
spec 2237 127 3123
spec 14788 112 14789
spec 14751 5 14790
mp 14448 14791 3123
= 6036 1
mp 14726 3123 3123
intro 14794
intro 14795
mp 14728 3123 14796
intro 14797
dne 14798
subst 3904 17 3323 14799 3906
= 6036 3509
imp 2853 1124
imp 14802 89
imp 14803 89
imp 748 14804
imp 14805 89
imp 14806 89
all 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
imp 14734 1089
imp 14813 89
imp 14814 89
imp 748 14815
imp 14816 89
imp 14817 89
all 14818
imp 14819 89
imp 14820 89
all 14821
imp 14822 89
imp 14745 2947
imp 14823 14824
imp 5064 1952
imp 14826 89
imp 14827 89
imp 748 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 5088 104
imp 14836 14837
all 14838
spec 14839 5 3123
spec 14825 1 14840
= 112 890
imp 14842 89
imp 14812 14843
mp 14812 3123 3123
intro 14845
intro 14846
mp 14844 3123 14847
intro 14848
dne 14849
mp 14812 14841 14850
mp 14695 3123 3123
intro 14852
intro 14853
mp 14728 3123 14854
intro 14855
dne 14856
mp 14695 14851 14857
refl 890
law 14859
subst 14801 5 1 14858 14860
subst 14793 3323 17 14800 14861
mp 14842 3123 3123
intro 14863
intro 14864
mp 14844 3123 14865
intro 14866
dne 14867
subst 3100 890 17 14862 14868
mp 3963 3123 14869
intro 14870
gen 14871
mp 14731 14792 14872
intro 14873
dne 14874
mp 37 3123 14875
intro 14876
gen 14877
mp 14684 14725 14878
intro 14879
dne 14880
intro 14881
intro 14882
gen 14883
gen 14884
intro 14885
gen 14886
mp 14635 14678 14887
gen 14888
mp 2255 14605 14889
intro 14890
imp 14684 89
= 112 3323
imp 14893 89
imp 14695 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
* 578 17
s 14900
= 7 14901
imp 14902 89
all 14903
imp 14904 89
* 1 14901
+ 14906 5
= 112 14907
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
imp 14905 14912
imp 14913 89
imp 14914 89
all 14915
= 379 333
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
imp 322 14921
imp 14922 89
imp 14923 89
all 14924
imp 14925 89
all 14926
spec 350 5 3123
spec 14927 1 14928
spec 348 112 14929
= 127 3509
imp 14931 89
imp 14745 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
spec 14935 1 3123
= 127 741
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
imp 739 14943
imp 14944 89
= 527 333
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
imp 322 14950
imp 14951 89
= 527 4476
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
imp 4475 14957
imp 14958 89
imp 14952 14959
imp 1139 14960
all 14961
all 14962
= 169 1144
imp 14964 89
all 14965
imp 14966 89
+ 1149 17
= 127 14968
imp 14969 89
all 14970
imp 14971 89
imp 14972 89
imp 14967 14973
imp 14974 89
imp 14975 89
imp 14963 14976
imp 14977 89
imp 14978 89
imp 14945 14979
imp 14980 89
imp 14981 89
all 14982
imp 14983 89
spec 14693 17 3123
s 6718
= 733 14986
imp 14987 89
all 14988
imp 14989 89
* 1 14986
+ 14991 51
= 112 14992
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
imp 14990 14997
imp 14998 89
* 756 127
s 15000
= 2199 15001
imp 15002 89
all 15003
imp 15004 89
* 1 15001
+ 15006 2197
= 379 15007
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
imp 15005 15012
imp 15013 89
imp 818 15014
imp 1515 15015
all 15016
all 15017
imp 15018 14915
imp 15019 89
imp 15020 89
imp 14999 15021
imp 15022 89
spec 14982 5 3123
mp 14999 3123 3123
= 680 1073
imp 15026 89
all 15027
imp 15028 89
= 7 399
imp 15030 89
all 15031
imp 15032 89
* 1 399
+ 15034 5
= 527 15035
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
imp 15033 15040
imp 15041 89
s 298
* 15043 379
s 15044
= 4471 15045
imp 15046 89
all 15047
imp 15048 89
* 1 15045
+ 15050 4469
= 527 15051
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
imp 15049 15056
imp 15057 89
imp 15042 15058
imp 15029 15059
* 756 527
s 15061
= 2837 15062
imp 15063 89
all 15064
imp 15065 89
* 1 15062
+ 15067 2835
= 534 15068
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
imp 15066 15073
imp 15074 89
imp 543 15075
imp 4602 15076
all 15077
spec 15078 5 3123
spec 15060 1 15079
= 2773 1108
imp 15081 89
all 15082
imp 15083 89
= 9514 5
imp 15085 89
all 15086
imp 15087 89
imp 15088 4386
imp 4010 15089
imp 108 4182
imp 5260 15091
all 15092
spec 125 6 3123
spec 15093 527 15094
spec 15090 844 15095
mp 1515 15096 3123
spec 102 527 3123
mp 15084 15097 15098
mp 2259 15080 15099
mp 818 15100 3123
intro 15101
intro 15102
gen 15103
gen 15104
mp 15018 3123 15105
mp 14914 15106 3123
intro 15107
mp 15020 15025 15108
intro 15109
mp 15023 15024 15110
intro 15111
mp 14984 14985 15112
intro 15113
mp 14695 3123 15114
* 1786 17
s 15116
= 992 15117
imp 15118 89
all 15119
imp 15120 89
* 1 15117
+ 15122 990
= 112 15123
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
imp 15121 15128
imp 15129 89
= 577 15117
imp 15131 89
all 15132
imp 15133 89
+ 15122 127
= 112 15135
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
imp 15134 15140
imp 15141 89
* 11098 112
s 15143
= 1072 15144
imp 15145 89
all 15146
imp 15147 89
* 1 15144
+ 15149 379
= 127 15150
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
imp 15148 15155
imp 15156 89
= 7 15144
imp 15158 89
all 15159
imp 15160 89
+ 15149 5
= 127 15162
imp 15163 89
all 15164
imp 15165 89
imp 15166 89
imp 15161 15167
imp 15168 89
imp 15169 3100
imp 15157 15170
* 4606 127
s 15172
= 169 15173
imp 15174 89
all 15175
imp 15176 89
* 1 15173
+ 15178 17
= 379 15179
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
imp 15177 15184
imp 15185 89
= 7 15173
imp 15187 89
all 15188
imp 15189 89
+ 15178 5
= 379 15191
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
imp 15190 15196
imp 15197 89
imp 15198 104
imp 15186 15199
all 15200
= 169 399
imp 15202 89
all 15203
imp 15204 89
+ 15034 17
= 527 15206
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
imp 15205 15211
imp 15212 89
imp 15042 104
imp 15213 15214
all 15215
all 15216
= 534 477
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
imp 475 15222
imp 15223 89
= 534 632
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
imp 631 15229
imp 15230 89
imp 15231 104
imp 15224 15232
all 15233
all 15234
all 15235
spec 645 17 3123
spec 15236 5 15237
spec 15217 576 15238
spec 15201 112 15239
spec 15171 3323 15240
mp 15142 15241 3123
= 1072 578
imp 15243 89
all 15244
imp 15245 89
= 3050 844
imp 15247 89
all 15248
imp 15249 89
= 7 14371
imp 15251 89
all 15252
imp 15253 89
* 1 14371
+ 15255 5
= 127 15256
imp 15257 89
all 15258
imp 15259 89
imp 15260 89
imp 15254 15261
imp 15262 89
= 923 15144
imp 15264 89
all 15265
imp 15266 89
+ 15149 921
= 127 15268
imp 15269 89
all 15270
imp 15271 89
imp 15272 89
imp 15267 15273
imp 15274 89
imp 15263 15275
imp 15250 15276
imp 2259 15015
all 15278
spec 15279 127 3123
spec 15277 1 15280
spec 92 576 3123
mp 15246 15281 15282
mp 14914 15283 3123
mp 15130 15242 15284
mp 14893 15115 15285
intro 15286
mp 14896 14938 15287
intro 15288
mp 14937 3123 15289
intro 15290
gen 15291
mp 14916 14930 15292
intro 15293
dne 15294
intro 15295
mp 1499 3123 3123
intro 15297
intro 15298
mp 2186 3123 15299
intro 15300
dne 15301
mp 1499 15296 15302
intro 15303
mp 953 3123 3123
intro 15305
intro 15306
mp 2186 3123 15307
intro 15308
dne 15309
mp 953 15304 15310
intro 15311
mp 2187 3123 3123
intro 15313
intro 15314
mp 2189 3123 15315
intro 15316
dne 15317
mp 2187 15312 15318
intro 15319
mp 748 3123 3123
intro 15321
intro 15322
mp 2189 3123 15323
intro 15324
dne 15325
mp 748 15320 15326
intro 15327
mp 2190 15328 3123
mp 14899 3123 15329
intro 15330
gen 15331
mp 2192 3123 15332
intro 15333
dne 15334
mp 14892 3123 15335
intro 15336
gen 15337
mp 2195 3123 15338
intro 15339
dne 15340
intro 15341
gen 15342
gen 15343
gen 15344
mp 2238 14891 15345
intro 15346
+ 15043 1
= 15348 17
imp 15349 89
all 15350
imp 15351 89
imp 15352 191
= 25 298
imp 15354 89
all 15355
imp 15356 89
= 1203 844
= 1072 2066
imp 15359 89
all 15360
imp 15361 89
+ 2071 379
= 17 15363
imp 15364 89
all 15365
imp 15366 89
imp 15367 89
imp 15362 15368
imp 15369 89
imp 15370 89
imp 2063 15371
imp 15372 89
imp 15373 89
imp 748 15374
imp 15375 89
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 15382 1878
imp 15383 89
imp 15384 89
imp 15358 15385
imp 15386 89
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
imp 15357 15399
imp 15400 89
imp 15353 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
all 15406
imp 2184 15407
all 15408
imp 240 191
= 25 0
imp 15411 89
all 15412
imp 15413 89
= 1203 0
imp 775 4739
imp 15416 89
imp 15417 89
imp 748 15418
imp 15419 89
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
all 15424
imp 15425 89
imp 15426 1878
imp 15427 89
imp 15428 89
imp 15415 15429
imp 15430 89
imp 15431 89
all 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
imp 15414 15443
imp 15444 89
imp 15410 15445
imp 15446 89
imp 15447 89
all 15448
imp 15449 89
all 15450
ind 2184
imp 244 1060
imp 216 89
all 15454
imp 15455 89
= 1062 0
imp 15426 1178
imp 15458 89
imp 15459 89
imp 15457 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
imp 15456 15474
imp 15475 89
imp 15453 15476
imp 15477 89
spec 15448 0 3123
imp 244 15478
spec 1201 0 3123
spec 15480 1 15481
spec 3796 1 3797
mp 97 15483 3893
subst 191 0 1 3123 3802
mp 191 3123 15485
intro 15486
mp 3144 15484 15487
mp 244 15482 15488
mp 15478 15479 15489
intro 15490
mp 15450 3123 15491
intro 15492
imp 244 1401
imp 15426 2023
imp 15495 89
imp 15496 89
imp 15457 15497
imp 15498 89
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
all 15503
imp 15504 89
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
all 15509
imp 15510 89
imp 15456 15511
imp 15512 89
imp 15494 15513
imp 15514 89
spec 15448 51 3123
subst 4135 1 0 3123 4144
spec 1482 0 3123
subst 15515 0 1 15517 15518
mp 15515 15516 15519
intro 15520
mp 15450 3123 15521
intro 15522
mp 192 15493 15523
intro 15524
dne 15525
gen 15526
mp 15451 15452 15527
spec 198 1 3123
mp 192 15529 3123
= 2116 112
imp 15531 89
all 15532
imp 15533 89
imp 15534 191
= 113 576
imp 15536 89
all 15537
imp 15538 89
= 1914 1108
imp 2150 1991
imp 15541 89
imp 15542 89
imp 15540 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
imp 15554 89
all 15555
imp 15556 89
imp 15539 15557
imp 15558 89
imp 15535 15559
imp 15560 89
imp 15561 89
all 15562
imp 15563 89
imp 10376 89
all 15565
imp 15566 89
spec 15567 1 3123
= 1787 127
imp 15569 89
all 15570
imp 15571 89
imp 15572 191
= 128 578
imp 15574 89
all 15575
imp 15576 89
= 1610 1073
imp 1828 6815
imp 15579 89
imp 15580 89
imp 15578 15581
imp 15582 89
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
all 15590
imp 15591 89
imp 15592 89
all 15593
imp 15594 89
imp 15577 15595
imp 15596 89
imp 15573 15597
imp 15598 89
imp 15599 89
all 15600
imp 15601 89
= 1072 298
imp 15603 89
all 15604
imp 15605 89
imp 15606 191
= 2055 705
imp 1646 2094
imp 15609 89
imp 15610 89
imp 15608 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
all 15623
imp 15624 89
imp 2929 15625
imp 15626 89
imp 15607 15627
imp 15628 89
imp 15629 89
all 15630
imp 6927 89
all 15632
imp 15633 89
spec 15634 6 3123
= 11099 379
imp 15636 89
all 15637
imp 15638 89
imp 15639 191
= 2359 844
imp 15641 89
all 15642
imp 15643 89
= 2364 1213
imp 11145 8632
imp 15646 89
imp 15647 89
imp 15645 15648
imp 15649 89
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
all 15654
imp 15655 89
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
all 15660
imp 15661 89
imp 15644 15662
imp 15663 89
imp 15640 15664
imp 15665 89
imp 15666 89
all 15667
imp 15668 89
imp 15572 216
imp 1681 1835
imp 15671 89
imp 15672 89
imp 1828 15673
imp 15674 89
imp 15675 89
imp 15578 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
all 15688
imp 15689 89
imp 15577 15690
imp 15691 89
imp 15670 15692
imp 15693 89
spec 15667 8 3123
= 11099 5
imp 15696 89
all 15697
imp 15698 89
= 18 0
imp 15699 15700
= 8 844
imp 15702 89
all 15703
imp 15704 89
= 1062 1213
* 59 2606
= 15707 17
imp 15708 89
imp 1169 15709
imp 15710 89
imp 15711 89
imp 1135 15712
imp 15713 89
imp 15714 89
imp 11145 15715
imp 15716 89
imp 15717 89
imp 15706 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
imp 15723 89
all 15724
imp 15725 89
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
all 15730
imp 15731 89
imp 15705 15732
imp 15733 89
imp 15701 15734
imp 15735 89
subst 3841 112 168 3123 3843
= 1072 112
imp 15738 89
all 15739
imp 15740 89
imp 15741 1604
= 1914 705
imp 1646 1966
imp 15744 89
imp 15745 89
imp 15743 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
all 15752
imp 15753 89
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
imp 4221 15760
imp 15761 89
imp 15742 15762
imp 15763 89
= 3050 127
imp 15765 89
all 15766
imp 15767 89
imp 15768 2471
= 128 527
imp 15770 89
all 15771
imp 15772 89
= 1610 794
imp 6906 11025
imp 15775 89
imp 15776 89
imp 15774 15777
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
all 15789
imp 15790 89
imp 15773 15791
imp 15792 89
imp 15769 15793
imp 15794 89
= 3050 576
imp 15796 89
all 15797
imp 15798 89
imp 15799 191
= 577 527
imp 15801 89
all 15802
imp 15803 89
= 1721 794
imp 6906 1764
imp 15806 89
imp 15807 89
imp 15805 15808
imp 15809 89
imp 15810 89
all 15811
imp 15812 89
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
all 15817
imp 15818 89
imp 15819 89
all 15820
imp 15821 89
imp 15804 15822
imp 15823 89
imp 15800 15824
imp 15825 89
= 11099 576
imp 15827 89
all 15828
imp 15829 89
imp 15830 15411
= 577 844
imp 15832 89
all 15833
imp 15834 89
= 1721 1213
+ 527 127
* 59 15837
= 15838 17
imp 15839 89
imp 1169 15840
imp 15841 89
imp 15842 89
imp 1757 15843
imp 15844 89
imp 15845 89
imp 11145 15846
imp 15847 89
imp 15848 89
imp 15836 15849
imp 15850 89
imp 15851 89
all 15852
imp 15853 89
imp 15854 89
all 15855
imp 15856 89
imp 15857 89
all 15858
imp 15859 89
imp 15860 89
all 15861
imp 15862 89
imp 15835 15863
imp 15864 89
imp 15831 15865
imp 15866 89
imp 15826 15867
imp 15795 15868
= 1267 379
imp 15870 89
all 15871
imp 15872 89
imp 15873 1604
= 2359 534
imp 15875 89
all 15876
imp 15877 89
= 2364 1064
imp 1317 11076
imp 15880 89
imp 15881 89
imp 15879 15882
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
all 15894
imp 15895 89
imp 15878 15896
imp 15897 89
imp 15874 15898
imp 15899 89
= 1267 578
imp 15901 89
all 15902
imp 15903 89
imp 15904 191
= 1072 534
imp 15906 89
all 15907
imp 15908 89
= 11109 1064
imp 1317 11172
imp 15911 89
imp 15912 89
imp 15910 15913
imp 15914 89
imp 15915 89
all 15916
imp 15917 89
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
imp 15924 89
all 15925
imp 15926 89
imp 15909 15927
imp 15928 89
imp 15905 15929
imp 15930 89
= 11221 578
imp 15932 89
all 15933
imp 15934 89
imp 15935 216
= 1072 1108
imp 15937 89
all 15938
imp 15939 89
= 11109 1654
imp 11169 1835
imp 15942 89
imp 15943 89
imp 11265 15944
imp 15945 89
imp 15946 89
imp 15941 15947
imp 15948 89
imp 15949 89
all 15950
imp 15951 89
imp 15952 89
all 15953
imp 15954 89
imp 15955 89
all 15956
imp 15957 89
imp 15958 89
all 15959
imp 15960 89
imp 15940 15961
imp 15962 89
imp 15936 15963
imp 15964 89
imp 15931 15965
imp 15900 15966
all 15967
= 3022 112
imp 15969 89
all 15970
imp 15971 89
imp 15972 1604
= 113 705
imp 15974 89
all 15975
imp 15976 89
= 1914 1205
imp 13549 1966
imp 15979 89
imp 15980 89
imp 15978 15981
imp 15982 89
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
all 15987
imp 15988 89
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
all 15993
imp 15994 89
imp 15977 15995
imp 15996 89
imp 15973 15997
imp 15998 89
= 3022 298
imp 16000 89
all 16001
imp 16002 89
imp 16003 191
= 2055 1205
imp 13549 2094
imp 16006 89
imp 16007 89
imp 16005 16008
imp 16009 89
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
all 16014
imp 16015 89
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
all 16020
imp 16021 89
imp 4010 16022
imp 16023 89
imp 16004 16024
imp 16025 89
s 1073
+ 16027 1
= 16028 298
imp 16029 89
all 16030
imp 16031 89
imp 16032 216
= 2055 1619
imp 12700 2153
imp 16035 89
imp 16036 89
imp 16034 16037
imp 16038 89
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
all 16046
imp 16047 89
imp 16048 89
all 16049
imp 16050 89
imp 15029 16051
imp 16052 89
imp 16033 16053
imp 16054 89
imp 16026 16055
imp 15999 16056
all 16057
all 16058
spec 2179 127 3123
spec 16059 17 16060
spec 15968 5 16061
spec 15869 1 16062
mp 15764 16063 3123
mp 15629 16064 3123
subst 15736 168 112 15737 16065
mp 15694 15695 16066
intro 16067
mp 15669 3123 16068
intro 16069
gen 16070
mp 15631 15635 16071
intro 16072
dne 16073
mp 15602 3123 16074
intro 16075
gen 16076
mp 5289 15568 16077
intro 16078
dne 16079
mp 15564 3123 16080
intro 16081
gen 16082
mp 196 15530 16083
intro 16084
dne 16085
mp 15406 3123 16086
intro 16087
+ 756 1
= 16089 5
imp 16090 89
all 16091
imp 16092 89
imp 16093 1401
= 8 168
imp 16095 89
all 16096
imp 16097 89
= 1062 578
= 169 1654
imp 16100 89
all 16101
imp 16102 89
imp 16103 772
all 16104
all 16105
* 16027 5
s 16107
= 1072 16108
imp 16109 89
all 16110
imp 16111 89
* 1 16108
+ 16113 379
= 17 16114
imp 16115 89
all 16116
imp 16117 89
imp 16118 89
imp 16112 16119
imp 16120 89
imp 16121 89
imp 16106 16122
imp 16123 89
imp 16124 89
imp 748 16125
imp 16126 89
imp 16127 89
all 16128
imp 16129 89
imp 16130 89
all 16131
imp 16132 89
imp 16133 2023
imp 16134 89
imp 16135 89
imp 16099 16136
imp 16137 89
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
all 16142
imp 16143 89
imp 16144 89
all 16145
imp 16146 89
imp 16147 89
all 16148
imp 16149 89
imp 16098 16150
imp 16151 89
imp 16094 16152
imp 16153 89
spec 15404 51 3123
= 15348 5
imp 16156 89
all 16157
imp 16158 89
imp 16159 1401
= 8 298
imp 16161 89
all 16162
imp 16163 89
= 1062 844
imp 15382 2023
imp 16166 89
imp 16167 89
imp 16165 16168
imp 16169 89
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
all 16177
imp 16178 89
imp 16179 89
all 16180
imp 16181 89
imp 16164 16182
imp 16183 89
imp 16160 16184
imp 16185 89
spec 1482 6 3123
subst 16186 0 1 15517 16187
mp 16154 16155 16188
intro 16189
mp 15406 3123 16190
intro 16191
mp 192 16088 16192
intro 16193
dne 16194
gen 16195
intro 16196
gen 16197
mp 15409 15528 16198
mp 2185 15347 16199
intro 16200
imp 3963 89
= 17 112
imp 16203 89
imp 4001 4182
imp 650 16205
spec 210 17 3123
spec 16206 112 16207
mp 1913 16208 11621
subst 3904 17 112 3123 3906
mp 3963 3123 16210
intro 16211
mp 16204 16209 16212
imp 1791 15700
imp 1757 15712
imp 16215 89
imp 16216 89
imp 1828 16217
imp 16218 89
imp 16219 89
imp 1793 16220
imp 16221 89
imp 16222 89
all 16223
imp 16224 89
imp 16225 89
all 16226
imp 16227 89
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
all 16232
imp 16233 89
imp 582 16234
imp 16235 89
imp 16214 16236
imp 16237 89
imp 1715 1604
imp 1757 1687
imp 16240 89
imp 16241 89
imp 1646 16242
imp 16243 89
imp 16244 89
imp 1722 16245
imp 16246 89
imp 16247 89
all 16248
imp 16249 89
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
all 16254
imp 16255 89
imp 16256 89
all 16257
imp 16258 89
imp 1720 16259
imp 16260 89
imp 16239 16261
imp 16262 89
+ 576 5
= 16264 379
imp 8623 2357
imp 6906 2436
imp 16267 89
imp 16268 89
imp 8629 16269
imp 16270 89
imp 16271 89
all 16272
imp 16273 89
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
all 16278
imp 16279 89
imp 16280 89
all 16281
imp 16282 89
imp 8628 16283
imp 16284 89
imp 16266 16285
imp 16286 89
= 3050 578
imp 16288 89
all 16289
imp 16290 89
imp 16291 191
= 1072 527
imp 16293 89
all 16294
imp 16295 89
= 11109 794
imp 6906 11172
imp 16298 89
imp 16299 89
imp 16297 16300
imp 16301 89
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
all 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16296 16314
imp 16315 89
imp 16292 16316
imp 16317 89
= 113 0
imp 11103 16319
* 59 13030
= 16321 17
imp 16322 89
imp 1169 16323
imp 16324 89
imp 16325 89
imp 11169 16326
imp 16327 89
imp 16328 89
imp 11145 16329
imp 16330 89
imp 16331 89
imp 11110 16332
imp 16333 89
imp 16334 89
all 16335
imp 16336 89
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
all 16341
imp 16342 89
imp 16343 89
all 16344
imp 16345 89
imp 11108 16346
imp 16347 89
imp 16320 16348
imp 16349 89
imp 16318 16350
imp 16287 16351
imp 16265 16352
+ 578 17
= 16354 527
imp 1271 1604
imp 1354 1687
imp 16357 89
imp 16358 89
imp 1317 16359
imp 16360 89
imp 16361 89
imp 1280 16362
imp 16363 89
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
all 16368
imp 16369 89
imp 16370 89
all 16371
imp 16372 89
imp 16373 89
all 16374
imp 16375 89
imp 1278 16376
imp 16377 89
imp 16356 16378
imp 16379 89
= 1267 844
imp 16381 89
all 16382
imp 16383 89
imp 16384 191
= 3050 534
imp 16386 89
all 16387
imp 16388 89
+ 1213 112
= 16390 1064
imp 12566 1761
imp 16392 89
imp 16393 89
imp 1317 16394
imp 16395 89
imp 16396 89
imp 16391 16397
imp 16398 89
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
all 16409
imp 16410 89
imp 16389 16411
imp 16412 89
imp 16385 16413
imp 16414 89
= 11221 844
imp 16416 89
all 16417
imp 16418 89
imp 16419 216
= 3050 1108
imp 16421 89
all 16422
imp 16423 89
= 16390 1654
imp 12566 1835
imp 16426 89
imp 16427 89
imp 11265 16428
imp 16429 89
imp 16430 89
imp 16425 16431
imp 16432 89
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
all 16437
imp 16438 89
imp 16439 89
all 16440
imp 16441 89
imp 16442 89
all 16443
imp 16444 89
imp 16424 16445
imp 16446 89
imp 16420 16447
imp 16448 89
imp 16415 16449
imp 16380 16450
imp 16355 16451
all 16452
+ 844 17
= 16454 534
= 3022 534
imp 16456 89
all 16457
imp 16458 89
imp 16459 1604
= 2773 705
imp 16461 89
all 16462
imp 16463 89
= 9373 1205
imp 9434 1687
imp 16466 89
imp 16467 89
imp 13549 16468
imp 16469 89
imp 16470 89
imp 16465 16471
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
all 16483
imp 16484 89
imp 16464 16485
imp 16486 89
imp 16460 16487
imp 16488 89
= 3022 1108
imp 16490 89
all 16491
imp 16492 89
imp 16493 191
= 1267 705
imp 16495 89
all 16496
imp 16497 89
+ 1654 112
= 16499 1205
imp 12724 1761
imp 16501 89
imp 16502 89
imp 13549 16503
imp 16504 89
imp 16505 89
imp 16500 16506
imp 16507 89
imp 16508 89
all 16509
imp 16510 89
imp 16511 89
all 16512
imp 16513 89
imp 16514 89
all 16515
imp 16516 89
imp 16517 89
all 16518
imp 16519 89
imp 16498 16520
imp 16521 89
imp 16494 16522
imp 16523 89
= 16028 1108
imp 16525 89
all 16526
imp 16527 89
imp 16528 216
= 1267 1073
imp 16530 89
all 16531
imp 16532 89
= 16499 1619
imp 12724 1835
imp 16535 89
imp 16536 89
imp 12700 16537
imp 16538 89
imp 16539 89
imp 16534 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
imp 16545 89
all 16546
imp 16547 89
imp 16548 89
all 16549
imp 16550 89
imp 16551 89
all 16552
imp 16553 89
imp 16533 16554
imp 16555 89
imp 16529 16556
imp 16557 89
imp 16524 16558
imp 16489 16559
imp 16455 16560
all 16561
all 16562
= 1598 705
= 5937 127
imp 16565 89
all 16566
imp 16567 89
imp 16568 1604
= 128 794
imp 16570 89
all 16571
imp 16572 89
= 1610 1326
imp 13277 1690
imp 16575 89
imp 16576 89
imp 16574 16577
imp 16578 89
imp 16579 89
all 16580
imp 16581 89
imp 16582 89
all 16583
imp 16584 89
imp 16585 89
all 16586
imp 16587 89
imp 16588 89
all 16589
imp 16590 89
imp 16573 16591
imp 16592 89
imp 16569 16593
imp 16594 89
= 5937 576
imp 16596 89
all 16597
imp 16598 89
imp 16599 191
= 577 794
imp 16601 89
all 16602
imp 16603 89
= 1721 1326
imp 13277 1764
imp 16606 89
imp 16607 89
imp 16605 16608
imp 16609 89
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
all 16617
imp 16618 89
imp 16619 89
all 16620
imp 16621 89
imp 16604 16622
imp 16623 89
imp 16600 16624
imp 16625 89
= 12215 576
imp 16627 89
all 16628
imp 16629 89
imp 16630 216
= 577 1213
imp 16632 89
all 16633
imp 16634 89
= 1721 1327
imp 12250 1838
imp 16637 89
imp 16638 89
imp 16636 16639
imp 16640 89
imp 16641 89
all 16642
imp 16643 89
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
all 16648
imp 16649 89
imp 16650 89
all 16651
imp 16652 89
imp 16635 16653
imp 16654 89
imp 16631 16655
imp 16656 89
imp 16626 16657
imp 16595 16658
imp 16564 16659
all 16660
all 16661
all 16662
spec 1866 127 3123
spec 16663 112 16664
spec 16563 1 16665
spec 16453 17 16666
spec 16353 5 16667
mp 2051 16668 3123
mp 11046 16669 3123
mp 16263 16670 3123
mp 16238 3123 16671
intro 16672
gen 16673
mp 2053 16213 16674
intro 16675
dne 16676
mp 2174 3123 16677
intro 16678
= 1 18
= 13 51
= 680 112
imp 16682 89
all 16683
imp 16684 89
imp 16685 1401
= 113 112
imp 16687 89
all 16688
imp 16689 89
= 1914 527
imp 1963 1458
imp 16692 89
imp 16693 89
imp 1240 16694
imp 16695 89
imp 16696 89
imp 16691 16697
imp 16698 89
imp 16699 89
all 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
all 16706
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
imp 16690 16711
imp 16712 89
imp 16686 16713
imp 16714 89
imp 16685 1604
imp 1240 1966
imp 16717 89
imp 16718 89
imp 16691 16719
imp 16720 89
imp 16721 89
all 16722
imp 16723 89
imp 16724 89
all 16725
imp 16726 89
imp 16727 89
all 16728
imp 16729 89
imp 16730 89
all 16731
imp 16732 89
imp 16690 16733
imp 16734 89
imp 16716 16735
imp 16736 89
= 577 127
imp 16738 89
all 16739
imp 16740 89
imp 16741 2471
= 128 127
imp 16743 89
all 16744
imp 16745 89
= 1610 534
imp 1939 11025
imp 16748 89
imp 16749 89
imp 16747 16750
imp 16751 89
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
imp 16746 16764
imp 16765 89
imp 16742 16766
imp 16767 89
imp 16741 191
imp 1939 6815
imp 16770 89
imp 16771 89
imp 16747 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
all 16781
imp 16782 89
imp 16783 89
all 16784
imp 16785 89
imp 16746 16786
imp 16787 89
imp 16769 16788
imp 16789 89
imp 16790 2947
imp 16768 16791
= 1072 379
imp 16793 89
all 16794
imp 16795 89
imp 16796 1604
= 2359 379
imp 16798 89
all 16799
imp 16800 89
= 2364 705
imp 1646 11076
imp 16803 89
imp 16804 89
imp 16802 16805
imp 16806 89
imp 16807 89
all 16808
imp 16809 89
imp 16810 89
all 16811
imp 16812 89
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 16801 16819
imp 16820 89
imp 16797 16821
imp 16822 89
imp 16796 191
imp 1646 8632
imp 16825 89
imp 16826 89
imp 16802 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
all 16836
imp 16837 89
imp 16838 89
all 16839
imp 16840 89
imp 16801 16841
imp 16842 89
imp 16824 16843
imp 16844 89
imp 16845 104
imp 16823 16846
all 16847
= 3050 112
imp 16849 89
all 16850
imp 16851 89
imp 16852 1604
= 113 527
imp 16854 89
all 16855
imp 16856 89
= 1914 794
imp 6906 1966
imp 16859 89
imp 16860 89
imp 16858 16861
imp 16862 89
imp 16863 89
all 16864
imp 16865 89
imp 16866 89
all 16867
imp 16868 89
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 16857 16875
imp 16876 89
imp 16853 16877
imp 16878 89
imp 16852 191
imp 6906 1991
imp 16881 89
imp 16882 89
imp 16858 16883
imp 16884 89
imp 16885 89
all 16886
imp 16887 89
imp 16888 89
all 16889
imp 16890 89
imp 16891 89
all 16892
imp 16893 89
imp 16894 89
all 16895
imp 16896 89
imp 16857 16897
imp 16898 89
imp 16880 16899
imp 16900 89
imp 16901 104
imp 16879 16902
all 16903
all 16904
spec 2017 17 3123
spec 16905 17 16906
spec 16848 5 16907
spec 16792 51 16908
imp 2963 2471
= 1610 127
imp 1428 11025
imp 16912 89
imp 16913 89
imp 16911 16914
imp 16915 89
imp 16916 89
all 16917
imp 16918 89
imp 16919 89
all 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
all 16926
imp 16927 89
imp 650 16928
imp 16929 89
imp 16910 16930
imp 16931 89
subst 16932 112 17 3123 3123
mp 16737 16909 16933
spec 2044 17 3123
mp 16715 16934 16935
subst 4548 5 51 16936 4556
= 231 51
imp 1785 191
imp 1715 16939
spec 14154 168 14155
spec 16940 1 16941
= 7 576
imp 16943 89
all 16944
imp 16945 89
subst 3841 112 17 3123 3843
spec 92 168 3123
subst 16946 17 112 16947 16948
mp 2049 16942 16949
mp 2115 16950 3123
subst 4135 1 0 16951 4144
add0 51
law 16953
subst 16938 0 1 16952 16954
subst 16681 51 5 16937 16955
refl 8
law 16957
subst 16680 8 51 16956 16958
imp 16946 1401
= 1721 127
imp 1757 1458
imp 16962 89
imp 16963 89
imp 1428 16964
imp 16965 89
imp 16966 89
imp 16961 16967
imp 16968 89
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
all 16973
imp 16974 89
imp 16975 89
all 16976
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
imp 4182 16981
imp 16982 89
imp 16960 16983
imp 16984 89
= 298 193
subst 16986 17 112 16947 11364
spec 2044 168 3123
subst 16985 168 298 16987 16988
subst 11068 51 8 16959 16989
mp 2174 3123 16990
intro 16991
mp 16202 16679 16992
intro 16993
dne 16994
mp 2174 3123 16995
intro 16996
= 13 0
= 2 0
= 113 298
imp 17000 89
all 17001
imp 17002 89
imp 650 4414
imp 1603 17004
= 3050 5
imp 17006 89
all 17007
imp 17008 89
imp 108 17009
imp 6876 17010
all 17011
spec 125 298 3123
spec 17012 17 17013
spec 17005 168 17014
mp 1908 17015 3123
spec 102 17 3123
mp 17003 17016 17017
mp 2049 16942 17018
mp 2115 17019 3123
subst 4135 1 0 17020 4144
add0 0
law 17022
subst 16999 0 1 17021 17023
subst 16998 0 5 14160 17024
subst 16680 8 0 17025 16958
imp 11300 1060
imp 1828 1178
imp 17028 89
imp 17029 89
imp 11306 17030
imp 17031 89
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
all 17042
imp 17043 89
imp 11305 17044
imp 17045 89
imp 17027 17046
imp 17047 89
imp 11300 17048
spec 1201 298 3123
spec 17049 168 17050
mp 2120 17051 14209
subst 11068 0 8 17026 17052
mp 2174 3123 17053
intro 17054
mp 11612 16997 17055
intro 17056
dne 17057
intro 17058
intro 17059
gen 17060
gen 17061
gen 17062
gen 17063
mp 2180 16201 17064
intro 17065
spec 888 1 3123
= 169 17
imp 17068 89
all 17069
imp 17070 89
imp 17071 1401
= 25 17
imp 17073 89
all 17074
imp 17075 89
= 1203 379
imp 1264 1458
imp 17078 89
imp 17079 89
imp 1100 17080
imp 17081 89
imp 17082 89
imp 17077 17083
imp 17084 89
imp 17085 89
all 17086
imp 17087 89
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
all 17092
imp 17093 89
imp 17094 89
all 17095
imp 17096 89
imp 17076 17097
imp 17098 89
imp 17072 17099
imp 17100 89
* 52 51
= 17102 1
+ 5 0
= 17104 5
= 11347 17
= 1453 5
imp 17107 16715
imp 1047 17108
imp 1580 17109
imp 1580 17110
imp 17106 17111
= 10902 112
= 1072 1144
imp 17114 89
all 17115
imp 17116 89
+ 1149 379
= 17 17118
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
imp 17117 17123
imp 17124 89
imp 17125 89
imp 1142 17126
imp 17127 89
imp 17128 89
imp 748 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
= 577 1144
imp 17138 89
all 17139
imp 17140 89
+ 1149 127
= 17 17142
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
imp 17141 17147
imp 17148 89
imp 17149 89
imp 1142 17150
imp 17151 89
imp 17152 89
imp 748 17153
imp 17154 89
imp 17155 89
all 17156
imp 17157 89
imp 17158 89
all 17159
imp 17160 89
imp 16741 1401
imp 1681 1458
imp 17163 89
imp 17164 89
imp 1939 17165
imp 17166 89
imp 17167 89
imp 16747 17168
imp 17169 89
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
all 17177
imp 17178 89
imp 17179 89
all 17180
imp 17181 89
imp 16746 17182
imp 17183 89
imp 17162 17184
imp 17185 89
imp 1454 17186
imp 1047 17187
imp 17161 17188
imp 17137 17189
imp 17113 17190
all 17191
= 10904 127
imp 16796 1401
imp 2427 1458
imp 17195 89
imp 17196 89
imp 1646 17197
imp 17198 89
imp 17199 89
imp 16802 17200
imp 17201 89
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
all 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 16801 17214
imp 17215 89
imp 17194 17216
imp 17217 89
imp 1454 17218
imp 1047 17219
imp 1135 17220
imp 1428 17221
imp 17193 17222
all 17223
all 17224
= 3050 527
imp 17226 89
all 17227
imp 17228 89
imp 17229 1401
= 1274 527
imp 17231 89
all 17232
imp 17233 89
= 1279 794
imp 1354 1458
imp 17236 89
imp 17237 89
imp 6906 17238
imp 17239 89
imp 17240 89
imp 17235 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
all 17250
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
imp 17234 17255
imp 17256 89
imp 17230 17257
imp 17258 89
imp 1454 17259
imp 1169 17260
imp 1264 17261
imp 1100 17262
imp 17077 17263
all 17264
all 17265
all 17266
= 1267 534
imp 17268 89
all 17269
imp 17270 89
imp 17271 1272
= 2773 534
imp 17273 89
all 17274
imp 17275 89
= 9373 1064
imp 9434 1360
imp 17278 89
imp 17279 89
imp 1317 17280
imp 17281 89
imp 17282 89
imp 17277 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
imp 17294 89
all 17295
imp 17296 89
imp 17276 17297
imp 17298 89
imp 17272 17299
imp 17300 89
imp 1266 17301
imp 1169 17302
imp 1963 17303
imp 1240 17304
imp 16691 17305
all 17306
all 17307
all 17308
all 17309
= 3022 527
imp 17311 89
all 17312
imp 17313 89
imp 17314 1272
= 1274 705
imp 17316 89
all 17317
imp 17318 89
= 1279 1205
imp 13549 1363
imp 17321 89
imp 17322 89
imp 17320 17323
imp 17324 89
imp 17325 89
all 17326
imp 17327 89
imp 17328 89
all 17329
imp 17330 89
imp 17331 89
all 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 17319 17337
imp 17338 89
imp 17315 17339
imp 17340 89
imp 1266 17341
imp 1169 17342
imp 1264 17343
imp 1939 17344
imp 5266 17345
all 17346
all 17347
all 17348
all 17349
all 17350
spec 1395 5 3123
spec 17351 5 17352
spec 17310 51 17353
spec 17267 0 17354
spec 17225 1 17355
spec 17192 1 17356
spec 17112 51 17357
add0 5
law 17359
mp 17105 17358 17360
mp 843 17361 3123
mp 843 17362 3123
mp 787 17363 3123
* 5 51
* 17365 51
= 17366 1
spec 53 1 3123
= 17366 52
refl 17102
law 17370
subst 17369 52 1 17368 17371
subst 17367 52 1 17368 17372
mp 17103 17364 17373
mp 17101 3123 17374
intro 17375
gen 17376
mp 887 17067 17377
intro 17378
dne 17379
gen 17380
mp 2045 17066 17381
intro 17382
= 379 127
= 527 379
= 3298 3296
= 3302 3298
= 534 527
imp 17387 17388
* 705 193
= 17390 221
= 705 5
imp 17391 17392
all 17393
spec 229 527 3123
spec 17394 379 17395
spec 17389 1 17396
= 7801 3310
* 534 363
= 17399 1
* 379 69
* 69 379
* 363 527
= 17403 1
* 527 363
= 1 17405
= 17405 1
= 17405 3310
refl 17401
law 17409
subst 17408 69 9232 9993 17410
subst 17407 11773 11761 11901 17411
subst 17406 17401 11761 17412 17410
= 17403 3509
refl 17402
law 17415
subst 17414 69 9232 9993 17416
subst 17404 11993 11761 12036 17417
subst 17404 11761 17401 17413 17418
= 1 17403
imp 13247 3691
imp 9589 9440
imp 17422 89
imp 17423 89
imp 13277 17424
imp 17425 89
imp 17426 89
imp 13253 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
all 17433
imp 17434 89
imp 17435 89
all 17436
imp 17437 89
imp 17438 89
all 17439
imp 17440 89
imp 13252 17441
imp 17442 89
imp 17421 17443
imp 17444 89
imp 13302 8691
imp 9737 9595
imp 17447 89
imp 17448 89
imp 13332 17449
imp 17450 89
imp 17451 89
imp 13308 17452
imp 17453 89
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
all 17458
imp 17459 89
imp 17460 89
all 17461
imp 17462 89
imp 17463 89
all 17464
imp 17465 89
imp 13307 17466
imp 17467 89
imp 17446 17468
imp 17469 89
* 253 527
= 17471 127
imp 11647 17472
imp 13149 17473
imp 13378 17474
imp 13354 17475
imp 17470 17476
imp 13389 9669
imp 9848 9743
imp 17479 89
imp 17480 89
imp 13419 17481
imp 17482 89
imp 17483 89
imp 13395 17484
imp 17485 89
imp 17486 89
all 17487
imp 17488 89
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
all 17496
imp 17497 89
imp 13394 17498
imp 17499 89
imp 17478 17500
imp 17501 89
= 2428 379
imp 9355 17503
imp 1354 17504
imp 13469 17505
imp 13445 17506
imp 17502 17507
all 17508
imp 13480 10493
imp 7434 12650
imp 17511 89
imp 17512 89
imp 13499 17513
imp 17514 89
imp 17515 89
imp 13488 17516
imp 17517 89
imp 17518 89
all 17519
imp 17520 89
imp 17521 89
all 17522
imp 17523 89
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
all 17528
imp 17529 89
imp 13486 17530
imp 17531 89
imp 17510 17532
imp 17533 89
imp 9434 12725
imp 13549 17535
imp 13525 17536
imp 17534 17537
all 17538
all 17539
imp 13560 12737
imp 7547 12809
imp 17542 89
imp 17543 89
imp 13580 17544
imp 17545 89
imp 17546 89
imp 13569 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
imp 17558 89
all 17559
imp 17560 89
imp 13567 17561
imp 17562 89
imp 17541 17563
imp 17564 89
imp 9589 12834
imp 13277 17566
imp 13253 17567
imp 17565 17568
all 17569
all 17570
all 17571
spec 13684 379 13750
spec 17572 127 17573
spec 17540 112 17574
spec 17509 17 17575
spec 17477 5 17576
mp 17445 17577 3123
mp 13243 17578 3123
mp 13149 17579 3123
mp 1939 17580 3123
mp 1135 17581 3123
subst 17420 17402 112 17582 17416
subst 3100 17402 17401 17419 17583
subst 13885 112 17401 17584 13760
= 1 11749
subst 17586 11746 13765 13892 13890
= 17399 7801
* 527 69
refl 17589
law 17590
subst 17588 69 9232 9993 17591
subst 17400 13928 13765 14055 17592
subst 17400 13765 11746 17587 17593
subst 17400 11746 17401 17585 17594
subst 17398 69 193 3123 17595
mp 17386 17397 17596
mp 17385 3123 17597
intro 17598
gen 17599
mp 11665 11718 17600
intro 17601
dne 17602
mp 17384 3123 17603
intro 17604
gen 17605
mp 11658 11659 17606
intro 17607
dne 17608
mp 3983 3123 17609
intro 17610
gen 17611
mp 11649 11650 17612
intro 17613
dne 17614
mp 3963 3123 17615
intro 17616
gen 17617
mp 11649 11650 17618
intro 17619
dne 17620
mp 37 3123 17621
intro 17622
gen 17623
mp 1912 11621 17624
intro 17625
dne 17626
mp 104 3123 17627
intro 17628
spec 14151 1 14156
mp 1908 17630 3123
mp 2012 17631 3123
subst 4135 1 0 17632 4144
subst 2947 0 1 17633 14159
mp 104 3123 17634
intro 17635
mp 11612 17629 17636
intro 17637
dne 17638
intro 17639
intro 17640
gen 17641
gen 17642
gen 17643
gen 17644
mp 2018 17383 17645
intro 17646
mp 1875 3123 3123
intro 17648
intro 17649
mp 1898 3123 17650
intro 17651
dne 17652
mp 1874 17653 3123
intro 17654
intro 17655
gen 17656
gen 17657
gen 17658
mp 1904 17647 17659
intro 17660
imp 1511 244
all 17662
imp 1869 17663
all 17664
imp 1047 244
all 17666
ind 1869
mp 1047 4958 3123
subst 4135 1 51 17669 4144
spec 235 0 3123
subst 244 51 1 17670 17671
intro 17672
gen 17673
mp 17667 17668 17674
= 5 303
imp 17676 89
imp 1169 17677
imp 17678 89
imp 17679 89
all 17680
imp 17681 89
imp 2311 17682
spec 1555 5 3123
spec 17683 1 17684
mp 1511 17685 3123
subst 4548 5 1546 3123 4556
= 231 583
imp 17688 89
all 17689
imp 17690 89
imp 244 17691
imp 4178 17692
spec 251 168 3123
spec 17693 1 17694
spec 235 17 3123
mp 4174 17695 17696
imp 1169 244
spec 17698 1 3123
mp 1545 17699 3123
mp 244 17697 17700
subst 244 1546 5 17687 17701
intro 17702
mp 1547 3123 3123
intro 17704
intro 17705
mp 1549 3123 17706
intro 17707
dne 17708
mp 1547 17703 17709
intro 17710
mp 1545 3123 3123
intro 17712
intro 17713
mp 1549 3123 17714
intro 17715
dne 17716
mp 1545 17711 17717
intro 17718
mp 1550 17719 3123
mp 240 3123 17720
intro 17721
gen 17722
mp 1552 17686 17723
intro 17724
dne 17725
intro 17726
gen 17727
intro 17728
gen 17729
mp 17665 17675 17730
mp 1870 17661 17731
intro 17732
imp 11103 15700
imp 11169 15712
imp 17735 89
imp 17736 89
imp 11145 17737
imp 17738 89
imp 17739 89
imp 11110 17740
imp 17741 89
imp 17742 89
all 17743
imp 17744 89
imp 17745 89
all 17746
imp 17747 89
imp 17748 89
all 17749
imp 17750 89
imp 17751 89
all 17752
imp 17753 89
imp 11108 17754
imp 17755 89
imp 17734 17756
imp 17757 89
+ 112 17
= 17759 0
imp 16419 17760
* 59 9236
= 17762 17
imp 17763 89
imp 1169 17764
imp 17765 89
imp 17766 89
imp 12566 17767
imp 17768 89
imp 17769 89
imp 11265 17770
imp 17771 89
imp 17772 89
imp 16425 17773
imp 17774 89
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
all 17779
imp 17780 89
imp 17781 89
all 17782
imp 17783 89
imp 17784 89
all 17785
imp 17786 89
imp 16424 17787
imp 17788 89
imp 17761 17789
imp 17790 89
imp 16528 15457
* 59 2686
= 17793 17
imp 17794 89
imp 1169 17795
imp 17796 89
imp 17797 89
imp 12724 17798
imp 17799 89
imp 17800 89
imp 12700 17801
imp 17802 89
imp 17803 89
imp 16534 17804
imp 17805 89
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
all 17810
imp 17811 89
imp 17812 89
all 17813
imp 17814 89
imp 17815 89
all 17816
imp 17817 89
imp 16533 17818
imp 17819 89
imp 17792 17820
imp 17821 89
* 578 1
* 1143 17823
* 17824 1062
= 17825 11755
s 11752
+ 17827 1
= 17828 16108
imp 17829 89
all 17830
imp 17831 89
+ 16113 11752
= 17 17833
imp 17834 89
all 17835
imp 17836 89
imp 17837 89
imp 17832 17838
imp 17839 89
imp 17840 89
imp 16106 17841
imp 17842 89
imp 17843 89
imp 748 17844
imp 17845 89
imp 17846 89
all 17847
imp 17848 89
imp 17849 89
all 17850
imp 17851 89
s 11753
+ 17853 1
= 17854 2066
imp 17855 89
all 17856
imp 17857 89
+ 2071 11753
= 17 17859
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
imp 17858 17864
imp 17865 89
imp 17866 89
imp 2063 17867
imp 17868 89
imp 17869 89
imp 748 17870
imp 17871 89
imp 17872 89
all 17873
imp 17874 89
imp 17875 89
all 17876
imp 17877 89
+ 844 578
= 17879 1108
+ 1108 844
= 17881 1073
= 680 2066
imp 17883 89
all 17884
imp 17885 89
+ 2071 112
= 17 17887
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
imp 17886 17892
imp 17893 89
imp 17894 89
imp 2063 17895
imp 17896 89
imp 17897 89
imp 748 17898
imp 17899 89
imp 17900 89
all 17901
imp 17902 89
imp 17903 89
all 17904
imp 17905 89
* 11755 1
* 17907 1829
= 17908 11752
= 1829 0
imp 12219 17910
* 59 2618
= 17912 17
imp 17913 89
imp 1169 17914
imp 17915 89
imp 17916 89
imp 12284 17917
imp 17918 89
imp 17919 89
imp 12250 17920
imp 17921 89
imp 17922 89
imp 12226 17923
imp 17924 89
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
all 17932
imp 17933 89
imp 17934 89
all 17935
imp 17936 89
imp 12224 17937
imp 17938 89
imp 17911 17939
imp 17940 89
imp 17909 17941
imp 17906 17942
imp 12185 17943
imp 12212 17944
imp 17882 17945
+ 1073 1108
= 17947 1213
= 680 1732
imp 17949 89
all 17950
imp 17951 89
+ 1737 112
= 17 17953
imp 17954 89
all 17955
imp 17956 89
imp 17957 89
imp 17952 17958
imp 17959 89
imp 17960 89
imp 1729 17961
imp 17962 89
imp 17963 89
imp 748 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
= 15707 11753
= 2606 0
imp 12313 17974
* 59 2678
= 17976 17
imp 17977 89
imp 1169 17978
imp 17979 89
imp 17980 89
imp 12368 17981
imp 17982 89
imp 17983 89
imp 12344 17984
imp 17985 89
imp 17986 89
imp 12320 17987
imp 17988 89
imp 17989 89
all 17990
imp 17991 89
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
all 17996
imp 17997 89
imp 17998 89
all 17999
imp 18000 89
imp 12318 18001
imp 18002 89
imp 17975 18003
imp 18004 89
imp 17973 18005
imp 17972 18006
imp 11169 18007
imp 12421 18008
imp 17948 18009
all 18010
+ 1213 1073
= 18012 1654
= 680 1803
imp 18014 89
all 18015
imp 18016 89
+ 1808 112
= 17 18018
imp 18019 89
all 18020
imp 18021 89
imp 18022 89
imp 18017 18023
imp 18024 89
imp 18025 89
imp 1800 18026
imp 18027 89
imp 18028 89
imp 748 18029
imp 18030 89
imp 18031 89
all 18032
imp 18033 89
imp 18034 89
all 18035
imp 18036 89
= 9236 0
imp 12434 18038
* 59 9309
= 18040 17
imp 18041 89
imp 1169 18042
imp 18043 89
imp 18044 89
imp 12489 18045
imp 18046 89
imp 18047 89
imp 12465 18048
imp 18049 89
imp 18050 89
imp 12441 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
all 18057
imp 18058 89
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
all 18063
imp 18064 89
imp 12439 18065
imp 18066 89
imp 18039 18067
imp 18068 89
imp 17763 18069
imp 18037 18070
imp 12566 18071
imp 11265 18072
imp 18013 18073
all 18074
all 18075
= 2686 0
imp 12578 18077
* 59 2628
= 18079 17
imp 18080 89
imp 1169 18081
imp 18082 89
imp 18083 89
imp 12644 18084
imp 18085 89
imp 18086 89
imp 12620 18087
imp 18088 89
imp 18089 89
imp 12585 18090
imp 18091 89
imp 18092 89
all 18093
imp 18094 89
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
all 18102
imp 18103 89
imp 12583 18104
imp 18105 89
imp 18078 18106
imp 18107 89
imp 17794 18108
imp 1169 18109
imp 12724 18110
imp 12700 18111
imp 16534 18112
all 18113
all 18114
all 18115
imp 12736 1272
imp 12803 1360
imp 18118 89
imp 18119 89
imp 12779 18120
imp 18121 89
imp 18122 89
imp 12744 18123
imp 18124 89
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
all 18129
imp 18130 89
imp 18131 89
all 18132
imp 18133 89
imp 18134 89
all 18135
imp 18136 89
imp 12742 18137
imp 18138 89
imp 18117 18139
imp 18140 89
imp 1266 18141
imp 1169 18142
imp 12284 18143
imp 12250 18144
imp 12226 18145
all 18146
all 18147
all 18148
all 18149
= 1203 1290
= 12842 527
imp 18152 89
all 18153
imp 18154 89
imp 18155 1272
= 1274 7230
imp 18157 89
all 18158
imp 18159 89
= 1279 5566
imp 12888 1363
imp 18162 89
imp 18163 89
imp 18161 18164
imp 18165 89
imp 18166 89
all 18167
imp 18168 89
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
all 18176
imp 18177 89
imp 18160 18178
imp 18179 89
imp 18156 18180
imp 18181 89
imp 1266 18182
imp 1169 18183
imp 1264 18184
imp 12344 18185
imp 18151 18186
all 18187
all 18188
all 18189
all 18190
all 18191
spec 1395 1108 3123
spec 18192 844 18193
spec 18150 1062 18194
spec 18116 578 18195
spec 18076 11755 18196
spec 18011 1143 18197
spec 17946 17823 18198
= 17881 1
+ 844 379
s 18201
+ 1108 527
s 18203
= 18204 193
refl 18202
law 18206
subst 18205 18201 534 3123 18207
+ 51 9307
+ 51 18209
= 1 18204
= 18204 1
+ 18209 51
+ 51 9465
+ 18214 51
= 18215 1
+ 9307 51
+ 51 18217
+ 9465 51
+ 51 18219
= 18220 231
= 18219 1
+ 379 8688
+ 527 231
+ 51 1274
= 18224 18225
+ 534 8
+ 5 2773
= 18227 18228
all 18229
spec 34 379 3123
spec 18230 51 18231
spec 18226 527 18232
+ 379 10054
+ 527 10145
= 18235 1274
+ 1 534
= 2773 18237
spec 15 527 3123
spec 18238 51 18239
refl 18234
law 18241
subst 18236 10054 8688 18240 18242
+ 9465 1
+ 527 2773
= 18244 18245
+ 11909 1
= 18247 18227
all 18248
spec 23 379 3123
spec 18249 527 18250
spec 18246 51 18251
subst 18222 18234 18223 18243 18252
subst 18222 18223 18209 18233 18253
refl 18218
law 18255
subst 18221 18217 18209 18254 18256
+ 18214 1
+ 51 18244
= 18258 18259
spec 13113 9307 13114
spec 18260 51 18261
subst 18216 18218 18210 18257 18262
s 18209
= 1 18215
+ 18209 0
s 18266
+ 18214 0
s 18268
= 18269 193
add0 18209
law 18271
refl 18267
law 18273
subst 18270 18266 18209 18272 18274
addS 18209 0
law 18276
subst 18216 18267 18264 18275 18277
refl 18213
law 18279
subst 18265 18213 18264 18278 18280
= 18203 1
+ 8688 379
+ 11927 527
= 18284 1
+ 51 2606
+ 51 9236
= 18287 231
spec 18238 379 18239
refl 18286
law 18290
subst 18288 2606 9307 18289 18291
+ 11927 1
+ 51 2773
= 18293 18294
spec 13113 527 13114
spec 18295 379 18296
subst 18285 18286 18209 18292 18297
= 18203 9967
= 1108 1
= 1 10145
= 10145 1
+ 527 0
s 18303
= 11962 193
add0 527
law 18306
refl 18304
law 18308
subst 18305 18303 527 18307 18309
addS 527 0
law 18311
subst 18302 18304 844 18310 18312
refl 10054
law 18314
subst 18301 10054 844 18313 18315
subst 18300 10054 8688 18240 18316
refl 18201
law 18318
subst 18299 844 8688 18317 18319
subst 18282 18283 18209 18298 18320
subst 18205 18201 18209 18321 18207
subst 18212 18264 18213 18281 18322
subst 18212 18213 18210 18263 18323
subst 18211 18202 18210 18324 18207
+ 8688 6847
+ 11927 8688
= 18327 1
+ 527 6847
+ 51 18329
+ 534 8688
+ 51 18331
= 18332 231
= 18331 1
+ 534 231
= 18335 18294
+ 705 8
+ 5 9514
= 18337 18338
all 18339
spec 34 527 3123
spec 18340 51 18341
spec 18336 379 18342
subst 18334 18286 18209 18292 18343
refl 18330
law 18345
subst 18333 18329 18209 18344 18346
spec 18295 6847 18296
subst 18328 18330 18210 18347 18348
+ 8688 578
+ 11927 844
= 18351 18293
= 844 1
= 1 10054
= 10054 1
+ 379 0
s 18356
= 18304 193
add0 379
law 18359
refl 18357
law 18361
subst 18358 18356 379 18360 18362
addS 379 0
law 18364
subst 18355 18357 578 18363 18365
refl 2592
law 18367
subst 18354 2592 578 18366 18368
subst 18353 2592 6847 10767 18369
refl 18350
law 18371
subst 18352 578 6847 18370 18372
+ 1 844
= 17881 18374
refl 17879
law 18376
subst 18375 844 8688 18317 18377
subst 18200 18350 18326 18373 18378
subst 18200 18326 18210 18349 18379
subst 18200 18210 18202 18325 18380
subst 18200 18202 1108 18208 18381
mp 17880 18199 18382
mp 12185 18383 13236
* 1654 112
s 18385
+ 18386 1
= 18387 1732
imp 18388 89
all 18389
imp 18390 89
+ 1737 18385
= 17 18392
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
imp 18391 18397
imp 18398 89
imp 18399 89
imp 1729 18400
imp 18401 89
imp 18402 89
imp 748 18403
imp 18404 89
imp 18405 89
all 18406
imp 18407 89
imp 18408 89
all 18409
imp 18410 89
imp 3281 18411
spec 884 527 3123
spec 18412 5 18413
mp 1963 18414 3123
mp 17878 18384 18415
* 1213 112
s 18417
+ 18418 1
= 18419 2066
imp 18420 89
all 18421
imp 18422 89
+ 2071 18417
= 17 18424
imp 18425 89
all 18426
imp 18427 89
imp 18428 89
imp 18423 18429
imp 18430 89
imp 18431 89
imp 2063 18432
imp 18433 89
imp 18434 89
imp 748 18435
imp 18436 89
imp 18437 89
all 18438
imp 18439 89
imp 18440 89
all 18441
imp 18442 89
imp 9355 18443
spec 884 379 3123
spec 18444 1 18445
mp 11647 18446 3123
mp 17852 18416 18447
* 11755 1143
* 18449 1829
= 18450 1
* 5 17823
* 18452 127
* 844 18453
* 1143 1
* 18455 112
* 578 18456
+ 18454 18457
* 17 1143
* 18459 379
* 1108 18460
* 11756 127
* 844 18462
+ 18461 18463
= 18464 1
* 844 17
+ 18466 14900
* 1108 112
+ 18468 14370
* 193 112
= 18469 18470
= 1 705
= 1 18203
subst 18473 18201 534 3123 18319
refl 534
law 18475
subst 18472 534 18201 18474 18476
= 18469 1
+ 3337 6036
+ 17 18479
+ 17 18480
* 18202 17
* 18204 112
= 1 18483
= 18483 1
* 18210 17
+ 51 18214
* 18487 112
= 18488 1
* 18209 17
+ 6718 18490
* 18214 112
+ 12122 18492
= 18493 1
+ 17 18490
+ 112 18492
= 18496 113
= 18492 1
* 9307 17
+ 6718 18499
* 9465 112
+ 12122 18501
= 18502 1
+ 17 18499
+ 112 18501
= 18505 113
= 18501 1
+ 3378 3697
+ 11806 13957
= 18509 1
+ 3337 3697
+ 11781 13957
+ 11781 1
= 18512 18513
refl 18511
law 18515
subst 18514 3697 6036 13960 18516
+ 1 13957
= 18509 18518
refl 18508
law 18520
subst 18519 3378 3337 11809 18521
subst 18510 18511 18479 18517 18522
* 9465 1
+ 3310 7801
= 18524 18525
spec 11913 527 11914
spec 18526 17 18527
subst 18507 18508 18479 18523 18528
refl 18504
law 18530
subst 18506 18499 18479 18529 18531
+ 1 18501
= 18502 18533
refl 18500
law 18535
subst 18534 6718 17 12133 18536
subst 18503 18504 18480 18532 18537
* 18214 1
+ 55 18524
= 18539 18540
spec 6661 9307 6662
spec 18541 17 18542
subst 18498 18500 18480 18538 18543
refl 18495
law 18545
subst 18497 18490 18480 18544 18546
+ 1 18492
= 18493 18548
refl 18491
law 18550
subst 18549 6718 17 12133 18551
subst 18494 18495 18481 18547 18552
* 18487 1
+ 55 18539
= 18554 18555
spec 6661 18209 6662
spec 18556 17 18557
subst 18489 18491 18481 18553 18558
= 18483 2227
refl 18482
law 18561
subst 18560 18202 18210 18324 18562
subst 18485 18486 18481 18559 18563
subst 18484 18482 18481 18564 18562
+ 17 6036
+ 17 3337
+ 18566 18567
+ 112 13772
+ 112 11781
+ 18569 18570
= 18571 1
+ 6036 18567
+ 17 18573
+ 13772 18570
+ 112 18575
= 18576 113
= 18575 1
+ 6036 3337
+ 17 18579
+ 13772 11781
+ 112 18581
= 18582 113
+ 13772 1
+ 1 13772
= 18584 18585
spec 15 6036 3123
spec 18586 3337 18587
refl 18580
law 18589
subst 18583 18579 18479 18588 18590
+ 13772 113
+ 112 18584
= 18592 18593
* 127 705
+ 18595 8
+ 18595 1
+ 5 18597
= 18596 18598
all 18599
spec 34 6036 3123
spec 18600 17 18601
spec 18594 3337 18602
subst 18578 18580 18480 18591 18603
refl 18574
law 18605
subst 18577 18573 18480 18604 18606
+ 18569 1
= 18608 18593
+ 12107 1
+ 127 8
= 18610 18611
all 18612
spec 23 17 3123
spec 18613 6036 18614
spec 18609 18567 18615
subst 18572 18574 18481 18607 18616
+ 18566 14900
+ 18569 14370
= 18619 18608
= 14370 1
* 6847 17
* 8688 112
= 18623 1
+ 6718 3378
+ 12122 11806
= 18626 1
+ 17 3378
+ 112 11806
= 18629 113
refl 18628
law 18631
subst 18630 3378 3337 11809 18632
+ 1 11806
= 18626 18634
refl 18625
law 18636
subst 18635 6718 17 12133 18637
subst 18627 18628 18567 18633 18638
spec 10762 17 10763
subst 18624 18625 18567 18639 18640
= 14370 2227
refl 14900
law 18643
subst 18642 578 6847 18370 18644
subst 18621 18622 18567 18641 18645
refl 18618
law 18647
subst 18620 14900 18567 18646 18648
+ 1 14370
= 18469 18650
= 18468 1
* 8688 17
* 11927 112
= 18654 1
+ 6718 3697
+ 12122 13957
= 18657 1
+ 17 3697
+ 112 13957
= 18660 113
refl 18659
law 18662
subst 18661 3697 6036 13960 18663
= 18657 18518
refl 18656
law 18666
subst 18665 6718 17 12133 18667
subst 18658 18659 18566 18664 18668
* 11927 1
+ 55 7801
= 18670 18671
spec 6661 527 6662
spec 18672 17 18673
subst 18655 18656 18566 18669 18674
= 18468 2227
refl 18466
law 18677
subst 18676 844 8688 18317 18678
subst 18652 18653 18566 18675 18679
refl 18467
law 18681
subst 18651 18466 18566 18680 18682
subst 18478 18618 18568 18649 18683
subst 18478 18568 18481 18617 18684
subst 18478 18481 18482 18565 18685
subst 18471 18201 534 18477 18686
* 1108 1
+ 18688 18463
= 18689 18469
= 1 18460
+ 527 578
= 18692 534
imp 16459 1272
imp 13549 17280
imp 18695 89
imp 18696 89
imp 16465 18697
imp 18698 89
imp 18699 89
all 18700
imp 18701 89
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
all 18706
imp 18707 89
imp 18708 89
all 18709
imp 18710 89
imp 16464 18711
imp 18712 89
imp 18694 18713
imp 18714 89
+ 534 844
= 18716 705
* 70 379
= 18718 112
imp 17906 18719
imp 1939 18720
imp 13149 18721
imp 18717 18722
imp 17445 18723
+ 705 1108
= 18725 794
= 5900 127
imp 17972 18727
imp 2427 18728
imp 13378 18729
imp 18726 18730
imp 17470 18731
all 18732
+ 794 1073
= 18734 1064
imp 18037 2429
imp 1354 18736
imp 1317 18737
imp 18735 18738
imp 17502 18739
all 18740
all 18741
imp 1169 1356
imp 9434 18743
imp 13549 18744
imp 16465 18745
imp 17534 18746
all 18747
all 18748
all 18749
imp 13560 1272
imp 7547 1360
imp 18752 89
imp 18753 89
imp 13580 18754
imp 18755 89
imp 18756 89
imp 13569 18757
imp 18758 89
imp 18759 89
all 18760
imp 18761 89
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
all 18769
imp 18770 89
imp 13567 18771
imp 18772 89
imp 18751 18773
imp 18774 89
imp 9589 1586
imp 13277 18776
imp 13253 18777
imp 18775 18778
all 18779
all 18780
all 18781
all 18782
= 7687 527
imp 18784 89
all 18785
imp 18786 89
imp 18787 1272
= 1274 1318
imp 18789 89
all 18790
imp 18791 89
= 1279 5431
imp 13652 1363
imp 18794 89
imp 18795 89
imp 18793 18796
imp 18797 89
imp 18798 89
all 18799
imp 18800 89
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
all 18805
imp 18806 89
imp 18807 89
all 18808
imp 18809 89
imp 18792 18810
imp 18811 89
imp 18788 18812
imp 18813 89
= 1203 1289
imp 13332 1587
imp 18815 18816
imp 18814 18817
all 18818
all 18819
all 18820
all 18821
all 18822
spec 1596 534 3123
spec 18823 527 18824
spec 18783 127 18825
spec 18750 578 18826
spec 18742 17 18827
spec 18733 5 18828
spec 18724 17823 18829
mp 18715 18830 3123
= 18716 1
subst 18473 18201 18209 18321 18319
= 18716 2773
refl 18692
law 18835
subst 18834 578 6847 18370 18836
subst 18832 18329 18209 18344 18837
subst 18832 18209 18201 18833 18838
subst 18832 18201 534 3123 18839
mp 18693 18831 18840
mp 1939 18841 3123
mp 1963 18842 3123
mp 17852 18843 18447
refl 18453
law 18845
subst 18691 18453 17 18844 18846
* 844 1
+ 18468 18848
= 18849 18469
= 1 18462
= 18201 534
imp 16493 2357
imp 12724 2433
imp 18854 89
imp 18855 89
imp 13549 18856
imp 18857 89
imp 18858 89
imp 16500 18859
imp 18860 89
imp 18861 89
all 18862
imp 18863 89
imp 18864 89
all 18865
imp 18866 89
imp 18867 89
all 18868
imp 18869 89
imp 18870 89
all 18871
imp 18872 89
imp 16498 18873
imp 18874 89
imp 18853 18875
imp 18876 89
= 5937 1073
imp 18878 89
all 18879
imp 18880 89
imp 18881 1272
= 3022 794
imp 18883 89
all 18884
imp 18885 89
= 12225 1326
imp 12284 1360
imp 18888 89
imp 18889 89
imp 13277 18890
imp 18891 89
imp 18892 89
imp 18887 18893
imp 18894 89
imp 18895 89
all 18896
imp 18897 89
imp 18898 89
all 18899
imp 18900 89
imp 18901 89
all 18902
imp 18903 89
imp 18904 89
all 18905
imp 18906 89
imp 18886 18907
imp 18908 89
imp 18882 18909
imp 18910 89
= 18203 705
* 17907 127
= 18913 112
imp 9355 18914
imp 12185 18915
imp 13149 18916
imp 18912 18917
imp 18911 18918
= 7269 1213
imp 18920 89
all 18921
imp 18922 89
imp 18923 3691
= 5937 1064
imp 18925 89
all 18926
imp 18927 89
= 12319 1289
imp 12368 9440
imp 18930 89
imp 18931 89
imp 13332 18932
imp 18933 89
imp 18934 89
imp 18929 18935
imp 18936 89
imp 18937 89
all 18938
imp 18939 89
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
imp 18946 89
all 18947
imp 18948 89
imp 18928 18949
imp 18950 89
imp 18924 18951
imp 18952 89
+ 1073 534
= 18954 794
= 1682 127
imp 3281 18956
imp 11169 18957
imp 13378 18958
imp 18955 18959
imp 18953 18960
all 18961
= 5526 1654
imp 18963 89
all 18964
imp 18965 89
imp 18966 8691
= 7269 1205
imp 18968 89
all 18969
imp 18970 89
= 12440 1318
imp 12489 9595
imp 18973 89
imp 18974 89
imp 13419 18975
imp 18976 89
imp 18977 89
imp 18972 18978
imp 18979 89
imp 18980 89
all 18981
imp 18982 89
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
all 18987
imp 18988 89
imp 18989 89
all 18990
imp 18991 89
imp 18971 18992
imp 18993 89
imp 18967 18994
imp 18995 89
+ 1213 705
= 18997 1064
imp 12566 9657
imp 1317 18999
imp 18998 19000
imp 18996 19001
all 19002
all 19003
= 6605 1619
imp 19005 89
all 19006
imp 19007 89
imp 19008 9669
= 5526 1326
imp 19010 89
all 19011
imp 19012 89
= 12584 1281
imp 12644 9743
imp 19015 89
imp 19016 89
imp 13499 19017
imp 19018 89
imp 19019 89
imp 19014 19020
imp 19021 89
imp 19022 89
all 19023
imp 19024 89
imp 19025 89
all 19026
imp 19027 89
imp 19028 89
all 19029
imp 19030 89
imp 19031 89
all 19032
imp 19033 89
imp 19013 19034
imp 19035 89
imp 19009 19036
imp 19037 89
imp 12724 9768
imp 13549 19039
imp 16500 19040
imp 19038 19041
all 19042
all 19043
all 19044
= 7674 1327
imp 19046 89
all 19047
imp 19048 89
imp 19049 1272
= 6605 1289
imp 19051 89
all 19052
imp 19053 89
= 12743 5311
imp 13580 18120
imp 19056 89
imp 19057 89
imp 19055 19058
imp 19059 89
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
all 19064
imp 19065 89
imp 19066 89
all 19067
imp 19068 89
imp 19069 89
all 19070
imp 19071 89
imp 19054 19072
imp 19073 89
imp 19050 19074
imp 19075 89
imp 12284 1586
imp 13277 19077
imp 18887 19078
imp 19076 19079
all 19080
all 19081
all 19082
all 19083
spec 18823 844 18824
spec 19084 112 19085
spec 19045 379 19086
spec 19004 17 19087
spec 18962 1143 19088
spec 18919 1 19089
mp 18877 19090 3123
mp 18852 19091 3123
mp 1939 19092 3123
mp 17878 19093 18415
mp 11647 19094 3123
refl 18456
law 19096
subst 18851 18456 17 19095 19097
subst 18850 17 18456 19098 18682
subst 18690 17 18453 18847 19099
subst 18465 18467 11755 18687 19100
* 1 2290
* 5 954
* 1 19103
* 112 3501
* 5 19105
* 1 19106
* 5 11781
* 1 19108
* 1 3335
* 5 3332
* 1 19111
* 127 3501
* 5 19113
* 1 19114
* 5 2754
* 1 19116
+ 19115 19117
+ 19112 19118
+ 19110 19119
+ 19109 19120
+ 19107 19121
+ 19104 19122
+ 19102 19123
= 1 18464
+ 19107 19109
+ 19104 19126
+ 19102 19127
+ 19120 19128
* 17 3501
* 5 19130
* 17 7746
* 5 19132
+ 19133 11763
+ 19131 19134
+ 11761 19135
* 5 3341
* 17 2754
* 5 19138
* 127 7745
* 17 19140
* 5 19141
* 127 534
* 17 19143
* 5 19144
+ 19142 19145
+ 19139 19146
+ 19137 19147
+ 19136 19148
= 19149 1
+ 19109 19119
+ 19107 19151
+ 19104 19152
+ 19102 19153
+ 19110 19154
+ 19145 19135
+ 19142 19156
+ 19139 19157
+ 19137 19158
+ 11761 19159
= 19160 1
+ 19110 19153
+ 19102 19162
+ 11761 19158
+ 19137 19164
+ 19137 1
= 19165 19166
= 19164 1
+ 19110 19152
+ 19104 19169
+ 11761 19157
+ 19139 19171
+ 19139 1
= 19172 19173
= 19171 1
+ 19110 19151
+ 19107 19176
+ 11761 19156
+ 19142 19178
+ 19142 1
= 19179 19180
+ 19145 1
+ 11761 19182
+ 11761 1
+ 19145 19184
= 19183 19185
+ 11782 8
+ 5 11784
= 19187 19188
all 19189
spec 34 19110 3123
spec 19190 19109 19191
spec 19186 19119 19192
refl 19177
law 19194
subst 19181 19176 19121 19193 19195
+ 11761 19180
+ 19142 19184
= 19197 19198
spec 19190 19107 19191
spec 19199 19151 19200
subst 19175 19177 19122 19196 19201
refl 19170
law 19203
subst 19174 19169 19122 19202 19204
+ 11761 19173
+ 19139 19184
= 19206 19207
spec 19190 19104 19191
spec 19208 19152 19209
subst 19168 19170 19123 19205 19210
refl 19163
law 19212
subst 19167 19162 19123 19211 19213
+ 11761 19166
+ 19137 19184
= 19215 19216
spec 19190 19102 19191
spec 19217 19153 19218
subst 19161 19163 19124 19214 19219
+ 19119 19128
+ 19110 19221
+ 19135 19148
+ 11761 19223
= 19224 19184
= 19223 1
+ 19109 19118
+ 19107 19227
+ 19104 19228
+ 19102 19229
+ 19112 19230
+ 19145 19134
+ 19142 19232
+ 19139 19233
+ 19137 19234
+ 19131 19235
= 19236 1
+ 19112 19229
+ 19102 19238
+ 19131 19234
+ 19137 19240
= 19241 19166
= 19240 1
+ 19112 19228
+ 19104 19244
+ 19131 19233
+ 19139 19246
= 19247 19173
= 19246 1
+ 19112 19227
+ 19107 19250
+ 19131 19232
+ 19142 19252
= 19253 19180
+ 19131 19182
+ 19131 1
+ 19145 19256
= 19255 19257
* 112 7745
* 17 19259
+ 19260 8
+ 19260 1
+ 5 19262
= 19261 19263
all 19264
spec 34 19112 3123
spec 19265 19109 19266
spec 19258 19118 19267
refl 19251
law 19269
subst 19254 19250 19151 19268 19270
+ 19131 19180
+ 19142 19256
= 19272 19273
spec 19265 19107 19266
spec 19274 19227 19275
subst 19249 19251 19152 19271 19276
refl 19245
law 19278
subst 19248 19244 19152 19277 19279
+ 19131 19173
+ 19139 19256
= 19281 19282
spec 19265 19104 19266
spec 19283 19228 19284
subst 19243 19245 19153 19280 19285
refl 19239
law 19287
subst 19242 19238 19153 19286 19288
+ 19131 19166
+ 19137 19256
= 19290 19291
spec 19265 19102 19266
spec 19292 19229 19293
subst 19237 19239 19154 19289 19294
+ 19118 19128
+ 19112 19296
+ 19134 19148
+ 19131 19298
= 19299 19256
= 19298 1
+ 19109 19117
+ 19107 19302
+ 19104 19303
+ 19102 19304
+ 19115 19305
+ 19145 11763
+ 19142 19307
+ 19139 19308
+ 19137 19309
+ 19133 19310
= 19311 1
+ 19115 19304
+ 19102 19313
+ 19133 19309
+ 19137 19315
= 19316 19166
= 19315 1
+ 19115 19303
+ 19104 19319
+ 19133 19308
+ 19139 19321
= 19322 19173
= 19321 1
+ 19115 19302
+ 19107 19325
+ 19133 19307
+ 19142 19327
= 19328 19180
+ 19133 19182
+ 19133 1
+ 19145 19331
= 19330 19332
* 112 7755
* 17 19334
+ 19335 8
+ 19335 1
+ 5 19337
= 19336 19338
all 19339
spec 34 19115 3123
spec 19340 19109 19341
spec 19333 19117 19342
refl 19326
law 19344
subst 19329 19325 19227 19343 19345
+ 19133 19180
+ 19142 19331
= 19347 19348
spec 19340 19107 19341
spec 19349 19302 19350
subst 19324 19326 19228 19346 19351
refl 19320
law 19353
subst 19323 19319 19228 19352 19354
+ 19133 19173
+ 19139 19331
= 19356 19357
spec 19340 19104 19341
spec 19358 19303 19359
subst 19318 19320 19229 19355 19360
refl 19314
law 19362
subst 19317 19313 19229 19361 19363
+ 19133 19166
+ 19137 19331
= 19365 19366
spec 19340 19102 19341
spec 19367 19304 19368
subst 19312 19314 19230 19364 19369
+ 19117 19128
+ 19115 19371
+ 11763 19148
+ 19133 19373
= 19374 19331
= 19373 1
+ 19117 19127
+ 19102 19377
+ 11763 19147
+ 19137 19379
= 19380 19166
= 19379 1
+ 19117 19126
+ 19104 19383
+ 11763 19146
+ 19139 19385
= 19386 19173
= 19385 1
+ 19117 19109
+ 19107 19389
+ 11763 19145
+ 19142 19391
= 19392 19180
+ 11763 1
+ 1 11763
= 19394 19395
spec 15 19117 3123
spec 19396 19109 19397
refl 19390
law 19399
subst 19393 19389 19302 19398 19400
+ 11763 19180
+ 19142 19394
= 19402 19403
* 112 8037
* 17 19405
+ 19406 8
+ 19406 1
+ 5 19408
= 19407 19409
all 19410
spec 34 19117 3123
spec 19411 19107 19412
spec 19404 19109 19413
subst 19388 19390 19303 19401 19414
refl 19384
law 19416
subst 19387 19383 19303 19415 19417
+ 11763 19173
+ 19139 19394
= 19419 19420
spec 19411 19104 19412
spec 19421 19126 19422
subst 19382 19384 19304 19418 19423
refl 19378
law 19425
subst 19381 19377 19304 19424 19426
+ 11763 19166
+ 19137 19394
= 19428 19429
spec 19411 19102 19412
spec 19430 19127 19431
subst 19376 19378 19305 19427 19432
refl 19372
law 19434
subst 19375 19371 19305 19433 19435
+ 19134 1
+ 19133 19394
= 19437 19438
+ 19335 5
+ 19440 1
= 19441 19336
all 19442
spec 23 19115 3123
spec 19443 19117 19444
spec 19439 19128 19445
subst 19301 19372 19306 19436 19446
subst 19301 19306 19230 19370 19447
refl 19297
law 19449
subst 19300 19296 19230 19448 19450
+ 19135 1
+ 19131 19437
= 19452 19453
+ 19260 5
+ 19455 1
= 19456 19261
all 19457
spec 23 19112 3123
spec 19458 19118 19459
spec 19454 19128 19460
subst 19226 19297 19231 19451 19461
subst 19226 19231 19154 19295 19462
refl 19222
law 19464
subst 19225 19221 19154 19463 19465
+ 19136 1
+ 11761 19452
= 19467 19468
+ 11782 5
+ 19470 1
= 19471 19187
all 19472
spec 23 19110 3123
spec 19473 19119 19474
spec 19469 19128 19475
subst 19150 19222 19155 19466 19476
subst 19150 19155 19124 19220 19477
+ 19120 18457
+ 19136 18463
= 19480 19467
= 18463 1
+ 19102 19109
* 6847 19483
+ 19137 19145
* 8688 19485
= 19486 1
+ 19104 19107
+ 19483 19488
+ 19139 19142
+ 19485 19490
= 19491 1
+ 19109 19488
+ 19102 19493
+ 19145 19490
+ 19137 19495
= 19496 19166
= 19495 1
+ 19109 19107
+ 19104 19499
+ 19145 19142
+ 19139 19501
= 19502 19173
+ 1 19145
= 19182 19504
spec 15 19109 3123
spec 19505 19107 19506
refl 19500
law 19508
subst 19503 19499 19126 19507 19509
+ 19145 19173
+ 19139 19182
= 19511 19512
* 379 705
* 112 19514
* 17 19515
+ 19516 8
+ 19516 1
+ 5 19518
= 19517 19519
all 19520
spec 34 19109 3123
spec 19521 19104 19522
spec 19513 19107 19523
subst 19498 19500 19127 19510 19524
refl 19494
law 19526
subst 19497 19493 19127 19525 19527
+ 19485 1
+ 19137 19182
= 19529 19530
* 17 954
+ 19532 5
+ 19533 1
+ 19532 8
= 19534 19535
all 19536
spec 23 19102 3123
spec 19537 19109 19538
spec 19531 19488 19539
subst 19492 19494 19128 19528 19540
* 51 19483
* 379 19483
+ 19542 19543
* 51 19485
* 527 19485
+ 19545 19546
= 19547 1
+ 19483 19543
+ 19485 19546
= 19550 19529
= 19546 1
* 379 19102
* 379 19109
+ 19553 19554
* 527 19137
* 527 19145
+ 19556 19557
= 19558 1
+ 19104 19554
+ 19139 19557
= 19561 19173
= 19557 1
* 379 19108
* 1 19564
* 527 19144
* 5 19566
= 19567 59
= 19566 1
* 379 11781
* 5 19570
* 527 19143
* 17 19572
= 19573 70
= 19572 1
* 954 527
spec 3574 527 3575
* 3528 527
* 3530 534
= 19579 8049
refl 19578
law 19581
subst 19580 3528 954 3535 19582
= 1 19579
spec 3586 527 3593
subst 19584 19578 19570 19585 19582
subst 19575 19578 19576 19583 19586
subst 19575 19576 19105 19577 19587
refl 19571
law 19589
subst 19574 19570 19105 19588 19590
* 890 11781
spec 10960 11781 10961
* 3148 11781
* 3697 19143
* 1 19143
= 19595 19596
refl 19594
law 19598
subst 19597 3148 890 10966 19599
= 1 19595
spec 10973 11781 10974
subst 19601 19594 19564 19602 19599
subst 19569 19594 19592 19600 19603
subst 19569 19592 19571 19593 19604
subst 19569 19571 19106 19591 19605
refl 19565
law 19607
subst 19568 19564 19106 19606 19608
* 3323 19108
* 990 1
* 5 3310
= 19611 19612
spec 86 1 3123
spec 85 379 19614
spec 19613 19108 19615
* 2491 19108
* 3517 19144
* 1 19144
= 19618 19619
spec 3533 1 3534
refl 19617
law 19622
subst 19620 2491 3323 19621 19623
= 1 19618
spec 3591 1 3592
spec 3520 19108 19626
subst 19625 19617 19554 19627 19623
subst 19563 19617 19610 19624 19628
subst 19563 19610 19565 19616 19629
subst 19563 19565 19107 19609 19630
refl 19560
law 19632
subst 19562 19554 19107 19631 19633
+ 1 19557
= 19558 19635
= 19556 1
* 379 2290
* 1 19638
* 527 3341
* 5 19640
= 19641 59
= 19640 1
* 5 3528
* 17 3530
= 19645 70
refl 19644
law 19647
subst 19646 3528 954 3535 19648
* 890 112
spec 10960 112 10961
* 3148 112
* 3697 127
= 19653 3356
refl 19652
law 19655
subst 19654 3148 890 10966 19656
= 1 19653
spec 10973 112 10974
subst 19658 19652 19638 19659 19656
subst 19643 19652 19650 19657 19660
subst 19643 19650 19644 19651 19661
subst 19643 19644 19103 19649 19662
refl 19639
law 19664
subst 19642 19638 19103 19663 19665
* 3323 2290
spec 19613 2290 19615
* 2491 2290
* 3517 3341
* 1 3341
= 19670 19671
refl 19669
law 19673
subst 19672 2491 3323 19621 19674
= 1 19670
spec 3520 2290 19626
subst 19676 19669 19553 19677 19674
subst 19637 19669 19667 19675 19678
subst 19637 19667 19639 19668 19679
subst 19637 19639 19104 19666 19680
refl 19555
law 19682
subst 19636 19553 19104 19681 19683
subst 19559 19560 19488 19634 19684
* 527 19166
+ 19556 3310
= 19686 19687
spec 11948 19102 11949
spec 19688 19109 19689
subst 19552 19555 19488 19685 19690
refl 19549
law 19692
subst 19551 19543 19488 19691 19693
+ 1 19546
= 19547 19695
= 19545 1
* 51 19102
* 51 19109
+ 19698 19699
* 51 19137
* 51 19145
+ 19701 19702
= 19703 1
+ 19102 19699
+ 19137 19702
= 19706 19166
spec 56 19109 3123
refl 19705
law 19709
subst 19707 19699 19109 19708 19710
+ 1 19702
= 19703 19712
spec 56 19102 3123
refl 19700
law 19715
subst 19713 19698 19102 19714 19716
subst 19704 19705 19483 19711 19717
* 51 19166
+ 19701 55
= 19719 19720
* 51 8
+ 734 55
= 19722 19723
all 19724
spec 74 51 3123
spec 19725 19102 19726
spec 19721 19109 19727
subst 19697 19700 19483 19718 19728
refl 19544
law 19730
subst 19696 19542 19483 19729 19731
subst 19548 19549 19489 19694 19732
spec 10762 19483 10763
subst 19487 19544 19489 19733 19734
subst 19487 19489 19128 19541 19735
* 6847 18456
* 8688 18462
= 19738 10760
= 18462 1
* 1 990
+ 64 19741
* 19742 112
* 11988 127
= 19744 1
* 64 112
* 19741 112
+ 19746 19747
* 9232 127
* 11787 127
+ 19749 19750
= 19751 1
+ 19102 19747
+ 19137 19750
= 19754 19166
= 19750 1
* 990 112
* 1 19757
* 10929 127
* 5 19759
= 19760 59
= 19759 1
* 5 11806
* 534 127
* 17 19764
= 19765 70
spec 8050 112 8051
refl 19763
law 19768
subst 19766 11806 11781 19767 19769
spec 10940 112 10941
subst 19762 19763 19108 19770 19771
refl 19758
law 19773
subst 19761 19757 19108 19772 19774
* 11787 1
* 5 10938
= 19776 19777
spec 85 990 19614
spec 19778 112 19779
subst 19756 19758 19109 19775 19780
refl 19753
law 19782
subst 19755 19747 19109 19781 19783
+ 1 19750
= 19751 19785
* 9232 1
* 5 70
= 19787 19788
spec 85 5 19614
spec 19789 112 19790
refl 19748
law 19792
subst 19786 19746 19102 19791 19793
subst 19752 19753 19483 19784 19794
* 11988 1
+ 19787 19776
= 19796 19797
+ 9978 5
* 19799 1
+ 9982 59
= 19800 19801
all 19802
spec 80 64 3123
spec 19803 19741 19804
spec 19798 112 19805
subst 19745 19748 19483 19795 19806
= 18462 3356
= 11756 1
+ 5 990
* 19810 1
= 12056 1
+ 59 19611
= 12061 1
+ 64 19611
+ 9232 1
= 12065 19816
= 12060 1
* 5 3509
= 12070 1
* 64 527
spec 19789 527 19790
= 12075 8049
= 70 3392
spec 66 5 3123
spec 19824 1 19825
refl 5900
law 19827
subst 19823 59 64 19826 19828
= 1 12075
spec 3349 1 3350
spec 84 527 19831
subst 19830 5900 19819 19832 19828
subst 19820 5900 19821 19829 19833
subst 19820 19821 19741 19822 19834
= 12086 70
spec 8050 1 8051
refl 19612
law 19838
subst 19836 3310 3509 19837 19839
spec 10940 1 10941
subst 19818 19612 19819 19840 19841
subst 19818 19819 19741 19835 19842
refl 19815
law 19844
subst 19817 19611 19741 19843 19845
+ 1 12060
= 12061 19847
refl 19813
law 19849
subst 19848 59 64 19826 19850
subst 19814 19815 19742 19846 19851
* 12055 1
+ 70 10938
= 19853 19854
spec 8025 990 8026
spec 19855 1 19856
subst 19812 19813 19742 19852 19857
= 11756 64
= 11755 1
* 8688 5
= 12118 1
+ 734 3517
= 12121 1
+ 5 3517
= 12125 25
refl 19865
law 19867
subst 19866 3517 990 10945 19868
+ 1 10820
= 12121 19870
refl 19863
law 19872
subst 19871 734 5 6734 19873
subst 19864 19865 19810 19869 19874
spec 18672 5 18673
subst 19862 19863 19810 19875 19876
= 11755 3392
refl 1143
law 19879
subst 19878 844 8688 18317 19880
subst 19860 19861 19810 19877 19881
refl 18455
law 19883
subst 19859 1143 19810 19882 19884
subst 19809 19811 19742 19858 19885
subst 19808 18455 19742 19886 19097
subst 19740 19743 19483 19807 19887
refl 19737
law 19889
subst 19739 18456 19483 19888 19890
* 1 18462
= 18463 19892
refl 18457
law 19894
subst 19893 578 6847 18370 19895
subst 19482 19737 19484 19891 19896
subst 19482 19484 19128 19736 19897
refl 19479
law 19899
subst 19481 18457 19128 19898 19900
+ 1 18463
= 18464 19902
= 18461 1
+ 19110 19112
* 8688 19905
+ 11761 19131
* 11927 19907
= 19908 1
+ 19905 19118
+ 19907 1
+ 11761 19256
= 19911 19912
spec 19473 19112 19474
spec 19913 19118 19914
* 51 19905
* 527 19905
+ 19916 19917
* 51 19907
* 534 19907
+ 19919 19920
= 19921 1
+ 19905 19917
+ 19907 19920
= 19924 19911
= 19920 1
+ 19117 19115
spec 19396 19115 19397
* 527 19110
* 527 19112
+ 19929 19930
* 534 11761
* 534 19131
+ 19932 19933
= 19934 1
+ 19117 19930
+ 11763 19933
= 19937 19394
= 19933 1
* 527 19111
* 1 19940
* 534 19130
* 5 19942
= 19943 59
= 19942 1
* 5 3563
* 534 3501
* 17 19947
= 19948 70
= 19947 1
* 379 3434
= 19951 2491
refl 3566
law 19953
subst 19952 2350 3501 8052 19954
* 2754 379
* 2747 1
* 379 7801
= 19957 19958
spec 3521 527 3522
spec 19959 379 19960
* 8064 527
= 19962 3509
spec 8050 127 8051
refl 3578
law 19965
subst 19963 3530 2754 19964 19966
= 1 19962
* 8064 1
* 534 2491
= 19969 19970
spec 7823 127 7824
spec 19971 379 19972
subst 19968 3578 3563 19973 19966
subst 19950 3578 19956 19967 19974
subst 19950 19956 3566 19961 19975
subst 19950 3566 19113 19955 19976
refl 19946
law 19978
subst 19949 3563 19113 19977 19979
* 990 3332
spec 10940 3332 10941
* 3517 3332
* 10820 3501
* 1 3501
= 19984 19985
refl 19983
law 19987
subst 19986 3517 990 10945 19988
= 1 19984
spec 13987 3332 13988
subst 19990 19983 19940 19991 19988
subst 19945 19983 19981 19989 19992
subst 19945 19981 19946 19982 19993
subst 19945 19946 19114 19980 19994
refl 19941
law 19996
subst 19944 19940 19114 19995 19997
* 3509 19111
* 921 1
* 5 7801
= 20000 20001
spec 85 527 19614
spec 20002 19111 20003
* 3310 19111
* 3587 19130
* 1 19130
= 20006 20007
refl 20005
law 20009
subst 20008 3310 3509 19837 20010
= 1 20006
spec 7823 1 7824
spec 3590 19111 20013
subst 20012 20005 19930 20014 20010
subst 19939 20005 19999 20011 20015
subst 19939 19999 19941 20004 20016
subst 19939 19941 19115 19998 20017
refl 19936
law 20019
subst 19938 19930 19115 20018 20020
+ 1 19933
= 19934 20022
= 19932 1
* 527 3335
* 1 20025
* 534 3337
* 5 20027
= 20028 59
= 20027 1
* 5 3530
= 12010 70
refl 20031
law 20033
subst 20032 3530 2754 19964 20034
* 990 127
spec 10940 127 10941
* 3517 127
* 10820 379
= 20039 3323
refl 20038
law 20041
subst 20040 3517 990 10945 20042
= 1 20039
spec 13987 127 13988
subst 20044 20038 20025 20045 20042
subst 20030 20038 20036 20043 20046
subst 20030 20036 20031 20037 20047
subst 20030 20031 19116 20035 20048
refl 20026
law 20050
subst 20029 20025 19116 20049 20051
* 3509 3335
spec 20002 3335 20003
* 3310 3335
* 3587 3337
* 1 3337
= 20056 20057
refl 20055
law 20059
subst 20058 3310 3509 19837 20060
= 1 20056
spec 3590 3335 20013
subst 20062 20055 19929 20063 20060
subst 20024 20055 20053 20061 20064
subst 20024 20053 20026 20054 20065
subst 20024 20026 19117 20052 20066
refl 19931
law 20068
subst 20023 19929 19117 20067 20069
subst 19935 19936 19927 20021 20070
* 534 19184
+ 19932 7801
= 20072 20073
* 705 8
+ 4046 7864
= 20075 20076
all 20077
spec 74 527 3123
spec 20078 19110 20079
spec 20074 19112 20080
subst 19926 19931 19927 20071 20081
subst 19926 19927 19118 19928 20082
refl 19923
law 20084
subst 19925 19917 19118 20083 20085
+ 1 19920
= 19921 20087
= 19919 1
* 51 19110
* 51 19112
+ 20090 20091
* 51 11761
* 51 19131
+ 20093 20094
= 20095 1
+ 19110 20091
+ 11761 20094
= 20098 19184
spec 56 19112 3123
refl 20097
law 20101
subst 20099 20091 19112 20100 20102
+ 1 20094
= 20095 20104
spec 56 19110 3123
refl 20092
law 20107
subst 20105 20090 19110 20106 20108
subst 20096 20097 19905 20103 20109
* 51 19184
+ 20093 55
= 20111 20112
spec 19725 19110 19726
spec 20113 19112 20114
subst 20089 20092 19905 20110 20115
refl 19918
law 20117
subst 20088 19916 19905 20116 20118
subst 19922 19923 19910 20086 20119
spec 18672 19905 18673
subst 19909 19918 19910 20120 20121
subst 19909 19910 19120 19915 20122
* 8688 18453
* 11927 18460
= 20125 18670
= 18460 1
* 1 890
+ 64 20128
* 20129 127
+ 9232 13765
* 20131 379
= 20132 1
* 64 127
* 20128 127
+ 20134 20135
* 13765 379
+ 11993 20137
= 20138 1
+ 19110 20135
+ 11761 20137
= 20141 19184
= 20137 1
* 890 127
* 1 20144
* 6036 379
* 5 20146
= 20147 59
= 20146 1
* 5 2463
* 17 2350
= 20151 70
refl 20150
law 20153
subst 20152 2463 3332 3547 20154
spec 10960 127 10961
subst 20149 20150 19111 20155 20156
refl 20145
law 20158
subst 20148 20144 19111 20157 20159
* 13765 1
* 5 10958
= 20161 20162
spec 85 890 19614
spec 20163 127 20164
subst 20143 20145 19112 20160 20165
refl 20140
law 20167
subst 20142 20135 19112 20166 20168
+ 1 20137
= 20138 20170
spec 19789 127 19790
refl 20136
law 20173
subst 20171 20134 19110 20172 20174
subst 20139 20140 19905 20169 20175
* 20131 1
+ 19787 20161
= 20177 20178
spec 19803 20128 19804
spec 20179 127 20180
subst 20133 20136 19905 20176 20181
= 18460 3323
= 18459 1
+ 1 3323
* 5 20185
* 17 19810
= 20187 1
* 5 3323
+ 59 20189
* 17 990
+ 69 20191
= 20192 1
+ 64 20189
+ 9232 20191
= 20195 19816
= 20191 1
* 64 379
spec 19789 379 19790
= 11746 3509
refl 1682
law 20201
subst 20200 59 64 19826 20202
= 1 11746
spec 84 379 19831
subst 20204 1682 20189 20205 20202
subst 20197 1682 20198 20203 20206
subst 20197 20198 20128 20199 20207
refl 20194
law 20209
subst 20196 20189 20128 20208 20210
+ 1 20191
= 20192 20212
refl 20190
law 20214
subst 20213 59 64 19826 20215
subst 20193 20194 20129 20211 20216
* 112 8
+ 148 253
= 20218 20219
all 20220
spec 74 5 3123
spec 20221 1 20222
spec 72 3323 20223
subst 20188 20190 20129 20217 20224
= 18459 70
= 1143 1
* 6847 1
= 19861 1
+ 55 2491
= 19863 1
+ 1 2491
= 19865 8
refl 20232
law 20234
subst 20233 2491 3323 19621 20235
+ 1 3517
= 19863 20237
spec 56 1 3123
refl 20230
law 20240
subst 20238 55 1 20239 20241
subst 20231 20232 20185 20236 20242
spec 10762 1 10763
subst 20229 20230 20185 20243 20244
= 1143 64
refl 17823
law 20247
subst 20246 578 6847 18370 20248
subst 20227 20228 20185 20245 20249
refl 18452
law 20251
subst 20226 17823 20185 20250 20252
subst 20184 20186 20129 20225 20253
subst 20183 18452 20129 20254 18846
subst 20127 20130 19905 20182 20255
refl 20124
law 20257
subst 20126 18453 19905 20256 20258
* 1 18460
= 18461 20260
refl 18454
law 20262
subst 20261 844 8688 18317 20263
subst 19904 20124 19906 20259 20264
subst 19904 19906 19120 20123 20265
refl 18458
law 20267
subst 19903 18454 19120 20266 20268
subst 18465 19479 19129 19901 20269
subst 18465 19129 19124 19478 20270
subst 19125 18458 19124 20271 20268
* 1 10925
+ 20273 19741
+ 20128 20274
+ 64 20275
+ 112 127
* 20276 20277
* 17 7745
* 5 20279
+ 20280 11787
+ 13765 20281
+ 9232 20282
* 20283 9234
= 20284 1
+ 19102 19110
+ 20286 19153
+ 19137 11761
+ 20288 19158
= 20289 1
+ 20288 1
= 20291 19216
spec 19537 19110 19538
spec 20292 19153 20293
subst 20290 19163 19124 19214 20294
* 64 20277
* 20275 20277
+ 20296 20297
* 9232 9234
* 20282 9234
+ 20299 20300
= 20301 1
+ 20286 20297
+ 20288 20300
= 20304 20291
= 20300 1
+ 19104 19112
+ 20307 19228
+ 19139 19131
+ 20309 19233
= 20310 1
+ 20309 1
= 20312 19282
* 112 2747
* 17 20314
+ 20315 5
+ 20316 1
+ 20315 8
= 20317 20318
all 20319
spec 23 19104 3123
spec 20320 19112 20321
spec 20313 19228 20322
subst 20311 19245 19153 19280 20323
* 20128 20277
* 20274 20277
+ 20325 20326
* 13765 9234
* 20281 9234
+ 20328 20329
= 20330 1
+ 20307 20326
+ 20309 20329
= 20333 20312
= 20329 1
+ 19107 19115
+ 20336 19302
+ 19142 19133
+ 20338 19307
= 20339 1
+ 20338 1
= 20341 19348
* 379 7754
* 112 20343
* 17 20344
+ 20345 5
+ 20346 1
+ 20345 8
= 20347 20348
all 20349
spec 23 19107 3123
spec 20350 19115 20351
spec 20342 19302 20352
subst 20340 19326 19228 19346 20353
* 20273 20277
* 19741 20277
+ 20355 20356
* 20280 9234
* 11787 9234
+ 20358 20359
= 20360 1
+ 20336 20356
+ 20338 20359
= 20363 20341
= 20359 1
* 19741 127
+ 19747 20366
+ 19750 11994
= 20368 1
+ 19109 20366
+ 19145 11994
= 20371 19182
= 11994 1
* 1 20036
= 12005 59
= 12004 1
subst 20376 20031 19116 20035 20037
refl 20374
law 20378
subst 20375 20036 19116 20377 20379
spec 19778 127 19779
subst 20373 20374 19117 20380 20381
refl 20370
law 20383
subst 20372 20366 19117 20382 20384
+ 1 11994
= 20368 20386
refl 20367
law 20388
subst 20387 19747 19109 19781 20389
subst 20369 20370 19302 20385 20390
* 11787 128
+ 19750 19776
= 20392 20393
* 11790 8
* 11790 5
+ 20396 12025
= 20395 20397
all 20398
spec 74 19741 3123
spec 20399 112 20400
spec 20394 127 20401
subst 20365 20367 19302 20391 20402
refl 20362
law 20404
subst 20364 20356 19302 20403 20405
+ 1 20359
= 20360 20407
= 20358 1
* 20273 112
* 20273 127
+ 20410 20411
* 20280 127
* 20280 379
+ 20413 20414
= 20415 1
+ 19107 20411
+ 19142 20414
= 20418 19180
= 20414 1
* 10925 127
* 1 20421
* 20279 379
* 5 20423
= 20424 59
= 20423 1
* 5 3502
* 17 8033
= 20428 70
= 8033 1
= 8036 1
* 3332 527
spec 3541 527 3542
= 8046 8049
refl 3493
law 20435
subst 20434 2463 3332 3547 20436
= 1 8046
* 527 2491
= 3427 20439
spec 3591 127 3592
spec 20440 527 20441
subst 20438 3493 3505 20442 20436
subst 20431 3493 20432 20437 20443
subst 20431 20432 19113 20433 20444
= 8065 3310
refl 3531
law 20447
subst 20446 3530 2754 19964 20448
spec 8043 127 8044
subst 20430 3531 3505 20449 20450
subst 20430 3505 19113 20445 20451
refl 20427
law 20453
subst 20429 3502 19113 20452 20454
* 20279 1
* 17 8041
= 20456 20457
spec 3349 3501 3350
spec 20458 127 20459
subst 20426 20427 19114 20455 20460
refl 20422
law 20462
subst 20425 20421 19114 20461 20463
* 20280 1
* 5 20456
= 20465 20466
spec 85 10925 19614
spec 20467 127 20468
subst 20420 20422 19115 20464 20469
refl 20417
law 20471
subst 20419 20411 19115 20470 20472
+ 1 20414
= 20415 20474
= 20413 1
* 10925 112
* 1 20477
* 20279 127
* 5 20479
= 20480 59
= 20479 1
* 3501 112
* 5 20483
* 7745 127
* 17 20485
= 20486 70
= 20485 1
* 379 11806
* 527 19764
= 20490 3310
refl 20489
law 20492
subst 20491 11806 11781 19767 20493
spec 8043 112 8044
subst 20488 20489 19570 20494 20495
subst 20488 19570 19105 19588 20496
refl 20484
law 20498
subst 20487 20483 19105 20497 20499
spec 20458 112 20459
subst 20482 20484 19106 20500 20501
refl 20478
law 20503
subst 20481 20477 19106 20502 20504
spec 20467 112 20468
subst 20476 20478 19107 20505 20506
refl 20412
law 20508
subst 20475 20410 19107 20507 20509
subst 20416 20417 20336 20473 20510
* 20280 128
+ 20413 20465
= 20512 20513
* 112 7754
* 17 20515
* 20516 8
* 20516 5
* 20516 1
+ 20518 20519
= 20517 20520
all 20521
spec 74 20273 3123
spec 20522 112 20523
spec 20514 127 20524
subst 20409 20412 20336 20511 20525
refl 20357
law 20527
subst 20408 20355 20336 20526 20528
subst 20361 20362 20337 20406 20529
* 20281 1
+ 20465 19776
= 20531 20532
+ 20516 5
* 20534 1
+ 20519 59
= 20535 20536
all 20537
spec 80 20273 3123
spec 20538 19741 20539
spec 20533 20277 20540
subst 20335 20357 20337 20530 20541
subst 20335 20337 19228 20354 20542
refl 20332
law 20544
subst 20334 20326 19228 20543 20545
+ 1 20329
= 20330 20547
= 20328 1
* 20128 112
+ 20550 20135
* 13765 127
+ 20552 20137
= 20553 1
+ 19104 20135
+ 19139 20137
= 20556 19173
refl 20555
law 20558
subst 20557 20135 19112 20166 20559
= 20553 20170
= 20552 1
* 1 19650
* 6036 127
* 5 20564
= 20565 59
= 20564 1
subst 20567 19644 19103 19649 19651
refl 20563
law 20569
subst 20566 19650 19103 20568 20570
spec 20163 112 20164
subst 20562 20563 19104 20571 20572
refl 20551
law 20574
subst 20561 20550 19104 20573 20575
subst 20554 20555 20307 20560 20576
* 13765 128
+ 20552 20161
= 20578 20579
* 13773 8
* 13773 5
* 13773 1
+ 20582 20583
= 20581 20584
all 20585
spec 74 20128 3123
spec 20586 112 20587
spec 20580 127 20588
subst 20549 20551 20307 20577 20589
refl 20327
law 20591
subst 20548 20325 20307 20590 20592
subst 20331 20332 20308 20546 20593
* 20282 1
+ 20161 20531
= 20595 20596
+ 13773 5
* 20598 1
+ 20583 59
= 20599 20600
all 20601
spec 80 20128 3123
spec 20602 20274 20603
spec 20597 20277 20604
subst 20306 20327 20308 20594 20605
subst 20306 20308 19153 20324 20606
refl 20303
law 20608
subst 20305 20297 19153 20607 20609
+ 1 20300
= 20301 20611
= 20299 1
+ 19746 20134
+ 19749 11993
= 20615 1
+ 19102 20134
+ 19137 11993
= 20618 19166
refl 20617
law 20620
subst 20619 20134 19110 20172 20621
+ 1 11993
= 20615 20623
refl 20614
law 20625
subst 20624 19746 19102 19791 20626
subst 20616 20617 20286 20622 20627
* 9232 128
+ 19749 19787
= 20629 20630
* 9978 8
+ 10002 9982
= 20632 20633
all 20634
spec 74 64 3123
spec 20635 112 20636
spec 20631 127 20637
subst 20613 20614 20286 20628 20638
refl 20298
law 20640
subst 20612 20296 20286 20639 20641
subst 20302 20303 20287 20610 20642
* 20283 1
+ 19787 20595
= 20644 20645
spec 19803 20275 19804
spec 20646 20277 20647
subst 20285 20298 20287 20643 20648
subst 20285 20287 19124 20295 20649
* 20276 1062
* 20283 1829
= 20652 20644
= 2359 4342
spec 15 127 3123
spec 20654 112 20655
refl 20651
law 20657
subst 20653 1062 20277 20656 20658
* 1 1829
= 18450 20660
= 18449 1
* 19810 20185
* 12055 19810
= 20664 1
+ 20129 20274
+ 20131 1
+ 13765 1
+ 9232 20668
= 20667 20669
+ 19799 1
+ 9978 8
= 20671 20672
all 20673
spec 23 64 3123
spec 20674 20128 20675
spec 20670 20274 20676
* 990 20185
+ 20186 20678
* 10929 19810
+ 20187 20680
= 20681 1
+ 20129 20678
+ 20131 20680
= 20684 20667
= 20680 1
+ 19741 20273
+ 11787 1
+ 1 11787
= 20688 20689
spec 15 19741 3123
spec 20690 20273 20691
* 990 3323
+ 19611 20693
* 10929 990
+ 12060 20695
= 20696 1
+ 19741 20693
+ 11787 20695
= 20699 20688
= 20695 1
* 5 19985
* 5 7745
* 17 20703
= 20704 1
* 64 3501
spec 19789 3501 19790
* 59 3501
* 69 7745
* 1 7745
= 20709 20710
refl 20708
law 20712
subst 20711 59 64 19826 20713
= 1 20709
spec 84 3501 19831
subst 20715 20708 20702 20716 20713
subst 20705 20708 20706 20714 20717
subst 20705 20706 20273 20707 20718
* 527 3323
* 5 20720
* 534 990
* 17 20722
= 20723 70
= 20722 1
* 1 2350
* 5 3434
= 20727 59
refl 20726
law 20729
subst 20728 2350 3501 8052 20730
* 3509 379
spec 20002 379 20003
* 3310 379
* 3587 527
= 20735 3509
refl 20734
law 20737
subst 20736 3310 3509 19837 20738
= 1 20735
spec 3590 379 20013
subst 20740 20734 20720 20741 20738
subst 20725 20734 20732 20739 20742
subst 20725 20732 20726 20733 20743
subst 20725 20726 19985 20731 20744
refl 20721
law 20746
subst 20724 20720 19985 20745 20747
spec 10940 3323 10941
subst 20701 20721 20702 20748 20749
subst 20701 20702 20273 20719 20750
refl 20698
law 20752
subst 20700 20693 20273 20751 20753
+ 1 20695
= 20696 20755
refl 20694
law 20757
subst 20756 19611 19741 19843 20758
subst 20697 20698 20687 20754 20759
* 10929 8
+ 12060 10938
= 20761 20762
* 11789 8
* 11789 5
+ 20765 12016
= 20764 20766
all 20767
spec 74 990 3123
spec 20768 1 20769
spec 20763 3323 20770
subst 20686 20694 20687 20760 20771
subst 20686 20687 20274 20692 20772
refl 20683
law 20774
subst 20685 20678 20274 20773 20775
+ 1 20680
= 20681 20777
refl 20679
law 20779
subst 20778 20186 20129 20225 20780
subst 20682 20683 20666 20776 20781
spec 19855 20185 19856
subst 20665 20679 20666 20782 20783
subst 20665 20666 20276 20677 20784
* 19810 17823
* 12055 1143
= 20787 19853
refl 20786
law 20789
subst 20788 17823 20185 20250 20790
* 1 1143
= 18449 20792
refl 17824
law 20794
subst 20793 1143 19810 19882 20795
subst 20662 20786 20663 20791 20796
subst 20662 20663 20276 20785 20797
refl 17825
law 20799
subst 20661 17824 20276 20798 20800
subst 18451 20651 20278 20659 20801
subst 18451 20278 19124 20650 20802
subst 18451 19124 18458 20272 20803
subst 18451 18458 11755 19101 20804
mp 17826 18448 20805
mp 17822 3123 20806
intro 20807
gen 20808
mp 11649 11650 20809
intro 20810
dne 20811
mp 17791 3123 20812
intro 20813
gen 20814
mp 11649 11650 20815
intro 20816
dne 20817
mp 17758 3123 20818
intro 20819
gen 20820
mp 11649 11650 20821
intro 20822
dne 20823
intro 20824
intro 20825
intro 20826
gen 20827
gen 20828
gen 20829
gen 20830
gen 20831
mp 1867 17733 20832
intro 20833
mp 1381 3123 3123
intro 20835
intro 20836
mp 1383 3123 20837
intro 20838
dne 20839
spec 1276 112 3123
mp 1204 20841 3123
intro 20842
mp 1278 20840 20843
= 17402 112
= 17403 127
* 2930 534
= 20847 379
* 2463 705
= 20849 527
* 2350 794
= 20851 1
= 1 534
= 5937 1292
imp 20854 89
all 20855
imp 20856 89
+ 1297 794
= 17 20858
imp 20859 89
all 20860
imp 20861 89
imp 20862 89
imp 20857 20863
imp 20864 89
imp 20865 89
imp 1288 20866
imp 20867 89
imp 20868 89
imp 748 20869
imp 20870 89
imp 20871 89
all 20872
imp 20873 89
imp 20874 89
all 20875
imp 20876 89
= 7269 9564
imp 20878 89
all 20879
imp 20880 89
+ 9569 1064
= 17 20882
imp 20883 89
all 20884
imp 20885 89
imp 20886 89
imp 20881 20887
imp 20888 89
imp 20889 89
imp 9563 20890
imp 20891 89
imp 20892 89
imp 748 20893
imp 20894 89
imp 20895 89
all 20896
imp 20897 89
imp 20898 89
all 20899
imp 20900 89
= 680 9564
imp 20902 89
all 20903
imp 20904 89
+ 9569 112
= 17 20906
imp 20907 89
all 20908
imp 20909 89
imp 20910 89
imp 20905 20911
imp 20912 89
imp 20913 89
imp 9563 20914
imp 20915 89
imp 20916 89
imp 748 20917
imp 20918 89
imp 20919 89
all 20920
imp 20921 89
imp 20922 89
all 20923
imp 20924 89
imp 20925 4350
imp 20901 20926
= 680 7146
imp 20928 89
all 20929
imp 20930 89
+ 7151 112
= 17 20932
imp 20933 89
all 20934
imp 20935 89
imp 20936 89
imp 20931 20937
imp 20938 89
imp 20939 89
imp 7143 20940
imp 20941 89
imp 20942 89
imp 748 20943
imp 20944 89
imp 20945 89
all 20946
imp 20947 89
imp 20948 89
all 20949
imp 20950 89
imp 20951 104
imp 9737 20952
all 20953
spec 1584 1064 3123
spec 20954 527 20955
spec 20927 17 20956
mp 20877 20957 3123
mp 1317 20958 3123
refl 527
law 20960
subst 20853 527 17 20959 20961
* 3323 794
= 20963 112
= 3022 1329
imp 20965 89
all 20966
imp 20967 89
+ 1334 705
= 17 20969
imp 20970 89
all 20971
imp 20972 89
imp 20973 89
imp 20968 20974
imp 20975 89
imp 20976 89
imp 1325 20977
imp 20978 89
imp 20979 89
imp 748 20980
imp 20981 89
imp 20982 89
all 20983
imp 20984 89
imp 20985 89
all 20986
imp 20987 89
= 680 1292
imp 20989 89
all 20990
imp 20991 89
+ 1297 112
= 17 20993
imp 20994 89
all 20995
imp 20996 89
imp 20997 89
imp 20992 20998
imp 20999 89
imp 21000 89
imp 1288 21001
imp 21002 89
imp 21003 89
imp 748 21004
imp 21005 89
imp 21006 89
all 21007
imp 21008 89
imp 21009 89
all 21010
imp 21011 89
= 527 1
imp 21012 21013
imp 20877 21014
imp 20925 104
imp 9589 21016
all 21017
spec 1584 794 3123
spec 21018 379 21019
spec 21015 5 21020
mp 20988 21021 3123
mp 1354 21022 3123
subst 11416 379 5 21023 11418
* 70 794
= 21025 112
= 1267 1656
imp 21027 89
all 21028
imp 21029 89
+ 1661 534
= 17 21031
imp 21032 89
all 21033
imp 21034 89
imp 21035 89
imp 21030 21036
imp 21037 89
imp 21038 89
imp 1653 21039
imp 21040 89
imp 21041 89
imp 748 21042
imp 21043 89
imp 21044 89
all 21045
imp 21046 89
imp 21047 89
all 21048
imp 21049 89
= 3022 1621
imp 21051 89
all 21052
imp 21053 89
+ 1626 705
= 17 21055
imp 21056 89
all 21057
imp 21058 89
imp 21059 89
imp 21054 21060
imp 21061 89
imp 21062 89
imp 1618 21063
imp 21064 89
imp 21065 89
imp 748 21066
imp 21067 89
imp 21068 89
all 21069
imp 21070 89
imp 21071 89
all 21072
imp 21073 89
imp 3261 4234
imp 21074 21075
imp 13173 104
imp 1354 21077
all 21078
spec 1584 534 3123
spec 21079 127 21080
spec 21076 1 21081
mp 21050 21082 3123
+ 794 534
= 1279 21084
= 4339 11955
= 127 705
imp 21086 21087
spec 4345 534 4346
spec 21088 794 21089
+ 1064 127
= 21091 1
+ 1064 705
= 1 21093
refl 21084
law 21095
subst 21094 21084 1064 3123 21096
subst 21092 1064 21084 21097 3123
mp 21085 21090 21098
subst 4987 112 534 21099 3123
mp 3281 21083 21100
subst 4352 127 1 21101 4354
subst 21026 1 127 21102 3123
subst 20964 5 379 21024 21103
subst 20852 17 527 20962 21104
intro 21105
mp 1356 3123 3123
intro 21107
intro 21108
mp 1358 3123 21109
intro 21110
dne 21111
mp 1356 21106 21112
intro 21113
mp 1169 3123 3123
intro 21115
intro 21116
mp 1358 3123 21117
intro 21118
dne 21119
mp 1169 21114 21120
intro 21121
mp 1359 3123 3123
intro 21123
intro 21124
mp 1361 3123 21125
intro 21126
dne 21127
mp 1359 21122 21128
intro 21129
mp 1354 3123 3123
intro 21131
intro 21132
mp 1361 3123 21133
intro 21134
dne 21135
mp 1354 21130 21136
intro 21137
mp 1362 3123 3123
intro 21139
intro 21140
mp 1364 3123 21141
intro 21142
dne 21143
mp 1362 21138 21144
intro 21145
mp 1317 3123 3123
intro 21147
intro 21148
mp 1364 3123 21149
intro 21150
dne 21151
mp 1317 21146 21152
intro 21153
mp 1365 3123 3123
intro 21155
intro 21156
mp 1367 3123 21157
intro 21158
dne 21159
mp 1365 21154 21160
intro 21161
mp 1280 3123 3123
intro 21163
intro 21164
mp 1367 3123 21165
intro 21166
dne 21167
mp 1280 21162 21168
intro 21169
mp 1368 21170 3123
mp 20850 3123 21171
intro 21172
gen 21173
mp 1370 3123 21174
intro 21175
dne 21176
mp 20848 3123 21177
intro 21178
gen 21179
mp 1373 3123 21180
intro 21181
dne 21182
mp 20846 3123 21183
intro 21184
gen 21185
mp 1376 3123 21186
intro 21187
dne 21188
mp 20845 3123 21189
intro 21190
gen 21191
mp 1379 20844 21192
intro 21193
dne 21194
intro 21195
intro 21196
intro 21197
intro 21198
intro 21199
gen 21200
gen 21201
gen 21202
gen 21203
gen 21204
gen 21205
gen 21206
mp 1597 20834 21207
intro 21208
imp 2300 14618
imp 21210 89
imp 21211 89
imp 748 21212
imp 21213 89
imp 21214 89
all 21215
imp 21216 89
imp 21217 89
all 21218
imp 21219 89
imp 2311 104
imp 21220 21221
all 21222
all 21223
imp 1584 21224
all 21225
imp 1047 104
imp 1452 21227
all 21228
all 21229
ind 1584
subst 2947 51 1 17670 4954
intro 21232
intro 21233
gen 21234
gen 21235
mp 21230 21231 21236
= 17 303
imp 21238 89
imp 1169 21239
imp 21240 89
imp 21241 89
all 21242
= 5 586
imp 21244 89
imp 11705 21245
imp 21246 89
imp 21247 89
all 21248
imp 21249 89
imp 14336 21250
spec 1555 17 3123
spec 21251 5 21252
mp 21220 21253 3123
= 17 586
imp 21255 89
imp 11705 21256
imp 21257 89
imp 21258 89
all 21259
= 5 17823
imp 21261 89
imp 11647 21262
imp 21263 89
imp 21264 89
all 21265
imp 21266 89
imp 14362 21267
spec 1555 112 3123
spec 21268 5 21269
mp 14312 21270 3123
= 14900 1
mp 21255 3123 3123
intro 21273
intro 21274
mp 21257 3123 21275
intro 21276
dne 21277
subst 3904 17 586 21278 3906
= 14900 17823
imp 11647 2947
imp 1100 21281
imp 9355 104
imp 1963 21283
all 21284
spec 21285 5 3123
spec 21282 1 21286
= 112 583
imp 21288 89
imp 1135 21289
mp 1135 3123 3123
intro 21291
intro 21292
mp 21290 3123 21293
intro 21294
dne 21295
mp 1135 21287 21296
mp 11705 3123 3123
intro 21298
intro 21299
mp 21257 3123 21300
intro 21301
dne 21302
mp 11705 21297 21303
refl 583
law 21305
subst 21280 5 1 21304 21306
subst 21272 586 17 21279 21307
mp 21288 3123 3123
intro 21309
intro 21310
mp 21290 3123 21311
intro 21312
dne 21313
subst 3100 583 17 21308 21314
mp 3963 3123 21315
intro 21316
gen 21317
mp 21260 21271 21318
intro 21319
dne 21320
mp 37 3123 21321
intro 21322
gen 21323
mp 21243 21254 21324
intro 21325
dne 21326
intro 21327
intro 21328
gen 21329
gen 21330
intro 21331
gen 21332
mp 21226 21237 21333
mp 1585 21209 21334
intro 21335
imp 21243 89
= 112 586
imp 21338 89
imp 11705 21339
imp 21340 89
imp 21341 89
all 21342
imp 21343 89
= 127 17823
imp 21345 89
imp 11647 21346
imp 21347 89
imp 21348 89
all 21349
imp 21350 89
spec 21349 1 3123
= 527 764
imp 21353 89
all 21354
imp 21355 89
imp 21356 89
imp 762 21357
imp 21358 89
imp 14952 21359
imp 1139 21360
all 21361
all 21362
imp 21363 14976
imp 21364 89
imp 21365 89
imp 14945 21366
imp 21367 89
imp 21368 89
all 21369
imp 21370 89
spec 11703 17 3123
= 755 15001
imp 21373 89
all 21374
imp 21375 89
+ 15006 753
= 379 21377
imp 21378 89
all 21379
imp 21380 89
imp 21381 89
imp 21376 21382
imp 21383 89
imp 818 21384
imp 1515 21385
all 21386
all 21387
imp 21388 14915
imp 21389 89
imp 21390 89
imp 14999 21391
imp 21392 89
spec 21369 5 3123
+ 4962 1
= 21395 15045
imp 21396 89
all 21397
imp 21398 89
+ 15050 2340
= 527 21400
imp 21401 89
all 21402
imp 21403 89
imp 21404 89
imp 21399 21405
imp 21406 89
imp 15042 21407
imp 15029 21408
= 755 15062
imp 21410 89
all 21411
imp 21412 89
+ 15067 753
= 534 21414
imp 21415 89
all 21416
imp 21417 89
imp 21418 89
imp 21413 21419
imp 21420 89
imp 543 21421
imp 4602 21422
all 21423
spec 21424 5 3123
spec 21409 1 21425
mp 2259 21426 15099
mp 818 21427 3123
intro 21428
intro 21429
gen 21430
gen 21431
mp 21388 3123 21432
mp 14914 21433 3123
intro 21434
mp 21390 15025 21435
intro 21436
mp 21393 21394 21437
intro 21438
mp 21371 21372 21439
intro 21440
mp 11705 3123 21441
+ 1520 1
= 21443 15117
imp 21444 89
all 21445
imp 21446 89
+ 15122 1519
= 112 21448
imp 21449 89
all 21450
imp 21451 89
imp 21452 89
imp 21447 21453
imp 21454 89
spec 15171 586 15240
mp 15142 21456 3123
+ 1144 1
= 21458 15144
imp 21459 89
all 21460
imp 21461 89
+ 15149 1143
= 127 21463
imp 21464 89
all 21465
imp 21466 89
imp 21467 89
imp 21462 21468
imp 21469 89
imp 15263 21470
imp 15250 21471
imp 2259 21385
all 21473
spec 21474 127 3123
spec 21472 1 21475
mp 15246 21476 15282
mp 14914 21477 3123
mp 21455 21457 21478
mp 21338 21442 21479
intro 21480
mp 21341 21352 21481
intro 21482
mp 21351 3123 21483
intro 21484
gen 21485
mp 14916 14930 21486
intro 21487
dne 21488
intro 21489
mp 1501 3123 15299
intro 21491
dne 21492
mp 1499 21490 21493
intro 21494
mp 851 3123 3123
intro 21496
intro 21497
mp 1501 3123 21498
intro 21499
dne 21500
mp 851 21495 21501
intro 21502
mp 1502 3123 3123
intro 21504
intro 21505
mp 1504 3123 21506
intro 21507
dne 21508
mp 1502 21503 21509
intro 21510
mp 1504 3123 15323
intro 21512
dne 21513
mp 748 21511 21514
intro 21515
mp 1505 21516 3123
mp 21344 3123 21517
intro 21518
gen 21519
mp 1507 3123 21520
intro 21521
dne 21522
mp 21337 3123 21523
intro 21524
gen 21525
mp 1510 3123 21526
intro 21527
dne 21528
intro 21529
gen 21530
gen 21531
mp 1556 21336 21532
intro 21533
imp 204 89
spec 574 1 3123
spec 573 5 21536
mp 21535 21537 3123
mp 186 3123 21538
intro 21539
dne 21540
intro 21541
gen 21542
gen 21543
mp 1487 21534 21544
intro 21545
imp 752 1401
= 2 17
imp 21548 89
all 21549
imp 21550 89
= 1403 379
imp 1100 1461
imp 21553 89
imp 21554 89
imp 21552 21555
imp 21556 89
imp 21557 89
all 21558
imp 21559 89
imp 21560 89
all 21561
imp 21562 89
imp 21563 89
all 21564
imp 21565 89
imp 21566 89
all 21567
imp 21568 89
imp 21551 21569
imp 21570 89
imp 21547 21571
imp 21572 89
* 55 51
= 21574 1
+ 0 5
= 21576 5
+ 0 17
= 21578 17
= 21574 5
= 680 0
imp 21581 89
all 21582
imp 21583 89
imp 21584 1401
= 1403 527
imp 1240 1461
imp 21587 89
imp 21588 89
imp 21586 21589
imp 21590 89
imp 21591 89
all 21592
imp 21593 89
imp 21594 89
all 21595
imp 21596 89
imp 21597 89
all 21598
imp 21599 89
imp 21600 89
all 21601
imp 21602 89
imp 3937 21603
imp 21604 89
imp 21585 21605
imp 21606 89
imp 21580 21607
imp 1545 21608
imp 787 21609
imp 1580 21610
imp 21579 21611
= 1403 112
= 577 0
imp 21614 89
all 21615
imp 21616 89
imp 21617 1401
= 1403 534
imp 1939 1461
imp 21620 89
imp 21621 89
imp 21619 21622
imp 21623 89
imp 21624 89
all 21625
imp 21626 89
imp 21627 89
all 21628
imp 21629 89
imp 21630 89
all 21631
imp 21632 89
imp 21633 89
all 21634
imp 21635 89
imp 3794 21636
imp 21637 89
imp 21618 21638
imp 21639 89
imp 1454 21640
imp 1169 21641
imp 1452 21642
imp 17137 21643
imp 21613 21644
all 21645
+ 0 127
= 21647 127
= 1072 0
imp 21649 89
all 21650
imp 21651 89
imp 21652 1401
= 1403 705
imp 1646 1461
imp 21655 89
imp 21656 89
imp 21654 21657
imp 21658 89
imp 21659 89
all 21660
imp 21661 89
imp 21662 89
all 21663
imp 21664 89
imp 21665 89
all 21666
imp 21667 89
imp 21668 89
all 21669
imp 21670 89
imp 11582 21671
imp 21672 89
imp 21653 21673
imp 21674 89
imp 1454 21675
imp 11705 21676
imp 1452 21677
imp 1428 21678
imp 21648 21679
all 21680
all 21681
= 3050 0
imp 21683 89
all 21684
imp 21685 89
imp 21686 1401
= 1403 794
imp 6906 1461
imp 21689 89
imp 21690 89
imp 21688 21691
imp 21692 89
imp 21693 89
all 21694
imp 21695 89
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
all 21700
imp 21701 89
imp 21702 89
all 21703
imp 21704 89
imp 10885 21705
imp 21706 89
imp 21687 21707
imp 21708 89
imp 1454 21709
imp 1169 21710
imp 1452 21711
imp 1100 21712
imp 21552 21713
all 21714
all 21715
all 21716
= 1267 0
imp 21718 89
all 21719
imp 21720 89
imp 21721 1272
= 1403 1064
imp 1452 1360
imp 21724 89
imp 21725 89
imp 1317 21726
imp 21727 89
imp 21728 89
imp 21723 21729
imp 21730 89
imp 21731 89
all 21732
imp 21733 89
imp 21734 89
all 21735
imp 21736 89
imp 21737 89
all 21738
imp 21739 89
imp 21740 89
all 21741
imp 21742 89
imp 10871 21743
imp 21744 89
imp 21722 21745
imp 21746 89
imp 1266 21747
imp 1169 21748
imp 1452 21749
imp 1240 21750
imp 21586 21751
all 21752
all 21753
all 21754
all 21755
spec 17351 0 17352
spec 21756 51 21757
spec 21717 5 21758
spec 21682 1 21759
spec 21646 51 21760
spec 21612 1 21761
spec 3 5 3123
mp 21577 21762 21763
mp 843 21764 3123
mp 787 21765 3123
mp 843 21766 3123
* 734 51
= 21768 1
= 21768 52
refl 21574
law 21771
subst 21770 55 1 20239 21772
subst 21769 52 1 17368 21773
mp 21575 21767 21774
mp 21573 3123 21775
intro 21776
gen 21777
mp 887 17067 21778
intro 21779
dne 21780
gen 21781
mp 1483 21546 21782
intro 21783
spec 181 527 3123
= 3022 5
imp 21786 89
all 21787
imp 21788 89
imp 11370 21789
imp 16459 21790
= 5937 17
imp 21792 89
all 21793
imp 21794 89
= 5937 5
imp 21796 89
all 21797
imp 21798 89
imp 108 21799
imp 21795 21800
all 21801
spec 125 844 3123
spec 21802 379 21803
spec 21791 527 21804
mp 1271 21805 3123
mp 1278 21806 20843
mp 17271 21785 21807
intro 21808
dne 21809
intro 21810
mp 1273 3123 21811
+ 705 527
= 21813 794
imp 9355 2430
imp 21815 89
imp 21816 89
imp 2427 21817
imp 21818 89
imp 21819 89
imp 6906 21820
imp 21821 89
imp 21822 89
imp 21814 21823
imp 21824 89
imp 21825 89
all 21826
imp 21827 89
imp 21828 89
all 21829
imp 21830 89
imp 21831 89
all 21832
imp 21833 89
spec 1378 112 3123
+ 534 379
= 21836 705
= 1267 1621
imp 21838 89
all 21839
imp 21840 89
+ 1626 534
= 17 21842
imp 21843 89
all 21844
imp 21845 89
imp 21846 89
imp 21841 21847
imp 21848 89
imp 21849 89
imp 1618 21850
imp 21851 89
imp 21852 89
imp 748 21853
imp 21854 89
imp 21855 89
all 21856
imp 21857 89
imp 21858 89
all 21859
imp 21860 89
imp 18727 89
imp 11647 21862
imp 21863 89
imp 21864 89
imp 1681 21865
imp 21866 89
imp 21867 89
imp 21861 21868
imp 21869 89
imp 21870 89
imp 21837 21871
imp 21872 89
imp 21873 89
all 21874
imp 21875 89
imp 21876 89
all 21877
imp 21878 89
spec 21832 17 3123
= 15837 534
= 3050 1656
imp 21882 89
all 21883
imp 21884 89
+ 1661 527
= 17 21886
imp 21887 89
all 21888
imp 21889 89
imp 21890 89
imp 21885 21891
imp 21892 89
imp 21893 89
imp 1653 21894
imp 21895 89
imp 21896 89
imp 748 21897
imp 21898 89
imp 21899 89
all 21900
imp 21901 89
imp 21902 89
all 21903
imp 21904 89
imp 18719 89
imp 11705 21906
imp 21907 89
imp 21908 89
imp 1240 21909
imp 21910 89
imp 21911 89
imp 21905 21912
imp 21913 89
imp 21914 89
imp 21881 21915
imp 21916 89
imp 21917 89
all 21918
imp 21919 89
spec 21877 5 3123
spec 21918 1 3123
mp 1204 3123 3123
mp 1240 3123 3123
mp 1264 3123 3123
mp 1266 21115 3123
intro 21926
mp 1760 21925 21927
intro 21928
mp 1877 21924 21929
intro 21930
mp 1880 21923 21931
intro 21932
mp 1883 21922 21933
intro 21934
mp 21920 21921 21935
intro 21936
mp 21879 21880 21937
intro 21938
mp 21834 21835 21939
intro 21940
intro 21941
mp 1381 21812 21942
intro 21943
intro 21944
intro 21945
intro 21946
intro 21947
intro 21948
gen 21949
gen 21950
gen 21951
gen 21952
gen 21953
gen 21954
gen 21955
mp 1396 21784 21956
intro 21957
intro 3802
mp 1061 3123 21959
spec 181 5 3123
imp 108 4386
imp 1874 21962
spec 15093 1 15094
spec 21963 5 21964
mp 186 21965 3123
mp 204 21966 3123
mp 17071 21961 21967
intro 21968
dne 21969
intro 21970
mp 1196 21960 21971
intro 21972
intro 21973
gen 21974
gen 21975
mp 1202 21958 21976
intro 21977
imp 287 279
spec 206 5 3123
spec 21979 1 21980
mp 200 21981 3123
imp 1913 387
imp 132 191
imp 21984 89
imp 21983 21985
imp 21986 89
imp 21987 89
all 21988
imp 21989 89
spec 21988 1 3123
intro 3123
mp 1050 3123 21992
mp 117 3123 3123
intro 21994
dne 21995
intro 21996
mp 1051 21993 21997
intro 21998
mp 1054 21991 21999
intro 22000
mp 21990 3123 22001
intro 22002
gen 22003
mp 203 21982 22004
intro 22005
dne 22006
mp 1057 3123 22007
intro 22008
= 3818 5
imp 204 22010
imp 108 1060
imp 22012 89
imp 22011 22013
imp 22014 89
spec 1055 0 3123
= 17104 1
spec 214 1 3123
spec 213 5 22018
mp 204 22019 3123
mp 108 22020 3123
add0 1
law 22022
subst 22017 1 5 22021 22023
intro 22024
mp 22011 3123 22025
mp 22012 22026 21959
intro 22027
mp 22015 22016 22028
intro 22029
mp 1057 3123 22030
intro 22031
mp 200 22009 22032
intro 22033
dne 22034
gen 22035
gen 22036
mp 1059 21978 22037
intro 22038
= 5 51
= 17 51
= 577 14986
imp 22042 89
all 22043
imp 22044 89
+ 14991 127
= 112 22046
imp 22047 89
all 22048
imp 22049 89
imp 22050 89
imp 22045 22051
imp 22052 89
= 7 14986
imp 22054 89
all 22055
imp 22056 89
+ 14991 5
= 112 22058
imp 22059 89
all 22060
imp 22061 89
imp 22062 89
imp 22057 22063
imp 22064 89
imp 22065 3315
imp 22053 22066
s 12122
= 169 22068
imp 22069 89
all 22070
imp 22071 89
* 1 22068
+ 22073 17
= 127 22074
imp 22075 89
all 22076
imp 22077 89
imp 22078 89
imp 22072 22079
imp 22080 89
= 7 22068
imp 22082 89
all 22083
imp 22084 89
+ 22073 5
= 127 22086
imp 22087 89
all 22088
imp 22089 89
imp 22090 89
imp 22085 22091
imp 22092 89
imp 22093 104
imp 22081 22094
all 22095
= 527 477
imp 22097 89
all 22098
imp 22099 89
imp 22100 89
imp 475 22101
imp 22102 89
= 527 632
imp 22104 89
all 22105
imp 22106 89
imp 22107 89
imp 631 22108
imp 22109 89
imp 22110 104
imp 22103 22111
all 22112
all 22113
all 22114
spec 645 5 3123
spec 22115 1 22116
spec 643 0 22117
spec 22096 17 22118
spec 22067 51 22119
mp 1020 22120 3123
mp 748 22121 3123
intro 22122
mp 1020 3123 3123
intro 22124
intro 22125
mp 1037 3123 22126
intro 22127
dne 22128
mp 1020 22123 22129
intro 22130
mp 775 3123 3123
intro 22132
intro 22133
mp 1037 3123 22134
intro 22135
dne 22136
mp 775 22131 22137
intro 22138
mp 1038 3123 3123
intro 22140
intro 22141
mp 1040 3123 22142
intro 22143
dne 22144
mp 1038 22139 22145
intro 22146
mp 1040 3123 15323
intro 22148
dne 22149
mp 748 22147 22150
intro 22151
mp 1041 22152 3123
mp 22041 3123 22153
intro 22154
gen 22155
mp 1043 3123 22156
intro 22157
dne 22158
mp 22040 3123 22159
intro 22160
gen 22161
mp 1046 3123 22162
intro 22163
dne 22164
intro 22165
gen 22166
mp 1049 22039 22167
intro 22168
mp 1022 3123 22126
intro 22170
dne 22171
mp 1020 22123 22172
intro 22173
mp 1008 3123 3123
intro 22175
intro 22176
mp 1022 3123 22177
intro 22178
dne 22179
mp 1008 22174 22180
intro 22181
mp 1023 3123 3123
intro 22183
intro 22184
mp 1025 3123 22185
intro 22186
dne 22187
mp 1023 22182 22188
intro 22189
mp 1025 3123 15323
intro 22191
dne 22192
mp 748 22190 22193
intro 22194
mp 1026 22195 3123
mp 22041 3123 22196
intro 22197
gen 22198
mp 1028 3123 22199
intro 22200
dne 22201
mp 22040 3123 22202
intro 22203
gen 22204
mp 1031 3123 22205
intro 22206
dne 22207
intro 22208
gen 22209
gen 22210
mp 1036 22169 22211
intro 22212
imp 2196 89
all 22214
imp 22215 89
imp 987 22216
all 22217
imp 1032 89
all 22219
imp 22220 89
ind 987
spec 22219 51 3123
spec 919 1 3123
mp 919 22223 22224
intro 22225
mp 22221 22222 22226
imp 2289 89
all 22228
imp 22229 89
spec 22228 3392 3123
s 11781
+ 22232 1
= 22233 2264
imp 22234 89
all 22235
imp 22236 89
+ 2269 11781
= 17 22238
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
imp 22237 22243
imp 22244 89
imp 22245 89
imp 2262 22246
imp 22247 89
imp 22248 89
imp 748 22249
imp 22250 89
imp 22251 89
all 22252
imp 22253 89
imp 22254 89
all 22255
imp 22256 89
imp 2226 22257
imp 698 4484
all 22259
all 22260
imp 22261 832
imp 22262 89
imp 22263 89
imp 748 22264
imp 22265 89
imp 22266 89
all 22267
imp 22268 89
imp 22269 89
all 22270
imp 22271 89
= 14522 857
imp 22273 89
all 22274
imp 22275 89
+ 862 13772
= 17 22277
imp 22278 89
all 22279
imp 22280 89
imp 22281 89
imp 22276 22282
imp 22283 89
imp 22284 89
imp 4509 22285
imp 22286 89
imp 22287 89
imp 748 22288
imp 22289 89
imp 22290 89
all 22291
imp 22292 89
imp 22293 89
all 22294
imp 22295 89
imp 22272 22296
all 22297
spec 983 17 3123
spec 22298 5 22299
spec 22258 1 22300
mp 950 22301 3123
mp 980 22231 22302
intro 22303
mp 22230 3123 22304
intro 22305
gen 22306
mp 986 3123 22307
intro 22308
dne 22309
intro 22310
gen 22311
mp 22218 22227 22312
gen 22313
mp 989 22213 22314
intro 22315
s 2747
+ 22317 1
= 22318 14287
imp 22319 89
all 22320
imp 22321 89
+ 14292 2747
= 17 22323
imp 22324 89
all 22325
imp 22326 89
imp 22327 89
imp 22322 22328
imp 22329 89
imp 22330 89
imp 14437 22331
imp 22332 89
imp 22333 89
imp 748 22334
imp 22335 89
imp 22336 89
all 22337
imp 22338 89
imp 22339 89
all 22340
imp 22341 89
= 7 396
imp 22343 89
all 22344
imp 22345 89
* 1 396
+ 22347 5
= 527 22348
imp 22349 89
all 22350
imp 22351 89
imp 22352 89
imp 22346 22353
imp 22354 89
imp 22355 340
imp 14282 22356
all 22357
all 22358
imp 22359 89
imp 22330 22360
imp 22361 89
imp 22362 89
all 22363
imp 22364 89
imp 22365 89
all 22366
imp 543 340
imp 4602 22368
all 22369
all 22370
imp 22371 89
imp 14350 22372
imp 22373 89
imp 22374 89
all 22375
imp 22376 89
imp 22377 89
all 22378
imp 22379 89
= 794 707
imp 22381 89
all 22382
imp 22383 89
imp 22384 89
imp 704 22385
imp 22386 89
imp 22387 340
imp 698 22388
all 22389
all 22390
imp 22391 89
imp 694 22392
imp 22393 89
imp 22394 89
all 22395
imp 22396 89
imp 22397 89
all 22398
imp 22399 89
all 22400
all 22401
spec 730 5 3123
spec 22402 1 22403
spec 728 298 22404
spec 22380 3341 22405
s 8037
+ 22407 1
= 22408 4608
imp 22409 89
all 22410
imp 22411 89
+ 4613 8037
= 17 22413
imp 22414 89
all 22415
imp 22416 89
imp 22417 89
imp 22412 22418
imp 22419 89
imp 22420 89
imp 4605 22421
imp 22422 89
imp 22423 89
imp 748 22424
imp 22425 89
imp 22426 89
all 22427
imp 22428 89
imp 22429 89
all 22430
imp 22431 89
imp 16103 3172
all 22433
all 22434
+ 2874 1
= 22436 16108
imp 22437 89
all 22438
imp 22439 89
+ 16113 2873
= 17 22441
imp 22442 89
all 22443
imp 22444 89
imp 22445 89
imp 22440 22446
imp 22447 89
imp 22448 89
imp 22435 22449
imp 22450 89
imp 22451 89
imp 748 22452
imp 22453 89
imp 22454 89
all 22455
imp 22456 89
imp 22457 89
all 22458
imp 22459 89
= 112 741
imp 22461 89
all 22462
imp 22463 89
imp 22464 89
imp 739 22465
imp 22466 89
= 379 2842
imp 22468 89
all 22469
imp 22470 89
imp 22471 89
imp 2841 22472
imp 22473 89
imp 14923 22474
imp 4602 22475
all 22476
all 22477
= 112 22413
imp 22479 89
all 22480
imp 22481 89
imp 22482 89
imp 22412 22483
imp 22484 89
imp 22485 89
imp 22478 22486
imp 22487 89
imp 22488 89
imp 22467 22489
imp 22490 89
imp 22491 89
all 22492
imp 22493 89
spec 22458 5 3123
spec 22492 1 3123
= 733 22068
imp 22497 89
all 22498
imp 22499 89
+ 22073 51
= 127 22501
imp 22502 89
all 22503
imp 22504 89
imp 22505 89
imp 22500 22506
imp 22507 89
= 231 844
imp 22509 89
all 22510
imp 22511 89
= 231 1108
imp 22513 89
all 22514
imp 22515 89
= 7 2729
imp 22517 89
all 22518
imp 22519 89
+ 2734 5
= 379 22521
imp 22522 89
all 22523
imp 22524 89
imp 22525 89
imp 22520 22526
imp 22527 89
imp 22528 22065
imp 22516 22529
spec 22358 0 3123
spec 22530 51 22531
spec 235 379 3123
mp 22512 22532 22533
mp 22508 22534 3123
mp 748 3123 22535
= 5 534
imp 22537 89
* 756 379
s 22539
= 4471 22540
imp 22541 89
all 22542
imp 22543 89
* 1 22540
+ 22545 4469
= 527 22546
imp 22547 89
all 22548
imp 22549 89
imp 22550 89
imp 22544 22551
imp 22552 89
= 16089 1073
imp 22554 89
all 22555
imp 22556 89
= 15348 1213
imp 22558 89
all 22559
imp 22560 89
* 15043 527
s 22562
= 7 22563
imp 22564 89
all 22565
imp 22566 89
* 1 22563
+ 22568 5
= 534 22569
imp 22570 89
all 22571
imp 22572 89
imp 22573 89
imp 22567 22574
imp 22575 89
* 15043 127
s 22577
= 7 22578
imp 22579 89
all 22580
imp 22581 89
* 1 22578
+ 22583 5
= 379 22584
imp 22585 89
all 22586
imp 22587 89
imp 22588 89
imp 22582 22589
imp 22590 89
imp 22576 22591
imp 22561 22592
imp 714 22355
imp 16103 22594
all 22595
spec 22596 6 3123
spec 22593 7955 22597
= 15348 6
imp 22599 89
all 22600
imp 22601 89
imp 4386 22602
spec 175 6 3123
spec 22603 534 22604
mp 1139 22605 3123
mp 22557 22598 22606
* 298 527
s 22608
= 7 22609
imp 22610 89
all 22611
imp 22612 89
* 1 22609
+ 22614 5
= 534 22615
imp 22616 89
all 22617
imp 22618 89
imp 22619 89
imp 22613 22620
imp 22621 89
= 2837 22563
imp 22623 89
all 22624
imp 22625 89
+ 22568 2835
= 534 22627
imp 22628 89
all 22629
imp 22630 89
imp 22631 89
imp 22626 22632
imp 22633 89
imp 22622 22634
imp 4035 22635
* 756 534
s 22637
= 3159 22638
imp 22639 89
all 22640
imp 22641 89
* 1 22638
+ 22643 3157
= 705 22644
imp 22645 89
all 22646
imp 22647 89
imp 22648 89
imp 22642 22649
imp 22650 89
imp 714 22651
imp 1068 22652
all 22653
spec 22654 5 3123
spec 22636 1 22655
mp 1139 22656 3123
all 22596
imp 2060 804
all 22659
all 22660
= 680 1213
imp 22662 89
all 22663
imp 22664 89
imp 639 22622
imp 22665 22666
imp 22661 22667
* 168 794
s 22669
= 7 22670
imp 22671 89
all 22672
imp 22673 89
* 1 22670
+ 22675 5
= 1064 22676
imp 22677 89
all 22678
imp 22679 89
imp 22680 89
imp 22674 22681
imp 22682 89
imp 22683 714
imp 1726 22684
all 22685
all 22686
imp 22355 714
imp 16103 22688
imp 22687 22689
all 22690
* 168 1064
s 22692
= 7 22693
imp 22694 89
all 22695
imp 22696 89
* 1 22693
+ 22698 5
= 1205 22699
imp 22700 89
all 22701
imp 22702 89
imp 22703 89
imp 22697 22704
imp 22705 89
imp 22706 803
imp 526 22707
all 22708
all 22709
imp 543 803
imp 811 22711
imp 22710 22712
all 22713
all 22714
= 1064 536
imp 22716 89
all 22717
imp 22718 89
imp 22719 89
imp 533 22720
imp 22721 89
imp 5044 22722
imp 526 22723
all 22724
all 22725
= 705 658
imp 22727 89
all 22728
imp 22729 89
imp 22730 89
imp 656 22731
imp 22732 89
imp 22733 22683
imp 811 22734
imp 22726 22735
all 22736
all 22737
all 22738
* 168 1326
s 22740
= 7 22741
imp 22742 89
all 22743
imp 22744 89
* 1 22741
+ 22746 5
= 1289 22747
imp 22748 89
all 22749
imp 22750 89
imp 22751 89
imp 22745 22752
imp 22753 89
imp 22754 543
imp 526 22755
all 22756
all 22757
imp 818 22706
imp 811 22759
imp 22758 22760
all 22761
all 22762
all 22763
all 22764
= 1318 796
imp 22766 89
all 22767
imp 22768 89
imp 22769 89
imp 793 22770
imp 22771 89
imp 22772 543
imp 526 22773
all 22774
all 22775
= 1326 536
imp 22777 89
all 22778
imp 22779 89
imp 22780 89
imp 533 22781
imp 22782 89
imp 818 22783
imp 811 22784
imp 22776 22785
all 22786
all 22787
all 22788
all 22789
all 22790
spec 827 379 3123
spec 22791 127 22792
spec 22765 112 22793
spec 22739 17 22794
spec 22715 1108 22795
spec 22691 5 22796
spec 22668 1 22797
mp 22658 22798 3123
mp 14282 22799 3123
mp 340 22800 3123
mp 22355 22657 22801
mp 22553 22607 22802
intro 22803
= 25 705
imp 22805 89
all 22806
imp 22807 89
imp 2948 4386
imp 121 22809
spec 210 5 3123
spec 22810 534 22811
= 680 6
imp 22813 89
all 22814
imp 22815 89
imp 22816 121
spec 267 5 3123
spec 22817 534 22818
mp 14282 22819 3123
mp 22808 22812 22820
mp 22538 22821 3123
mp 1139 22804 22822
mp 4483 3123 22823
intro 22824
* 17 1064
s 22826
+ 22827 1
s 6
* 22829 127
s 22830
= 22828 22831
imp 22832 89
all 22833
imp 22834 89
* 1 22831
+ 22836 22826
= 379 22837
imp 22838 89
all 22839
imp 22840 89
imp 22841 89
imp 22835 22842
imp 22843 89
subst 4548 5 534 3123 4556
* 2064 127
s 22846
= 2837 22847
imp 22848 89
all 22849
imp 22850 89
* 1 22847
+ 22852 2835
= 379 22853
imp 22854 89
all 22855
imp 22856 89
imp 22857 89
imp 22851 22858
imp 22859 89
= 7 17827
imp 22861 89
all 22862
imp 22863 89
* 1 17827
+ 22865 5
= 127 22866
imp 22867 89
all 22868
imp 22869 89
imp 22870 89
imp 22864 22871
imp 22872 89
= 1267 17827
imp 22874 89
all 22875
imp 22876 89
+ 22865 534
= 127 22878
imp 22879 89
all 22880
imp 22881 89
imp 22882 89
imp 22877 22883
imp 22884 89
= 3022 17853
imp 22886 89
all 22887
imp 22888 89
* 1 17853
+ 22890 705
= 379 22891
imp 22892 89
all 22893
imp 22894 89
imp 22895 89
imp 22889 22896
imp 22897 89
= 7 17853
imp 22899 89
all 22900
imp 22901 89
+ 22890 5
= 379 22903
imp 22904 89
all 22905
imp 22906 89
imp 22907 89
imp 22902 22908
imp 22909 89
imp 22910 4350
imp 22898 22911
= 169 12160
imp 22913 89
all 22914
imp 22915 89
* 1 12160
+ 22917 17
= 527 22918
imp 22919 89
all 22920
imp 22921 89
imp 22922 89
imp 22916 22923
imp 22924 89
= 7 12160
imp 22926 89
all 22927
imp 22928 89
+ 22917 5
= 527 22930
imp 22931 89
all 22932
imp 22933 89
imp 22934 89
imp 22929 22935
imp 22936 89
imp 22937 104
imp 22925 22938
all 22939
= 169 22609
imp 22941 89
all 22942
imp 22943 89
+ 22614 17
= 534 22945
imp 22946 89
all 22947
imp 22948 89
imp 22949 89
imp 22944 22950
imp 22951 89
imp 22622 104
imp 22952 22953
all 22954
all 22955
= 705 477
imp 22957 89
all 22958
imp 22959 89
imp 22960 89
imp 475 22961
imp 22962 89
= 705 632
imp 22964 89
all 22965
imp 22966 89
imp 22967 89
imp 631 22968
imp 22969 89
imp 22970 104
imp 22963 22971
all 22972
all 22973
all 22974
spec 645 112 3123
spec 22975 17 22976
spec 22956 534 22977
spec 22940 527 22978
spec 22912 1 22979
* 1073 379
s 22981
= 1267 22982
imp 22983 89
all 22984
imp 22985 89
* 1 22982
+ 22987 534
= 527 22988
imp 22989 89
all 22990
imp 22991 89
imp 22992 89
imp 22986 22993
imp 22994 89
= 3022 1073
imp 22996 89
all 22997
imp 22998 89
= 5937 1213
imp 23000 89
all 23001
imp 23002 89
* 1213 527
s 23004
= 7 23005
imp 23006 89
all 23007
imp 23008 89
* 1 23005
+ 23010 5
= 534 23011
imp 23012 89
all 23013
imp 23014 89
imp 23015 89
imp 23009 23016
imp 23017 89
imp 23018 22910
imp 23003 23019
spec 22596 534 3123
spec 23020 527 23021
spec 92 1108 3123
mp 22999 23022 23023
mp 22995 23024 3123
mp 22885 22980 23025
= 169 440
imp 23027 89
all 23028
imp 23029 89
* 1 440
+ 23031 17
= 379 23032
imp 23033 89
all 23034
imp 23035 89
imp 23036 89
imp 23030 23037
imp 23038 89
subst 23039 5 534 3123 3123
mp 22873 23026 23040
subst 22860 527 1 23041 3123
subst 22844 534 5 22845 23042
mp 4483 3123 23043
intro 23044
mp 22538 22825 23045
intro 23046
dne 23047
intro 23048
intro 23049
gen 23050
gen 23051
mp 14437 3123 23052
mp 22330 23053 3123
intro 23054
mp 22333 22536 23055
intro 23056
mp 22336 22496 23057
intro 23058
mp 22494 22495 23059
intro 23060
intro 23061
mp 22359 3123 3123
intro 23063
intro 23064
mp 22361 3123 23065
intro 23066
dne 23067
mp 22359 23062 23068
intro 23069
mp 22330 3123 3123
intro 23071
intro 23072
mp 22361 3123 23073
intro 23074
dne 23075
mp 22330 23070 23076
intro 23077
mp 22362 23078 3123
mp 22460 3123 23079
intro 23080
gen 23081
mp 22364 3123 23082
intro 23083
dne 23084
mp 22432 3123 23085
intro 23086
gen 23087
mp 22367 22406 23088
intro 23089
dne 23090
intro 23091
mp 694 3123 3123
intro 23093
intro 23094
mp 940 3123 23095
intro 23096
dne 23097
mp 694 23092 23098
intro 23099
mp 939 3123 3123
intro 23101
intro 23102
mp 940 3123 23103
intro 23104
dne 23105
mp 939 23100 23106
intro 23107
mp 941 3123 3123
intro 23109
intro 23110
mp 943 3123 23111
intro 23112
dne 23113
mp 941 23108 23114
intro 23115
mp 943 3123 15323
intro 23117
dne 23118
mp 748 23116 23119
intro 23120
mp 944 23121 3123
mp 22342 3123 23122
intro 23123
gen 23124
mp 946 3123 23125
intro 23126
dne 23127
mp 14434 3123 23128
intro 23129
gen 23130
mp 949 3123 23131
intro 23132
dne 23133
intro 23134
gen 23135
gen 23136
gen 23137
mp 984 22316 23138
intro 23139
= 51 741
imp 23141 89
all 23142
imp 23143 89
imp 23144 89
imp 739 23145
imp 23146 89
= 51 333
imp 23148 89
all 23149
imp 23150 89
imp 23151 89
imp 322 23152
imp 23153 89
s 3335
+ 23155 1
= 23156 758
imp 23157 89
all 23158
imp 23159 89
+ 763 3335
= 51 23161
imp 23162 89
all 23163
imp 23164 89
imp 23165 89
imp 23160 23166
imp 23167 89
imp 23154 23168
imp 752 23169
all 23170
all 23171
imp 23147 89
imp 23172 23173
imp 23174 89
imp 23175 89
imp 23147 23176
imp 23177 89
imp 23178 89
all 23179
imp 23180 89
spec 917 51 3123
s 4950
= 733 23183
imp 23184 89
all 23185
imp 23186 89
* 1 23183
+ 23188 51
= 51 23189
imp 23190 89
all 23191
imp 23192 89
imp 23193 89
imp 23187 23194
imp 23195 89
* 168 51
s 23197
= 7 23198
imp 23199 89
all 23200
imp 23201 89
* 1 23198
+ 23203 5
= 51 23204
imp 23205 89
all 23206
imp 23207 89
imp 23208 89
imp 23202 23209
imp 23210 89
s 2290
+ 23212 1
* 756 51
s 23214
= 23213 23215
imp 23216 89
all 23217
imp 23218 89
* 1 23215
+ 23220 2290
= 51 23221
imp 23222 89
all 23223
imp 23224 89
imp 23225 89
imp 23219 23226
imp 23227 89
imp 23211 23228
imp 752 23229
all 23230
all 23231
imp 23196 89
imp 23232 23233
imp 23234 89
imp 23235 89
imp 23196 23236
imp 23237 89
spec 23179 51 3123
+ 732 0
= 23240 23183
spec 23185 0 3123
= 23240 1
+ 51 51
= 1 23183
= 23183 1
= 1 23244
= 23244 1
+ 51 0
s 23249
= 23250 193
refl 23250
law 23252
subst 23251 23249 51 16954 23253
addS 51 0
law 23255
subst 23248 23250 732 23254 23256
refl 23244
law 23258
subst 23247 23244 732 23257 23259
= 23183 193
refl 23183
law 23262
subst 23261 4950 51 4993 23263
subst 23246 732 23244 23260 23264
subst 23245 23183 23244 23265 23263
+ 23244 0
add0 23244
law 23268
= 23240 3818
refl 23240
law 23271
subst 23270 732 23244 23260 23272
subst 23243 23267 23244 23269 23273
subst 23243 23244 23183 23266 23274
mp 23241 23242 23275
intro 23276
mp 23187 3123 23277
* 0 23183
+ 23279 51
= 51 23280
spec 23191 0 3123
= 1 23280
= 23280 1
+ 0 51
spec 3 51 3123
+ 1 51
= 23280 23287
= 23279 1
* 0 23244
spec 49 23244 3123
= 23279 48
refl 23279
law 23293
subst 23292 23183 23244 23265 23294
subst 23289 23290 0 23291 23295
refl 23280
law 23297
subst 23288 23279 0 23296 23298
subst 23284 23285 51 23286 23299
subst 23283 23280 51 23300 23298
mp 23281 23282 23301
intro 23302
mp 23193 23278 23303
intro 23304
mp 23196 3123 23305
imp 97 4386
imp 21584 23307
spec 15093 0 15094
spec 23308 5 23309
mp 752 23310 3123
spec 97 5 3123
mp 21551 23311 23312
mp 17071 21961 23313
intro 23314
dne 23315
intro 23316
intro 23317
gen 23318
gen 23319
mp 23232 3123 23320
mp 23196 23321 23305
intro 23322
mp 23235 23306 23323
intro 23324
mp 23238 23239 23325
intro 23326
mp 23181 23182 23327
intro 23328
gen 23329
mp 920 23140 23330
intro 23331
imp 1511 89
all 23333
imp 23334 89
imp 888 23335
all 23336
imp 1047 89
all 23338
imp 23339 89
ind 888
spec 23338 51 3123
mp 787 23342 3123
intro 23343
mp 23340 23341 23344
imp 2311 89
all 23346
imp 23347 89
spec 23346 58 3123
s 11651
+ 23350 1
= 23351 2264
imp 23352 89
all 23353
imp 23354 89
+ 2269 11651
= 17 23356
imp 23357 89
all 23358
imp 23359 89
imp 23360 89
imp 23355 23361
imp 23362 89
imp 23363 89
imp 2300 23364
imp 23365 89
imp 23366 89
imp 748 23367
imp 23368 89
imp 23369 89
all 23370
imp 23371 89
imp 23372 89
all 23373
imp 23374 89
imp 1545 23375
spec 884 5 3123
spec 23376 1 23377
mp 843 23378 3123
mp 882 23349 23379
intro 23380
mp 23348 3123 23381
intro 23382
gen 23383
mp 887 3123 23384
intro 23385
dne 23386
intro 23387
gen 23388
mp 23337 23345 23389
mp 889 23332 23390
intro 23391
* 844 379
s 23393
+ 23394 1
= 23395 14287
imp 23396 89
all 23397
imp 23398 89
+ 14292 23393
= 17 23400
imp 23401 89
all 23402
imp 23403 89
imp 23404 89
imp 23399 23405
imp 23406 89
imp 23407 89
imp 14285 23408
imp 23409 89
imp 23410 89
imp 748 23411
imp 23412 89
imp 23413 89
all 23414
imp 23415 89
imp 23416 89
all 23417
imp 23418 89
imp 23407 22360
imp 23420 89
imp 23421 89
all 23422
imp 23423 89
imp 23424 89
all 23425
* 298 17
spec 22380 23427 22405
* 1108 527
s 23429
+ 23430 1
= 23431 4608
imp 23432 89
all 23433
imp 23434 89
+ 4613 23429
= 17 23436
imp 23437 89
all 23438
imp 23439 89
imp 23440 89
imp 23435 23441
imp 23442 89
imp 23443 89
imp 4636 23444
imp 23445 89
imp 23446 89
imp 748 23447
imp 23448 89
imp 23449 89
all 23450
imp 23451 89
imp 23452 89
all 23453
imp 23454 89
* 1073 534
s 23456
+ 23457 1
= 23458 16108
imp 23459 89
all 23460
imp 23461 89
+ 16113 23456
= 17 23463
imp 23464 89
all 23465
imp 23466 89
imp 23467 89
imp 23462 23468
imp 23469 89
imp 23470 89
imp 16106 23471
imp 23472 89
imp 23473 89
imp 748 23474
imp 23475 89
imp 23476 89
all 23477
imp 23478 89
imp 23479 89
all 23480
imp 23481 89
= 379 764
imp 23483 89
all 23484
imp 23485 89
imp 23486 89
imp 762 23487
imp 23488 89
imp 14923 23489
imp 4602 23490
all 23491
all 23492
= 112 23436
imp 23494 89
all 23495
imp 23496 89
imp 23497 89
imp 23435 23498
imp 23499 89
imp 23500 89
imp 23493 23501
imp 23502 89
imp 23503 89
imp 22467 23504
imp 23505 89
imp 23506 89
all 23507
imp 23508 89
spec 23480 5 3123
spec 23507 1 3123
= 755 22540
imp 23512 89
all 23513
imp 23514 89
+ 22545 753
= 527 23516
imp 23517 89
all 23518
imp 23519 89
imp 23520 89
imp 23515 23521
imp 23522 89
spec 22593 58 22597
mp 22557 23524 22606
= 21395 22563
imp 23526 89
all 23527
imp 23528 89
+ 22568 2340
= 534 23530
imp 23531 89
all 23532
imp 23533 89
imp 23534 89
imp 23529 23535
imp 23536 89
imp 22622 23537
imp 4035 23538
= 755 22638
imp 23540 89
all 23541
imp 23542 89
+ 22643 753
= 705 23544
imp 23545 89
all 23546
imp 23547 89
imp 23548 89
imp 23543 23549
imp 23550 89
imp 714 23551
imp 1068 23552
all 23553
spec 23554 5 3123
spec 23539 1 23555
mp 1139 23556 3123
mp 22355 23557 22801
mp 23523 23525 23558
intro 23559
mp 1139 23560 22822
mp 771 3123 23561
intro 23562
* 6 17
s 23564
+ 23565 1
= 23566 22831
imp 23567 89
all 23568
imp 23569 89
+ 22836 23564
= 379 23571
imp 23572 89
all 23573
imp 23574 89
imp 23575 89
imp 23570 23576
imp 23577 89
+ 1215 1
= 23579 22847
imp 23580 89
all 23581
imp 23582 89
+ 22852 1214
= 379 23584
imp 23585 89
all 23586
imp 23587 89
imp 23588 89
imp 23583 23589
imp 23590 89
subst 23591 527 1 23041 3123
subst 23578 534 5 22845 23592
mp 771 3123 23593
intro 23594
mp 22538 23563 23595
intro 23596
dne 23597
intro 23598
intro 23599
gen 23600
gen 23601
mp 14285 3123 23602
mp 23407 23603 3123
intro 23604
mp 23410 22536 23605
intro 23606
mp 23413 23511 23607
intro 23608
mp 23509 23510 23609
intro 23610
intro 23611
mp 23420 3123 23065
intro 23613
dne 23614
mp 22359 23612 23615
intro 23616
mp 23407 3123 3123
intro 23618
intro 23619
mp 23420 3123 23620
intro 23621
dne 23622
mp 23407 23617 23623
intro 23624
mp 23421 23625 3123
mp 23482 3123 23626
intro 23627
gen 23628
mp 23423 3123 23629
intro 23630
dne 23631
mp 23455 3123 23632
intro 23633
gen 23634
mp 23426 23428 23635
intro 23636
dne 23637
intro 23638
mp 833 3123 23095
intro 23640
dne 23641
mp 694 23639 23642
intro 23643
mp 831 3123 3123
intro 23645
intro 23646
mp 833 3123 23647
intro 23648
dne 23649
mp 831 23644 23650
intro 23651
mp 834 3123 3123
intro 23653
intro 23654
mp 836 3123 23655
intro 23656
dne 23657
mp 834 23652 23658
intro 23659
mp 836 3123 15323
intro 23661
dne 23662
mp 748 23660 23663
intro 23664
mp 837 23665 3123
mp 23419 3123 23666
intro 23667
gen 23668
mp 839 3123 23669
intro 23670
dne 23671
mp 14278 3123 23672
intro 23673
gen 23674
mp 842 3123 23675
intro 23676
dne 23677
intro 23678
gen 23679
gen 23680
mp 885 23392 23681
intro 23682
* 298 534
s 23684
= 7 23685
imp 23686 89
all 23687
imp 23688 89
* 1 23685
+ 23690 5
= 705 23691
imp 23692 89
all 23693
imp 23694 89
imp 23695 89
imp 23689 23696
imp 23697 89
imp 23698 89
all 23699
imp 803 89
all 23701
imp 23702 89
= 1064 333
imp 23704 89
all 23705
imp 23706 89
imp 23707 89
imp 322 23708
imp 23709 89
imp 23710 89
all 23711
imp 23712 89
all 23713
spec 350 527 3123
spec 23714 379 23715
spec 23703 5 23716
= 169 23685
imp 23718 89
all 23719
imp 23720 89
+ 23690 17
= 705 23722
imp 23723 89
all 23724
imp 23725 89
imp 23726 89
imp 23721 23727
imp 23728 89
* 576 705
s 23730
= 7 23731
imp 23732 89
all 23733
imp 23734 89
* 1 23731
+ 23736 5
= 794 23737
imp 23738 89
all 23739
imp 23740 89
imp 23741 89
imp 23735 23742
imp 23743 89
* 576 527
s 23745
= 169 23746
imp 23747 89
all 23748
imp 23749 89
* 1 23746
+ 23751 17
= 534 23752
imp 23753 89
all 23754
imp 23755 89
imp 23756 89
imp 23750 23757
imp 23758 89
= 7 23746
imp 23760 89
all 23761
imp 23762 89
+ 23751 5
= 534 23764
imp 23765 89
all 23766
imp 23767 89
imp 23768 89
imp 23763 23769
imp 23770 89
imp 23771 104
imp 23759 23772
* 578 534
s 23774
= 169 23775
imp 23776 89
all 23777
imp 23778 89
* 1 23775
+ 23780 17
= 705 23781
imp 23782 89
all 23783
imp 23784 89
imp 23785 89
imp 23779 23786
imp 23787 89
= 7 23775
imp 23789 89
all 23790
imp 23791 89
+ 23780 5
= 705 23793
imp 23794 89
all 23795
imp 23796 89
imp 23797 89
imp 23792 23798
imp 23799 89
imp 23800 104
imp 23788 23801
all 23802
* 298 705
s 23804
= 169 23805
imp 23806 89
all 23807
imp 23808 89
* 1 23805
+ 23810 17
= 794 23811
imp 23812 89
all 23813
imp 23814 89
imp 23815 89
imp 23809 23816
imp 23817 89
= 7 23805
imp 23819 89
all 23820
imp 23821 89
+ 23810 5
= 794 23823
imp 23824 89
all 23825
imp 23826 89
imp 23827 89
imp 23822 23828
imp 23829 89
imp 23830 104
imp 23818 23831
all 23832
all 23833
= 1064 477
imp 23835 89
all 23836
imp 23837 89
imp 23838 89
imp 475 23839
imp 23840 89
= 1064 632
imp 23842 89
all 23843
imp 23844 89
imp 23845 89
imp 631 23846
imp 23847 89
imp 23848 104
imp 23841 23849
all 23850
all 23851
all 23852
spec 645 379 3123
spec 23853 127 23854
spec 23834 17 23855
spec 23803 1 23856
spec 23773 5 23857
imp 23744 23771
imp 1720 23859
imp 698 22684
all 23861
spec 23862 17 3123
spec 23860 1 23863
mp 2054 23864 3123
mp 23698 23865 3123
mp 15042 23858 23866
mp 15213 23867 3123
subst 23744 1 5 23868 3123
mp 23729 3123 23869
intro 23870
gen 23871
mp 23700 23717 23872
intro 23873
dne 23874
intro 23875
intro 23876
intro 23877
gen 23878
gen 23879
gen 23880
gen 23881
gen 23882
gen 23883
gen 23884
mp 828 23683 23885
intro 23886
= 51 764
imp 23888 89
all 23889
imp 23890 89
imp 23891 89
imp 762 23892
imp 23893 89
imp 23154 23894
imp 752 23895
all 23896
all 23897
imp 23898 23173
imp 23899 89
imp 23900 89
imp 23147 23901
imp 23902 89
imp 23903 89
all 23904
imp 23905 89
spec 785 51 3123
= 755 23215
imp 23908 89
all 23909
imp 23910 89
+ 23220 753
= 51 23912
imp 23913 89
all 23914
imp 23915 89
imp 23916 89
imp 23911 23917
imp 23918 89
imp 23211 23919
imp 752 23920
all 23921
all 23922
imp 23923 23233
imp 23924 89
imp 23925 89
imp 23196 23926
imp 23927 89
spec 23904 51 3123
mp 23923 3123 23320
mp 23196 23930 23305
intro 23931
mp 23925 23306 23932
intro 23933
mp 23928 23929 23934
intro 23935
mp 23906 23907 23936
intro 23937
mp 787 23887 23938
intro 23939
imp 378 283
imp 244 23941
all 23942
+ 379 17
+ 23944 1
= 23945 5
imp 23946 89
all 23947
imp 23948 89
imp 23949 89
imp 23943 23950
imp 23951 89
imp 23952 89
imp 244 23953
imp 23954 89
imp 23955 89
all 23956
+ 1914 1
= 23958 5
imp 23959 89
all 23960
imp 23961 89
imp 23962 89
imp 286 23963
imp 23964 89
imp 23965 89
imp 244 23966
imp 23967 89
imp 23968 89
all 23969
imp 23970 89
spec 296 113 3123
spec 23971 5 23972
imp 803 340
imp 1515 23974
all 23975
all 23976
imp 23977 89
imp 1568 23978
imp 23979 89
imp 23980 89
all 23981
imp 23982 89
imp 23983 89
all 23984
imp 23985 89
imp 714 665
imp 698 23987
all 23988
all 23989
imp 23990 89
all 23991
= 2359 5
imp 23993 89
all 23994
imp 23995 89
imp 11617 283
imp 244 23997
all 23998
imp 803 665
imp 1515 24000
all 24001
all 24002
imp 24003 89
all 24004
imp 24005 89
imp 4229 24006
imp 23999 24007
imp 244 24008
imp 22683 665
imp 526 24010
all 24011
all 24012
imp 24013 89
all 24014
imp 24015 89
imp 11370 24016
imp 286 24017
imp 244 24018
all 24019
= 1205 536
imp 24021 89
all 24022
imp 24023 89
imp 24024 89
imp 533 24025
imp 24026 89
imp 24027 665
imp 526 24028
all 24029
all 24030
imp 24031 89
all 24032
imp 24033 89
imp 15088 24034
imp 286 24035
imp 244 24036
all 24037
all 24038
spec 678 127 3123
spec 24039 112 24040
spec 24020 17 24041
spec 24009 1 24042
mp 244 24043 3123
mp 23943 24044 3123
= 2359 23944
imp 24046 89
all 24047
imp 24048 89
= 1274 1914
imp 24050 89
all 24051
imp 24052 89
imp 23962 4229
imp 24053 24054
= 2773 17
imp 24056 89
all 24057
imp 24058 89
imp 108 11370
imp 24059 24060
all 24061
spec 125 127 3123
spec 24062 12107 24063
spec 24055 1 24064
= 12107 12107
spec 24047 5 3123
refl 12107
law 24068
mp 24066 24067 24069
intro 24070
mp 24049 24065 24071
mp 23949 24072 3123
mp 23996 24045 24073
imp 22683 340
imp 1139 24075
all 24076
all 24077
imp 24078 89
imp 17125 24079
imp 24080 89
imp 24081 89
all 24082
imp 24083 89
imp 24084 89
all 24085
imp 24086 89
= 577 23350
imp 24088 89
all 24089
imp 24090 89
* 1 23350
+ 24092 127
= 5 24093
imp 24094 89
all 24095
imp 24096 89
imp 24097 89
imp 24091 24098
imp 24099 89
= 127 22348
imp 24101 89
all 24102
imp 24103 89
imp 24104 89
imp 22346 24105
imp 24106 89
= 112 22348
imp 24108 89
all 24109
imp 24110 89
imp 24111 89
imp 22346 24112
imp 24113 89
imp 24107 24114
imp 1515 24115
all 24116
all 24117
imp 24118 89
imp 24100 24119
imp 24120 89
imp 24121 89
all 24122
imp 11617 431
imp 244 24124
all 24125
imp 4233 512
imp 244 24127
all 24128
s 11654
= 169 24130
imp 24131 89
all 24132
imp 24133 89
* 1 24130
+ 24135 17
= 5 24136
imp 24137 89
all 24138
imp 24139 89
imp 24140 89
imp 24134 24141
imp 24142 89
= 379 536
imp 24144 89
all 24145
imp 24146 89
imp 24147 89
imp 533 24148
imp 24149 89
imp 24150 550
imp 1139 24151
all 24152
all 24153
imp 24154 89
imp 24143 24155
imp 24156 89
imp 24157 89
all 24158
imp 24159 89
imp 279 24160
imp 24129 24161
imp 508 24162
imp 279 383
imp 244 24164
all 24165
= 5 15206
imp 24167 89
all 24168
imp 24169 89
imp 24170 89
imp 15205 24171
imp 24172 89
= 527 707
imp 24174 89
all 24175
imp 24176 89
imp 24177 89
imp 704 24178
imp 24179 89
= 112 707
imp 24181 89
all 24182
imp 24183 89
imp 24184 89
imp 704 24185
imp 24186 89
imp 24180 24187
imp 526 24188
all 24189
all 24190
imp 24191 89
imp 24173 24192
imp 24193 89
imp 24194 89
all 24195
imp 24196 89
imp 378 24197
imp 24166 24198
imp 374 24199
all 24200
spec 566 1 3123
spec 565 5 24202
spec 24201 112 24203
spec 24163 17 24204
mp 240 24205 3123
mp 24126 24206 3123
= 23958 17
imp 24208 89
all 24209
imp 24210 89
= 113 1914
imp 24212 89
all 24213
imp 24214 89
= 128 13030
imp 24216 89
all 24217
imp 24218 89
+ 13030 1
= 24220 5
imp 24221 89
all 24222
imp 24223 89
imp 24224 650
imp 24219 24225
= 2359 17
imp 24227 89
all 24228
imp 24229 89
imp 108 23996
imp 24230 24231
all 24232
spec 125 17 3123
spec 24233 23944 24234
spec 24226 5 24235
+ 17 379
= 24237 23944
spec 24213 379 3123
spec 11342 379 11343
mp 24238 24239 24240
intro 24241
mp 24215 24236 24242
mp 24211 24243 3123
mp 117 24207 24244
= 3050 1110
imp 24246 89
all 24247
imp 24248 89
+ 1115 527
= 17 24250
imp 24251 89
all 24252
imp 24253 89
imp 24254 89
imp 24249 24255
imp 24256 89
imp 22706 340
imp 1104 24258
all 24259
all 24260
imp 24261 89
imp 24257 24262
imp 24263 89
imp 24264 89
all 24265
imp 24266 89
imp 24267 89
all 24268
imp 24269 89
spec 24268 1 3123
imp 803 24114
imp 1515 24272
all 24273
all 24274
imp 24275 89
imp 24100 24276
imp 24277 89
spec 24082 17 3123
mp 24100 3123 3123
= 379 22615
imp 24281 89
all 24282
imp 24283 89
imp 24284 89
imp 22613 24285
imp 24286 89
= 127 22615
imp 24288 89
all 24289
imp 24290 89
imp 24291 89
imp 22613 24292
imp 24293 89
imp 24287 24294
imp 4010 24295
= 379 707
imp 24297 89
all 24298
imp 24299 89
imp 24300 89
imp 704 24301
imp 24302 89
imp 24180 24303
imp 1104 24304
all 24305
spec 24306 5 3123
spec 24296 1 24307
mp 1515 24308 3123
* 298 794
s 24310
= 7 24311
imp 24312 89
all 24313
imp 24314 89
* 1 24311
+ 24316 5
= 1064 24317
imp 24318 89
all 24319
imp 24320 89
imp 24321 89
imp 24315 24322
imp 24323 89
imp 24324 24287
imp 4010 24325
imp 22706 24180
imp 1104 24327
all 24328
spec 24329 5 3123
spec 24326 1 24330
mp 1515 24331 3123
mp 803 24332 3123
mp 24107 24309 24333
intro 24334
intro 24335
gen 24336
gen 24337
mp 24275 24280 24338
intro 24339
mp 24278 24279 24340
intro 24341
mp 24084 24271 24342
intro 24343
intro 24344
mp 24118 3123 3123
intro 24346
intro 24347
mp 24120 3123 24348
intro 24349
dne 24350
mp 24118 24345 24351
intro 24352
intro 24280
intro 24354
mp 24120 3123 24355
intro 24356
dne 24357
mp 24100 24353 24358
intro 24359
mp 24121 24360 3123
mp 24270 3123 24361
intro 24362
gen 24363
mp 24123 24245 24364
intro 24365
dne 24366
mp 24087 3123 24367
intro 24368
gen 24369
mp 23992 24074 24370
intro 24371
dne 24372
intro 24373
mp 23949 3123 3123
intro 24375
intro 24376
mp 23951 3123 24377
intro 24378
dne 24379
mp 23949 24374 24380
intro 24381
mp 23943 3123 3123
intro 24383
intro 24384
mp 23951 3123 24385
intro 24386
dne 24387
mp 23943 24382 24388
intro 24389
mp 23952 3123 3123
intro 24391
intro 24392
mp 23954 3123 24393
intro 24394
dne 24395
mp 23952 24390 24396
intro 24397
mp 244 3123 3123
intro 24399
intro 24400
mp 23954 3123 24401
intro 24402
dne 24403
mp 244 24398 24404
intro 24405
mp 23955 24406 3123
mp 23986 3123 24407
intro 24408
gen 24409
mp 23957 23973 24410
intro 24411
dne 24412
gen 24413
gen 24414
gen 24415
gen 24416
mp 731 23940 24417
intro 24418
= 169 127
imp 24420 89
all 24421
imp 24422 89
imp 714 24114
imp 24423 24424
all 24425
all 24426
imp 24427 89
all 24428
imp 24429 89
imp 279 24430
all 24431
spec 24431 5 3123
spec 92 5 3123
mp 17076 24433 24434
intro 24435
= 169 576
imp 24437 89
all 24438
imp 24439 89
imp 24440 24424
all 24441
all 24442
imp 24443 89
all 24444
imp 24445 89
imp 438 24446
imp 24431 24447
all 24448
imp 752 666
all 24450
all 24451
imp 24452 89
all 24453
imp 24454 89
imp 21551 24455
ind 24431
= 0 333
imp 24458 89
all 24459
imp 24460 89
imp 24461 89
imp 322 24462
imp 24463 89
imp 22355 24464
imp 752 24465
all 24466
all 24467
spec 24453 0 3123
mp 24468 24469 23320
intro 24470
intro 24471
mp 24456 24457 24472
mp 279 3123 3123
= 169 578
imp 24475 89
all 24476
imp 24477 89
imp 803 550
imp 24478 24479
all 24480
all 24481
imp 24482 89
all 24483
imp 24484 89
imp 22622 89
all 24486
imp 714 89
all 24488
imp 24489 89
= 794 333
imp 24491 89
all 24492
imp 24493 89
imp 24494 89
imp 322 24495
imp 24496 89
imp 24497 89
all 24498
imp 24499 89
all 24500
spec 350 379 3123
spec 24501 127 24502
spec 24490 5 24503
imp 22683 24187
imp 848 24505
all 24506
all 24507
imp 24508 89
all 24509
imp 24510 89
* 576 379
s 24512
= 169 24513
imp 24514 89
all 24515
imp 24516 89
* 1 24513
+ 24518 17
= 5 24519
imp 24520 89
all 24521
imp 24522 89
imp 24523 89
imp 24517 24524
imp 24525 89
imp 24303 24187
imp 698 24527
all 24528
all 24529
imp 24530 89
imp 24526 24531
imp 24532 89
imp 24533 89
all 24534
= 59 527
imp 24536 89
all 24537
imp 24538 89
imp 11617 24539
imp 244 24540
all 24541
* 578 527
s 24543
= 169 24544
imp 24545 89
all 24546
imp 24547 89
* 1 24544
+ 24549 17
= 5 24550
imp 24551 89
all 24552
imp 24553 89
imp 24554 89
imp 24548 24555
imp 24556 89
= 527 796
imp 24558 89
all 24559
imp 24560 89
imp 24561 89
imp 793 24562
imp 24563 89
= 112 796
imp 24565 89
all 24566
imp 24567 89
imp 24568 89
imp 793 24569
imp 24570 89
imp 24564 24571
imp 1515 24572
all 24573
all 24574
imp 24575 89
imp 24557 24576
imp 24577 89
imp 24578 89
all 24579
imp 24580 89
imp 11617 24581
imp 24542 24582
imp 2479 24583
= 59 534
imp 24585 89
all 24586
imp 24587 89
imp 279 24588
imp 244 24589
all 24590
= 5 23722
imp 24592 89
all 24593
imp 24594 89
imp 24595 89
imp 23721 24596
imp 24597 89
= 534 22676
imp 24599 89
all 24600
imp 24601 89
imp 24602 89
imp 22674 24603
imp 24604 89
= 112 22676
imp 24606 89
all 24607
imp 24608 89
imp 24609 89
imp 22674 24610
imp 24611 89
imp 24605 24612
imp 526 24613
all 24614
all 24615
imp 24616 89
imp 24598 24617
imp 24618 89
imp 24619 89
all 24620
imp 24621 89
imp 4233 24622
imp 24591 24623
imp 3236 24624
all 24625
= 705 536
imp 24627 89
all 24628
imp 24629 89
imp 24630 89
imp 533 24631
imp 24632 89
imp 24633 550
imp 526 24634
all 24635
all 24636
imp 24637 89
imp 522 24638
imp 24639 89
imp 24640 89
all 24641
imp 24642 89
imp 279 24643
imp 515 24644
imp 508 24645
all 24646
all 24647
spec 566 5 3123
spec 24648 112 24649
spec 24626 17 24650
spec 24584 1 24651
mp 374 24652 3123
= 8 534
imp 24654 89
all 24655
imp 24656 89
imp 24657 24539
imp 244 24658
spec 24659 1 3123
mp 244 24660 3123
imp 23996 108
imp 10354 24662
spec 125 1 3123
spec 124 112 24664
spec 24663 379 24665
mp 378 24666 3123
mp 15773 24667 3123
mp 4233 24661 24668
intro 24669
intro 24670
gen 24671
mp 386 24653 24672
= 2773 127
imp 24674 89
all 24675
imp 24676 89
imp 15088 108
imp 22808 24678
spec 124 527 24664
spec 24679 112 24680
* 576 534
s 24682
= 7 24683
imp 24684 89
all 24685
imp 24686 89
* 1 24683
+ 24688 5
= 705 24689
imp 24690 89
all 24691
imp 24692 89
imp 24693 89
imp 24687 24694
imp 24695 89
= 8 705
imp 24697 89
all 24698
imp 24699 89
imp 24696 24700
= 8 794
imp 24702 89
all 24703
imp 24704 89
imp 803 24705
all 24706
= 8 1064
imp 24708 89
all 24709
imp 24710 89
imp 23710 24711
all 24712
all 24713
spec 571 527 3123
spec 24714 379 24715
spec 24707 17 24716
spec 24701 1 24717
mp 22622 24718 3123
mp 24657 24681 24719
mp 24677 24720 3123
mp 378 24673 24721
imp 22706 24571
imp 2259 24723
all 24724
all 24725
imp 24726 89
all 24727
imp 24728 89
spec 24727 1 3123
= 5 379
imp 24731 89
= 680 534
imp 24733 89
all 24734
imp 24735 89
= 527 23823
imp 24737 89
all 24738
imp 24739 89
imp 24740 89
imp 23822 24741
imp 24742 89
= 127 23823
imp 24744 89
all 24745
imp 24746 89
imp 24747 89
imp 23822 24748
imp 24749 89
imp 24743 24750
imp 24736 24751
= 379 22676
imp 24753 89
all 24754
imp 24755 89
imp 24756 89
imp 22674 24757
imp 24758 89
imp 24605 24759
imp 1139 24760
all 24761
spec 24762 5 3123
spec 24752 1 24763
mp 698 24764 3123
* 298 1064
s 24766
= 7 24767
imp 24768 89
all 24769
imp 24770 89
* 1 24767
+ 24772 5
= 1205 24773
imp 24774 89
all 24775
imp 24776 89
imp 24777 89
imp 24771 24778
imp 24779 89
imp 24780 24743
imp 24736 24781
imp 5044 24605
imp 1139 24783
all 24784
spec 24785 5 3123
spec 24782 1 24786
mp 698 24787 3123
mp 22683 24788 3123
mp 24303 24765 24789
intro 24790
spec 22810 379 22811
spec 22817 379 22818
mp 848 24793 3123
mp 6881 24792 24794
mp 24732 24795 3123
mp 698 24791 24796
mp 24187 3123 24797
intro 24798
* 6 705
s 24800
= 169 24801
imp 24802 89
all 24803
imp 24804 89
* 1 24801
+ 24806 17
= 127 24807
imp 24808 89
all 24809
imp 24810 89
imp 24811 89
imp 24805 24812
imp 24813 89
subst 4548 5 379 3123 4556
* 844 794
s 24816
= 7 24817
imp 24818 89
all 24819
imp 24820 89
* 1 24817
+ 24822 5
= 1064 24823
imp 24824 89
all 24825
imp 24826 89
imp 24827 89
imp 24821 24828
imp 24829 89
* 1108 705
s 24831
= 7 24832
imp 24833 89
all 24834
imp 24835 89
* 1 24832
+ 24837 5
= 127 24838
imp 24839 89
all 24840
imp 24841 89
imp 24842 89
imp 24836 24843
imp 24844 89
= 577 24817
imp 24846 89
all 24847
imp 24848 89
+ 24822 127
= 1064 24850
imp 24851 89
all 24852
imp 24853 89
imp 24854 89
imp 24849 24855
imp 24856 89
* 1108 1064
s 24858
= 1072 24859
imp 24860 89
all 24861
imp 24862 89
* 1 24859
+ 24864 379
= 1205 24865
imp 24866 89
all 24867
imp 24868 89
imp 24869 89
imp 24863 24870
imp 24871 89
= 7 24859
imp 24873 89
all 24874
imp 24875 89
+ 24864 5
= 1205 24877
imp 24878 89
all 24879
imp 24880 89
imp 24881 89
imp 24876 24882
imp 24883 89
imp 24884 3100
imp 24872 24885
* 1073 1205
s 24887
= 169 24888
imp 24889 89
all 24890
imp 24891 89
* 1 24888
+ 24893 17
= 1326 24894
imp 24895 89
all 24896
imp 24897 89
imp 24898 89
imp 24892 24899
imp 24900 89
= 7 24888
imp 24902 89
all 24903
imp 24904 89
+ 24893 5
= 1326 24906
imp 24907 89
all 24908
imp 24909 89
imp 24910 89
imp 24905 24911
imp 24912 89
imp 24913 104
imp 24901 24914
all 24915
* 298 1326
s 24917
= 169 24918
imp 24919 89
all 24920
imp 24921 89
* 1 24918
+ 24923 17
= 1289 24924
imp 24925 89
all 24926
imp 24927 89
imp 24928 89
imp 24922 24929
imp 24930 89
= 7 24918
imp 24932 89
all 24933
imp 24934 89
+ 24923 5
= 1289 24936
imp 24937 89
all 24938
imp 24939 89
imp 24940 89
imp 24935 24941
imp 24942 89
imp 24943 104
imp 24931 24944
all 24945
all 24946
= 1318 477
imp 24948 89
all 24949
imp 24950 89
imp 24951 89
imp 475 24952
imp 24953 89
= 1318 632
imp 24955 89
all 24956
imp 24957 89
imp 24958 89
imp 631 24959
imp 24960 89
imp 24961 104
imp 24954 24962
all 24963
all 24964
all 24965
spec 645 794 3123
spec 24966 705 24967
spec 24947 379 24968
spec 24916 112 24969
spec 24886 1 24970
mp 24857 24971 3123
mp 24830 24972 3123
subst 24845 112 1 24973 3123
intro 24974
* 6 1064
s 24976
= 169 24977
imp 24978 89
all 24979
imp 24980 89
* 1 24977
+ 24982 17
= 1205 24983
imp 24984 89
all 24985
imp 24986 89
imp 24987 89
imp 24981 24988
imp 24989 89
subst 11416 379 5 24815 11418
subst 24990 5 379 24991 3123
mp 24830 24975 24992
subst 24814 379 5 24815 24993
mp 24187 3123 24994
intro 24995
mp 24732 24799 24996
intro 24997
dne 24998
intro 24999
intro 25000
gen 25001
gen 25002
mp 24508 24730 25003
intro 25004
intro 25005
mp 24530 3123 3123
intro 25007
intro 25008
mp 24532 3123 25009
intro 25010
dne 25011
mp 24530 25006 25012
intro 25013
mp 24526 3123 3123
intro 25015
intro 25016
mp 24532 3123 25017
intro 25018
dne 25019
mp 24526 25014 25020
intro 25021
mp 24533 25022 3123
mp 24729 3123 25023
intro 25024
gen 25025
mp 24535 24722 25026
intro 25027
dne 25028
mp 24511 3123 25029
intro 25030
gen 25031
mp 24487 24504 25032
intro 25033
dne 25034
mp 24485 3123 25035
intro 25036
gen 25037
mp 24429 24474 25038
intro 25039
dne 25040
intro 25041
= 25 168
imp 25043 89
all 25044
imp 25045 89
imp 186 108
imp 25046 25047
spec 124 193 24664
spec 25048 17 25049
spec 102 1 3123
mp 102 25050 25051
mp 438 25052 3123
mp 279 25042 25053
intro 25054
intro 25055
gen 25056
mp 24449 24473 25057
mp 24432 24436 25058
intro 25059
intro 25060
intro 25061
gen 25062
gen 25063
gen 25064
gen 25065
mp 679 24419 25066
intro 25067
+ 485 5
= 25069 379
imp 25070 89
all 25071
imp 25072 89
imp 25073 89
imp 631 25074
imp 25075 89
+ 485 17
= 25077 379
imp 25078 89
all 25079
imp 25080 89
imp 25081 89
imp 475 25082
imp 25083 89
= 680 24513
imp 25085 89
all 25086
imp 25087 89
* 24513 1
+ 25089 112
= 25090 527
imp 25091 89
all 25092
imp 25093 89
imp 25094 89
imp 25088 25095
imp 25096 89
= 7 24513
imp 25098 89
all 25099
imp 25100 89
+ 25089 5
= 25102 527
imp 25103 89
all 25104
imp 25105 89
imp 25106 89
imp 25101 25107
imp 25108 89
imp 25109 2947
imp 25097 25110
* 24544 1
+ 25112 17
= 25113 534
imp 25114 89
all 25115
imp 25116 89
imp 25117 89
imp 24548 25118
imp 25119 89
= 7 24544
imp 25121 89
all 25122
imp 25123 89
+ 25112 5
= 25125 534
imp 25126 89
all 25127
imp 25128 89
imp 25129 89
imp 25124 25130
imp 25131 89
imp 25132 104
imp 25120 25133
all 25134
= 602 705
imp 25136 89
all 25137
imp 25138 89
imp 25139 89
imp 601 25140
imp 25141 89
= 304 705
imp 25143 89
all 25144
imp 25145 89
imp 25146 89
imp 302 25147
imp 25148 89
imp 25149 104
imp 25142 25150
all 25151
all 25152
spec 621 127 3123
spec 25153 317 25154
spec 25135 5 25155
spec 25111 1 25156
+ 24518 5
= 527 25158
imp 25159 89
all 25160
imp 25161 89
imp 25162 89
imp 25101 25163
imp 25164 89
imp 25165 25109
* 529 1
+ 25167 5
= 25168 534
imp 25169 89
all 25170
imp 25171 89
imp 25172 89
imp 533 25173
imp 25174 89
imp 543 25175
all 25176
= 705 333
imp 25178 89
all 25179
imp 25180 89
imp 25181 89
imp 322 25182
imp 25183 89
= 324 705
imp 25185 89
all 25186
imp 25187 89
imp 25188 89
imp 322 25189
imp 25190 89
imp 25184 25191
all 25192
all 25193
spec 626 127 3123
spec 25194 112 25195
spec 25177 17 25196
spec 25166 5 25197
mp 484 25198 3123
mp 25084 25157 25199
spec 25166 1 25197
mp 639 25201 3123
mp 25076 25200 25202
intro 25203
intro 25204
gen 25205
gen 25206
gen 25207
gen 25208
gen 25209
mp 646 25068 25210
intro 25211
mp 322 3123 3123
intro 25213
intro 25214
mp 339 3123 25215
intro 25216
dne 25217
mp 322 3123 25218
mp 337 3123 3123
intro 25220
intro 25221
mp 339 3123 25222
intro 25223
dne 25224
spec 25079 1 3123
* 443 5
+ 25227 17
= 25228 1
subst 4352 127 333 3123 4354
= 25228 42
= 485 476
spec 66 318 3123
spec 25232 1 25233
refl 324
law 25235
subst 25231 323 332 25234 25236
subst 25229 333 127 25230 25237
mp 325 25226 25238
intro 25239
mp 25081 3123 25240
intro 25241
gen 25242
mp 336 25225 25243
intro 25244
dne 25245
mp 328 25219 25246
intro 25247
intro 25248
gen 25249
gen 25250
gen 25251
gen 25252
mp 627 25212 25253
intro 25254
imp 588 89
all 25256
+ 583 17
= 584 25258
= 4339 11341
imp 25260 3983
spec 4345 17 4346
spec 25261 583 25262
+ 14900 127
= 25264 1
+ 17823 112
+ 14900 112
= 25266 25267
imp 279 2947
imp 121 25269
spec 214 5 3123
spec 25270 1 25271
= 680 578
imp 25273 89
all 25274
imp 25275 89
+ 1519 112
= 25277 527
+ 17823 127
= 25279 527
imp 25280 204
imp 25278 25281
imp 15835 25282
+ 1143 127
= 25284 534
+ 18848 379
= 25286 534
imp 25287 204
imp 25285 25288
imp 15940 25289
all 25290
= 3050 1073
imp 25292 89
all 25293
imp 25294 89
+ 1109 379
= 25296 705
+ 18688 17
= 25298 705
imp 25299 204
imp 25297 25300
imp 25295 25301
all 25302
all 25303
+ 1074 112
= 25305 794
* 1073 1
+ 25307 17
= 25308 794
imp 25309 204
imp 25306 25310
imp 16635 25311
all 25312
all 25313
all 25314
all 4274
spec 596 379 3123
spec 25316 127 25317
spec 25315 17 25318
spec 25304 112 25319
spec 25291 1 25320
spec 25283 5 25321
mp 25276 25322 3123
mp 588 25323 3123
mp 585 25324 3123
mp 108 25272 25325
= 25264 527
= 25266 527
imp 25328 279
imp 25327 25329
imp 11108 25330
+ 1143 379
= 25332 534
+ 18848 127
= 25334 534
imp 25335 204
imp 25333 25336
imp 16424 25337
all 25338
+ 1109 527
= 25340 705
imp 25341 25300
imp 16533 25342
all 25343
all 25344
spec 25315 112 25318
spec 25345 17 25346
spec 25339 5 25347
spec 25331 1 25348
mp 582 25349 3123
mp 585 25350 3123
mp 588 25351 3123
mp 204 25326 25352
subst 4548 5 1 25353 4556
subst 4135 1 5 25354 4144
refl 25258
law 25356
subst 25268 5 1 25355 25357
= 1 25277
refl 587
law 25360
subst 25359 587 379 3123 25361
subst 21013 587 25258 25358 25362
subst 25265 379 25258 25363 3123
mp 25259 25263 25364
mp 3963 3123 25365
intro 25366
gen 25367
mp 25257 3123 25368
intro 25369
dne 25370
mp 37 3123 25371
intro 25372
gen 25373
mp 605 3123 25374
intro 25375
dne 25376
intro 25377
mp 613 3123 3123
intro 25379
intro 25380
mp 615 3123 25381
intro 25382
dne 25383
mp 613 25378 25384
intro 25385
mp 302 3123 3123
intro 25387
intro 25388
mp 615 3123 25389
intro 25390
dne 25391
mp 302 25386 25392
intro 25393
mp 616 25394 3123
intro 25395
mp 606 3123 3123
intro 25397
intro 25398
mp 608 3123 25399
intro 25400
dne 25401
mp 606 25396 25402
intro 25403
mp 601 3123 3123
intro 25405
intro 25406
mp 608 3123 25407
intro 25408
dne 25409
mp 601 25404 25410
intro 25411
mp 609 25412 3123
intro 25413
intro 25414
gen 25415
gen 25416
gen 25417
gen 25418
mp 622 25255 25419
intro 25420
s 25264
+ 25422 1
= 25423 25264
imp 25424 89
all 25425
imp 25426 89
spec 181 584 3123
+ 25277 1
= 25429 25264
imp 25430 89
all 25431
imp 25432 89
= 25423 25277
imp 25434 89
all 25435
imp 25436 89
+ 14370 379
s 25438
+ 25439 1
+ 18466 127
= 25440 25441
imp 25442 89
all 25443
imp 25444 89
+ 25441 1
= 25446 5
imp 25447 89
all 25448
imp 25449 89
= 25440 5
imp 25451 89
all 25452
imp 25453 89
imp 25450 25454
imp 25445 25455
* 1108 127
+ 25457 527
s 25458
+ 25459 1
= 25460 17
imp 25461 89
all 25462
imp 25463 89
= 25460 5
imp 25465 89
all 25466
imp 25467 89
imp 108 25468
imp 25464 25469
all 25470
s 584
spec 125 25472 3123
spec 25471 587 25473
spec 25456 584 25474
+ 14900 578
+ 25476 1
= 25477 25277
imp 25478 89
all 25479
imp 25480 89
= 25423 25476
imp 25482 89
all 25483
imp 25484 89
+ 14370 844
= 25440 25486
imp 25487 89
all 25488
imp 25489 89
+ 25486 1
= 25491 5
imp 25492 89
all 25493
imp 25494 89
imp 25495 25454
imp 25490 25496
+ 583 576
spec 25471 25498 25473
spec 25497 587 25499
+ 14900 576
+ 25501 1
= 25502 25476
imp 25503 89
all 25504
imp 25505 89
= 25423 25501
imp 25507 89
all 25508
imp 25509 89
+ 14370 578
= 25440 25511
imp 25512 89
all 25513
imp 25514 89
+ 25511 1
= 25516 5
imp 25517 89
all 25518
imp 25519 89
imp 25520 25454
imp 25515 25521
+ 583 298
spec 25471 25523 25473
spec 25522 25498 25524
= 25472 25523
= 25422 1
imp 25527 25454
spec 110 25472 3123
spec 25528 25523 25529
= 1 25501
addS 583 112
law 25532
refl 25523
law 25534
subst 25531 25523 25472 25533 25535
mp 25526 25530 25536
mp 25510 25525 25537
+ 14900 1
= 25539 14900
imp 25540 89
all 25541
imp 25542 89
+ 14370 1
= 25544 14370
imp 25545 89
all 25546
imp 25547 89
+ 14370 5
= 25516 25549
imp 25550 89
all 25551
imp 25552 89
imp 4414 25553
imp 25548 25554
+ 25457 1
= 25556 25457
imp 25557 89
all 25558
imp 25559 89
+ 25457 17
+ 25561 1
+ 25457 5
= 25562 25563
imp 25564 89
all 25565
imp 25566 89
imp 108 25567
imp 25560 25568
all 25569
+ 22981 1
= 25571 112
imp 25572 89
all 25573
imp 25574 89
+ 22981 17
+ 25576 1
= 25577 135
imp 25578 89
all 25579
imp 25580 89
imp 108 25581
imp 25575 25582
all 25583
all 25584
spec 144 583 3123
spec 25585 583 25586
spec 25570 298 25587
spec 25555 576 25588
spec 92 583 3123
mp 25543 25589 25590
mp 582 25591 3123
mp 25506 25538 25592
mp 25485 25500 25593
+ 1519 1
= 25595 25277
imp 25596 89
all 25597
imp 25598 89
= 25477 1519
imp 25600 89
all 25601
imp 25602 89
= 25491 18466
imp 25604 89
all 25605
imp 25606 89
+ 18466 1
= 25608 5
imp 25609 89
all 25610
imp 25611 89
imp 25612 25495
imp 25607 25613
+ 25457 1108
+ 25615 1
= 25616 17
imp 25617 89
all 25618
imp 25619 89
= 25616 5
imp 25621 89
all 25622
imp 25623 89
imp 108 25624
imp 25620 25625
all 25626
spec 125 25498 3123
spec 25627 586 25628
spec 25614 587 25629
* 578 168
+ 25631 1
= 25632 1519
imp 25633 89
all 25634
imp 25635 89
= 25477 25631
imp 25637 89
all 25638
imp 25639 89
* 844 298
= 25491 25641
imp 25642 89
all 25643
imp 25644 89
+ 25641 1
= 25646 5
imp 25647 89
all 25648
imp 25649 89
imp 25650 25495
imp 25645 25651
* 576 6
spec 25627 25653 25628
spec 25652 586 25654
= 25498 25653
= 25476 1
imp 25657 25495
spec 110 25498 3123
spec 25658 25653 25659
= 1 25631
mulS 576 5
law 25662
refl 25653
law 25664
subst 25661 25653 25498 25663 25665
mp 25656 25660 25666
mp 25640 25655 25667
= 25646 1143
imp 25669 89
all 25670
imp 25671 89
imp 4386 25672
imp 15250 25673
= 1267 1108
imp 25675 89
all 25676
imp 25677 89
+ 11755 1
= 25679 1109
imp 25680 89
all 25681
imp 25682 89
imp 108 25683
imp 25678 25684
all 25685
* 1073 17
+ 25687 1
= 25688 148
imp 25689 89
all 25690
imp 25691 89
imp 108 25692
imp 15972 25693
all 25694
all 25695
spec 157 576 3123
spec 25696 576 25697
spec 25686 6 25698
spec 25674 1 25699
mp 15246 25700 15282
mp 186 25701 3123
mp 25636 25668 25702
mp 25603 25630 25703
= 587 587
spec 25597 17 3123
mp 25705 25706 25361
intro 25707
mp 25599 25704 25708
mp 25481 25594 25709
mp 25437 25475 25710
= 587 584
= 25277 1
imp 25713 25450
spec 110 587 3123
spec 25714 584 25715
= 1 25264
refl 584
law 25718
subst 25717 584 379 3123 25719
subst 25713 379 584 25720 3123
mp 25712 25716 25721
mp 25433 25711 25722
mp 25427 25428 25723
intro 25724
mp 186 25725 21538
intro 25726
dne 25727
intro 25728
intro 25729
intro 25730
gen 25731
gen 25732
gen 25733
gen 25734
gen 25735
gen 25736
mp 597 25421 25737
intro 25738
imp 4135 89
spec 210 1 3123
spec 209 5 25741
mp 204 25742 21982
imp 2947 121
spec 110 5 3123
spec 25744 1 25745
subst 4135 1 5 3123 4144
mp 104 25746 25747
mp 108 3123 25748
intro 25749
mp 25740 25743 25750
intro 25751
gen 25752
gen 25753
mp 575 25739 25754
intro 25755
+ 5 332
= 25757 127
spec 10352 332 3123
* 5 443
+ 17 25760
= 25761 1
= 25 42
spec 15 5 3123
spec 25763 332 25764
subst 25762 333 127 25230 25765
mp 25758 25759 25766
intro 25767
mp 10354 3123 25768
intro 25769
gen 25770
mp 336 25225 25771
intro 25772
dne 25773
intro 25774
gen 25775
gen 25776
gen 25777
gen 25778
mp 572 25756 25779
intro 25780
s 4298
* 25782 1
* 24513 17
s 25784
= 25783 25785
imp 25786 89
all 25787
imp 25788 89
imp 2963 25789
all 25790
imp 25791 89
all 25792
imp 204 383
imp 244 25794
all 25795
* 6 527
s 25797
* 25798 1
* 22609 17
s 25800
= 25799 25801
imp 25802 89
all 25803
imp 25804 89
imp 438 25805
all 25806
imp 25807 89
all 25808
imp 25809 89
imp 25796 25810
imp 374 25811
spec 457 17 3123
spec 25812 5 25813
mp 508 25814 3123
mp 515 25815 3123
+ 24518 112
= 5 25817
imp 25818 89
all 25819
imp 25820 89
imp 25821 89
imp 25088 25822
imp 25823 89
imp 714 24187
imp 698 25825
all 25826
all 25827
imp 25828 89
imp 25824 25829
imp 25830 89
imp 25831 89
all 25832
imp 25833 89
s 25227
* 442 379
+ 25836 17
* 25835 25837
+ 379 25838
= 25839 477
imp 25840 89
all 25841
imp 25842 89
imp 25843 89
imp 475 25844
imp 25845 89
* 24544 112
s 25847
* 24543 534
+ 25849 127
* 25848 25850
+ 534 25851
= 25852 536
imp 25853 89
all 25854
imp 25855 89
imp 25856 89
imp 533 25857
imp 25858 89
imp 543 25859
imp 526 25860
all 25861
all 25862
imp 25863 89
imp 25846 25864
imp 25865 89
s 323
* 317 127
+ 25868 5
* 25867 25869
+ 127 25870
spec 25832 25871 3123
= 25 442
imp 25873 89
all 25874
imp 25875 89
imp 121 22816
spec 175 5 3123
spec 25877 317 25878
= 128 442
imp 25880 89
all 25881
imp 25882 89
imp 23996 121
imp 4221 25884
= 128 17
imp 25886 89
all 25887
imp 25888 89
imp 108 650
imp 25889 25890
all 25891
spec 125 5 3123
spec 25892 112 25893
spec 25885 317 25894
mp 5265 25895 3123
+ 2728 1
= 25897 442
imp 25898 89
all 25899
imp 25900 89
= 128 2728
imp 25902 89
all 25903
imp 25904 89
= 2359 8354
imp 25906 89
all 25907
imp 25908 89
+ 8354 1
= 25910 5
imp 25911 89
all 25912
imp 25913 89
imp 25914 23996
imp 25909 25915
= 1274 17
imp 25917 89
all 25918
imp 25919 89
imp 108 4229
imp 25920 25921
all 25922
spec 125 112 3123
spec 25923 12122 25924
spec 25916 317 25925
= 112 12122
imp 3100 23996
spec 110 112 3123
spec 25928 12122 25929
= 1 2728
spec 56 112 3123
refl 12122
law 25933
subst 25931 12122 112 25932 25934
mp 25927 25930 25935
mp 25905 25926 25936
= 25910 583
imp 25938 89
all 25939
imp 25940 89
imp 23996 25941
imp 4178 25942
= 231 578
imp 25944 89
all 25945
imp 25946 89
+ 6718 1
= 25948 1519
imp 25949 89
all 25950
imp 25951 89
imp 108 25952
imp 25947 25953
all 25954
= 25948 148
imp 25956 89
all 25957
imp 25958 89
imp 108 25959
imp 508 25960
all 25961
all 25962
spec 157 51 3123
spec 25963 168 25964
spec 25955 112 25965
spec 25943 112 25966
mp 4174 25967 17696
spec 92 112 3123
mp 16746 25968 25969
mp 25901 25937 25970
mp 25883 25896 25971
mp 25876 25879 25972
mp 475 3123 25973
* 1 25869
+ 25975 127
* 25976 318
+ 25977 5
= 25871 25978
spec 25841 25976 3123
s 485
* 25981 25837
+ 379 25982
* 1 25837
+ 25984 379
* 25985 443
+ 25986 17
= 25983 25987
s 25089
* 24512 527
+ 25990 5
* 25989 25991
+ 527 25992
* 1 25991
+ 25994 527
* 25995 24513
+ 25996 5
= 25993 25997
all 25998
s 25112
* 24543 17
+ 26001 5
* 26000 26002
+ 17 26003
* 1 26002
+ 26005 17
* 26006 24544
+ 26007 5
= 26004 26008
all 26009
all 26010
spec 470 317 3123
spec 26011 127 26012
spec 25999 5 26013
spec 25988 1 26014
mp 25979 25980 26015
intro 26016
mp 25843 25974 26017
intro 26018
mp 25846 3123 26019
= 25167 25851
imp 26021 89
all 26022
imp 26023 89
* 23685 1
= 26025 5
imp 26026 89
all 26027
imp 26028 89
= 14063 23722
imp 26030 89
all 26031
imp 26032 89
imp 26033 89
imp 23721 26034
imp 26035 89
imp 26029 26036
imp 23729 26037
+ 25990 112
* 25785 26039
= 169 23731
imp 26041 89
all 26042
imp 26043 89
+ 23736 17
= 794 26045
imp 26046 89
all 26047
imp 26048 89
imp 26049 89
imp 26044 26050
imp 26051 89
* 23731 1
= 26053 5
imp 26054 89
all 26055
imp 26056 89
+ 794 5
= 26058 26045
imp 26059 89
all 26060
imp 26061 89
imp 26062 89
imp 26044 26063
imp 26064 89
imp 26057 26065
imp 26052 26066
all 26067
= 169 24311
imp 26069 89
all 26070
imp 26071 89
+ 24316 17
= 1064 26073
imp 26074 89
all 26075
imp 26076 89
imp 26077 89
imp 26072 26078
imp 26079 89
* 24311 1
= 26081 5
imp 26082 89
all 26083
imp 26084 89
+ 1064 5
= 26086 26073
imp 26087 89
all 26088
imp 26089 89
imp 26090 89
imp 26072 26091
imp 26092 89
imp 26085 26093
imp 26080 26094
all 26095
all 26096
= 1205 477
imp 26098 89
all 26099
imp 26100 89
imp 26101 89
imp 475 26102
imp 26103 89
+ 1205 5
= 26105 477
imp 26106 89
all 26107
imp 26108 89
imp 26109 89
imp 475 26110
imp 26111 89
imp 489 26112
imp 26104 26113
all 26114
all 26115
all 26116
spec 503 527 3123
spec 26117 379 26118
spec 26097 5 26119
spec 26068 1 26120
spec 26038 26040 26121
mp 543 26122 3123
= 25167 25848
imp 26124 89
all 26125
imp 26126 89
* 844 534
s 26128
* 26129 127
s 26130
= 26025 26131
imp 26132 89
all 26133
imp 26134 89
* 26131 5
= 26025 26136
imp 26137 89
all 26138
imp 26139 89
imp 26135 26140
= 26053 17
imp 26142 89
all 26143
imp 26144 89
= 26053 69
imp 26146 89
all 26147
imp 26148 89
imp 26145 26149
all 26150
spec 264 25782 3123
spec 26151 25785 26152
spec 26141 26039 26153
* 6 534
s 26155
* 26156 1
= 26157 26131
imp 26158 89
all 26159
imp 26160 89
imp 3663 26161
spec 26162 5 3123
mp 526 26163 3123
mp 26127 26154 26164
mp 26024 26123 26165
intro 26166
intro 26167
gen 26168
gen 26169
mp 25863 26020 26170
intro 26171
mp 25866 25872 26172
intro 26173
mp 25834 3123 26174
intro 26175
gen 26176
mp 25793 25816 26177
intro 26178
dne 26179
intro 26180
intro 26181
intro 26182
gen 26183
gen 26184
gen 26185
gen 26186
mp 567 25781 26187
intro 26188
mp 475 3123 3123
intro 26190
intro 26191
mp 483 3123 26192
intro 26193
dne 26194
mp 475 3123 26195
mp 481 3123 3123
intro 26197
intro 26198
mp 483 3123 26199
intro 26200
dne 26201
+ 527 17
= 26203 25817
imp 26204 89
all 26205
imp 26206 89
= 25089 17
imp 26208 89
all 26209
+ 24549 127
= 1610 26211
imp 26212 89
all 26213
imp 26214 89
* 8 24513
+ 26216 112
= 26203 26217
spec 26213 8 3123
* 18 24544
+ 26220 127
= 11341 26221
* 5 24513
+ 26223 112
subst 20853 527 26224 3123 20961
* 17 24544
+ 26226 127
+ 26227 1
= 26228 26221
* 24544 5
= 1 26230
refl 25089
law 26232
subst 26231 25089 17 3123 26233
subst 3904 17 25089 26234 3906
+ 26227 26230
= 26236 1
* 1 3332
+ 890 112
+ 19111 26239
+ 5 26240
+ 3323 26241
+ 26238 26242
+ 1 26243
= 1 26221
= 26221 1
+ 19111 890
+ 5 26247
+ 3323 26248
+ 26238 26249
+ 1 26250
+ 26251 112
+ 19130 6036
+ 17 26253
+ 990 26254
+ 10925 26255
+ 5 26256
+ 26257 127
= 26258 1
+ 26250 112
+ 1 26260
+ 26256 127
+ 5 26262
= 26263 8
= 26262 1
+ 26249 112
+ 26238 26266
+ 26255 127
+ 10925 26268
+ 10925 1
= 26269 26270
= 26268 1
+ 26248 112
+ 3323 26273
+ 26254 127
+ 990 26275
+ 990 1
= 26276 26277
= 26275 1
+ 26247 112
+ 5 26280
+ 26253 127
+ 17 26282
= 26283 25
+ 26253 1
+ 6036 1
+ 19130 26286
= 26285 26287
+ 19259 5
+ 26289 1
+ 19259 8
= 26290 26291
all 26292
spec 23 19111 3123
spec 26293 890 26294
spec 26288 112 26295
refl 26281
law 26297
subst 26284 26280 26240 26296 26298
+ 26254 1
+ 17 26285
= 26300 26301
+ 112 8
= 159 26303
all 26304
spec 23 5 3123
spec 26305 26247 26306
spec 26302 112 26307
subst 26279 26281 26241 26299 26308
refl 26274
law 26310
subst 26278 26273 26241 26309 26311
+ 26255 1
+ 990 26300
= 26313 26314
+ 10929 5
+ 26316 1
+ 10929 8
= 26317 26318
all 26319
spec 23 3323 3123
spec 26320 26248 26321
spec 26315 112 26322
subst 26272 26274 26242 26312 26323
refl 26267
law 26325
subst 26271 26266 26242 26324 26326
+ 26256 1
+ 10925 26313
= 26328 26329
+ 20279 5
+ 26331 1
+ 20279 8
= 26332 26333
all 26334
spec 23 26238 3123
spec 26335 26249 26336
spec 26330 112 26337
subst 26265 26267 26243 26327 26338
refl 26261
law 26340
subst 26264 26260 26243 26339 26341
+ 26257 1
+ 5 26328
= 26343 26344
spec 23 1 3123
spec 22 26250 26346
spec 26345 112 26347
subst 26259 26261 26244 26342 26348
= 26221 4339
= 26220 1
+ 3332 379
+ 51 26352
* 13 26353
+ 5 17
+ 3501 527
+ 51 26356
* 26355 26357
= 26358 1
+ 26238 3323
+ 1 26360
+ 26361 26248
+ 10925 990
+ 5 26363
+ 26364 26254
= 26365 1
+ 26360 26248
+ 1 26367
+ 26363 26254
+ 5 26369
= 26370 8
+ 26363 1
+ 10925 26277
= 26372 26373
spec 26335 3323 26336
spec 26374 26248 26375
refl 26368
law 26377
subst 26371 26367 26250 26376 26378
+ 26364 1
+ 5 26372
= 26380 26381
spec 22 26360 26346
spec 26382 26248 26383
subst 26366 26368 26251 26379 26384
* 1 26353
* 5 26353
+ 26386 26387
* 5 26357
* 17 26357
+ 26389 26390
= 26391 1
+ 26361 26387
+ 26364 26390
= 26394 26380
= 26390 1
* 5 26352
+ 17365 26397
* 17 51
* 17 26356
+ 26399 26400
= 26401 1
+ 5 26397
+ 17 26400
= 26404 25
* 17 10774
+ 19130 70
= 26406 26407
spec 20221 3332 20222
spec 26408 379 26409
refl 26403
law 26411
subst 26405 26397 26247 26410 26412
+ 1 26400
= 26401 26414
spec 53 5 3123
refl 26398
law 26417
subst 26415 17365 5 26416 26418
subst 26402 26403 26248 26413 26419
* 17 231
+ 26399 70
= 26421 26422
spec 20221 51 20222
spec 26423 26352 26424
subst 26396 26398 26248 26420 26425
refl 26393
law 26427
subst 26395 26387 26248 26426 26428
+ 1 26390
= 26391 26430
= 26389 1
* 1 26352
+ 52 26433
* 5 26356
+ 17365 26435
= 26436 1
+ 1 26433
+ 5 26435
= 26439 8
* 5 10774
+ 10925 59
= 26441 26442
spec 74 1 3123
spec 73 3332 26444
spec 26443 379 26445
refl 26438
law 26447
subst 26440 26433 26360 26446 26448
+ 1 26435
= 26436 26450
refl 26434
law 26452
subst 26451 52 1 17368 26453
subst 26437 26438 26361 26449 26454
* 5 231
+ 17365 59
= 26456 26457
spec 73 51 26444
spec 26458 26352 26459
subst 26432 26434 26361 26455 26460
refl 26388
law 26462
subst 26431 26386 26361 26461 26463
subst 26392 26393 26362 26429 26464
* 26355 1
+ 59 70
= 26466 26467
spec 80 1 3123
spec 79 5 26469
spec 26468 26353 26470
subst 26359 26388 26362 26465 26471
subst 26359 26362 26251 26385 26472
* 13 24513
* 26355 24544
= 26475 26466
= 24544 1
+ 26352 51
+ 26356 51
= 26479 1
+ 3332 6847
+ 3501 231
+ 51 10774
= 26482 26483
+ 7745 8
+ 7745 1
+ 5 26486
= 26485 26487
all 26488
spec 34 3332 3123
spec 26489 51 26490
spec 26484 379 26491
+ 3332 2592
+ 3501 10054
= 26494 10774
refl 26493
law 26496
subst 26495 2592 6847 10767 26497
+ 26356 1
+ 3501 1274
= 26499 26500
+ 7745 5
+ 26502 1
= 26503 26485
all 26504
spec 23 3332 3123
spec 26505 379 26506
spec 26501 51 26507
subst 26480 26493 26481 26498 26508
subst 26480 26481 26353 26492 26509
s 26352
= 1 26479
+ 26352 0
s 26513
+ 26356 0
s 26515
= 26516 193
add0 26352
law 26518
refl 26514
law 26520
subst 26517 26513 26352 26519 26521
addS 26352 0
law 26523
subst 26480 26514 26511 26522 26524
refl 26478
law 26526
subst 26512 26478 26511 26525 26527
= 24544 193
= 24543 1
* 6786 379
* 6847 527
= 26532 1
+ 379 3332
spec 9968 3332 9969
+ 8354 3332
+ 8356 3501
= 26537 10775
refl 26536
law 26539
subst 26538 8354 379 8367 26540
= 20228 20230
spec 6661 127 6662
spec 26542 379 26543
subst 26533 26536 26534 26541 26544
subst 26533 26534 26352 26535 26545
= 24543 3509
= 578 1
spec 20654 51 20655
= 1 2592
= 2592 1
= 18357 193
add0 127
law 26553
refl 10905
law 26555
subst 26552 10904 127 26554 26556
addS 127 0
law 26558
subst 26551 10905 576 26557 26559
refl 10899
law 26561
subst 26550 10899 576 26560 26562
subst 26548 10899 6786 26549 26563
refl 24512
law 26565
subst 26547 576 6786 26564 26566
subst 26530 26531 26352 26546 26567
refl 24513
law 26569
subst 26529 24512 26352 26568 26570
subst 26477 26511 26478 26528 26571
subst 26477 26478 26353 26510 26572
refl 26474
law 26574
subst 26476 24513 26353 26573 26575
= 26220 24549
spec 25763 1 25764
refl 26216
law 26579
subst 26577 8 13 26578 26580
subst 26351 26474 26354 26576 26581
subst 26351 26354 26251 26473 26582
refl 26217
law 26584
subst 26350 26216 26251 26583 26585
subst 26246 26252 26244 26349 26586
subst 26245 26217 26244 26587 26585
+ 26241 26361
+ 6036 127
+ 19130 26590
+ 17 26591
+ 26592 26364
= 26593 1
+ 3323 26240
+ 26238 26595
+ 1 26596
+ 5 26597
+ 990 26591
+ 10925 26599
+ 5 26600
+ 17 26601
= 26602 1
+ 5 26596
+ 1 26604
+ 17 26600
+ 5 26606
= 26607 8
= 26606 1
+ 5 26595
+ 26238 26610
+ 17 26599
+ 10925 26612
= 26613 26270
+ 17 26277
+ 990 25
= 26615 26616
+ 5 113
= 26303 26618
all 26619
spec 34 5 3123
spec 26620 3323 26621
spec 26617 26240 26622
refl 26611
law 26624
subst 26614 26610 26242 26623 26625
+ 17 26270
+ 10925 25
= 26627 26628
spec 26620 26238 26621
spec 26629 26595 26630
subst 26609 26611 26243 26626 26631
refl 26605
law 26633
subst 26608 26604 26243 26632 26634
spec 26620 1 26621
spec 32 26596 26636
subst 26603 26605 26244 26635 26637
+ 26240 26361
+ 5 26639
+ 26591 26364
+ 17 26641
= 26642 25
= 26641 1
+ 3323 26239
+ 26238 26645
+ 1 26646
+ 19111 26647
+ 990 26590
+ 10925 26649
+ 5 26650
+ 19130 26651
= 26652 1
+ 19111 26646
+ 1 26654
+ 19130 26650
+ 5 26656
= 26657 8
= 26656 1
+ 19111 26645
+ 26238 26660
+ 19130 26649
+ 10925 26662
= 26663 26270
+ 19130 26277
+ 19130 1
+ 990 26666
= 26665 26667
+ 19259 1
+ 5 26669
= 26291 26670
all 26671
spec 34 19111 3123
spec 26672 3323 26673
spec 26668 26239 26674
refl 26661
law 26676
subst 26664 26660 26595 26675 26677
+ 19130 26270
+ 10925 26666
= 26679 26680
spec 26672 26238 26673
spec 26681 26645 26682
subst 26659 26661 26596 26678 26683
refl 26655
law 26685
subst 26658 26654 26596 26684 26686
+ 19130 8
+ 5 26666
= 26688 26689
spec 26672 1 26673
spec 26690 26646 26691
subst 26653 26655 26597 26687 26692
+ 26239 26361
+ 19111 26694
+ 26590 26364
+ 19130 26696
= 26697 26666
= 26696 1
+ 3323 112
+ 26238 26700
+ 1 26701
+ 890 26702
+ 990 127
+ 10925 26704
+ 5 26705
+ 6036 26706
= 26707 1
+ 890 26701
+ 1 26709
+ 6036 26705
+ 5 26711
= 26712 8
= 26711 1
+ 890 26700
+ 26238 26715
+ 6036 26704
+ 10925 26717
= 26718 26270
+ 6036 26277
+ 990 26286
= 26720 26721
+ 13772 8
+ 5 18584
= 26723 26724
all 26725
spec 34 890 3123
spec 26726 3323 26727
spec 26722 112 26728
refl 26716
law 26730
subst 26719 26715 26645 26729 26731
+ 6036 26270
+ 10925 26286
= 26733 26734
spec 26726 26238 26727
spec 26735 26700 26736
subst 26714 26716 26646 26732 26737
refl 26710
law 26739
subst 26713 26709 26646 26738 26740
+ 6036 8
+ 5 26286
= 26742 26743
spec 26726 1 26727
spec 26744 26701 26745
subst 26708 26710 26647 26741 26746
+ 112 26361
+ 890 26748
+ 127 26364
+ 6036 26750
= 26751 26286
= 26750 1
+ 112 26360
+ 1 26754
+ 127 26363
+ 5 26756
= 26757 8
= 26756 1
+ 112 3323
+ 26238 26760
+ 127 990
+ 10925 26762
= 26763 26270
spec 10896 3323 10897
refl 26761
law 26766
subst 26764 26760 26700 26765 26767
+ 127 26270
+ 10925 128
= 26769 26770
+ 379 8
+ 5 2359
= 26772 26773
all 26774
spec 34 112 3123
spec 26775 26238 26776
spec 26771 3323 26777
subst 26759 26761 26701 26768 26778
refl 26755
law 26780
subst 26758 26754 26701 26779 26781
+ 5 128
= 18611 26783
spec 26775 1 26776
spec 26784 26360 26785
subst 26753 26755 26702 26782 26786
refl 26749
law 26788
subst 26752 26748 26702 26787 26789
+ 26590 1
+ 6036 128
= 26791 26792
+ 13772 5
+ 26794 1
= 26795 26723
all 26796
spec 23 890 3123
spec 26797 112 26798
spec 26793 26361 26799
subst 26699 26749 26703 26790 26800
subst 26699 26703 26647 26747 26801
refl 26695
law 26803
subst 26698 26694 26647 26802 26804
+ 26591 1
+ 19130 26791
= 26806 26807
spec 26293 26239 26294
spec 26808 26361 26809
subst 26644 26695 26648 26805 26810
subst 26644 26648 26597 26693 26811
refl 26640
law 26813
subst 26643 26639 26597 26812 26814
+ 26592 1
+ 17 26806
= 26816 26817
spec 26305 26240 26306
spec 26818 26361 26819
subst 26594 26640 26598 26815 26820
subst 26594 26598 26244 26638 26821
+ 26241 25089
+ 26592 26230
= 26824 26816
= 26230 1
* 26353 1
* 26357 5
= 26828 1
* 26352 1
+ 55 26830
* 26356 5
+ 734 26832
= 26833 1
+ 1 26830
+ 5 26832
= 26836 8
= 26832 1
+ 3385 2491
+ 10951 3517
= 26840 1
+ 26238 2491
+ 10925 3517
= 26843 26270
refl 26842
law 26845
subst 26844 2491 3323 19621 26846
= 26840 20237
= 10951 1
* 127 3323
= 10954 1
* 3356 379
* 890 1
* 5 2491
= 26853 26854
spec 85 127 19614
spec 26855 379 26856
* 3343 379
= 10963 3509
spec 3324 1 3325
refl 26858
law 26861
subst 26859 3343 3356 26860 26862
= 1 10963
spec 3521 1 3522
spec 3369 379 26865
subst 26864 26858 26850 26866 26862
subst 26851 26858 26852 26863 26867
subst 26851 26852 26238 26857 26868
= 10979 2491
refl 3386
law 26871
subst 26870 2491 3323 19621 26872
spec 3541 1 3542
subst 26849 3386 26850 26873 26874
subst 26849 26850 26238 26869 26875
refl 26839
law 26877
subst 26848 3385 26238 26876 26878
subst 26841 26842 26360 26847 26879
* 26356 1
+ 3539 3310
= 26881 26882
* 26502 1
+ 8041 59
= 26884 26885
all 26886
spec 80 3332 3123
spec 26887 379 26888
spec 26883 1 26889
subst 26838 26839 26360 26880 26890
refl 26835
law 26892
subst 26837 26830 26360 26891 26893
+ 1 26832
= 26833 26895
refl 26831
law 26897
subst 26896 55 1 20239 26898
subst 26834 26835 26361 26894 26899
* 26357 1
+ 55 26881
= 26901 26902
spec 6661 26352 6662
spec 26903 1 26904
subst 26829 26831 26361 26900 26905
= 26230 64
subst 26907 24513 26353 26573 26233
subst 26826 26827 26361 26906 26908
refl 26823
law 26910
subst 26825 25089 26361 26909 26911
+ 1 26230
= 26236 26913
= 26227 1
= 26227 4339
= 26226 1
= 26226 70
refl 26223
law 26919
subst 26918 24513 26353 26573 26920
subst 26917 26387 26248 26426 26921
refl 26224
law 26923
subst 26916 26223 26248 26922 26924
subst 26915 26273 26241 26309 26925
+ 26224 25089
refl 26927
law 26928
subst 26914 26224 26241 26926 26929
subst 26237 26823 26589 26912 26930
subst 26237 26589 26244 26822 26931
subst 26237 26244 26217 26588 26932
subst 26229 25089 17 26235 26933
subst 26222 26224 527 26225 26934
mp 26218 26219 26935
intro 26936
mp 26215 3123 26937
intro 26938
gen 26939
mp 26210 3123 26940
intro 26941
dne 26942
mp 26207 3123 26943
intro 26944
gen 26945
mp 480 26202 26946
intro 26947
dne 26948
mp 494 26196 26949
intro 26950
intro 26951
intro 26952
gen 26953
gen 26954
gen 26955
gen 26956
gen 26957
mp 504 26189 26958
intro 26959
* 681 2931
+ 112 26961
= 26962 1
* 1 9978
* 112 112
* 17 26965
* 1 26966
+ 17 9978
+ 5 26968
+ 26967 26969
+ 26964 26970
+ 19102 26971
+ 64 26972
* 5 2931
+ 26974 112
* 26975 576
+ 26976 17
= 1 26977
= 26977 1
+ 26967 26968
+ 26964 26980
+ 19102 26981
+ 64 26982
+ 26983 5
* 127 127
* 112 26985
* 5 26986
+ 112 3318
+ 26987 26988
+ 3319 26989
+ 19137 26990
+ 9232 26991
+ 26992 17
= 26993 1
+ 26982 5
+ 64 26995
+ 26991 17
+ 9232 26997
= 26998 19816
= 26997 1
+ 26981 5
+ 19102 27001
+ 26990 17
+ 19137 27003
= 27004 19166
= 27003 1
+ 26980 5
+ 26964 27007
+ 26989 17
+ 3319 27009
+ 3319 1
= 27010 27011
= 27009 1
+ 26968 5
+ 26967 27014
+ 26988 17
+ 26987 27016
+ 26987 1
= 27017 27018
= 27016 1
+ 5 9978
+ 17 27021
+ 112 25
+ 17 113
= 27023 27024
all 26784
spec 34 17 3123
spec 27026 5 27027
spec 27025 9978 27028
+ 17 19799
+ 3318 17
+ 112 27031
= 27032 113
+ 3318 1
+ 1 3318
= 27034 27035
spec 15 9978 3123
spec 27036 5 27037
refl 27030
law 27039
subst 27033 19799 27021 27038 27040
+ 26988 1
+ 112 27034
= 27042 27043
spec 18613 9978 18614
spec 27044 5 27045
subst 27020 27030 27022 27041 27046
subst 27020 27022 26969 27029 27047
refl 27015
law 27049
subst 27019 27014 26969 27048 27050
+ 26989 1
+ 26987 27042
= 27052 27053
* 379 379
* 127 27055
* 17 27056
+ 27057 5
+ 27058 1
+ 27057 8
= 27059 27060
all 27061
spec 23 26967 3123
spec 27062 26968 27063
spec 27054 5 27064
subst 27013 27015 26970 27051 27065
refl 27008
law 27067
subst 27012 27007 26970 27066 27068
+ 26990 1
+ 3319 27052
= 27070 27071
* 17 3332
+ 27073 5
+ 27074 1
+ 27073 8
= 27075 27076
all 27077
spec 23 26964 3123
spec 27078 26980 27079
spec 27072 5 27080
subst 27006 27008 26971 27069 27081
refl 27002
law 27083
subst 27005 27001 26971 27082 27084
+ 26991 1
+ 19137 27070
= 27086 27087
spec 19537 26981 19538
spec 27088 5 27089
subst 27000 27002 26972 27085 27090
refl 26996
law 27092
subst 26999 26995 26972 27091 27093
+ 26992 1
+ 9232 27086
= 27095 27096
spec 20674 26982 20675
spec 27097 5 27098
subst 26994 26996 26973 27094 27099
= 26977 42
= 26976 1
+ 26964 17
+ 64 27103
* 27104 2753
+ 3319 112
+ 9232 27106
* 27107 6786
= 27108 1
+ 64 19102
+ 27110 26981
+ 9232 19137
+ 27112 1
+ 9232 19166
= 27113 27114
spec 20674 19102 20675
spec 27115 26981 27116
* 64 2753
* 27103 2753
+ 27118 27119
* 9232 6786
* 27106 6786
+ 27121 27122
= 27123 1
+ 27110 27119
+ 27112 27122
= 27126 27113
= 27122 1
+ 26964 26967
+ 27129 26968
+ 3319 26987
+ 27131 1
+ 3319 27018
= 27132 27133
spec 27078 26967 27079
spec 27134 26968 27135
* 26964 2753
* 17 2753
+ 27137 27138
* 3319 6786
* 112 6786
+ 27140 27141
= 27142 1
+ 27129 27138
+ 27131 27141
= 27145 27132
= 27141 1
+ 26399 9978
* 112 51
+ 27149 3318
= 27150 27035
spec 53 17 3123
refl 27148
law 27153
subst 27151 26399 17 27152 27154
* 112 231
+ 27149 253
= 27156 27157
* 127 8
+ 2940 3343
= 27159 27160
all 27161
spec 74 17 3123
spec 27162 51 27163
spec 27158 112 27164
subst 27147 27148 26968 27155 27165
refl 27144
law 27167
subst 27146 27138 26968 27166 27168
+ 1 27141
= 27142 27170
= 27140 1
* 26964 51
* 26964 112
+ 27173 27174
* 3319 51
* 3319 127
+ 27176 27177
= 27178 1
+ 26964 27174
+ 3319 27177
= 27181 27011
= 27177 1
* 9978 112
* 1 27184
* 3318 127
* 5 27186
= 27187 59
spec 10029 112 10030
refl 27185
law 27190
subst 27188 27184 26966 27189 27191
* 3319 1
* 5 10027
= 27193 27194
spec 85 9978 19614
spec 27195 112 27196
subst 27183 27185 26967 27192 27197
refl 27180
law 27199
subst 27182 27174 26967 27198 27200
+ 1 27177
= 27178 27202
spec 53 26964 3123
refl 27175
law 27205
subst 27203 27173 26964 27204 27206
subst 27179 27180 27129 27201 27207
* 3319 231
+ 27176 27193
= 27209 27210
* 27073 8
* 27073 5
* 27073 1
+ 27213 27214
= 27212 27215
all 27216
spec 74 26964 3123
spec 27217 51 27218
spec 27211 112 27219
subst 27172 27175 27129 27208 27220
refl 27139
law 27222
subst 27171 27137 27129 27221 27223
subst 27143 27144 27130 27169 27224
* 27106 1
+ 27193 253
= 27226 27227
* 27074 1
+ 27214 59
= 27229 27230
all 27231
spec 80 26964 3123
spec 27232 17 27233
spec 27228 2753 27234
subst 27128 27139 27130 27225 27235
subst 27128 27130 26981 27136 27236
refl 27125
law 27238
subst 27127 27119 26981 27237 27239
+ 1 27122
= 27123 27241
= 27121 1
* 64 51
+ 27244 19746
* 9232 51
+ 27246 19749
= 27247 1
+ 64 19746
+ 9232 19749
= 27250 19816
refl 27249
law 27252
subst 27251 19746 19102 19791 27253
+ 1 19749
= 27247 27255
spec 53 64 3123
refl 27245
law 27258
subst 27256 27244 64 27257 27259
subst 27248 27249 27110 27254 27260
* 9232 231
+ 27246 19787
= 27262 27263
spec 20635 51 20636
spec 27264 112 27265
subst 27243 27245 27110 27261 27266
refl 27120
law 27268
subst 27242 27118 27110 27267 27269
subst 27124 27125 27111 27240 27270
* 27107 1
+ 19787 27226
= 27272 27273
spec 19803 27103 19804
spec 27274 2753 27275
subst 27109 27120 27111 27271 27276
subst 27109 27111 26983 27117 27277
* 27104 298
* 27107 576
= 27280 27272
refl 27279
law 27282
subst 27281 298 2753 10918 27283
= 26976 11194
= 26975 1
+ 64 26964
+ 27287 17
+ 9232 3319
+ 27289 1
+ 9232 27011
= 27290 27291
spec 20674 26964 20675
spec 27292 17 27293
= 26975 11341
= 26974 1
* 1 27021
* 5 25
+ 9232 59
= 27298 27299
spec 73 5 26444
spec 27300 9978 27301
= 26974 59
= 2931 1
= 2931 42
refl 460
law 27306
subst 27305 363 9978 10035 27307
subst 27304 19799 27021 27038 27308
refl 463
law 27310
subst 27303 460 27021 27309 27311
subst 27296 27297 27287 27302 27312
refl 464
law 27314
subst 27295 463 27287 27313 27315
subst 27286 27288 27104 27294 27316
refl 465
law 27318
subst 27285 464 27104 27317 27319
subst 27102 27279 27105 27284 27320
subst 27102 27105 26983 27278 27321
refl 466
law 27323
subst 27101 465 26983 27322 27324
subst 26979 26984 26973 27100 27325
subst 26978 466 26973 27326 27324
+ 26967 27021
+ 26964 27328
+ 19102 27329
+ 64 27330
+ 17 27331
+ 17 3318
+ 26987 27333
+ 3319 27334
+ 19137 27335
+ 9232 27336
+ 112 27337
= 27338 1
+ 17 27330
+ 64 27340
+ 112 27336
+ 9232 27342
= 27343 19816
= 27342 1
+ 17 27329
+ 19102 27346
+ 112 27335
+ 19137 27348
= 27349 19166
= 27348 1
+ 17 27328
+ 26964 27352
+ 112 27334
+ 3319 27354
= 27355 27011
= 27354 1
+ 26967 27022
+ 112 27333
+ 26987 27359
= 27360 27018
refl 27358
law 27362
subst 27361 27022 26969 27029 27363
+ 112 27018
+ 26987 113
= 27365 27366
spec 27026 26967 27027
spec 27367 27021 27368
subst 27357 27358 26970 27364 27369
refl 27353
law 27371
subst 27356 27352 26970 27370 27372
+ 112 27011
+ 3319 113
= 27374 27375
spec 27026 26964 27027
spec 27376 27328 27377
subst 27351 27353 26971 27373 27378
refl 27347
law 27380
subst 27350 27346 26971 27379 27381
+ 112 19166
+ 19137 113
= 27383 27384
spec 27026 19102 27027
spec 27385 27329 27386
subst 27345 27347 26972 27382 27387
refl 27341
law 27389
subst 27344 27340 26972 27388 27390
+ 112 19816
+ 9232 113
= 27392 27393
spec 27026 64 27027
spec 27394 27330 27395
subst 27339 27341 26973 27391 27396
= 26962 113
= 26961 1
+ 1 2227
+ 51 27400
* 27401 27021
+ 5 3335
+ 51 27403
* 27404 27333
= 27405 1
+ 19102 27129
+ 64 27407
+ 27021 27408
+ 19137 27131
+ 9232 27410
+ 27333 27411
= 27412 1
+ 26967 9978
+ 26964 27414
+ 19102 27415
+ 64 27416
+ 5 27417
+ 26987 3318
+ 3319 27419
+ 19137 27420
+ 9232 27421
+ 17 27422
= 27423 1
+ 5 27416
+ 64 27425
+ 17 27421
+ 9232 27427
= 27428 19816
= 27427 1
+ 5 27415
+ 19102 27431
+ 17 27420
+ 19137 27433
= 27434 19166
= 27433 1
+ 5 27414
+ 26964 27437
+ 17 27419
+ 3319 27439
= 27440 27011
+ 17 27018
+ 26987 25
= 27442 27443
spec 26620 26967 26621
spec 27444 9978 27445
refl 27438
law 27447
subst 27441 27437 27328 27446 27448
+ 17 27011
+ 3319 25
= 27450 27451
spec 26620 26964 26621
spec 27452 27414 27453
subst 27436 27438 27329 27449 27454
refl 27432
law 27456
subst 27435 27431 27329 27455 27457
+ 17 19166
+ 19137 25
= 27459 27460
spec 26620 19102 26621
spec 27461 27415 27462
subst 27430 27432 27330 27458 27463
refl 27426
law 27465
subst 27429 27425 27330 27464 27466
+ 17 19816
+ 9232 25
= 27468 27469
spec 26620 64 26621
spec 27470 27416 27471
subst 27424 27426 27331 27467 27472
+ 9978 27408
+ 5 27474
+ 3318 27411
+ 17 27476
= 27477 25
= 27476 1
+ 9978 27407
+ 64 27480
+ 3318 27410
+ 9232 27482
= 27483 19816
= 27482 1
+ 9978 27129
+ 19102 27486
+ 3318 27131
+ 19137 27488
= 27489 19166
= 27488 1
+ 9978 26967
+ 26964 27492
+ 3318 26987
+ 3319 27494
= 27495 27011
spec 27036 26967 27037
refl 27493
law 27498
subst 27496 27492 27414 27497 27499
+ 3318 27011
+ 3319 27034
= 27501 27502
+ 3332 8
+ 3332 1
+ 5 27505
= 27504 27506
all 27507
spec 34 9978 3123
spec 27508 26964 27509
spec 27503 26967 27510
subst 27491 27493 27415 27500 27511
refl 27487
law 27513
subst 27490 27486 27415 27512 27514
+ 3318 19166
+ 19137 27034
= 27516 27517
spec 27508 19102 27509
spec 27518 27129 27519
subst 27485 27487 27416 27515 27520
refl 27481
law 27522
subst 27484 27480 27416 27521 27523
+ 3318 19816
+ 9232 27034
= 27525 27526
spec 27508 64 27509
spec 27527 27407 27528
subst 27479 27481 27417 27524 27529
refl 27475
law 27531
subst 27478 27474 27417 27530 27532
+ 27333 1
+ 17 27034
= 27534 27535
spec 26305 9978 26306
spec 27536 27408 27537
subst 27413 27475 27418 27533 27538
subst 27413 27418 27331 27473 27539
* 51 27021
* 27400 27021
+ 27541 27542
* 51 27333
* 27403 27333
+ 27544 27545
= 27546 1
+ 27021 27542
+ 27333 27545
= 27549 27534
= 27545 1
+ 19102 26967
+ 27287 27552
+ 19137 26987
+ 27289 27554
= 27555 1
+ 26964 27552
+ 64 27557
+ 3319 27554
+ 9232 27559
= 27560 19816
+ 3319 19166
+ 19137 27011
= 27562 27563
+ 27073 1
+ 5 27565
= 27076 27566
all 27567
spec 34 26964 3123
spec 27568 19102 27569
spec 27564 26967 27570
refl 27558
law 27572
subst 27561 27557 27407 27571 27573
spec 27292 27552 27293
subst 27556 27558 27408 27574 27575
* 2227 27021
+ 27297 27577
* 5 27333
* 3335 27333
+ 27579 27580
= 27581 1
+ 27287 27577
+ 27289 27580
= 27584 27290
= 27580 1
* 2227 5
* 2227 9978
+ 27587 27588
* 3335 17
* 3335 3318
+ 27590 27591
= 27592 1
+ 19102 27588
+ 19137 27591
= 27595 19166
= 27591 1
* 112 9978
* 1 27598
* 127 3318
* 5 27600
= 27601 59
= 27600 1
* 363 112
* 2930 127
= 27605 3356
refl 27604
law 27607
subst 27606 363 9978 10035 27608
= 1 27605
* 2930 1
* 127 253
= 27611 27612
spec 3370 17 3371
spec 27613 112 27614
subst 27610 27604 27598 27615 27608
subst 27603 27604 27184 27609 27616
subst 27603 27184 26966 27189 27617
refl 27599
law 27619
subst 27602 27598 26966 27618 27620
* 3335 1
* 5 3343
= 27622 27623
spec 85 112 19614
spec 27624 9978 27625
subst 27597 27599 26967 27621 27626
refl 27594
law 27628
subst 27596 27588 26967 27627 27629
+ 1 27591
= 27592 27631
= 27590 1
* 1 148
* 5 146
= 27635 59
refl 27634
law 27637
subst 27636 148 2290 3359 27638
spec 27624 5 27625
subst 27633 27634 19102 27639 27640
refl 27589
law 27642
subst 27632 27587 19102 27641 27643
subst 27593 27594 27552 27630 27644
* 3335 25
+ 27590 27622
= 27646 27647
* 3337 8
* 3337 5
* 3337 1
+ 27650 27651
= 27649 27652
all 27653
spec 74 2227 3123
spec 27654 5 27655
spec 27648 9978 27656
subst 27586 27589 27552 27645 27657
refl 27583
law 27659
subst 27585 27577 27552 27658 27660
+ 1 27580
= 27581 27662
refl 27578
law 27664
subst 27663 27297 27287 27302 27665
subst 27582 27583 27553 27661 27666
* 27403 1
+ 59 27622
= 27668 27669
spec 79 2227 26469
spec 27670 27021 27671
subst 27551 27578 27553 27667 27672
subst 27551 27553 27408 27576 27673
refl 27548
law 27675
subst 27550 27542 27408 27674 27676
+ 1 27545
= 27546 27678
= 27544 1
* 51 9978
+ 734 27681
* 51 3318
+ 6718 27683
= 27684 1
+ 5 27681
+ 17 27683
= 27687 25
spec 56 9978 3123
refl 27686
law 27690
subst 27688 27681 9978 27689 27691
+ 1 27683
= 27684 27693
refl 27682
law 27695
subst 27694 734 5 6734 27696
subst 27685 27686 27021 27692 27697
* 51 25
+ 6718 55
= 27699 27700
spec 19725 5 19726
spec 27701 9978 27702
subst 27680 27682 27021 27698 27703
refl 27543
law 27705
subst 27679 27541 27021 27704 27706
subst 27547 27548 27409 27677 27707
* 27404 1
+ 55 27668
= 27709 27710
spec 6661 27400 6662
spec 27711 27021 27712
subst 27406 27543 27409 27708 27713
subst 27406 27409 27331 27540 27714
* 27401 460
* 27404 2931
= 27717 27709
refl 27716
law 27719
subst 27718 460 27021 27309 27720
* 1 2931
= 26961 27722
= 681 1
+ 27400 51
+ 27403 51
= 27726 1
+ 51 2227
+ 1 27728
+ 5 231
= 27730 13111
spec 34 1 3123
spec 33 51 27732
spec 27731 2227 27733
+ 2227 51
+ 1 27735
+ 3335 51
+ 5 27737
= 27738 8
+ 3335 1
+ 1 3335
= 27740 27741
spec 15 2227 3123
spec 27742 51 27743
refl 27736
law 27745
subst 27739 27735 27728 27744 27746
+ 27403 1
+ 5 27740
= 27748 27749
spec 22 2227 26346
spec 27750 51 27751
subst 27727 27736 27729 27747 27752
subst 27727 27729 27401 27734 27753
s 27400
= 1 27726
+ 27400 0
s 27757
+ 27403 0
s 27759
= 27760 193
add0 27400
law 27762
refl 27758
law 27764
subst 27761 27757 27400 27763 27765
addS 27400 0
law 27767
subst 27727 27758 27755 27766 27768
refl 27725
law 27770
subst 27756 27725 27755 27769 27771
= 681 193
= 583 1
* 2753 1
* 6786 5
= 27776 1
+ 55 253
+ 734 2940
= 27779 1
+ 1 253
+ 5 2940
= 27782 8
refl 27781
law 27784
subst 27783 253 2227 3811 27785
+ 1 2940
= 27779 27787
refl 27778
law 27789
subst 27788 55 1 20239 27790
subst 27780 27781 27400 27786 27791
* 6786 1
+ 55 3343
= 27793 27794
spec 6661 112 6662
spec 27795 1 27796
subst 27777 27778 27400 27792 27797
= 583 64
refl 303
law 27800
subst 27799 298 2753 10918 27801
subst 27774 27775 27400 27798 27802
refl 459
law 27804
subst 27773 303 27400 27803 27805
subst 27724 27755 27725 27772 27806
subst 27724 27725 27401 27754 27807
refl 461
law 27809
subst 27723 459 27401 27808 27810
subst 27399 27716 27402 27721 27811
subst 27399 27402 27331 27715 27812
refl 462
law 27814
subst 27398 461 27331 27813 27815
subst 26963 27332 26973 27397 27816
subst 26963 26973 466 27327 27817
gen 27818
gen 27819
gen 27820
gen 27821
mp 471 26960 27822
intro 27823
imp 438 25789
all 27825
imp 27826 89
all 27827
imp 27828 89
imp 204 27829
all 27830
spec 27830 1 3123
spec 92 1 3123
mp 92 27832 27833
intro 27834
imp 302 25789
all 27836
imp 27837 89
all 27838
imp 27839 89
imp 394 27840
imp 27830 27841
all 27842
imp 1400 449
all 27844
imp 27845 89
all 27846
imp 27847 89
imp 97 27848
ind 27830
s 4243
* 27851 1
* 318 0
s 27853
= 27852 27854
imp 27855 89
all 27856
imp 27857 89
imp 1400 27858
all 27859
spec 27846 0 3123
spec 181 1 3123
imp 97 186
imp 752 27863
all 21963
spec 125 193 3123
spec 27865 0 27866
spec 27864 1 27867
mp 1400 27868 3123
mp 97 27869 3893
mp 180 27862 27870
intro 27871
dne 27872
intro 27873
gen 27874
mp 27860 27861 27875
intro 27876
intro 27877
mp 27849 27850 27878
spec 25048 5 25049
mp 102 27880 25051
mp 394 27881 3123
mp 204 3123 27882
* 24544 17
s 27884
= 25799 27885
imp 27886 89
all 27887
imp 27888 89
imp 16946 27889
all 27890
imp 27891 89
all 27892
imp 27893 89
* 399 5
= 27895 25989
imp 27896 89
all 27897
imp 27898 89
imp 27899 89
all 27900
* 529 5
= 27902 26000
imp 27903 89
all 27904
imp 27905 89
imp 27906 89
all 27907
imp 27908 89
imp 2963 27909
imp 16746 27910
imp 24542 27911
imp 2479 27912
imp 4233 24588
imp 244 27914
all 27915
* 700 5
s 26025
= 27917 27918
imp 27919 89
all 27920
imp 27921 89
imp 27922 89
all 27923
imp 27924 89
imp 394 27925
imp 10354 27926
imp 27916 27927
imp 3236 27928
all 27929
= 59 705
imp 27931 89
all 27932
imp 27933 89
imp 378 27934
imp 244 27935
all 27936
* 789 5
* 23805 1
s 27939
= 27938 27940
imp 27941 89
all 27942
imp 27943 89
imp 27944 89
all 27945
imp 27946 89
imp 394 27947
imp 390 27948
imp 27937 27949
imp 2770 27950
all 27951
all 27952
spec 415 112 3123
spec 27953 17 27954
spec 27930 17 27955
spec 27913 5 27956
mp 374 27957 3123
mp 386 27958 3123
spec 92 17 3123
mp 16690 27959 27960
mp 811 27961 3123
= 7 578
imp 27963 89
all 27964
imp 27965 89
* 26129 17
s 27967
= 26157 27968
imp 27969 89
all 27970
imp 27971 89
imp 27966 27972
all 27973
imp 27974 89
all 27975
imp 27976 89
= 7 844
imp 27978 89
all 27979
imp 27980 89
* 24801 1
* 24832 17
s 27983
= 27982 27984
imp 27985 89
all 27986
imp 27987 89
imp 27981 27988
all 27989
imp 27990 89
all 27991
imp 27992 89
* 127 27968
+ 27994 17
* 26129 27995
s 27996
= 26157 27997
imp 27998 89
all 27999
imp 28000 89
imp 27966 28001
all 28002
* 17 25989
+ 28004 1
spec 27991 28005 3123
* 789 1
= 28007 5
imp 28008 89
all 28009
imp 28010 89
s 26230
* 25848 28012
* 112 28012
+ 28014 5
* 24544 28015
s 28016
= 1 27997
* 26129 1
s 28019
* 127 28020
+ 28021 1
* 26129 28022
s 28023
* 26131 28020
= 28024 28025
* 24832 1
s 28027
* 5 28028
+ 28029 1
* 24832 28030
s 28031
* 24832 5
s 28033
* 28034 28028
= 28032 28035
all 28036
spec 426 24544 3123
spec 28037 112 28038
spec 28026 5 28039
refl 28017
law 28041
subst 28018 28017 28013 28040 28042
imp 3841 89
* 26131 27968
= 26157 28045
imp 28046 89
all 28047
imp 28048 89
* 24832 379
s 28050
= 28007 28051
imp 28052 89
all 28053
imp 28054 89
* 28051 5
= 28007 28056
imp 28057 89
all 28058
imp 28059 89
imp 28055 28060
= 26081 17
imp 28062 89
all 28063
imp 28064 89
= 26081 69
imp 28066 89
all 28067
imp 28068 89
imp 28065 28069
all 28070
* 193 527
s 28072
spec 264 28073 3123
spec 28071 25848 28074
spec 28061 28012 28075
= 27982 28051
imp 28077 89
all 28078
imp 28079 89
imp 3663 28080
spec 28081 1 3123
spec 209 127 25741
spec 267 1 3123
spec 266 127 28084
mp 27966 28085 3123
mp 11617 28083 28086
mp 28044 28087 3123
mp 2939 28082 28088
mp 26161 28076 28089
mp 28049 3123 28090
intro 28091
* 24832 112
s 28093
* 28051 28094
= 27982 28095
imp 28096 89
all 28097
imp 28098 89
subst 4135 1 127 3123 4144
* 844 705
s 28101
* 28102 1
= 28103 5
imp 28104 89
all 28105
imp 28106 89
* 28012 25848
= 1 28045
* 26131 1
* 1 26131
= 28110 28111
spec 66 25848 3123
spec 28112 28012 28113
refl 28013
law 28115
subst 28109 28013 28108 28114 28116
* 23775 1
= 28118 27968
imp 28119 89
all 28120
imp 28121 89
= 28103 28094
imp 28123 89
all 28124
imp 28125 89
* 28094 5
= 28103 28127
imp 28128 89
all 28129
imp 28130 89
imp 28126 28131
* 4670 1
= 28133 17
imp 28134 89
all 28135
imp 28136 89
= 28133 69
imp 28138 89
all 28139
imp 28140 89
imp 28137 28141
all 28142
spec 264 23746 3123
spec 28143 28012 28144
spec 28132 25848 28145
* 23746 17
= 28147 28012
spec 28120 17 3123
mp 28148 28149 3123
intro 28150
mp 28122 28146 28151
subst 28107 28108 28013 28117 28152
subst 28099 127 1 28100 28153
mp 28049 3123 28154
intro 28155
mp 28044 28092 28156
intro 28157
dne 28158
subst 28011 28013 28017 28043 28159
intro 28160
gen 28161
mp 28003 28006 28162
intro 28163
mp 27993 3123 28164
intro 28165
gen 28166
mp 27898 3123 28167
intro 28168
dne 28169
mp 27977 3123 28170
intro 28171
gen 28172
mp 27901 27962 28173
intro 28174
dne 28175
mp 27894 3123 28176
intro 28177
gen 28178
mp 27828 27883 28179
intro 28180
dne 28181
intro 28182
intro 28183
gen 28184
mp 27843 27879 28185
mp 27831 27835 28186
intro 28187
intro 28188
gen 28189
gen 28190
mp 458 27824 28191
intro 28192
s 148
* 17 28194
+ 28195 5
* 112 28196
s 28197
= 28198 1
* 17 17
* 5 28200
* 1 28201
+ 3392 9232
+ 28202 28203
+ 51 28204
s 363
* 28206 28194
= 1 28207
= 28207 1
+ 51 9232
+ 51 3392
* 28210 28211
+ 51 9978
+ 51 2290
* 28213 28214
= 28215 1
+ 28202 9232
+ 28211 28217
* 5 26966
+ 28219 9978
+ 28214 28220
= 28221 1
+ 3392 28217
+ 51 28223
+ 2290 28220
+ 51 28225
= 28226 231
+ 28219 1
+ 2290 28228
+ 2290 1
+ 28219 28230
= 28229 28231
+ 3341 8
+ 3341 1
+ 5 28234
= 28233 28235
all 28236
spec 34 3392 3123
spec 28237 28202 28238
spec 28232 9232 28239
refl 28224
law 28241
subst 28227 28223 28204 28240 28242
+ 28214 1
+ 51 28230
= 28244 28245
spec 13113 3392 13114
spec 28246 28217 28247
subst 28222 28224 28205 28243 28248
* 51 28211
* 9232 28211
+ 28250 28251
* 51 28214
* 9978 28214
+ 28253 28254
= 28255 1
+ 28211 28251
+ 28214 28254
= 28258 28244
= 28254 1
+ 9232 28202
+ 1 9978
= 12067 28262
spec 15 9232 3123
spec 28263 28202 28264
* 9232 3392
+ 27246 28266
* 9978 51
* 9978 2290
+ 28268 28269
= 28270 1
+ 9232 28266
+ 9978 28269
= 28273 12067
= 28269 1
* 1 28200
* 5 28276
* 5 26965
* 17 28278
= 28279 1
* 64 28200
spec 19789 28200 19790
* 59 28200
* 69 26965
* 1 26965
= 28284 28285
refl 28283
law 28287
subst 28286 59 64 19826 28288
= 1 28284
spec 84 28200 19831
subst 28290 28283 28277 28291 28288
subst 28280 28283 28281 28289 28292
subst 28280 28281 28202 28282 28293
* 17 3392
* 5 28295
* 112 2290
* 17 28297
= 28298 70
= 28297 1
* 3392 17
* 2290 1
* 5 253
= 28302 28303
spec 85 17 19614
spec 28304 17 28305
* 70 17
* 148 112
= 28308 2227
spec 9991 1 9992
refl 28307
law 28311
subst 28309 70 3392 28310 28312
= 1 28308
spec 10014 1 10015
spec 3348 17 28315
subst 28314 28307 28295 28316 28312
subst 28300 28307 28301 28313 28317
subst 28300 28301 28276 28306 28318
refl 28296
law 28320
subst 28299 28295 28276 28319 28321
spec 9984 3392 9985
subst 28275 28296 28277 28322 28323
subst 28275 28277 28202 28294 28324
refl 28272
law 28326
subst 28274 28266 28202 28325 28327
+ 1 28269
= 28270 28329
spec 53 9232 3123
refl 28267
law 28332
subst 28330 27246 9232 28331 28333
subst 28271 28272 28261 28328 28334
* 9978 231
+ 28268 9982
= 28336 28337
* 3318 8
+ 3331 10027
= 28339 28340
all 28341
spec 74 9232 3123
spec 28342 51 28343
spec 28338 3392 28344
subst 28260 28267 28261 28335 28345
subst 28260 28261 28217 28265 28346
refl 28257
law 28348
subst 28259 28251 28217 28347 28349
+ 1 28254
= 28255 28351
= 28253 1
* 51 3392
+ 4950 28354
* 51 2290
+ 4950 28356
= 28357 1
+ 51 28354
+ 51 28356
= 28360 231
spec 56 3392 3123
refl 28359
law 28363
subst 28361 28354 3392 28362 28364
+ 1 28356
= 28357 28366
refl 28355
law 28368
subst 28367 4950 51 4993 28369
subst 28358 28359 28211 28365 28370
* 51 231
+ 4950 55
= 28372 28373
spec 19725 51 19726
spec 28374 3392 28375
subst 28353 28355 28211 28371 28376
refl 28252
law 28378
subst 28352 28250 28211 28377 28379
subst 28256 28257 28218 28350 28380
* 28213 1
+ 55 9982
= 28382 28383
spec 6661 9232 6662
spec 28384 28211 28385
subst 28216 28252 28218 28381 28386
subst 28216 28218 28205 28249 28387
* 28210 417
* 28213 28194
= 28390 28382
= 28194 1
+ 3392 51
+ 1 2290
= 28230 28394
spec 15 3392 3123
spec 28395 51 28396
s 3392
+ 2290 51
= 1 28399
= 28399 1
+ 3392 0
s 28402
+ 2290 0
s 28404
= 28405 193
add0 3392
law 28407
refl 28403
law 28409
subst 28406 28402 3392 28408 28410
addS 3392 0
law 28412
subst 28401 28403 28398 28411 28413
refl 28393
law 28415
subst 28400 28393 28398 28414 28416
= 28194 193
refl 417
law 28419
subst 28418 70 3392 28310 28420
subst 28392 28398 28393 28417 28421
subst 28392 28393 28211 28397 28422
refl 28389
law 28424
subst 28391 417 28211 28423 28425
* 1 28194
= 28207 28427
= 28206 1
+ 9232 51
spec 28263 51 28264
s 9232
+ 9978 51
= 1 28433
= 28433 1
+ 9232 0
s 28436
+ 9978 0
s 28438
= 28439 193
add0 9232
law 28441
refl 28437
law 28443
subst 28440 28436 9232 28442 28444
addS 9232 0
law 28446
subst 28435 28437 28432 28445 28447
refl 28430
law 28449
subst 28434 28430 28432 28448 28450
= 28206 193
refl 422
law 28453
subst 28452 69 9232 9993 28454
subst 28429 28432 28430 28451 28455
subst 28429 28430 28210 28431 28456
refl 423
law 28458
subst 28428 422 28210 28457 28459
subst 28209 28389 28212 28426 28460
subst 28209 28212 28205 28388 28461
subst 28208 423 28205 28462 28459
+ 28204 51
+ 2290 9978
+ 28219 28465
+ 28466 51
= 28467 1
+ 51 28203
+ 28202 28469
+ 28219 231
+ 51 28228
= 28471 28472
* 17 26986
+ 28474 8
+ 28474 1
+ 5 28476
= 28475 28477
all 28478
spec 34 28202 3123
spec 28479 51 28480
spec 28473 28203 28481
+ 28203 51
+ 28202 28483
+ 28465 51
+ 28219 28485
= 28486 28228
= 28485 1
+ 3392 28210
+ 2290 231
= 28490 28245
spec 28237 51 28238
spec 28491 9232 28492
+ 3392 28430
+ 2290 28433
= 28495 28230
refl 28494
law 28497
subst 28496 28430 28210 28431 28498
+ 28465 1
+ 2290 12067
= 28500 28501
+ 3341 5
+ 28503 1
= 28504 28233
all 28505
spec 23 3392 3123
spec 28506 9232 28507
spec 28502 51 28508
subst 28488 28494 28489 28499 28509
subst 28488 28489 28469 28493 28510
refl 28484
law 28512
subst 28487 28483 28469 28511 28513
+ 28466 1
+ 28219 28500
= 28515 28516
+ 28474 5
+ 28518 1
= 28519 28475
all 28520
spec 23 28202 3123
spec 28521 28203 28522
spec 28517 51 28523
subst 28468 28484 28470 28514 28524
subst 28468 28470 28205 28482 28525
s 28204
= 1 28467
+ 28204 0
s 28529
+ 28466 0
s 28531
= 28532 193
add0 28204
law 28534
refl 28530
law 28536
subst 28533 28529 28204 28535 28537
addS 28204 0
law 28539
subst 28468 28530 28527 28538 28540
refl 28464
law 28542
subst 28528 28464 28527 28541 28543
= 28198 193
= 28197 1
* 1 9232
+ 28547 5
+ 1 28548
* 17 28549
+ 9979 17
+ 5 28551
* 112 28552
= 28553 1
* 17 28548
+ 70 28555
* 112 28551
+ 148 28557
= 28558 1
+ 3392 28555
+ 2290 28557
= 28561 28230
= 28557 1
* 17 28547
+ 28564 69
* 112 9979
+ 28566 363
= 28567 1
+ 28202 69
+ 28219 363
= 28570 28228
refl 28569
law 28572
subst 28571 69 9232 9993 28573
+ 1 363
= 28567 28575
= 28566 1
* 17 9232
* 1 28578
* 5 27598
= 28580 59
= 27598 1
* 9232 17
spec 9984 17 9985
* 69 17
= 27604 2227
refl 28585
law 28587
subst 28586 69 9232 9993 28588
= 1 27604
spec 10010 17 10016
subst 28590 28585 28578 28591 28588
subst 28582 28585 28583 28589 28592
subst 28582 28583 28201 28584 28593
refl 28579
law 28595
subst 28581 28578 28201 28594 28596
* 3392 9232
spec 28304 9232 28305
* 70 9232
* 148 9978
= 28601 26964
refl 28600
law 28603
subst 28602 70 3392 28310 28604
= 1 28601
spec 3348 9232 28315
subst 28606 28600 28564 28607 28604
subst 28577 28600 28598 28605 28608
subst 28577 28598 28579 28599 28609
subst 28577 28579 28202 28597 28610
refl 28565
law 28612
subst 28576 28564 28202 28611 28613
subst 28568 28569 28217 28574 28614
+ 9979 1
* 112 28616
+ 28566 253
= 28617 28618
spec 27162 28547 27163
spec 28619 5 28620
subst 28563 28565 28217 28615 28621
refl 28560
law 28623
subst 28562 28555 28217 28622 28624
+ 1 28557
= 28558 28626
refl 28556
law 28628
subst 28627 70 3392 28310 28629
subst 28559 28560 28223 28625 28630
spec 27162 1 27163
spec 20220 28548 28632
subst 28554 28556 28223 28631 28633
subst 28554 28223 28204 28240 28634
= 28197 253
= 28196 1
+ 28548 1
+ 28551 5
= 28639 1
+ 28547 13
+ 9979 8
+ 5 28616
= 28642 28643
* 17 3318
+ 28645 8
+ 28645 1
+ 5 28647
= 28646 28648
all 28649
spec 34 28547 3123
spec 28650 1 28651
spec 28644 5 28652
+ 28547 8
+ 9979 18
= 28655 28616
refl 28654
law 28657
subst 28656 8 13 26578 28658
+ 28551 1
+ 9979 25
= 28660 28661
+ 28645 5
+ 28663 1
= 28664 28646
all 28665
spec 23 28547 3123
spec 28666 5 28667
spec 28662 1 28668
subst 28640 28654 28641 28659 28669
subst 28640 28641 28549 28653 28670
= 28196 13
= 28195 1
* 5 28211
* 17 28214
= 28675 1
+ 5 28547
spec 25763 28547 25764
* 5 3392
+ 17365 28679
+ 26399 10005
= 28681 1
+ 5 28679
+ 17 10005
= 28684 25
= 10005 1
* 64 17
spec 19789 17 19790
* 59 17
= 9229 2227
refl 28689
law 28691
subst 28690 59 64 19826 28692
= 1 9229
spec 84 17 19831
subst 28694 28689 28679 28695 28692
subst 28686 28689 28687 28693 28696
subst 28686 28687 28547 28688 28697
refl 28683
law 28699
subst 28685 28679 28547 28698 28700
+ 1 10005
= 28681 28702
refl 28680
law 28704
subst 28703 17365 5 26416 28705
subst 28682 28683 28677 28701 28706
spec 26423 3392 26424
subst 28676 28680 28677 28707 28708
subst 28676 28677 28548 28678 28709
= 28195 70
refl 418
law 28712
subst 28711 417 28211 28423 28713
subst 28673 28674 28548 28710 28714
refl 419
law 28716
subst 28672 418 28548 28715 28717
subst 28637 28638 28549 28671 28718
refl 420
law 28720
subst 28636 419 28549 28719 28721
subst 28546 28550 28204 28635 28722
refl 421
law 28724
subst 28545 420 28204 28723 28725
subst 28199 28527 28464 28544 28726
subst 28199 28464 28205 28526 28727
subst 28199 28205 423 28463 28728
gen 28729
gen 28730
gen 28731
mp 427 28193 28732
intro 28733
* 22609 5
* 23746 1
s 28736
= 28735 28737
imp 28738 89
all 28739
imp 28740 89
imp 28741 89
all 28742
imp 28743 89
= 58 379
imp 28745 89
all 28746
spec 24541 193 3123
spec 235 1 3123
mp 235 28748 28749
imp 650 186
imp 24423 28751
spec 27865 17 27866
spec 28752 112 28753
+ 193 5
= 28755 17
spec 436 5 3123
+ 6 17
= 28758 1
+ 51 13
+ 168 5
= 1 28761
= 28761 1
+ 2462 5
= 28764 1
+ 51 18
= 28766 231
refl 13111
law 28768
subst 28767 8 13 26578 28769
+ 2462 1
+ 51 25
= 28771 28772
spec 13113 5 13114
spec 28773 1 28774
subst 28765 13111 28760 28770 28775
= 28761 13
= 168 1
+ 5 51
spec 25763 51 25764
= 1 11340
= 11340 1
s 17104
= 11348 193
refl 28783
law 28785
subst 28784 17104 5 17360 28786
addS 5 0
law 28788
subst 28782 28783 6 28787 28789
refl 28779
law 28791
subst 28781 28779 6 28790 28792
subst 28778 28779 2480 28780 28793
refl 7
law 28795
subst 28777 6 2480 28794 28796
subst 28763 13110 28760 28776 28797
subst 28762 7 28760 28798 28796
+ 231 5
spec 13113 1 13114
spec 13112 5 28801
= 28758 42
= 6 1
spec 15 1 3123
spec 14 51 28805
= 1 28779
= 28779 1
s 3818
= 28783 193
refl 28809
law 28811
subst 28810 3818 1 22023 28812
addS 1 0
law 28814
subst 28808 28809 193 28813 28815
refl 23287
law 28817
subst 28807 23287 193 28816 28818
subst 28804 23287 231 28806 28819
refl 28755
law 28821
subst 28803 193 231 28820 28822
subst 28759 28800 28760 28802 28823
subst 28759 28760 7 28799 28824
subst 28759 7 17 3123 28825
mp 28756 28757 28826
intro 28827
mp 438 28754 28828
mp 1913 28829 3123
mp 2963 28750 28830
* 24683 5
s 28118
= 28832 28833
imp 28834 89
all 28835
imp 28836 89
imp 28837 89
all 28838
imp 28839 89
* 22609 1
* 22608 22608
* 22608 28842
s 28843
= 28841 28844
imp 28845 89
all 28846
= 231 22608
imp 28848 89
all 28849
imp 28850 89
spec 361 395 3123
spec 17693 379 17694
mp 4174 28853 17696
mp 3236 28854 3123
mp 28851 28852 28855
* 578 705
s 28857
* 28858 5
s 28103
= 28859 28860
imp 28861 89
all 28862
imp 28863 89
imp 28864 89
all 28865
imp 28866 89
* 576 24682
* 10995 28868
+ 28869 5
* 24683 28870
= 28871 28833
imp 28872 89
all 28873
imp 28874 89
* 298 22608
* 2340 28876
+ 28877 1
spec 28865 28878 3123
* 22609 28878
* 23746 28877
s 28881
= 28880 28882
spec 28873 28877 3123
= 28871 1
* 22609 28877
+ 28886 28841
* 24683 28869
+ 28888 28832
= 28889 1
+ 28886 28844
* 24682 24682
* 24682 28892
s 28893
+ 28888 28894
= 28895 1
* 528 28877
s 28897
+ 28886 28898
* 23684 28869
s 28900
+ 28888 28901
= 28902 1
+ 22609 528
* 28904 28877
s 28905
+ 24683 23684
* 28907 28869
s 28908
* 1 28869
s 28910
= 28909 28911
= 1 23775
= 23775 1
+ 298 168
* 28915 527
s 28916
+ 576 298
* 28918 534
s 28919
= 28920 1
+ 22608 528
s 28922
= 1 28907
+ 24683 1
+ 24682 1
s 28926
= 28925 28927
spec 11 22608 3123
spec 28928 528 28929
refl 28904
law 28931
subst 28924 28904 28923 28930 28932
= 28920 193
* 28918 1
+ 586 303
= 28935 28936
+ 578 5
* 28938 1
+ 17823 59
= 28939 28940
all 28941
spec 80 298 3123
spec 28942 168 28943
spec 28937 527 28944
refl 28917
law 28946
subst 28934 28916 28922 28945 28947
subst 28921 28923 28904 28933 28948
s 8049
= 23775 28950
s 1598
= 1 28918
addS 298 17
law 28954
refl 28915
law 28956
subst 28953 28915 28952 28955 28957
= 578 193
+ 576 112
= 1 28960
refl 1598
law 28962
subst 28961 1598 127 3123 28963
refl 576
law 28965
subst 28959 127 1598 28964 28966
subst 26548 28952 28915 28958 28967
refl 23746
law 28969
subst 28951 576 28915 28968 28970
subst 28914 28917 28904 28949 28971
subst 28913 23746 28904 28972 28970
refl 28906
law 28974
subst 28912 28904 23746 28973 28975
+ 28886 28897
s 28977
+ 28888 28900
s 28979
= 28980 193
= 1 28908
* 28907 1
* 24683 1
* 23684 1
+ 28984 28985
= 28983 28986
+ 28858 5
* 28988 1
* 28858 1
+ 28990 59
= 28989 28991
all 28992
spec 80 22609 3123
spec 28993 528 28994
spec 28987 28877 28995
refl 28905
law 28997
subst 28982 28905 28977 28996 28998
refl 28978
law 29000
subst 28981 28977 28905 28999 29001
addS 28886 28897
law 29003
subst 28903 28978 28906 29002 29004
subst 28903 28906 28882 28976 29005
+ 28888 193
= 28895 29007
= 1 28900
= 28900 1
* 168 2340
* 527 28876
* 29011 29012
* 534 28868
* 1 29014
= 29015 28893
* 298 10995
= 1 29017
= 29017 1
* 298 753
* 576 23427
= 29021 586
refl 29020
law 29023
subst 29022 753 527 3123 29024
+ 9979 2290
+ 9232 29026
+ 5 29027
= 1 29021
= 29021 1
+ 5 9232
* 2753 29031
* 6786 26968
= 29033 1
+ 29031 29026
+ 26968 1
+ 17 12067
= 29036 29037
spec 26305 9232 26306
spec 29038 29026 29039
* 51 29031
* 112 29031
+ 29041 29042
* 51 26968
* 127 26968
+ 29044 29045
= 29046 1
+ 29031 29042
+ 26968 29045
= 29049 29036
= 29045 1
+ 2290 9979
+ 1 3341
= 28234 29053
spec 15 2290 3123
spec 29054 9979 29055
* 112 9232
+ 148 29057
* 127 9978
+ 146 29059
= 29060 1
+ 2290 29057
+ 3341 29059
= 29063 28234
= 29059 1
* 5 363
* 17 2930
= 29067 70
refl 29066
law 29069
subst 29068 363 9978 10035 29070
* 2290 17
spec 3345 17 3351
* 148 17
* 146 112
= 29075 2227
refl 29074
law 29077
subst 29076 148 2290 3359 29078
= 1 29075
spec 3366 17 3372
subst 29080 29074 29057 29081 29078
subst 29065 29074 29072 29079 29082
subst 29065 29072 29066 29073 29083
subst 29065 29066 9979 29071 29084
refl 29062
law 29086
subst 29064 29057 9979 29085 29087
+ 1 29059
= 29060 29089
refl 29058
law 29091
subst 29090 148 2290 3359 29092
subst 29061 29062 29052 29088 29093
* 127 25
+ 146 3343
= 29095 29096
* 379 8
+ 3148 2491
= 29098 29099
all 29100
spec 74 112 3123
spec 29101 5 29102
spec 29097 9232 29103
subst 29051 29058 29052 29094 29104
subst 29051 29052 29026 29056 29105
refl 29048
law 29107
subst 29050 29042 29026 29106 29108
+ 1 29045
= 29046 29110
= 29044 1
* 51 9232
+ 734 29113
+ 6718 27681
= 29115 1
+ 5 29113
+ 17 27681
= 29118 25
spec 56 9232 3123
refl 29117
law 29121
subst 29119 29113 9232 29120 29122
+ 1 27681
= 29115 29124
refl 29114
law 29126
subst 29125 734 5 6734 29127
subst 29116 29117 29031 29123 29128
spec 27701 9232 27702
subst 29112 29114 29031 29129 29130
refl 29043
law 29132
subst 29111 29041 29031 29131 29133
subst 29047 29048 29035 29109 29134
spec 27795 29031 27796
subst 29034 29043 29035 29135 29136
subst 29034 29035 29028 29040 29137
* 2753 753
* 6786 23427
= 29140 27793
= 23427 1
* 2462 5
* 2753 17
= 29144 1
+ 734 69
+ 6718 363
= 29147 1
+ 5 69
+ 17 363
= 29150 25
refl 29149
law 29152
subst 29151 69 9232 9993 29153
= 29147 28575
refl 29146
law 29156
subst 29155 734 5 6734 29157
subst 29148 29149 29031 29154 29158
= 27775 27778
spec 6661 17 6662
spec 29160 5 29161
subst 29145 29146 29031 29159 29162
= 23427 3392
refl 753
law 29165
subst 29164 168 2462 11361 29166
subst 29142 29143 29031 29163 29167
refl 29139
law 29169
subst 29141 753 29031 29168 29170
* 1 23427
= 29021 29172
subst 29173 298 2753 10918 29024
subst 29030 29139 29032 29171 29174
subst 29030 29032 29028 29138 29175
subst 29029 29020 29028 29176 29024
+ 5 2290
* 2462 29178
+ 17 3341
* 2753 29180
= 29181 1
+ 9232 9979
+ 29178 29183
+ 9978 28645
+ 29180 29185
= 29186 1
+ 2290 29183
+ 5 29188
+ 3341 29185
+ 17 29190
= 29191 25
= 29190 1
+ 9232 29052
+ 3341 28645
+ 9978 29195
= 29196 12067
refl 29194
law 29198
subst 29197 29052 29026 29056 29199
+ 3341 12067
+ 9978 28234
= 29201 29202
+ 954 8
+ 954 1
+ 5 29205
= 29204 29206
all 29207
spec 34 2290 3123
spec 29208 9232 29209
spec 29203 9979 29210
subst 29193 29194 29027 29200 29211
refl 29189
law 29213
subst 29192 29188 29027 29212 29214
+ 29180 1
+ 17 28234
= 29216 29217
spec 26305 2290 26306
spec 29218 29183 29219
subst 29187 29189 29028 29215 29220
* 51 29178
* 17 29178
+ 29222 29223
* 51 29180
* 112 29180
+ 29225 29226
= 29227 1
+ 29178 29223
+ 29180 29226
= 29230 29216
= 29226 1
+ 69 10005
+ 363 10006
= 29234 1
+ 9232 10005
+ 9978 10006
= 29237 12067
refl 29236
law 29239
subst 29238 10005 9979 10020 29240
+ 1 10006
= 29234 29242
refl 29233
law 29244
subst 29243 69 9232 9993 29245
subst 29235 29236 29183 29241 29246
* 112 25
+ 363 253
= 29248 29249
spec 27162 5 27163
spec 29250 2290 29251
subst 29232 29233 29183 29247 29252
refl 29229
law 29254
subst 29231 29223 29183 29253 29255
+ 1 29226
= 29227 29257
= 29225 1
+ 734 28356
* 51 3341
+ 6718 29261
= 29262 1
+ 5 28356
+ 17 29261
= 29265 25
spec 56 2290 3123
refl 29264
law 29268
subst 29266 28356 2290 29267 29269
+ 1 29261
= 29262 29271
refl 29260
law 29273
subst 29272 734 5 6734 29274
subst 29263 29264 29178 29270 29275
spec 27701 2290 27702
subst 29259 29260 29178 29276 29277
refl 29224
law 29279
subst 29258 29222 29178 29278 29280
subst 29228 29229 29184 29256 29281
spec 29160 29178 29161
subst 29182 29224 29184 29282 29283
subst 29182 29184 29028 29221 29284
* 2462 2340
* 2753 10995
= 29287 27775
= 10995 1
* 2753 5
* 6786 17
= 29291 1
+ 734 148
+ 6718 146
= 29294 1
+ 5 148
+ 17 146
= 29297 25
refl 29296
law 29299
subst 29298 148 2290 3359 29300
+ 1 146
= 29294 29302
refl 29293
law 29304
subst 29303 734 5 6734 29305
subst 29295 29296 29178 29301 29306
spec 27795 5 27796
subst 29292 29293 29178 29307 29308
= 10995 3392
subst 29310 298 2753 10918 11397
subst 29289 29290 29178 29309 29311
refl 29286
law 29313
subst 29288 2340 29178 29312 29314
* 1 10995
= 29017 29316
refl 29011
law 29318
subst 29317 168 2462 11361 29319
subst 29019 29286 29179 29315 29320
subst 29019 29179 29028 29285 29321
subst 29019 29028 29020 29177 29322
subst 29019 29020 22608 29025 29323
subst 29018 29011 22608 29324 29319
* 24682 1
= 29326 28893
= 1 29014
= 29014 1
* 527 298
* 29330 22608
* 534 576
* 29332 24682
* 1 24682
= 29333 29334
spec 8050 298 8051
refl 29331
law 29337
subst 29335 29330 22608 29336 29338
= 1 29333
* 29332 1
* 534 586
= 29341 29342
spec 7823 298 7824
spec 29343 22608 29344
subst 29340 29331 29012 29345 29338
subst 29329 29331 28842 29339 29346
refl 29012
law 29348
subst 29328 29012 28842 29347 29349
refl 28843
law 29351
subst 29327 28842 29012 29350 29352
subst 29016 22608 29011 29325 29353
* 10995 1
* 23684 29355
* 29017 7801
= 29356 29357
* 23730 59
* 583 7864
= 29359 29360
all 29361
* 14900 59
* 1519 70
= 29363 29364
all 29365
all 29366
spec 369 168 3123
spec 29367 527 29368
spec 29362 2340 29369
spec 29358 28876 29370
subst 29010 29013 28843 29354 29371
refl 28897
law 29373
subst 29009 28897 28843 29372 29374
refl 28891
law 29376
subst 29008 28843 28897 29375 29377
subst 28896 28899 28882 29006 29378
+ 28888 1
= 28889 29380
refl 28887
law 29382
subst 29381 28841 28844 3123 29383
subst 28890 28891 28882 29379 29384
+ 28869 1
* 24683 29386
+ 28888 28984
= 29387 29388
* 28858 8
+ 28859 28990
= 29390 29391
all 29392
spec 74 22609 3123
spec 29393 28877 29394
spec 29389 1 29395
subst 28885 28887 28882 29385 29396
mp 28883 28884 29397
intro 29398
mp 28875 28879 29399
intro 29400
mp 28867 3123 29401
intro 29402
gen 29403
mp 28847 28856 29404
intro 29405
dne 29406
mp 28840 3123 29407
intro 29408
gen 29409
mp 28747 28831 29410
intro 29411
dne 29412
mp 28744 3123 29413
intro 29414
gen 29415
mp 393 3123 29416
intro 29417
dne 29418
intro 29419
intro 29420
intro 29421
intro 29422
gen 29423
gen 29424
gen 29425
gen 29426
mp 416 28734 29427
intro 29428
* 2930 69
= 29430 1
* 112 83
* 112 69
* 127 29433
= 29434 1
* 112 19788
* 146 148
= 1 29437
spec 3366 70 3372
refl 365
law 29440
subst 29438 365 29436 29439 29441
= 29434 3343
= 29433 1
= 1 10021
= 10021 1
= 10021 70
refl 19788
law 29448
subst 29447 70 3392 28310 29449
subst 29446 28679 28547 28698 29450
subst 29445 19788 28547 29451 29449
* 17 64
= 29057 1
* 1 69
= 29066 59
refl 29455
law 29457
subst 29456 69 9232 9993 29458
* 3392 5
spec 28304 5 28305
* 70 5
= 29074 3392
refl 29462
law 29464
subst 29463 70 3392 28310 29465
= 1 29074
spec 3348 5 28315
subst 29467 29462 29453 29468 29465
subst 29454 29462 29460 29466 29469
subst 29454 29460 29455 29461 29470
subst 29454 29455 28547 29459 29471
= 29433 253
refl 83
law 29474
subst 29473 59 64 19826 29475
subst 29444 29453 28547 29472 29476
subst 29444 28547 19788 29452 29477
refl 29432
law 29479
subst 29443 83 19788 29478 29480
subst 29435 29436 365 29442 29481
spec 27613 59 27614
subst 29431 29432 365 29482 29483
gen 29484
gen 29485
gen 29486
gen 29487
mp 370 29429 29488
intro 29489
spec 352 1 3123
mp 244 29491 3123
* 17 28200
s 29493
= 1546 29494
imp 29495 89
all 29496
imp 29497 89
s 59
* 6 29499
= 29500 356
spec 29496 29499 3123
s 64
* 193 29503
* 1 1
* 1 29505
s 29506
= 29504 29507
subst 4548 5 193 3123 4556
* 6 5
s 29510
* 22829 29511
= 29512 1
+ 29505 29506
+ 29505 29514
+ 29505 29515
+ 1 29516
+ 1 29517
+ 1 29518
+ 51 29519
+ 51 29520
* 193 193
* 193 29522
s 29523
* 6 6
* 6 29525
s 29526
= 1 29527
= 29527 1
+ 29520 51
+ 354 355
+ 354 29531
+ 354 29532
+ 5 29533
+ 5 29534
+ 5 29535
+ 51 29536
+ 29537 51
= 29538 1
+ 29519 51
+ 51 29540
+ 29536 51
+ 51 29542
= 29543 231
= 29542 1
+ 51 29518
+ 1 29546
spec 27731 29518 27733
+ 29518 51
+ 1 29549
+ 29535 51
+ 5 29551
= 29552 8
= 29551 1
+ 51 29517
+ 1 29555
spec 27731 29517 27733
+ 29517 51
+ 1 29558
+ 29534 51
+ 5 29560
= 29561 8
= 29560 1
+ 51 29516
+ 1 29564
spec 27731 29516 27733
+ 29516 51
+ 1 29567
+ 29533 51
+ 5 29569
= 29570 8
= 29569 1
+ 51 29515
+ 29505 29573
+ 354 231
+ 354 1
+ 51 29576
= 29575 29577
+ 28200 8
+ 28200 1
+ 5 29580
= 29579 29581
all 29582
spec 34 29505 3123
spec 29583 51 29584
spec 29578 29515 29585
+ 29515 51
+ 29505 29587
+ 29532 51
+ 354 29589
= 29590 29576
= 29589 1
+ 51 29514
+ 29505 29593
spec 29578 29514 29585
+ 29514 51
+ 29505 29596
+ 29531 51
+ 354 29598
= 29599 29576
= 29598 1
+ 51 29506
+ 29505 29602
spec 29578 29506 29585
+ 29506 51
+ 29505 29605
+ 355 51
+ 354 29607
= 29608 29576
+ 355 1
+ 1 355
= 29610 29611
spec 15 29506 3123
spec 29612 51 29613
refl 29606
law 29615
subst 29609 29605 29602 29614 29616
+ 29531 1
+ 354 29610
= 29618 29619
+ 28200 5
+ 29621 1
= 29622 29579
all 29623
spec 23 29505 3123
spec 29624 29506 29625
spec 29620 51 29626
subst 29601 29606 29603 29617 29627
subst 29601 29603 29593 29604 29628
refl 29597
law 29630
subst 29600 29596 29593 29629 29631
+ 29532 1
+ 354 29618
= 29633 29634
spec 29624 29514 29625
spec 29635 51 29636
subst 29592 29597 29594 29632 29637
subst 29592 29594 29573 29595 29638
refl 29588
law 29640
subst 29591 29587 29573 29639 29641
+ 29533 1
+ 354 29633
= 29643 29644
spec 29624 29515 29625
spec 29645 51 29646
subst 29572 29588 29574 29642 29647
subst 29572 29574 29564 29586 29648
refl 29568
law 29650
subst 29571 29567 29564 29649 29651
+ 29534 1
+ 5 29643
= 29653 29654
spec 22 29516 26346
spec 29655 51 29656
subst 29563 29568 29565 29652 29657
subst 29563 29565 29555 29566 29658
refl 29559
law 29660
subst 29562 29558 29555 29659 29661
+ 29535 1
+ 5 29653
= 29663 29664
spec 22 29517 26346
spec 29665 51 29666
subst 29554 29559 29556 29662 29667
subst 29554 29556 29546 29557 29668
refl 29550
law 29670
subst 29553 29549 29546 29669 29671
+ 29536 1
+ 5 29663
= 29673 29674
spec 22 29518 26346
spec 29675 51 29676
subst 29545 29550 29547 29672 29677
subst 29545 29547 29520 29548 29678
refl 29541
law 29680
subst 29544 29540 29520 29679 29681
+ 29537 1
+ 51 29673
= 29683 29684
spec 13113 29519 13114
spec 29685 51 29686
subst 29539 29541 29521 29682 29687
s 29520
= 1 29538
+ 29520 0
s 29691
+ 29537 0
s 29693
= 29694 193
add0 29520
law 29696
refl 29692
law 29698
subst 29695 29691 29520 29697 29699
addS 29520 0
law 29701
subst 29539 29692 29689 29700 29702
refl 29530
law 29704
subst 29690 29530 29689 29703 29705
= 29527 193
= 29526 1
+ 1 29505
+ 1 29709
+ 51 29710
* 231 29711
+ 5 354
+ 5 29713
+ 51 29714
* 2480 29715
= 29716 1
+ 1 29515
+ 29711 29718
+ 5 29532
+ 29715 29720
= 29721 1
+ 29710 29718
+ 51 29723
+ 29714 29720
+ 51 29725
= 29726 231
= 29725 1
+ 29709 29718
+ 1 29729
+ 29713 29720
+ 5 29731
= 29732 8
= 29731 1
+ 29505 29718
+ 1 29735
+ 354 29720
+ 5 29737
= 29738 8
+ 354 8
+ 5 29576
= 29740 29741
spec 29583 1 29584
spec 29742 29515 29743
refl 29736
law 29745
subst 29739 29735 29517 29744 29746
+ 29713 1
= 29748 29741
spec 22 29505 26346
spec 29749 29718 29750
subst 29734 29736 29518 29747 29751
refl 29730
law 29753
subst 29733 29729 29518 29752 29754
+ 29714 1
+ 5 29748
= 29756 29757
spec 22 29709 26346
spec 29758 29718 29759
subst 29728 29730 29519 29755 29760
refl 29724
law 29762
subst 29727 29723 29519 29761 29763
+ 29715 1
+ 51 29756
= 29765 29766
spec 13113 29710 13114
spec 29767 29718 29768
subst 29722 29724 29520 29764 29769
* 51 29711
* 1 29711
+ 29771 29772
* 51 29715
* 5 29715
+ 29774 29775
= 29776 1
+ 29711 29772
+ 29715 29775
= 29779 29765
= 29775 1
* 1 29710
+ 52 29782
* 5 29714
+ 17365 29784
= 29785 1
+ 1 29782
+ 5 29784
= 29788 8
= 29784 1
* 1 29709
+ 29505 29791
* 5 29713
+ 354 29793
= 29794 29576
* 5 8
+ 354 59
= 29796 29797
spec 73 1 26444
spec 29798 29505 29799
refl 29792
law 29801
subst 29795 29791 29514 29800 29802
spec 29798 29709 29799
subst 29790 29792 29515 29803 29804
refl 29787
law 29806
subst 29789 29782 29515 29805 29807
+ 1 29784
= 29785 29809
refl 29783
law 29811
subst 29810 52 1 17368 29812
subst 29786 29787 29718 29808 29813
spec 26458 29710 26459
subst 29781 29783 29718 29814 29815
refl 29778
law 29817
subst 29780 29772 29718 29816 29818
+ 1 29775
= 29776 29820
= 29774 1
* 51 29710
+ 4950 29823
* 51 29714
+ 4950 29825
= 29826 1
+ 51 29823
+ 51 29825
= 29829 231
= 29825 1
* 51 29709
+ 55 29832
* 51 29713
+ 734 29834
= 29835 1
+ 1 29832
+ 5 29834
= 29838 8
= 29834 1
* 51 29505
+ 55 29841
* 51 354
+ 734 29843
= 29844 1
+ 1 29841
+ 5 29843
= 29847 8
spec 56 29505 3123
refl 29846
law 29850
subst 29848 29841 29505 29849 29851
+ 1 29843
= 29844 29853
refl 29842
law 29855
subst 29854 55 1 20239 29856
subst 29845 29846 29709 29852 29857
spec 19725 1 19726
spec 19724 29505 29859
subst 29840 29842 29709 29858 29860
refl 29837
law 29862
subst 29839 29832 29709 29861 29863
+ 1 29834
= 29835 29865
refl 29833
law 29867
subst 29866 55 1 20239 29868
subst 29836 29837 29710 29864 29869
spec 19724 29709 29859
subst 29831 29833 29710 29870 29871
refl 29828
law 29873
subst 29830 29823 29710 29872 29874
+ 1 29825
= 29826 29876
refl 29824
law 29878
subst 29877 4950 51 4993 29879
subst 29827 29828 29711 29875 29880
spec 28374 29710 28375
subst 29822 29824 29711 29881 29882
refl 29773
law 29884
subst 29821 29771 29711 29883 29885
subst 29777 29778 29719 29819 29886
spec 6661 1 6662
spec 6660 29711 29888
subst 29717 29773 29719 29887 29889
subst 29717 29719 29520 29770 29890
* 231 29522
* 2480 29525
= 29893 6658
= 29525 1
* 231 231
* 2480 2480
= 29897 1
+ 231 29709
spec 13112 29709 28801
* 1 231
+ 28372 29901
* 51 2480
* 5 2480
+ 29903 29904
= 29905 1
+ 231 29901
+ 2480 29904
= 29908 13110
= 29904 1
+ 52 29505
+ 17365 354
+ 1 354
= 29912 29913
refl 29911
law 29915
subst 29914 52 1 17368 29916
spec 26458 1 26459
subst 29910 29911 29709 29917 29918
refl 29907
law 29920
subst 29909 29901 29709 29919 29921
+ 1 29904
= 29905 29923
= 29903 1
+ 4950 734
= 29926 1
+ 51 55
+ 51 734
= 29929 231
refl 29928
law 29931
subst 29930 55 1 20239 29932
+ 1 734
= 29926 29934
refl 28373
law 29936
subst 29935 4950 51 4993 29937
subst 29927 29928 231 29933 29938
spec 28374 1 28375
subst 29925 28373 231 29939 29940
refl 29902
law 29942
subst 29924 28372 231 29941 29943
subst 29906 29907 29899 29922 29944
spec 6660 231 29888
subst 29898 29902 29899 29945 29946
subst 29898 29899 29711 29900 29947
* 231 193
* 2480 6
= 29950 6658
refl 29949
law 29952
subst 29951 193 231 28820 29953
* 1 6
= 29525 29955
refl 29522
law 29957
subst 29956 193 231 28820 29958
subst 29895 29949 29896 29954 29959
subst 29895 29896 29711 29948 29960
refl 29892
law 29962
subst 29894 29522 29711 29961 29963
* 1 29525
= 29526 29965
refl 29523
law 29967
subst 29966 193 231 28820 29968
subst 29708 29892 29712 29964 29969
subst 29708 29712 29520 29891 29970
refl 29524
law 29972
subst 29707 29523 29520 29971 29973
subst 29529 29689 29530 29706 29974
subst 29529 29530 29521 29688 29975
subst 29528 29524 29521 29976 29973
+ 51 231
+ 51 29709
* 29978 29979
+ 51 2480
+ 51 29713
* 29981 29982
= 29983 1
+ 1 29718
+ 51 29985
+ 29979 29986
+ 5 29720
+ 51 29988
+ 29982 29989
= 29990 1
+ 29709 29986
+ 51 29992
+ 29713 29989
+ 51 29994
= 29995 231
= 29994 1
+ 29505 29986
+ 1 29998
+ 354 29989
+ 5 30000
= 30001 8
= 30000 1
+ 29505 29985
+ 51 30004
+ 354 29988
+ 51 30006
= 30007 231
= 30006 1
spec 29742 29718 29743
subst 30009 29736 29518 29747 30010
refl 30005
law 30012
subst 30008 30004 29518 30011 30013
spec 29578 29985 29585
subst 30003 30005 29546 30014 30015
refl 29999
law 30017
subst 30002 29998 29546 30016 30018
spec 29749 29986 29750
subst 29997 29999 29547 30019 30020
subst 29997 29547 29520 29548 30021
refl 29993
law 30023
subst 29996 29992 29520 30022 30024
+ 29982 1
+ 51 29748
= 30026 30027
spec 13113 29709 13114
spec 30028 29986 30029
subst 29991 29993 29521 30025 30030
* 51 29979
* 231 29979
+ 30032 30033
* 51 29982
* 2480 29982
+ 30035 30036
= 30037 1
+ 29979 30033
+ 29982 30036
= 30040 30026
= 30036 1
+ 1 29514
+ 29979 30043
+ 5 29531
+ 29982 30045
= 30046 1
+ 29709 30043
+ 51 30048
+ 29713 30045
+ 51 30050
= 30051 231
= 30050 1
+ 29505 30043
+ 1 30054
+ 354 30045
+ 5 30056
= 30057 8
spec 29742 29514 29743
refl 30055
law 30060
subst 30058 30054 29718 30059 30061
spec 29749 30043 29750
subst 30053 30055 29985 30062 30063
refl 30049
law 30065
subst 30052 30048 29985 30064 30066
spec 30028 30043 30029
subst 30047 30049 29986 30067 30068
* 1 29979
+ 30032 30070
* 5 29982
+ 30035 30072
= 30073 1
+ 29979 30070
+ 29982 30072
= 30076 30026
= 30072 1
+ 52 29791
+ 17365 29793
= 30080 1
+ 1 29791
+ 5 29793
= 30083 8
refl 30082
law 30085
subst 30084 29791 29514 29800 30086
+ 1 29793
= 30080 30088
refl 30079
law 30090
subst 30089 52 1 17368 30091
subst 30081 30082 30043 30087 30092
spec 26458 29709 26459
subst 30078 30079 30043 30093 30094
refl 30075
law 30096
subst 30077 30070 30043 30095 30097
+ 1 30072
= 30073 30099
= 30035 1
+ 4950 29832
+ 4950 29834
= 30103 1
+ 51 29832
+ 51 29834
= 30106 231
refl 30105
law 30108
subst 30107 29832 29709 29861 30109
= 30103 29865
refl 30102
law 30112
subst 30111 4950 51 4993 30113
subst 30104 30105 29979 30110 30114
spec 28374 29709 28375
subst 30101 30102 29979 30115 30116
refl 30071
law 30118
subst 30100 30032 29979 30117 30119
subst 30074 30075 30044 30098 30120
spec 6660 29979 29888
subst 30042 30071 30044 30121 30122
subst 30042 30044 29986 30069 30123
refl 30039
law 30125
subst 30041 30033 29986 30124 30126
+ 1 30036
= 30037 30128
refl 30034
law 30130
subst 30129 30032 29979 30117 30131
subst 30038 30039 29987 30127 30132
* 29981 1
+ 55 6658
= 30134 30135
spec 6661 231 6662
spec 30136 29979 30137
subst 29984 30034 29987 30133 30138
subst 29984 29987 29521 30031 30139
* 193 1
s 30141
* 29978 30142
* 29981 29511
= 30144 30134
= 29511 1
+ 29709 51
+ 29713 51
= 30148 1
+ 51 29505
+ 1 30150
spec 27731 29505 27733
+ 29505 51
+ 1 30153
+ 354 51
+ 5 30155
= 30156 8
= 29576 29913
spec 15 29505 3123
spec 30158 51 30159
refl 30154
law 30161
subst 30157 30153 30150 30160 30162
spec 29749 51 29750
subst 30149 30154 30151 30163 30164
subst 30149 30151 29979 30152 30165
s 29709
= 1 30148
+ 29709 0
s 30169
+ 29713 0
s 30171
= 30172 193
add0 29709
law 30174
refl 30170
law 30176
subst 30173 30169 29709 30175 30177
addS 29709 0
law 30179
subst 30149 30170 30167 30178 30180
refl 30147
law 30182
subst 30168 30147 30167 30181 30183
= 29511 193
= 29510 1
* 231 1
* 2480 5
= 30188 1
+ 55 29505
+ 734 354
= 30191 29913
refl 30190
law 30193
subst 30192 55 1 20239 30194
spec 6660 1 29888
subst 30189 30190 29709 30195 30196
= 29510 64
refl 30141
law 30199
subst 30198 193 231 28820 30200
subst 30186 30187 29709 30197 30201
refl 30142
law 30203
subst 30185 30141 29709 30202 30204
subst 30146 30167 30147 30184 30205
subst 30146 30147 29979 30166 30206
refl 30143
law 30208
subst 30145 30142 29979 30207 30209
* 1 29511
= 29512 30211
s 193
= 22829 1
+ 231 51
+ 2480 51
= 30216 1
+ 51 23287
+ 51 28779
= 30219 231
refl 30218
law 30221
subst 30220 23287 231 28806 30222
spec 13112 51 28801
subst 30217 30218 29978 30223 30224
s 231
= 1 30216
+ 231 0
s 30228
+ 2480 0
s 30230
= 30231 193
add0 231
law 30233
refl 30229
law 30235
subst 30232 30228 231 30234 30236
addS 231 0
law 30238
subst 30217 30229 30226 30237 30239
refl 30215
law 30241
subst 30227 30215 30226 30240 30242
= 22829 193
refl 30213
law 30245
subst 30244 193 231 28820 30246
subst 30214 30226 30215 30243 30247
subst 30214 30215 29978 30225 30248
* 30213 30142
refl 30250
law 30251
subst 30212 30213 29978 30249 30252
subst 29513 30143 29980 30210 30253
subst 29513 29980 29521 30140 30254
subst 29513 29521 29524 29977 30255
subst 29508 193 5 29509 30256
mp 29501 29502 30257
intro 30258
mp 29498 3123 30259
intro 30260
gen 30261
mp 196 29492 30262
intro 30263
dne 30264
intro 30265
gen 30266
mp 362 29490 30267
intro 30268
spec 3145 1 3146
mp 244 30270 3123
mp 3143 30271 15517
intro 30272
mp 192 15529 30273
intro 30274
gen 30275
mp 353 30269 30276
intro 30277
imp 331 89
all 30279
= 25069 17
imp 30281 89
all 30282
imp 30283 89
imp 30284 89
imp 631 30285
imp 30286 89
imp 30287 89
all 30288
imp 30289 89
* 193 5
spec 315 30291 3123
spec 30290 17 30292
imp 639 89
all 30294
imp 30295 89
spec 30294 1 3123
imp 25076 639
* 396 1
+ 30299 5
= 30300 527
imp 30301 89
all 30302
imp 30303 89
imp 30304 89
imp 22346 30305
imp 30306 89
imp 30307 22355
all 30308
= 324 534
imp 30310 89
all 30311
imp 30312 89
imp 30313 89
imp 322 30314
imp 30315 89
= 534 333
imp 30317 89
all 30318
imp 30319 89
imp 30320 89
imp 322 30321
imp 30322 89
imp 30316 30323
all 30324
all 30325
spec 344 112 3123
spec 30326 17 30327
spec 30309 5 30328
spec 30298 1 30329
mp 331 30330 3123
mp 340 30297 30331
intro 30332
mp 30296 3123 30333
intro 30334
gen 30335
mp 30280 30293 30336
intro 30337
dne 30338
gen 30339
gen 30340
gen 30341
mp 351 30278 30342
intro 30343
mp 330 3123 25215
intro 30345
dne 30346
mp 322 3123 30347
mp 328 3123 3123
intro 30349
intro 30350
mp 330 3123 30351
intro 30352
dne 30353
spec 479 1 3123
= 1 25228
subst 30356 324 127 3123 25236
subst 4234 324 333 25237 30357
mp 334 30355 30358
intro 30359
mp 481 3123 30360
intro 30361
gen 30362
mp 327 30354 30363
intro 30364
dne 30365
mp 337 30348 30366
intro 30367
intro 30368
gen 30369
gen 30370
gen 30371
gen 30372
mp 345 30344 30373
intro 30374
= 304 168
imp 30376 89
all 30377
imp 30378 89
imp 30379 89
imp 302 30380
imp 30381 89
imp 30382 89
all 30383
imp 30384 89
imp 314 30385
all 30386
= 7 168
imp 30388 89
all 30389
imp 30390 89
+ 1546 5
= 30392 0
imp 30393 89
all 30394
imp 30395 89
imp 30396 89
imp 30391 30397
imp 30398 89
imp 30399 89
all 30400
imp 30401 89
ind 314
+ 58 0
= 30404 0
imp 30405 89
all 30406
imp 30407 89
imp 30408 89
imp 235 30409
imp 30410 89
spec 30400 0 3123
mp 235 3123 28749
* 193 0
+ 30414 0
= 30415 0
spec 30406 0 3123
* 6 0
+ 30418 0
= 30419 1
mul0 193
law 30421
add0 30414
law 30423
subst 30420 30414 0 30422 30424
mp 30416 30417 30425
intro 30426
mp 30408 30413 30427
intro 30428
mp 30411 30412 30429
intro 30430
mp 30402 30403 30431
+ 586 5
= 30433 298
imp 30434 89
all 30435
imp 30436 89
imp 30437 89
imp 16946 30438
imp 30439 89
imp 30440 89
all 30441
imp 30442 89
mp 308 3123 3123
intro 30444
intro 30445
mp 310 3123 30446
intro 30447
dne 30448
+ 17823 5
= 30450 576
imp 30451 89
all 30452
imp 30453 89
imp 30454 89
imp 27966 30455
imp 30456 89
imp 30457 89
all 30458
imp 30459 89
= 6 298
imp 30461 89
= 16089 576
imp 30463 89
all 30464
imp 30465 89
+ 586 168
= 30467 298
imp 30468 89
all 30469
imp 30470 89
imp 30471 89
imp 30466 30472
imp 30473 89
spec 30458 6 3123
imp 28778 89
imp 30476 16159
imp 4386 30477
spec 210 6 3123
spec 30478 298 30479
mp 24440 30480 3123
mp 30462 30481 3123
mp 30466 3123 30482
+ 303 6
= 30484 168
spec 30469 1 3123
+ 583 168
= 30487 1
s 304
s 25258
= 30490 193
refl 30489
law 30492
subst 30491 304 17 3123 30493
addS 303 5
law 30495
subst 30488 30489 168 30494 30496
mp 30485 30486 30497
intro 30498
mp 30471 30483 30499
intro 30500
mp 30474 30475 30501
intro 30502
mp 30460 3123 30503
intro 30504
+ 586 0
= 30506 298
imp 30507 89
all 30508
imp 30509 89
imp 30510 89
imp 4178 30511
imp 30512 89
spec 30458 0 3123
spec 235 112 3123
mp 4178 3123 30515
* 298 193
+ 30517 0
= 30518 168
spec 30508 193 3123
+ 25653 0
= 30521 1
+ 303 298
= 25498 1
+ 64 1
+ 64 168
= 30525 30526
= 1 168
refl 6
law 30529
subst 30528 6 298 3123 30530
subst 10840 298 6 30531 10921
+ 58 6
refl 30533
law 30534
subst 30527 6 298 30532 30535
subst 30524 30484 168 30497 30536
mulS 298 1
law 30538
add0 30517
law 30540
subst 30522 30517 30523 30539 30541
subst 30522 30523 168 30537 30542
mp 30519 30520 30543
intro 30544
mp 30510 30516 30545
intro 30546
mp 30513 30514 30547
intro 30548
mp 30460 3123 30549
intro 30550
mp 30462 30505 30551
intro 30552
dne 30553
mp 30460 3123 30554
intro 30555
gen 30556
mp 307 30449 30557
intro 30558
dne 30559
intro 30560
mp 310 3123 25389
intro 30562
dne 30563
mp 302 30561 30564
mp 30443 3123 30565
intro 30566
gen 30567
mp 313 3123 30568
intro 30569
dne 30570
intro 30571
gen 30572
mp 30387 30432 30573
gen 30574
mp 316 30375 30575
intro 30576
imp 16164 283
imp 244 30578
all 30579
imp 30580 287
imp 30581 89
imp 30582 89
imp 244 30583
imp 30584 89
imp 30585 89
all 30586
imp 30587 89
imp 295 30588
all 30589
imp 15456 283
imp 244 30591
all 30592
imp 30593 200
imp 30594 89
imp 30595 89
imp 244 30596
imp 30597 89
imp 30598 89
all 30599
imp 30600 89
ind 295
= 59 168
imp 30603 89
all 30604
imp 30605 89
imp 15456 30606
imp 244 30607
all 30608
imp 102 89
imp 30609 30610
imp 30611 89
imp 30612 89
imp 235 30613
imp 30614 89
spec 30599 193 3123
= 231 0
imp 30617 89
all 30618
imp 30619 89
spec 181 0 3123
spec 3886 1 3887
spec 3885 0 30622
mp 244 30623 3123
mp 15456 30624 3123
mp 30620 30621 30625
intro 30626
dne 30627
intro 30628
intro 30629
gen 30630
mp 30609 3123 30631
mp 102 30632 25051
intro 30633
mp 30612 30413 30634
intro 30635
mp 30615 30616 30636
intro 30637
mp 30601 30602 30638
= 8 576
imp 30640 89
all 30641
imp 30642 89
imp 30643 283
imp 244 30644
all 30645
imp 650 89
imp 30646 30647
imp 30648 89
imp 30649 89
imp 244 30650
imp 30651 89
imp 30652 89
all 30653
imp 30654 89
* 5 168
= 231 30656
imp 30657 89
all 30658
imp 30659 89
* 17 298
= 59 30661
imp 30662 89
all 30663
imp 30664 89
imp 16164 30665
imp 244 30666
all 30667
= 113 30656
imp 30669 89
all 30670
imp 30671 89
imp 30672 89
imp 30668 30673
imp 30674 89
imp 30675 89
imp 30660 30676
imp 30677 89
spec 30653 29955 3123
spec 250 6 4558
mp 244 30680 3123
spec 235 5 3123
mp 3881 30681 30682
mp 30660 3123 30683
imp 30528 89
= 70 112
imp 30686 89
all 30687
imp 30688 89
= 70 148
imp 30690 89
all 30691
imp 30692 89
imp 30689 30693
spec 264 1 3123
spec 263 5 30695
spec 30694 168 30696
imp 378 431
imp 244 30698
spec 30699 1 3123
mp 244 30700 3123
spec 266 17 28084
spec 209 168 25741
mp 16164 30703 3123
mp 30685 30704 3123
mp 302 30702 30705
mp 279 30701 30706
mp 283 30697 30707
mp 30665 3123 30708
intro 30709
= 64 30656
spec 30663 5 3123
= 3392 30661
subst 4135 1 168 3123 4144
= 303 11069
spec 66 168 3123
spec 30715 5 30716
subst 30713 168 1 30714 30717
mp 30711 30712 30718
intro 30719
mp 30665 3123 30720
intro 30721
mp 30685 30710 30722
intro 30723
dne 30724
intro 30725
intro 30726
gen 30727
mp 30668 3123 30728
= 8 30656
imp 30730 89
all 30731
imp 30732 89
spec 24233 1 24234
spec 25891 29955 30734
mp 121 30735 3123
spec 274 1 3123
spec 273 6 30737
mp 3881 30738 30682
mp 30733 30736 30739
mp 30672 30729 30740
intro 30741
mp 30675 30684 30742
intro 30743
mp 30678 30679 30744
intro 30745
intro 30746
mp 121 3123 3123
intro 30748
intro 30749
mp 288 3123 30750
intro 30751
dne 30752
mp 121 30747 30753
intro 30754
mp 286 3123 3123
intro 30756
intro 30757
mp 288 3123 30758
intro 30759
dne 30760
mp 286 30755 30761
intro 30762
mp 289 3123 3123
intro 30764
intro 30765
mp 291 3123 30766
intro 30767
dne 30768
mp 289 30763 30769
intro 30770
mp 291 3123 24401
intro 30772
dne 30773
mp 244 30771 30774
intro 30775
mp 292 30776 3123
mp 30655 3123 30777
intro 30778
gen 30779
mp 294 3123 30780
intro 30781
dne 30782
intro 30783
gen 30784
mp 30590 30639 30785
gen 30786
mp 297 30577 30787
intro 30788
+ 26399 1
= 30790 69
imp 30791 89
all 30792
imp 30793 89
= 25 26399
imp 30795 89
all 30796
imp 30797 89
= 113 27149
imp 30799 89
all 30800
imp 30801 89
+ 27149 1
= 30803 5
imp 30804 89
all 30805
imp 30806 89
imp 30807 121
imp 30802 30808
spec 25892 17365 25893
spec 30809 59 30810
= 5 17365
spec 25744 17365 25745
= 1 26399
refl 17365
law 30815
subst 30814 17365 5 26416 30816
mp 30812 30813 30817
mp 30798 30811 30818
= 30803 148
imp 30820 89
all 30821
imp 30822 89
imp 244 30823
imp 16690 30824
= 147 2940
imp 30826 89
all 30827
imp 30828 89
imp 108 30829
imp 16746 30830
all 30831
= 3763 148
imp 30833 89
all 30834
imp 30835 89
imp 108 30836
imp 4225 30837
all 30838
all 30839
spec 157 5 3123
spec 30840 5 30841
spec 30832 51 30842
spec 30825 1 30843
mp 17076 30844 24434
mp 244 30845 3123
mp 30794 30819 30846
intro 30847
gen 30848
gen 30849
mp 275 30789 30850
intro 30851
+ 11340 1
= 30853 28779
imp 30854 89
all 30855
imp 30856 89
= 18610 18
imp 30858 89
all 30859
imp 30860 89
imp 30861 25889
all 30862
spec 166 5 3123
spec 30863 1 30864
spec 164 51 30865
= 169 28779
imp 30867 89
all 30868
imp 30869 89
= 30853 168
imp 30871 89
all 30872
imp 30873 89
+ 10895 1
= 30875 298
imp 30876 89
all 30877
imp 30878 89
= 30875 5
imp 30880 89
all 30881
imp 30882 89
imp 4386 30883
imp 30879 30884
+ 10899 1
= 30886 17
imp 30887 89
all 30888
imp 30889 89
= 30886 5
imp 30891 89
all 30892
imp 30893 89
imp 108 30894
imp 30890 30895
all 30896
spec 125 28779 3123
spec 30897 6 30898
spec 30885 23287 30899
= 28779 6
imp 28782 30883
spec 110 28779 3123
spec 30902 6 30903
subst 30528 6 2480 28794 30530
subst 28782 2480 6 30905 28780
mp 30901 30904 30906
mp 30874 30900 30907
= 7 28779
imp 30909 89
all 30910
imp 30911 89
imp 186 4386
imp 4242 30913
spec 15093 193 15094
spec 30914 23287 30915
mp 173 30916 3123
= 193 23287
imp 28804 186
spec 110 193 3123
spec 30919 23287 30920
subst 28807 23287 231 28806 28818
subst 28804 231 23287 30922 28820
mp 30918 30921 30923
mp 30912 30917 30924
mp 30870 30908 30925
mp 30857 30866 30926
intro 30927
gen 30928
gen 30929
mp 268 30852 30930
intro 30931
= 3343 363
imp 30933 89
all 30934
imp 30935 89
* 112 64
= 30937 69
spec 30934 64 3123
* 127 9232
= 30940 1
* 253 5
* 2940 17
= 30943 3392
refl 30942
law 30945
subst 30944 253 17 3123 30946
= 1 30943
spec 3370 1 3371
spec 10013 5 30949
subst 30948 30942 30937 30950 30946
subst 30941 30942 69 30947 30951
mp 30938 30939 30952
intro 30953
mp 30936 3123 30954
intro 30955
gen 30956
mp 256 3123 30957
intro 30958
dne 30959
intro 30960
gen 30961
gen 30962
gen 30963
mp 265 30932 30964
intro 30965
+ 4950 1
= 30967 69
imp 30968 89
all 30969
imp 30970 89
= 231 4950
imp 30972 89
all 30973
imp 30974 89
= 30967 5
imp 30976 89
all 30977
imp 30978 89
imp 30979 244
imp 30975 30980
spec 3886 4950 3887
spec 30981 59 30982
= 51 4950
= 51 1
imp 30985 244
spec 110 51 3123
spec 30986 4950 30987
= 1 4950
refl 4950
law 30990
subst 30989 4950 51 4993 30991
mp 30984 30988 30992
mp 30975 30983 30993
= 30967 148
imp 30995 89
all 30996
imp 30997 89
imp 244 30998
imp 508 30999
= 25948 2940
imp 31001 89
all 31002
imp 31003 89
imp 108 31004
imp 374 31005
all 31006
spec 25963 5 25964
spec 31007 51 31008
spec 31000 1 31009
mp 240 31010 3123
mp 244 31011 3123
mp 30971 30994 31012
intro 31013
intro 31014
gen 31015
gen 31016
mp 252 30966 31017
intro 31018
gen 3894
mp 236 31019 31020
intro 31021
imp 117 89
= 221 220
* 112 193
= 220 31025
imp 31026 16203
imp 1913 31027
= 31025 221
imp 31029 2946
imp 25889 31030
all 31031
spec 226 5 3123
spec 31032 17 31033
spec 31028 1 31034
imp 30647 378
spec 206 17 3123
spec 31036 5 31037
mp 31023 31038 3123
mp 390 31035 31039
* 112 6
= 1 31041
refl 220
law 31043
subst 31042 220 221 3123 31044
mp 31024 31040 31045
subst 4548 5 17 31046 4556
mp 37 3123 31047
intro 31048
= 31025 220
imp 31050 3963
imp 132 31051
= 10817 221
= 127 5
imp 31053 31054
imp 24230 31055
all 31056
spec 226 17 3123
spec 31057 5 31058
spec 31052 1 31059
mp 117 31060 3123
mp 222 31061 3123
mp 37 3123 31062
intro 31063
mp 31023 31049 31064
intro 31065
dne 31066
intro 31067
gen 31068
gen 31069
gen 31070
mp 230 31022 31071
intro 31072
= 29955 0
= 127 128
= 1 10904
refl 10902
law 31077
subst 31076 10902 112 10908 31078
subst 31075 0 1 15517 31079
subst 3100 113 17 3123 31080
intro 31081
= 30525 0
= 19816 0
imp 31084 191
spec 218 64 3123
spec 31085 1 31086
+ 9232 5
= 31088 1
= 1 30656
mulS 1 5
law 31091
refl 29955
law 31093
subst 31090 29955 30525 31092 31094
subst 31089 29955 0 3123 31095
mp 31083 31087 31096
mp 191 31082 31097
intro 31098
+ 31041 29955
+ 31041 0
= 31100 31101
+ 1 30656
= 31103 3818
= 30656 0
imp 31104 31105
+ 1 30661
= 31107 13
= 30661 5
imp 31108 31109
all 31110
spec 46 29955 3123
spec 31111 0 31112
spec 31106 31041 31113
+ 10834 30656
= 31115 1
* 113 6
* 12107 168
= 31118 1
* 17 6
* 112 168
= 31121 1
+ 10834 0
= 1 31123
add0 31041
law 31125
refl 31101
law 31127
subst 31124 31101 31041 31126 31128
= 1 10834
refl 31041
law 31131
subst 31130 31041 31120 3123 31132
subst 31122 31041 31101 31129 31133
= 31118 2341
refl 31117
law 31136
subst 31135 113 17 3123 31137
subst 31119 31120 31101 31134 31138
+ 2290 112
+ 64 31140
+ 1 31141
= 1 31118
* 11341 2480
+ 5 127
* 31145 2462
= 31146 1
+ 1 64
+ 31148 31140
+ 29031 1
+ 5 19816
= 31150 31151
spec 22 64 26346
spec 31152 31140 31153
* 1 2480
* 112 2480
+ 31155 31156
* 5 2462
* 127 2462
+ 31158 31159
= 31160 1
+ 31148 31156
+ 29031 31159
= 31163 31150
= 31159 1
+ 112 2290
spec 10896 2290 10897
+ 27149 148
* 127 51
+ 31169 146
= 31170 1
+ 112 148
+ 127 146
= 31173 128
refl 31172
law 31175
subst 31174 148 2290 3359 31176
= 31170 29302
spec 53 112 3123
refl 31168
law 31180
subst 31178 27149 112 31179 31181
subst 31171 31172 31166 31177 31182
* 127 231
+ 31169 3343
= 31184 31185
spec 29101 51 29102
spec 31186 5 31187
subst 31165 31168 31166 31183 31188
subst 31165 31166 31140 31167 31189
refl 31162
law 31191
subst 31164 31156 31140 31190 31192
+ 1 31159
= 31160 31194
= 31158 1
+ 52 64
+ 17365 9232
+ 1 9232
= 31198 31199
refl 31197
law 31201
subst 31200 52 1 17368 31202
spec 26458 5 26459
subst 31196 31197 31148 31203 31204
refl 31157
law 31206
subst 31195 31155 31148 31205 31207
subst 31161 31162 31149 31193 31208
* 31145 1
+ 59 3343
= 31210 31211
spec 79 112 26469
spec 31212 2480 31213
subst 31147 31157 31149 31209 31214
subst 31147 31149 31142 31154 31215
* 11341 6
* 31145 168
= 31218 31210
refl 31217
law 31220
subst 31219 6 2480 28794 31221
spec 10896 1 10897
subst 31135 113 11341 31223 31137
subst 31119 31217 31144 31222 31224
subst 31119 31144 31142 31216 31225
subst 31143 31117 31142 31226 31137
+ 31140 31148
+ 3341 127
+ 31229 29031
= 31230 1
+ 64 112
+ 1 31232
+ 2290 31233
+ 9232 127
+ 5 31235
+ 3341 31236
= 31237 1
+ 2290 31232
+ 1 31239
+ 3341 31235
+ 5 31241
= 31242 8
+ 3341 19816
+ 9232 28234
= 31244 31245
spec 29208 64 29209
spec 31246 112 31247
refl 31240
law 31249
subst 31243 31239 31141 31248 31250
spec 29208 1 29209
spec 28236 31232 31252
subst 31238 31240 31142 31251 31253
+ 112 31148
+ 2290 31255
+ 127 29031
+ 3341 31257
= 31258 28234
= 31257 1
+ 112 64
+ 1 31261
+ 127 9232
+ 5 31263
= 31264 8
spec 10896 64 10897
refl 31262
law 31267
subst 31265 31261 31232 31266 31268
spec 26784 64 26785
subst 31260 31262 31233 31269 31270
refl 31256
law 31272
subst 31259 31255 31233 31271 31273
+ 31229 1
+ 3341 128
= 31275 31276
+ 954 5
+ 31278 1
= 31279 29204
all 31280
spec 23 2290 3123
spec 31281 112 31282
spec 31277 31148 31283
subst 31231 31256 31234 31274 31284
subst 31231 31234 31142 31254 31285
+ 31140 29955
+ 31229 30656
= 31288 31275
= 30656 1
= 30656 59
subst 31291 6 2480 28794 31094
subst 31290 31155 31148 31205 31292
refl 31287
law 31294
subst 31289 29955 31148 31293 31295
= 31115 31103
= 10834 1
= 10834 3343
subst 31299 6 2480 28794 31132
subst 31298 31156 31140 31190 31300
refl 31100
law 31302
subst 31297 31041 31140 31301 31303
subst 31116 31287 31228 31296 31304
subst 31116 31228 31142 31286 31305
subst 31116 31142 31117 31227 31306
subst 31116 31117 31101 31139 31307
mp 31102 31114 31308
mp 31074 31099 31309
mp 3963 3123 31310
intro 31311
gen 31312
mp 116 3123 31313
intro 31314
dne 31315
intro 31316
intro 31317
gen 31318
gen 31319
gen 31320
mp 227 31073 31321
intro 31322
+ 5 193
= 31324 0
= 193 0
imp 31325 31326
imp 217 31327
all 31328
= 3818 0
imp 31330 1060
ind 217
mp 31331 31332 21959
= 9 0
nz 8
law 31335
s 18
= 31337 1
+ 17 6
= 1 31339
addS 5 1
law 31341
refl 31324
law 31343
subst 31340 31324 9 31342 31344
subst 31338 31324 0 3123 31345
mp 31334 31336 31346
intro 31347
dne 31348
intro 31349
intro 31350
gen 31351
mp 31329 31333 31352
gen 31353
mp 219 31323 31354
intro 31355
spec 22810 1 22811
mp 108 31357 3123
mp 187 31358 3123
mp 186 21965 31359
mp 204 31360 3123
mp 17071 21961 31361
intro 31362
dne 31363
intro 31364
intro 31365
gen 31366
gen 31367
mp 215 31356 31368
intro 31369
spec 1906 1 3123
= 16264 1
= 1 133
refl 135
law 31374
subst 31373 135 17 3123 31375
subst 3904 17 135 31376 3906
= 16264 128
+ 51 11341
+ 112 193
+ 127 6
= 1 31381
= 31381 1
+ 112 231
+ 127 2480
= 31385 1
+ 51 113
+ 51 12107
= 31388 231
refl 31387
law 31390
subst 31389 113 11341 31223 31391
+ 127 231
+ 51 128
= 31393 31394
spec 26775 51 26776
spec 31395 1 31396
subst 31386 31387 31379 31392 31397
= 31381 128
refl 31380
law 31400
subst 31399 193 231 28820 31401
subst 31383 31384 31379 31398 31402
subst 31382 31380 31379 31403 31401
+ 2753 1
+ 6786 5
= 31406 1
+ 6786 1
= 31408 31394
spec 13113 112 13114
spec 31409 1 31410
subst 31407 31387 31379 31392 31411
= 16264 13
refl 680
law 31414
subst 31413 298 2753 10918 31415
subst 31372 31405 31379 31412 31416
subst 31372 31379 31380 31404 31417
subst 31378 193 5 29509 31418
subst 31372 135 17 31377 31419
mp 1871 31371 31420
intro 31421
mp 1908 3123 31422
intro 31423
gen 31424
mp 196 15530 31425
intro 31426
dne 31427
mp 1874 3123 31428
intro 31429
= 112 113
= 1 10902
refl 11347
law 31433
subst 31432 11347 17 11351 31434
subst 31431 0 1 15517 31435
subst 3315 25 5 3123 31436
mp 37 3123 31437
intro 31438
dne 31439
mp 1874 3123 31440
intro 31441
mp 192 31430 31442
intro 31443
dne 31444
mp 1874 3123 31445
intro 31446
gen 31447
mp 107 3123 31448
intro 31449
dne 31450
intro 31451
intro 31452
gen 31453
gen 31454
mp 211 31370 31455
intro 31456
imp 1484 16098
all 31458
imp 206 31459
all 31460
imp 97 89
imp 31462 15456
all 31463
ind 206
mp 97 3123 3893
intro 31466
dne 31467
intro 31468
gen 31469
mp 31464 31465 31470
spec 175 1 3123
spec 174 17 31472
spec 31036 1 3123
imp 650 4205
spec 175 17 3123
spec 31475 1 31476
mp 121 31477 3123
subst 4182 193 5 29509 31478
mp 1874 3123 31479
intro 31480
mp 287 31474 31481
mp 279 31473 31482
subst 30643 193 5 29509 31483
mp 15357 3123 31484
intro 31485
gen 31486
mp 196 15530 31487
intro 31488
dne 31489
mp 16098 3123 31490
intro 31491
spec 97 6 3123
subst 16164 0 1 15517 31493
mp 16098 3123 31494
intro 31495
mp 192 31492 31496
intro 31497
dne 31498
intro 31499
gen 31500
intro 31501
gen 31502
mp 31461 31471 31503
mp 207 31457 31504
intro 31505
imp 31326 89
= 6 193
imp 31508 89
all 31509
imp 31510 89
imp 31507 31511
imp 198 31512
all 31513
imp 1060 89
= 0 193
imp 31516 89
all 31517
imp 31518 89
imp 31515 31519
ind 198
mp 1060 3123 3802
intro 31522
dne 31523
intro 31524
mp 31520 31521 31525
= 193 193
spec 31509 1 3123
refl 193
law 31529
mp 31527 31528 31530
intro 31531
intro 31532
intro 31533
gen 31534
mp 31514 31526 31535
mp 199 31506 31536
intro 31537
spec 110 1 3123
spec 109 5 31539
subst 4548 5 1 3123 4556
mp 4135 31540 31541
mp 204 21966 31542
mp 17071 21961 31543
intro 31544
intro 31545
gen 31546
gen 31547
mp 190 31538 31548
intro 31549
nz 1
law 31551
= 31324 17104
+ 1 6
= 31554 3818
= 6 0
imp 31555 31556
+ 1 168
= 31558 13
= 168 5
imp 31559 31560
all 31561
spec 46 193 3123
spec 31562 0 31563
spec 31557 5 31564
= 31339 1
= 1 11347
refl 17104
law 31568
subst 31567 17104 5 17360 31569
subst 28763 5 17104 31570 3123
+ 17 2480
= 31572 1
+ 17 231
= 31574 28772
spec 26620 51 26621
spec 31575 1 31576
subst 31573 13111 28760 28770 31577
= 31339 25
subst 31579 193 231 28820 31344
subst 31566 27730 28760 31578 31580
subst 31566 28760 7 28799 31581
subst 31566 7 17104 31571 31582
mp 31553 31565 31583
mp 31326 31552 31584
mp 89 3123 31585
intro 31586
gen 31587
mp 179 3123 31588
intro 31589
dne 31590
intro 31591
gen 31592
mp 182 31550 31593
intro 31594
spec 4240 1 3123
+ 298 5
= 31597 193
= 1 135
refl 25
law 31600
subst 31599 25 5 3123 31601
subst 4548 5 25 31602 4556
= 31597 1
+ 51 42
s 25
s 135
= 1 31607
= 31607 1
+ 42 51
+ 5 112
+ 31611 51
= 31612 1
+ 1 2462
spec 27731 17 27733
+ 1 11340
+ 5 10895
= 31617 8
refl 31616
law 31619
subst 31618 11340 2462 11344 31620
+ 31611 1
= 31622 26618
spec 22 17 26346
spec 31623 51 31624
subst 31613 31616 31614 31621 31625
subst 31613 31614 31605 31615 31626
s 42
= 1 31612
+ 42 0
s 31630
+ 31611 0
s 31632
= 31633 193
add0 42
law 31635
refl 31631
law 31637
subst 31634 31630 42 31636 31638
addS 42 0
law 31640
subst 31613 31631 31628 31639 31641
refl 31610
law 31643
subst 31629 31610 31628 31642 31644
= 31607 193
spec 11342 1 11343
refl 31606
law 31648
subst 31646 25 42 31647 31649
subst 31609 31628 31610 31645 31650
subst 31609 31610 31605 31627 31651
subst 31608 31606 31605 31652 31649
+ 2753 5
= 31654 1
+ 51 135
= 31656 231
refl 28772
law 31658
subst 31657 25 42 31647 31659
= 31405 31387
spec 13113 17 13114
spec 31661 1 31662
subst 31655 28772 31605 31660 31663
= 31597 13
refl 169
law 31666
subst 31665 168 2462 11361 31667
subst 31604 28771 31605 31664 31668
subst 31604 31605 31606 31653 31669
subst 31598 25 5 31603 31670
mp 170 31596 31671
intro 31672
mp 4242 3123 31673
intro 31674
gen 31675
mp 107 3123 31676
intro 31677
dne 31678
intro 31679
gen 31680
gen 31681
mp 176 31595 31682
intro 31683
spec 130 1 3123
+ 113 5
= 31686 18
= 18610 113
= 12107 112
imp 31688 31689
= 23945 8
= 23944 5
imp 31691 31692
all 31693
spec 40 113 3123
spec 31694 17 31695
spec 31690 5 31696
+ 12107 17
= 31698 1
+ 1 31611
+ 133 5
= 1 31701
= 31701 1
+ 17 127
+ 31704 5
= 31705 1
+ 5 11341
spec 32 112 26636
+ 17 12107
= 31709 25
refl 26618
law 31711
subst 31710 113 11341 31223 31712
+ 31704 1
+ 17 128
= 31714 31715
spec 26305 112 26306
spec 31716 1 31717
subst 31706 26618 31707 31713 31718
subst 31706 31707 31700 31708 31719
= 31701 13
spec 10896 5 10897
refl 159
law 31723
subst 31721 135 31611 31722 31724
subst 31703 31622 31700 31720 31725
subst 31702 159 31700 31726 31724
+ 11341 5
+ 31145 17
= 31729 1
+ 1 135
+ 5 133
= 31732 8
refl 31731
law 31734
subst 31733 135 31611 31722 31735
+ 31145 1
= 31737 26783
spec 22 112 26346
spec 31738 5 31739
subst 31730 31731 31700 31736 31740
= 31698 42
refl 31686
law 31743
subst 31742 113 11341 31223 31744
subst 31699 31728 31700 31741 31745
subst 31699 31700 159 31727 31746
subst 31699 159 18 3123 31747
mp 31687 31697 31748
mp 114 31685 31749
intro 31750
mp 132 3123 31751
intro 31752
gen 31753
mp 162 3123 31754
intro 31755
dne 31756
intro 31757
gen 31758
gen 31759
gen 31760
mp 167 31684 31761
intro 31762
= 3664 146
imp 31764 89
all 31765
imp 31766 89
+ 3530 1
= 31768 3528
imp 31769 89
all 31770
imp 31771 89
+ 2290 3343
+ 3528 31773
= 31774 146
spec 31770 31773 3123
+ 3341 64
+ 3530 31777
= 31778 2227
= 1 26203
refl 490
law 31781
subst 31780 490 127 3123 31782
subst 4352 127 490 31783 4354
* 26203 5
+ 3341 31785
+ 3530 31786
* 26203 1
= 31787 31788
= 1 12107
refl 113
law 31791
subst 31790 113 17 3123 31792
subst 3904 17 113 31793 3906
= 31787 1
+ 2290 954
+ 3323 31796
+ 64 31797
* 490 113
* 26203 12107
= 1 31800
= 31800 1
+ 5 379
* 31803 11341
+ 17 527
* 31805 31145
= 31806 1
+ 64 2290
+ 3323 954
+ 31808 31809
+ 9232 3341
+ 990 2754
+ 31811 31812
= 31813 1
+ 2290 31809
+ 64 31815
+ 3341 31812
+ 9232 31817
= 31818 19816
+ 3341 26277
+ 990 28234
= 31820 31821
spec 29208 3323 29209
spec 31822 954 31823
refl 31816
law 31825
subst 31819 31815 31797 31824 31826
+ 31811 1
= 31828 31245
spec 20674 2290 20675
spec 31829 31809 31830
subst 31814 31816 31798 31827 31831
* 5 11341
* 379 11341
+ 31833 31834
* 17 31145
* 527 31145
+ 31836 31837
= 31838 1
+ 31808 31834
+ 31811 31837
= 31841 31828
= 31837 1
+ 2491 3528
+ 3517 3530
= 31845 1
+ 3323 3528
+ 990 3530
= 31848 26277
refl 31847
law 31850
subst 31849 3528 954 3535 31851
+ 1 3530
= 31845 31853
refl 31844
law 31855
subst 31854 2491 3323 19621 31856
subst 31846 31847 31809 31852 31857
* 527 8
+ 3517 3310
= 31859 31860
spec 11948 1 11949
spec 31861 112 31862
subst 31843 31844 31809 31858 31863
refl 31840
law 31865
subst 31842 31834 31809 31864 31866
+ 1 31837
= 31838 31868
= 31836 1
+ 59 2290
+ 69 3341
= 31872 29053
refl 31871
law 31874
subst 31873 59 64 19826 31875
spec 72 112 20223
subst 31870 31871 31808 31876 31877
refl 31835
law 31879
subst 31869 31833 31808 31878 31880
subst 31839 31840 31810 31867 31881
* 31805 1
+ 70 3310
= 31883 31884
spec 8025 379 8026
spec 31885 11341 31886
subst 31807 31835 31810 31882 31887
subst 31807 31810 31798 31832 31888
* 31803 113
* 31805 12107
= 31891 31883
refl 31890
law 31893
subst 31892 113 11341 31223 31894
* 1 12107
= 31800 31896
spec 9968 5 9969
refl 31799
law 31899
subst 31897 490 31803 31898 31900
subst 31802 31890 31804 31895 31901
subst 31802 31804 31798 31889 31902
subst 31801 31799 31798 31903 31900
+ 3323 2290
+ 64 31905
+ 954 31906
+ 990 3341
+ 9232 31908
+ 2754 31909
= 31910 1
+ 954 31905
+ 64 31912
+ 2754 31908
+ 9232 31914
= 31915 19816
= 31914 1
+ 954 2290
+ 3323 31918
+ 2754 3341
+ 990 31920
= 31921 26277
+ 2754 1
+ 1 2754
= 31923 31924
spec 15 954 3123
spec 31925 2290 31926
refl 31919
law 31928
subst 31922 31918 31796 31927 31929
+ 2754 26277
+ 990 31923
= 31931 31932
+ 2747 8
+ 2747 1
+ 5 31935
= 31934 31936
all 31937
spec 34 954 3123
spec 31938 3323 31939
spec 31933 2290 31940
subst 31917 31919 31797 31930 31941
refl 31913
law 31943
subst 31916 31912 31797 31942 31944
+ 2754 19816
+ 9232 31923
= 31946 31947
spec 31938 64 31939
spec 31948 31905 31949
subst 31911 31913 31798 31945 31950
* 490 1
+ 2290 31952
+ 954 31953
+ 2754 31786
= 31955 31923
= 31786 1
+ 64 3323
+ 2290 31958
+ 9232 990
+ 3341 31960
= 31961 1
+ 2290 3323
+ 64 31963
+ 3341 990
+ 9232 31965
= 31966 19816
spec 29054 3323 29055
refl 31964
law 31969
subst 31967 31963 31905 31968 31970
spec 31246 3323 31247
subst 31962 31964 31906 31971 31972
= 31786 28234
= 31785 1
* 31803 1
* 31805 5
= 31977 1
+ 59 2491
+ 69 3517
= 31980 1
+ 64 2491
+ 9232 3517
= 31983 19816
refl 31982
law 31985
subst 31984 2491 3323 19621 31986
= 31980 20237
refl 31979
law 31989
subst 31988 59 64 19826 31990
subst 31981 31982 31958 31987 31991
spec 31885 1 31886
subst 31978 31979 31958 31992 31993
= 31785 64
refl 31952
law 31996
subst 31995 490 31803 31898 31997
subst 31975 31976 31958 31994 31998
refl 31953
law 32000
subst 31974 31952 31958 31999 32001
subst 31957 31959 31906 31973 32002
refl 31954
law 32004
subst 31956 31953 31906 32003 32005
+ 1 31786
= 31787 32007
+ 3528 31953
refl 32009
law 32010
subst 32008 3528 954 3535 32011
subst 31795 31954 31907 32006 32012
subst 31795 31907 31798 31951 32013
subst 31795 31798 31799 31904 32014
subst 31789 113 17 31794 32015
subst 31779 490 127 31784 32016
mp 31775 31776 32017
intro 32018
mp 31772 3123 32019
intro 32020
gen 32021
mp 116 3123 32022
intro 32023
dne 32024
mp 31767 3123 32025
intro 32026
gen 32027
mp 131 3123 32028
intro 32029
dne 32030
intro 32031
intro 32032
gen 32033
gen 32034
gen 32035
gen 32036
mp 158 31763 32037
intro 32038
+ 1203 1
= 32040 133
imp 32041 89
all 32042
imp 32043 89
+ 15837 1
= 32045 1203
imp 32046 89
all 32047
imp 32048 89
+ 1203 8
= 32050 133
spec 32047 8 3123
+ 15837 18
= 32053 11341
+ 26203 1
= 32053 32055
= 32053 1
+ 112 379
+ 5 32058
+ 1 32059
+ 490 113
+ 26203 12107
= 1 32062
= 32062 1
+ 31803 11341
+ 31805 31145
= 32066 1
+ 1 32058
+ 5 32068
spec 32 32058 26636
+ 379 11341
+ 5 32071
+ 527 31145
+ 17 32073
= 32074 25
= 32073 1
+ 1 1203
+ 5 15837
= 32078 8
spec 9968 112 9969
refl 32077
law 32081
subst 32079 1203 32058 32080 32082
spec 18230 1 18231
spec 13052 112 32084
subst 32076 32077 32068 32083 32085
refl 32072
law 32087
subst 32075 32071 32068 32086 32088
+ 31805 1
+ 17 1274
= 32090 32091
spec 26305 379 26306
spec 32092 11341 32093
subst 32067 32072 32069 32089 32094
subst 32067 32069 32060 32070 32095
+ 31803 113
+ 31805 12107
= 32098 32090
refl 32097
law 32100
subst 32099 113 11341 31223 32101
+ 1 12107
= 32062 32103
refl 32061
law 32105
subst 32104 490 31803 31898 32106
subst 32064 32097 32065 32102 32107
subst 32064 32065 32060 32096 32108
subst 32063 32061 32060 32109 32106
+ 32058 13
+ 127 527
+ 32112 26355
= 32113 1
+ 1 31803
+ 112 32115
+ 5 31805
+ 127 32117
= 32118 1
+ 112 31803
+ 1 32120
+ 127 31805
+ 5 32122
= 32123 8
+ 127 25
= 32125 31715
spec 26775 5 26776
spec 32126 379 32127
refl 32121
law 32129
subst 32124 32120 32059 32128 32130
spec 26784 31803 26785
subst 32119 32121 32060 32131 32132
+ 379 13
+ 112 32134
+ 527 26355
+ 127 32136
= 32137 128
= 32136 1
+ 1 490
+ 5 26203
= 32141 8
refl 32140
law 32143
subst 32142 490 31803 31898 32144
spec 13052 5 32084
subst 32139 32140 32115 32145 32146
refl 32135
law 32148
subst 32138 32134 32115 32147 32149
+ 32112 1
+ 127 1274
= 32151 32152
+ 490 1
= 32154 26772
all 32155
spec 23 112 3123
spec 32156 379 32157
spec 32153 13 32158
subst 32114 32135 32116 32150 32159
subst 32114 32116 32060 32133 32160
+ 32058 8
+ 32112 18
= 32163 32151
refl 32162
law 32165
subst 32164 8 13 26578 32166
+ 1 18
= 32053 32168
refl 32050
law 32170
subst 32169 1203 32058 32080 32171
subst 32057 32162 32111 32167 32172
subst 32057 32111 32060 32161 32173
subst 32057 32060 32061 32110 32174
subst 32056 113 17 31794 32175
subst 32054 490 127 31784 32176
mp 32051 32052 32177
intro 32178
mp 32049 3123 32179
intro 32180
gen 32181
mp 116 3123 32182
intro 32183
dne 32184
mp 32044 3123 32185
intro 32186
gen 32187
mp 131 3123 32188
intro 32189
dne 32190
intro 32191
intro 32192
gen 32193
gen 32194
gen 32195
gen 32196
mp 145 32039 32197
intro 32198
= 18611 17
spec 4223 8 3123
+ 379 18
= 32202 1
= 32202 13
= 1 23944
subst 32205 12107 112 3123 24069
subst 3841 112 12107 32206 3843
+ 1 31145
+ 23944 5
= 1 32209
= 32209 1
+ 24237 5
= 32212 1
+ 5 4339
spec 32 127 26636
+ 17 490
= 32216 25
spec 20654 1 20655
refl 26783
law 32219
subst 32217 128 4339 32218 32220
+ 24237 1
+ 17 2359
= 32222 32223
spec 26305 127 26306
spec 32224 1 32225
subst 32213 26783 32214 32221 32226
subst 32213 32214 32208 32215 32227
= 32209 13
spec 20654 5 20655
refl 18610
law 32231
subst 32229 12107 31145 32230 32232
subst 32211 31737 32208 32228 32233
subst 32210 18610 32208 32234 32232
+ 127 13
+ 379 26355
= 32237 1
+ 5 23944
= 32239 8
refl 32103
law 32241
subst 32240 12107 31145 32230 32242
spec 13053 1 13054
spec 26774 5 32244
subst 32238 32103 32208 32243 32245
= 32202 2359
refl 18611
law 32248
subst 32247 8 13 26578 32249
subst 32203 32236 32208 32246 32250
subst 32203 32208 18610 32235 32251
subst 32204 12107 112 32207 32252
subst 32203 113 17 31794 32253
mp 32200 32201 32254
intro 32255
mp 4225 3123 32256
intro 32257
gen 32258
mp 116 3123 32259
intro 32260
dne 32261
mp 25889 3123 32262
intro 32263
gen 32264
mp 116 3123 32265
intro 32266
dne 32267
intro 32268
intro 32269
gen 32270
gen 32271
gen 32272
mp 126 32199 32273
intro 32274
spec 106 0 3123
= 11347 1
subst 32277 5 1 3123 17360
mp 22017 32276 32278
intro 32279
intro 32280
gen 32281
gen 32282
mp 111 32275 32283
intro 32284
= 23287 193
spec 100 51 3123
= 1 6
subst 32288 193 231 28820 31530
subst 28808 231 193 32289 28806
mp 32286 32287 32290
intro 32291
gen 32292
mp 103 32285 32293
intro 32294
spec 95 1 3123
spec 3 1 3123
mp 3 32296 32297
intro 32298
gen 32299
mp 98 32295 32300
intro 32301
= 3818 1
spec 90 0 3123
mp 32303 32304 22023
intro 32305
gen 32306
mp 93 32302 32307
intro 32308
* 69 193
* 17 221
= 32310 32311
imp 84 32312
all 32313
* 5 14229
= 1170 32315
ind 84
* 69 0
= 32318 1
* 5 0
* 17 0
= 32321 70
= 1 32320
mul0 1
law 32324
refl 14229
law 32326
subst 32323 14229 0 32325 32327
refl 32320
law 32329
subst 32322 0 14229 32328 32330
= 1 32321
mul0 5
law 32333
subst 32332 32320 0 32334 32330
subst 3143 32320 32315 32331 32335
mul0 59
law 32337
subst 32319 0 32315 32336 32338
mp 32316 32317 32339
* 363 6
= 32341 1
+ 82 69
+ 2715 363
= 32344 1
+ 83 69
+ 29433 363
= 32347 1
+ 59 5
* 17 32349
+ 69 17
* 112 32351
= 32352 253
= 1 31120
mulS 5 1
law 32355
refl 221
law 32357
subst 32354 221 32349 32356 32358
refl 32350
law 32360
subst 32353 32349 221 32359 32361
= 1 32352
* 112 2995
+ 29433 253
= 32364 32365
spec 27162 59 27163
spec 32366 5 32367
subst 32363 32350 32346 32368 32361
subst 32348 32350 32311 32362 32369
= 32344 28575
refl 32343
law 32372
subst 32371 82 83 3123 32373
subst 32345 32346 32311 32370 32374
mulS 69 1
law 32376
subst 32342 32343 32311 32375 32377
intro 32378
gen 32379
mp 32314 32340 32380
gen 32381
gen 32382
mp 87 32309 32383
intro 32384
* 17759 5
= 32386 1
* 1 18
* 5 17759
= 32389 1
+ 3392 64
+ 2290 9232
= 32392 1
+ 70 64
+ 148 9232
= 32395 2977
spec 66 1 3123
spec 65 5 32397
refl 32394
law 32399
subst 32396 64 59 32398 32400
= 32392 31199
spec 65 17 32397
refl 32391
law 32404
subst 32402 3392 70 32403 32405
subst 32393 32394 77 32401 32406
* 5 113
+ 2290 59
= 32408 32409
spec 73 17 26444
spec 32410 5 32411
subst 32390 32391 77 32407 32412
* 17759 1
* 1 17759
= 32414 32415
spec 66 18 3123
spec 32416 1 32417
subst 32387 32388 77 32413 32418
gen 32419
gen 32420
gen 32421
mp 81 32385 32422
intro 32423
* 17 31324
+ 69 220
= 32425 32426
imp 72 32427
all 32428
* 5 3818
+ 59 32320
= 32430 32431
ind 72
* 17 17104
= 32434 1
= 69 1
+ 59 0
+ 69 0
= 32438 2995
refl 32437
law 32440
subst 32439 0 32320 32335 32441
= 1 32438
add0 59
law 32444
subst 32443 32437 59 32445 32441
subst 32436 32437 32431 32442 32446
= 32434 70
refl 32430
law 32449
subst 32448 3818 1 22023 32450
subst 32435 59 32431 32447 32451
mp 32432 32433 32452
* 112 31339
= 32454 1
* 17 9
* 112 31337
= 32457 1
+ 68 17
* 112 18
+ 32460 112
= 32461 1
+ 71 17
+ 363 148
+ 32464 112
= 32465 1
+ 70 17
+ 69 32467
+ 148 112
+ 363 32469
= 32470 2964
mulS 17 1
law 32472
subst 31042 220 32467 32473 31044
refl 32468
law 32475
subst 32471 32467 220 32474 32476
+ 32464 1
+ 363 2977
= 32478 32479
+ 3965 1
+ 2930 8
= 32481 32482
all 32483
spec 23 69 3123
spec 32484 70 32485
spec 32480 17 32486
subst 32466 32468 32426 32477 32487
= 32461 11341
refl 32459
law 32490
subst 32489 68 71 3123 32491
subst 32462 32463 32426 32488 32492
mulS 17 8
law 32494
subst 32458 32459 32426 32493 32495
= 32454 253
refl 32425
law 32498
subst 32497 31324 9 31342 32499
subst 32455 32456 32426 32496 32500
intro 32501
gen 32502
mp 32429 32453 32503
gen 32504
gen 32505
mp 75 32424 32506
intro 32507
= 221 30291
imp 65 32509
all 32510
= 14229 48
ind 65
= 32320 1
subst 32514 0 48 3851 32325
mp 32512 32513 32515
= 31120 1
= 32351 1
+ 64 5
= 1 23564
spec 62 1 3123
spec 61 5 32521
refl 30291
law 32523
subst 32520 30291 32519 32522 32524
= 32351 42
refl 32349
law 32527
subst 32526 59 64 3123 32528
subst 32518 32519 30291 32525 32529
subst 32517 32349 30291 32530 32356
intro 32531
gen 32532
mp 32511 32516 32533
gen 32534
mp 67 32508 32535
intro 32536
* 6 193
+ 221 193
= 32538 32539
imp 61 32540
all 32541
+ 14229 0
= 30414 32543
ind 61
= 30418 1
+ 32320 0
= 1 32547
add0 14229
law 32549
refl 32543
law 32551
subst 32548 32543 14229 32550 32552
subst 3143 14229 32543 32553 32328
subst 32546 0 32543 32554 30422
mp 32544 32545 32555
* 168 6
= 32557 1
+ 753 168
= 32559 1
+ 60 6
+ 69 5
+ 32562 168
= 32563 1
+ 60 5
s 32565
+ 32562 17
s 32567
= 32568 1
+ 32349 1
s 32570
+ 32351 5
s 32572
= 32573 1
+ 32349 193
+ 32351 6
= 32576 31554
refl 32575
law 32578
subst 32577 32349 221 32359 32579
= 1 32576
addS 32349 1
law 32582
subst 32581 32575 32571 32583 32579
subst 32574 32575 32539 32580 32584
= 32568 193
+ 32562 1
+ 2995 5
= 32587 32588
+ 460 1
+ 2964 5
= 32590 32591
all 32592
spec 29 59 3123
spec 32593 1 32594
spec 32589 5 32595
refl 32566
law 32597
subst 32586 32565 32570 32596 32598
subst 32569 32571 32539 32585 32599
addS 60 5
law 32601
subst 32564 32566 32539 32600 32602
= 32559 31558
subst 32604 58 60 3123 30535
subst 32560 32561 32539 32603 32605
mulS 6 1
law 32607
subst 32558 30533 32539 32606 32608
intro 32609
gen 32610
mp 32542 32556 32611
gen 32612
mp 63 32537 32613
intro 32614
* 51 193
= 32616 193
imp 56 32617
all 32618
* 51 0
= 32620 0
ind 56
mul0 51
law 32623
mp 32621 32622 32624
* 51 6
= 32626 1
+ 55 51
+ 734 51
= 32629 1
+ 55 0
s 32631
+ 734 0
s 32633
= 32634 1
s 55
= 735 193
refl 32636
law 32638
subst 32637 55 1 3123 32639
= 32634 193
add0 55
law 32642
refl 32632
law 32644
subst 32641 32631 55 32643 32645
subst 32635 32636 193 32640 32646
addS 55 0
law 32648
subst 32630 32632 193 32647 32649
mulS 51 1
law 32651
subst 32627 32628 193 32650 32652
intro 32653
gen 32654
mp 32619 32625 32655
mp 57 32615 32656
intro 32657
= 17365 1
+ 14229 1
+ 32320 5
= 32661 1
= 32661 13
refl 32660
law 32664
subst 32663 14229 0 32325 32665
subst 32662 2 1 32297 32666
mulS 1 0
law 32668
subst 32659 32660 1 32667 32669
gen 32670
mp 54 32658 32671
intro 32672
* 0 193
= 32674 0
imp 49 32675
all 32676
* 0 0
= 32678 0
ind 49
mul0 0
law 32681
mp 32679 32680 32682
* 0 6
= 32684 1
+ 48 0
+ 3836 0
= 32687 1
add0 48
law 32689
subst 32688 48 0 3123 32690
mulS 0 1
law 32692
subst 32685 32686 0 32691 32693
intro 32694
gen 32695
mp 32677 32683 32696
mp 50 32673 32697
intro 32698
= 113 25
imp 32700 3963
= 128 8
imp 32702 31054
all 32703
spec 40 17 3123
spec 32704 5 32705
spec 32701 1 32706
= 135 1
= 31611 1
spec 14 5 28805
subst 32709 13 8 32710 3123
subst 32708 42 8 32711 31647
mp 36 32707 32712
intro 32713
gen 32714
gen 32715
gen 32716
mp 47 32699 32717
intro 32718
+ 17 193
= 32720 31324
imp 32721 37
imp 38 32722
all 32723
= 17104 3818
imp 32725 104
ind 38
subst 32277 3818 1 22023 3123
subst 2947 17104 1 32728 31570
intro 32729
mp 32726 32727 32730
= 31606 9
inj 25 8
law 32733
+ 112 6
= 32735 1
subst 32736 31324 9 31342 3123
= 1 32735
addS 17 1
law 32739
refl 32720
law 32741
subst 32738 32720 31606 32740 32742
subst 31609 32720 9 32737 32743
mp 32732 32734 32744
mp 36 3123 32745
intro 32746
intro 32747
gen 32748
mp 32724 32731 32749
gen 32750
gen 32751
mp 41 32719 32752
intro 32753
+ 112 18
= 32755 1
+ 17759 5
= 32757 1
+ 26355 1
+ 17 112
+ 32760 1
= 32761 27024
spec 26305 17 26306
spec 32762 1 32763
= 32757 13
spec 11342 5 11343
refl 19
law 32767
subst 32765 18 26355 32766 32768
subst 32758 32759 31 32764 32769
= 1 32757
+ 17759 1
= 32772 27023
spec 18613 5 18614
spec 32773 1 32774
subst 32771 19 20 32775 32768
subst 32756 19 31 32770 32776
gen 32777
gen 32778
gen 32779
mp 35 32754 32780
intro 32781
+ 17 13
+ 135 17
= 1 32784
spec 18613 1 18614
spec 26304 5 32786
refl 26
law 32788
subst 32785 26 32783 32787 32789
= 32755 113
refl 20
law 32792
subst 32791 8 13 26578 32793
subst 32756 32783 26 32790 32794
subst 32758 20 26 32795 32775
gen 32796
gen 32797
gen 32798
mp 30 32782 32799
intro 32800
+ 18 193
+ 17 31324
= 32802 32803
imp 21 32804
all 32805
+ 8 0
+ 5 3818
= 32807 32808
ind 21
+ 18 0
= 32811 1
= 18 25
= 1 17104
refl 3818
law 32815
subst 32814 3818 1 22023 32816
subst 32813 1 3818 32817 16958
add0 8
law 32819
subst 32812 8 32808 32818 32820
mp 32809 32810 32821
+ 17759 6
= 32823 1
s 19
s 32757
= 32826 1
s 20
s 32755
= 32829 1
+ 17 9
+ 112 31337
= 32832 113
refl 32831
law 32834
subst 32833 9 31324 31345 32835
= 1 32832
addS 17 8
law 32838
subst 32837 32831 32828 32839 32835
subst 32830 32831 32803 32836 32840
= 32826 193
refl 32825
law 32843
subst 32842 19 20 3123 32844
subst 32827 32828 32803 32841 32845
addS 18 1
law 32847
subst 32824 32825 32803 32846 32848
intro 32849
gen 32850
mp 32806 32822 32851
gen 32852
gen 32853
mp 24 32801 32854
intro 32855
= 31324 28755
imp 14 32857
all 32858
= 3818 2
ind 14
= 1 21576
refl 2
law 32863
subst 32862 2 1 32297 32864
subst 22017 1 2 32865 22023
mp 32860 32861 32866
s 13
= 1 28758
spec 11 1 3123
spec 10 5 32870
subst 32869 28755 32868 32871 28822
= 31337 193
refl 9
law 32874
subst 32873 8 13 3123 32875
subst 31338 32868 28755 32872 32876
subst 31566 9 28755 32877 31342
intro 32878
gen 32879
mp 32859 32867 32880
gen 32881
mp 16 32856 32882
intro 32883
+ 6 193
s 31324
= 32885 32886
imp 10 32887
all 32888
+ 193 0
= 32890 28809
ind 10
+ 6 0
= 32893 1
subst 31508 1 3818 32817 31530
add0 193
law 32896
subst 32894 193 28809 32895 32897
mp 32891 32892 32898
+ 168 6
= 32900 1
s 7
s 28761
= 32903 1
s 9
s 31337
= 32906 193
refl 32905
law 32908
subst 32907 9 31324 31345 32909
= 32903 193
refl 32902
law 32912
subst 32911 7 9 3123 32913
subst 32904 32905 32886 32910 32914
addS 6 1
law 32916
subst 32901 32902 32886 32915 32917
intro 32918
gen 32919
mp 32889 32899 32920
gen 32921
mp 12 32884 32922
intro 32923
+ 0 193
= 32925 193
imp 3 32926
all 32927
+ 0 0
= 32929 0
ind 3
mp 32930 32931 17023
+ 0 6
= 32933 1
s 2
s 21576
= 32936 193
refl 32935
law 32938
subst 32937 2 1 3123 32939
addS 0 1
law 32941
subst 32934 32935 193 32940 32942
intro 32943
gen 32944
mp 32928 32932 32945
mp 4 32924 32946"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 3
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 3
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 6
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 3 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 3 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 6 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n3 = 0) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n2) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = ((n5 * n3) + n3)) → False)) → False) → (((Nat.succ 0) + n6) = ((n5 * n3) + n3))) → ((((∀ n10 : Nat, (((((n5 * n3) + n3) + n10) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n3) → False)) → False) → (((Nat.succ 0) + n7) = n3)) → ((((∀ n10 : Nat, (((n3 + n10) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = n7) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, (((n7 + n10) = n6) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n7 + n10) = n6) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n6) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n6) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n7) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n7) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n7) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n8)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n8 * n9))) → False)) → False) → False)) → False))))))))))) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 + n6) = n2) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n4)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n5 * n3)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ (n5 * n3)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n5 * n3)) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n6 * n7) * n8) = n9)))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n3 * n4) * n5) = n6) → ((((((n4 * n5) = 0) → (n7 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (n4 * n5)) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (n4 * n5)) → False)) → False) → (((((n4 * n5) * n7) + n8) = n6) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n7)))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n3 = 0) → False) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n2)) → ((((∃ n10 : Nat, (((Nat.succ 0) + n10) = ((n5 * n3) + n3))) → (((Nat.succ 0) + n6) = ((n5 * n3) + n3))) ∧ ((∃ n10 : Nat, ((((n5 * n3) + n3) + n10) = (Nat.succ 0))) → (n6 = 0))) → ((((∃ n10 : Nat, (((Nat.succ 0) + n10) = n3)) → (((Nat.succ 0) + n7) = n3)) ∧ ((∃ n10 : Nat, ((n3 + n10) = (Nat.succ 0))) → (n7 = 0))) → ((((∃ n10 : Nat, (((Nat.succ n6) + n10) = n7)) → (n9 = 0)) ∧ ((∃ n10 : Nat, ((n7 + n10) = n6)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n7 + n10) = n6) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n6)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n6) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n6) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n7)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n7) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n7) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n8)))) → ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + (n8 * n9))))))))))))))) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 + n6) = n2)) → (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n4)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n4))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n8)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n5 * n3))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ (n5 * n3)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n5 * n3)) * n11))) + n9)))))))) → (((n6 * n7) * n8) = n9)))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n2)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n4)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)))))))) → ((((n3 * n4) * n5) = n6) → (((((n4 * n5) = 0) → (n7 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = (n4 * n5))) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (n4 * n5))) ∧ ((((n4 * n5) * n7) + n8) = n6))))) → (n3 = n7)))))))))))))))))) :=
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
