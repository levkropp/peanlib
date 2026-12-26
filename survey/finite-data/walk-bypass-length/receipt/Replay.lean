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
  peanis_table% "v n1
v n0
+ 0 1
+ 1 0
= 2 3
all 4
all 5
s 1
+ 0 7
s 2
= 8 9
all 10
all 11
* 0 7
* 0 1
+ 14 0
= 13 15
all 16
all 17
* 1 0
= 14 19
all 20
all 21
v n2
+ 23 0
+ 24 1
+ 23 2
= 25 26
all 27
all 28
all 29
z
+ 1 31
= 32 1
all 33
* 1 31
= 35 31
all 36
bot
imp 37 38
imp 34 39
imp 40 38
imp 41 38
imp 30 42
imp 43 38
imp 44 38
imp 22 45
imp 46 38
imp 47 38
imp 18 48
imp 49 38
imp 50 38
imp 12 51
imp 52 38
imp 53 38
imp 6 54
imp 55 38
+ 23 1
v n3
= 57 58
imp 59 38
all 60
imp 61 38
= 2 23
imp 62 63
+ 58 1
= 65 23
imp 66 38
all 67
imp 68 38
= 1 31
imp 69 70
imp 71 38
imp 64 72
imp 73 38
imp 74 64
all 75
all 76
all 77
imp 74 71
all 79
all 80
all 81
imp 82 38
imp 78 83
imp 84 38
imp 85 38
imp 56 86
imp 87 38
= 1 23
imp 69 89
= 1 0
imp 62 91
imp 92 38
imp 90 93
imp 94 38
imp 95 90
all 96
all 97
all 98
imp 95 92
all 100
all 101
all 102
imp 103 38
imp 99 104
imp 105 38
imp 106 38
imp 88 107
imp 108 38
= 57 0
imp 110 38
all 111
imp 112 38
imp 63 38
all 114
imp 115 38
= 0 1
imp 116 117
imp 113 118
all 119
all 120
s 0
+ 122 1
= 123 23
imp 124 38
all 125
imp 126 38
imp 127 38
imp 128 113
all 129
all 130
s 122
+ 132 1
s 23
= 133 134
imp 135 38
all 136
imp 137 38
imp 127 138
all 139
all 140
imp 138 127
all 142
all 143
s 31
+ 145 1
= 146 122
imp 147 38
all 148
imp 149 38
all 150
+ 134 1
= 152 122
imp 153 38
all 154
imp 155 38
imp 113 156
all 157
all 158
imp 156 113
all 160
all 161
imp 117 38
= 152 0
imp 164 38
all 165
imp 166 38
imp 163 167
imp 113 168
all 169
all 170
s 58
+ 172 1
= 173 23
imp 174 38
all 175
imp 176 38
= 173 0
imp 178 38
all 179
imp 180 38
imp 167 181
imp 177 182
all 183
all 184
all 185
= 9 23
= 123 58
imp 188 38
all 189
imp 190 38
imp 187 191
all 192
all 193
all 194
+ 58 0
s 196
v n4
= 197 198
s 57
= 200 198
s 198
+ 202 1
= 203 58
imp 204 38
all 205
imp 206 38
imp 207 127
imp 201 208
imp 199 209
all 210
all 211
all 212
all 213
all 214
imp 215 38
imp 195 216
imp 217 38
imp 218 38
imp 186 219
imp 220 38
imp 221 38
imp 171 222
imp 223 38
imp 224 38
imp 162 225
imp 226 38
imp 227 38
imp 159 228
imp 229 38
imp 230 38
imp 151 231
imp 232 38
imp 233 38
imp 144 234
imp 235 38
imp 236 38
imp 141 237
imp 238 38
imp 239 38
imp 131 240
imp 241 38
imp 242 38
imp 121 243
imp 244 38
imp 245 38
imp 109 246
imp 247 38
* 145 0
s 249
= 146 250
imp 251 38
all 252
imp 253 38
* 1 250
+ 255 31
= 23 256
imp 257 38
all 258
imp 259 38
imp 260 38
imp 254 261
imp 262 38
= 173 31
imp 264 38
all 265
imp 266 38
* 172 198
s 268
= 152 269
imp 270 38
all 271
imp 272 38
v n5
* 1 269
+ 275 23
= 274 276
imp 277 38
all 278
imp 279 38
imp 280 38
imp 273 281
imp 282 38
s 172
* 284 198
s 285
= 123 286
imp 287 38
all 288
imp 289 38
* 1 286
+ 291 0
= 274 292
imp 293 38
all 294
imp 295 38
imp 296 38
imp 290 297
imp 298 38
= 1 122
imp 300 38
imp 301 116
imp 299 302
imp 283 303
imp 267 304
all 305
all 306
all 307
imp 308 38
imp 263 309
imp 310 38
imp 311 38
imp 263 312
imp 313 38
imp 314 38
all 315
imp 316 38
imp 317 38
all 318
imp 319 38
s 274
* 321 0
s 322
= 203 323
imp 324 38
all 325
imp 326 38
* 1 323
+ 328 198
= 23 329
imp 330 38
all 331
imp 332 38
imp 333 38
imp 327 334
imp 335 38
v n8
= 173 337
imp 338 38
all 339
imp 340 38
imp 341 304
all 342
all 343
all 344
imp 345 38
imp 336 346
imp 347 38
imp 348 38
imp 263 349
imp 350 38
imp 351 38
all 352
imp 353 38
imp 354 38
all 355
imp 356 38
s 321
* 358 0
s 359
= 173 360
imp 361 38
all 362
imp 363 38
* 1 360
+ 365 58
= 23 366
imp 367 38
all 368
imp 369 38
imp 370 38
imp 364 371
imp 372 38
s 337
= 173 374
imp 375 38
all 376
imp 377 38
imp 378 304
all 379
all 380
all 381
imp 382 38
imp 373 383
imp 384 38
imp 385 38
imp 263 386
imp 387 38
imp 388 38
all 389
imp 390 38
imp 391 38
all 392
imp 393 38
imp 302 394
imp 357 395
all 396
all 397
all 398
* 202 0
s 400
= 173 401
imp 402 38
all 403
imp 404 38
* 1 401
+ 406 58
= 23 407
imp 408 38
all 409
imp 410 38
imp 411 38
imp 405 412
imp 413 38
v n7
= 173 415
imp 416 38
all 417
imp 418 38
imp 419 304
all 420
all 421
all 422
imp 423 38
imp 414 424
imp 425 38
imp 426 38
imp 263 427
imp 428 38
imp 429 38
all 430
imp 431 38
imp 432 38
all 433
imp 434 38
imp 435 116
all 436
all 437
imp 438 38
imp 399 439
imp 440 38
imp 441 38
imp 320 442
imp 443 38
imp 444 38
imp 248 445
imp 446 38"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
imp 186 89
imp 223 204
all 224
all 225
imp 173 108
all 227
all 228
+ 51 1
= 230 6
imp 231 89
all 232
imp 233 89
all 234
= 230 17
imp 236 89
all 237
imp 238 89
= 230 5
imp 240 89
all 241
imp 242 89
= 230 69
imp 244 89
all 245
imp 246 89
imp 243 247
imp 239 248
all 249
all 250
* 112 1
= 252 17
imp 253 89
all 254
imp 255 89
= 252 69
imp 257 89
all 258
imp 259 89
imp 256 260
all 261
all 262
all 263
= 25 69
imp 265 89
all 266
imp 267 89
imp 243 268
all 269
all 270
= 8 112
imp 272 89
all 273
imp 274 89
= 59 17
imp 276 89
all 277
imp 278 89
imp 275 279
imp 243 280
all 281
imp 121 89
imp 282 283
imp 284 89
imp 285 89
imp 243 286
imp 287 89
imp 288 89
all 289
imp 290 89
all 291
all 292
s 112
= 7 294
imp 295 89
all 296
imp 297 89
* 294 1
+ 299 5
= 300 17
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
* 168 112
s 313
= 7 314
imp 315 89
all 316
imp 317 89
* 314 1
+ 319 5
= 320 127
imp 321 89
all 322
imp 323 89
imp 324 89
imp 318 325
imp 326 89
* 1 314
+ 328 5
= 127 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 318 334
imp 335 89
imp 327 336
all 337
all 338
all 339
all 340
imp 336 89
all 342
imp 343 89
all 344
all 345
all 346
imp 243 197
all 348
* 5 5
* 5 350
s 351
= 58 352
imp 353 89
all 354
imp 355 89
imp 243 356
all 357
* 112 17
* 359 59
* 148 70
= 360 361
all 362
all 363
all 364
all 365
= 230 127
imp 367 89
all 368
imp 369 89
= 8 127
imp 371 89
all 372
imp 373 89
v n5
= 59 375
imp 376 89
all 377
imp 378 89
imp 374 379
imp 243 380
all 381
= 25 112
imp 383 89
all 384
imp 385 89
* 168 375
s 387
* 388 5
* 294 375
s 390
* 391 1
s 392
= 389 393
imp 394 89
all 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 219 400
imp 386 401
imp 382 402
imp 370 403
all 404
all 405
all 406
all 407
s 70
* 5 409
+ 410 1
* 17 411
s 412
s 69
* 414 409
= 413 415
all 416
all 417
all 418
= 59 112
imp 420 89
all 421
imp 422 89
imp 204 423
imp 243 424
all 425
= 7 112
imp 427 89
all 428
imp 429 89
* 6 127
s 431
* 432 1
* 294 127
s 434
* 435 17
s 436
= 433 437
imp 438 89
all 439
imp 440 89
imp 430 441
all 442
imp 443 89
all 444
imp 445 89
imp 426 446
imp 239 447
all 448
all 449
s 299
+ 359 5
* 451 452
+ 17 453
* 1 452
+ 455 17
* 456 294
+ 457 5
= 454 458
all 459
all 460
all 461
all 462
= 169 435
imp 464 89
all 465
imp 466 89
* 1 435
+ 468 17
= 375 469
imp 470 89
all 471
imp 472 89
imp 473 89
imp 467 474
imp 475 89
* 435 1
= 477 5
imp 478 89
all 479
imp 480 89
+ 375 5
= 482 469
imp 483 89
all 484
imp 485 89
imp 486 89
imp 467 487
imp 488 89
imp 481 489
imp 476 490
all 491
all 492
all 493
all 494
all 495
= 230 112
imp 497 89
all 498
imp 499 89
= 59 127
imp 501 89
all 502
imp 503 89
imp 275 504
imp 243 505
all 506
= 5 469
imp 508 89
all 509
imp 510 89
imp 511 89
imp 467 512
imp 513 89
= 169 375
imp 515 89
all 516
imp 517 89
v n6
* 168 519
s 520
= 7 521
imp 522 89
all 523
imp 524 89
v n7
* 1 521
+ 527 5
= 526 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 525 533
imp 534 89
= 112 528
imp 536 89
all 537
imp 538 89
imp 539 89
imp 525 540
imp 541 89
imp 535 542
imp 518 543
all 544
all 545
imp 546 89
imp 514 547
imp 548 89
imp 549 89
all 550
imp 551 89
imp 275 552
imp 507 553
imp 500 554
all 555
all 556
all 557
all 558
imp 336 374
all 560
all 561
all 562
all 563
s 127
+ 565 1
s 375
= 566 567
imp 568 89
all 569
imp 570 89
* 565 5
+ 572 112
= 573 375
* 565 1
+ 575 17
= 576 375
imp 577 204
imp 574 578
imp 571 579
all 580
all 581
all 582
all 583
all 584
all 585
= 169 294
imp 587 89
all 588
imp 589 89
+ 299 17
= 591 127
imp 592 89
all 593
imp 594 89
imp 595 89
imp 590 596
imp 597 89
= 300 127
imp 599 89
all 600
imp 601 89
imp 602 89
imp 298 603
imp 604 89
imp 605 104
imp 598 606
all 607
all 608
all 609
all 610
imp 336 327
all 612
all 613
all 614
all 615
= 7 435
imp 617 89
all 618
imp 619 89
+ 468 5
= 375 621
imp 622 89
all 623
imp 624 89
imp 625 89
imp 620 626
imp 627 89
imp 628 104
imp 476 629
all 630
all 631
all 632
all 633
all 634
= 128 5
imp 636 89
all 637
imp 638 89
* 168 127
s 640
= 7 641
imp 642 89
all 643
imp 644 89
* 1 641
+ 646 5
= 112 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 645 652
imp 653 89
imp 535 654
imp 518 655
all 656
all 657
imp 658 89
all 659
imp 660 89
imp 639 661
imp 282 662
imp 243 663
all 664
all 665
all 666
all 667
+ 294 1
s 572
= 669 670
imp 671 89
all 672
imp 673 89
* 1 670
+ 675 112
= 17 676
imp 677 89
all 678
imp 679 89
imp 680 89
imp 674 681
imp 682 89
= 169 519
imp 684 89
all 685
imp 686 89
* 168 526
s 688
= 7 689
imp 690 89
all 691
imp 692 89
v n8
* 1 689
+ 695 5
= 694 696
imp 697 89
all 698
imp 699 89
imp 700 89
imp 693 701
imp 702 89
imp 703 336
imp 687 704
all 705
all 706
imp 707 89
imp 683 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 713 89
all 714
imp 715 89
all 716
all 717
all 718
all 719
* 168 694
s 721
= 7 722
imp 723 89
all 724
imp 725 89
v n9
* 1 722
+ 728 5
= 727 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 726 734
imp 735 89
imp 736 535
imp 518 737
all 738
all 739
= 169 112
imp 741 89
all 742
imp 743 89
= 375 647
imp 745 89
all 746
imp 747 89
imp 748 89
imp 645 749
imp 750 89
imp 751 535
imp 744 752
imp 740 753
all 754
all 755
all 756
all 757
all 758
all 759
all 760
imp 219 89
imp 762 108
all 763
all 764
s 6
+ 766 1
= 767 168
imp 768 89
all 769
imp 770 89
imp 219 771
all 772
all 773
imp 771 219
all 775
all 776
= 669 17
imp 778 89
all 779
imp 780 89
= 669 5
imp 782 89
all 783
imp 784 89
imp 186 785
imp 781 786
all 787
all 788
all 789
= 9 17
imp 791 430
all 792
all 793
all 794
s 135
= 796 127
s 25
= 798 127
= 566 112
imp 800 89
all 801
imp 802 89
imp 803 219
imp 799 804
imp 797 805
all 806
all 807
all 808
all 809
all 810
* 51 5
s 812
= 230 813
imp 814 89
all 815
imp 816 89
* 1 813
+ 818 0
= 17 819
imp 820 89
all 821
imp 822 89
imp 823 89
imp 817 824
imp 825 89
= 669 0
imp 827 89
all 828
imp 829 89
s 294
* 831 127
s 832
= 7 833
imp 834 89
all 835
imp 836 89
* 1 833
+ 838 5
= 375 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 837 844
imp 845 89
= 1 6
imp 847 89
imp 848 204
imp 846 849
imp 476 850
imp 830 851
all 852
all 853
all 854
imp 855 89
imp 826 856
imp 857 89
imp 858 89
imp 826 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
* 567 5
s 868
= 566 869
imp 870 89
all 871
imp 872 89
* 1 869
+ 874 127
= 17 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 873 880
imp 881 89
= 669 694
imp 883 89
all 884
imp 885 89
imp 886 851
all 887
all 888
all 889
imp 890 89
imp 882 891
imp 892 89
imp 893 89
imp 826 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 899 89
all 900
imp 901 89
s 567
* 903 5
s 904
= 669 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 112
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
s 694
= 669 919
imp 920 89
all 921
imp 922 89
imp 923 851
all 924
all 925
all 926
imp 927 89
imp 918 928
imp 929 89
imp 930 89
imp 826 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 849 939
imp 902 940
all 941
all 942
all 943
* 51 17
s 945
= 230 946
imp 947 89
all 948
imp 949 89
* 1 946
+ 951 0
= 112 952
imp 953 89
all 954
imp 955 89
imp 956 89
imp 950 957
imp 958 89
= 669 127
imp 960 89
all 961
imp 962 89
= 169 391
imp 964 89
all 965
imp 966 89
* 1 391
+ 968 17
= 519 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 967 974
imp 975 89
* 831 375
s 977
= 7 978
imp 979 89
all 980
imp 981 89
* 1 978
+ 983 5
= 519 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 982 989
imp 990 89
imp 991 849
imp 976 992
imp 963 993
all 994
all 995
all 996
imp 751 204
imp 386 998
all 999
all 1000
imp 997 1001
imp 959 1002
all 1003
all 1004
all 1005
= 669 526
imp 1007 89
all 1008
imp 1009 89
imp 1010 851
all 1011
all 1012
all 1013
imp 1014 89
imp 683 1015
imp 1016 89
imp 1017 89
imp 826 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 204
all 1027
all 1028
imp 1029 89
imp 944 1030
imp 1031 89
imp 1032 89
imp 867 1033
imp 1034 89
+ 5 193
= 1036 9
all 1037
all 1038
* 5 193
+ 59 5
= 1040 1041
all 1042
all 1043
+ 1 0
= 1045 1
all 1046
* 1 0
= 1048 0
all 1049
imp 1050 89
imp 1047 1051
imp 1052 89
imp 1053 89
imp 24 1054
imp 1055 89
imp 1056 89
imp 67 1057
imp 1058 89
imp 1059 89
imp 1044 1060
imp 1061 89
imp 1062 89
imp 1039 1063
imp 1064 89
imp 1065 89
imp 16 1066
imp 1067 89
imp 386 201
imp 117 191
imp 1070 89
imp 1069 1071
imp 1072 89
imp 1073 1069
all 1074
all 1075
all 1076
imp 1073 1070
all 1078
all 1079
all 1080
imp 1081 89
imp 1077 1082
imp 1083 89
imp 1084 89
imp 1068 1085
imp 1086 89
= 1 17
imp 117 1088
= 1 5
imp 386 1090
imp 1091 89
imp 1089 1092
imp 1093 89
imp 1094 1089
all 1095
all 1096
all 1097
imp 1094 1091
all 1099
all 1100
all 1101
imp 1102 89
imp 1098 1103
imp 1104 89
imp 1105 89
imp 1087 1106
imp 1107 89
imp 811 89
imp 795 1109
imp 1110 89
imp 1111 89
imp 790 1112
imp 1113 89
imp 1114 89
imp 211 1115
imp 1116 89
imp 1117 89
imp 229 1118
imp 1119 89
imp 1120 89
imp 176 1121
imp 1122 89
imp 1123 89
imp 235 1124
imp 1125 89
imp 1126 89
imp 777 1127
imp 1128 89
imp 1129 89
imp 774 1130
imp 1131 89
imp 1132 89
imp 765 1133
imp 1134 89
imp 1135 89
imp 215 1136
imp 1137 89
imp 1138 89
imp 1108 1139
imp 1140 89
hyp
= 25 42
spec 15 5 1142
spec 1143 1 1144
gen 1145
gen 1146
mp 16 1142 1147
+ 17 6
= 1149 1
+ 51 13
s 18
= 1 1152
= 1152 1
+ 13 51
+ 5 17
+ 1156 51
= 1157 1
+ 51 5
+ 1 1159
+ 5 230
+ 51 8
= 1161 1162
spec 34 1 1142
spec 33 51 1164
spec 1163 5 1165
+ 5 51
+ 1 1167
+ 17 51
+ 5 1169
= 1170 8
spec 1143 51 1144
refl 1168
law 1173
subst 1171 1167 1159 1172 1174
+ 1156 1
= 1176 31
spec 23 1 1142
spec 22 5 1178
spec 1177 51 1179
subst 1158 1168 1160 1175 1180
subst 1158 1160 1151 1166 1181
s 13
= 1 1157
+ 13 0
s 1185
+ 1156 0
s 1187
= 1188 193
add0 13
law 1190
refl 1186
law 1192
subst 1189 1185 13 1191 1193
addS 13 0
law 1195
subst 1158 1186 1183 1194 1196
refl 1155
law 1198
subst 1184 1155 1183 1197 1199
= 1152 193
refl 9
law 1202
subst 1201 8 13 1145 1203
subst 1154 1183 1155 1200 1204
subst 1154 1155 1151 1182 1205
subst 1153 9 1151 1206 1203
+ 17 1159
= 1208 1
+ 51 18
= 1210 230
refl 1162
law 1212
subst 1211 8 13 1145 1213
+ 17 230
+ 51 25
= 1215 1216
+ 112 8
+ 5 113
= 1218 1219
all 1220
spec 34 5 1142
spec 1221 51 1222
spec 1217 1 1223
subst 1209 1162 1151 1214 1224
= 1149 25
= 6 1
+ 1 51
spec 15 1 1142
spec 14 51 1229
= 1 1167
= 1167 1
s 1045
+ 5 0
s 1234
= 1235 193
add0 1
law 1237
refl 1233
law 1239
subst 1236 1045 1 1238 1240
addS 1 0
law 1242
subst 1232 1233 193 1241 1243
refl 1228
law 1245
subst 1231 1228 193 1244 1246
subst 1227 1228 230 1230 1247
refl 1036
law 1249
subst 1226 193 230 1248 1250
subst 1150 1161 1151 1225 1251
subst 1150 1151 9 1207 1252
gen 1253
gen 1254
mp 1039 1142 1255
* 17 6
= 1257 1
+ 64 5
+ 69 17
= 1 1260
= 1260 42
* 1 17
= 70 1263
spec 66 5 1142
spec 1264 1 1265
refl 1041
law 1267
subst 1262 59 64 1266 1268
subst 1261 1041 1259 1269 1268
* 5 230
* 17 1159
= 1272 1
+ 5 64
spec 1143 64 1144
* 5 51
+ 1276 59
* 17 51
+ 1278 69
= 1279 1
+ 5 59
+ 17 69
= 1282 25
refl 1281
law 1284
subst 1283 59 64 1266 1285
+ 1 69
= 1279 1287
spec 53 5 1142
refl 1277
law 1290
subst 1288 1276 5 1289 1291
subst 1280 1281 1274 1286 1292
* 17 230
+ 1278 70
= 1294 1295
* 112 8
+ 148 252
= 1297 1298
all 1299
spec 74 5 1142
spec 1300 51 1301
spec 1296 1 1302
subst 1273 1277 1274 1293 1303
subst 1273 1274 1259 1275 1304
= 1257 70
refl 1040
law 1307
subst 1306 193 230 1248 1308
subst 1258 1271 1259 1305 1309
subst 1258 1259 1041 1270 1310
gen 1311
gen 1312
mp 1044 1142 1313
gen 1266
gen 1315
mp 67 1142 1316
+ 112 17
+ 1318 5
= 1319 1
+ 1 1156
+ 112 18
= 1 1322
= 1322 1
+ 17 13
+ 112 1156
= 1326 1
+ 1 18
+ 5 1318
= 1329 8
+ 1 112
= 113 1331
spec 15 17 1142
spec 1332 5 1333
refl 1328
law 1335
subst 1330 18 1156 1334 1336
+ 127 8
+ 5 128
= 1338 1339
all 1340
spec 34 17 1142
spec 1341 1 1342
spec 1220 5 1343
subst 1327 1328 1321 1337 1344
= 1322 113
refl 20
law 1347
subst 1346 8 13 1145 1348
subst 1324 1325 1321 1345 1349
subst 1323 20 1321 1350 1348
+ 17 112
+ 1352 5
= 1353 1
+ 5 42
spec 1221 1 1222
spec 32 17 1356
+ 17 135
= 1358 25
spec 1332 1 1333
refl 31
law 1361
subst 1359 25 42 1360 1362
+ 1352 1
+ 17 113
= 1364 1365
= 159 1218
all 1367
spec 23 5 1142
spec 1368 17 1369
spec 1366 1 1370
subst 1354 31 1355 1363 1371
subst 1354 1355 1321 1357 1372
= 1319 13
refl 19
law 1375
subst 1374 18 1156 1334 1376
subst 1320 1176 1321 1373 1377
subst 1320 1321 20 1351 1378
gen 1379
gen 1380
gen 1381
mp 24 1142 1382
gen 1238
mp 1047 1142 1384
mul0 1
law 1386
gen 1387
mp 1050 1385 1388
intro 1389
mp 1053 1383 1390
intro 1391
mp 1056 1317 1392
intro 1393
mp 1059 1314 1394
intro 1395
mp 1062 1256 1396
intro 1397
mp 1065 1148 1398
intro 1399
mp 1068 1142 1400
mp 1069 1142 1142
intro 1402
intro 1403
mp 1072 1142 1404
intro 1405
dne 1406
mp 386 1407 1142
intro 1408
intro 1409
gen 1410
gen 1411
gen 1412
mp 1077 1142 1413
mp 1070 1142 1142
intro 1415
intro 1416
mp 1072 1142 1417
intro 1418
dne 1419
mp 117 1420 1142
intro 1421
intro 1422
gen 1423
gen 1424
gen 1425
mp 1081 1414 1426
intro 1427
mp 1084 1401 1428
intro 1429
mp 1087 1142 1430
mp 1089 1142 1142
intro 1432
intro 1433
mp 1093 1142 1434
intro 1435
dne 1436
mp 117 1437 1142
intro 1438
intro 1439
gen 1440
gen 1441
gen 1442
mp 1098 1142 1443
mp 1091 1142 1142
intro 1445
intro 1446
mp 1093 1142 1447
intro 1448
dne 1449
mp 386 1450 1142
intro 1451
intro 1452
gen 1453
gen 1454
gen 1455
mp 1102 1444 1456
intro 1457
mp 1105 1431 1458
intro 1459
mp 1108 1142 1460
mp 215 1142 1142
mp 765 1142 1142
mp 774 1142 1142
mp 777 1142 1142
mp 235 1142 1142
mp 176 1142 1142
mp 229 1142 1142
mp 211 1142 1142
mp 790 1142 1142
mp 795 1142 1142
mp 811 1471 1142
intro 1472
mp 1111 1470 1473
intro 1474
mp 1114 1469 1475
intro 1476
mp 1117 1468 1477
intro 1478
mp 1120 1467 1479
intro 1480
mp 1123 1466 1481
intro 1482
mp 1126 1465 1483
intro 1484
mp 1129 1464 1485
intro 1486
mp 1132 1463 1487
intro 1488
mp 1135 1462 1489
intro 1490
mp 1138 1461 1491
intro 1492
mp 1141 1142 1493
mp 867 1142 1142
mp 944 1142 1142
mp 1029 1496 1142
intro 1497
mp 1032 1495 1498
intro 1499
mp 1035 1494 1500
intro 1501
intro 1502
= 113 127
imp 1504 89
all 1505
imp 1506 89
= 128 127
imp 1508 89
all 1509
imp 1510 89
+ 375 1
= 1512 375
imp 1513 89
all 1514
imp 1515 89
* 567 17
s 1517
= 7 1518
imp 1519 89
all 1520
imp 1521 89
* 1 1518
+ 1523 5
= 112 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
imp 1522 1529
imp 1530 89
= 8 375
imp 1532 89
all 1533
imp 1534 89
imp 1531 1535
imp 1516 1536
= 25 519
imp 1538 89
all 1539
imp 1540 89
imp 336 204
imp 1541 1542
all 1543
= 127 952
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 950 1549
imp 1550 89
= 526 969
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 967 1556
imp 1557 89
= 526 984
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 982 1563
imp 1564 89
imp 1565 849
imp 1558 1566
imp 963 1567
all 1568
all 1569
all 1570
= 519 647
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 645 1576
imp 1577 89
imp 1578 204
imp 386 1579
all 1580
all 1581
imp 1571 1582
imp 1551 1583
all 1584
spec 1005 5 1142
spec 1585 1 1586
spec 1003 112 1587
mp 826 1588 1142
mp 1014 1589 1142
spec 1544 112 1590
spec 1537 17 1591
spec 92 112 1142
mp 1511 1592 1593
mp 683 1594 1142
intro 1595
mp 1014 1142 1142
intro 1597
intro 1598
mp 1016 1142 1599
intro 1600
dne 1601
mp 1014 1596 1602
intro 1603
mp 683 1142 1142
intro 1605
intro 1606
mp 1016 1142 1607
intro 1608
dne 1609
mp 683 1604 1610
intro 1611
mp 1017 1142 1142
intro 1613
intro 1614
mp 1019 1142 1615
intro 1616
dne 1617
mp 1017 1612 1618
intro 1619
mp 826 1142 1142
intro 1621
intro 1622
mp 1019 1142 1623
intro 1624
dne 1625
mp 826 1620 1626
intro 1627
mp 1020 1628 1142
mp 1507 1142 1629
intro 1630
gen 1631
mp 1022 1142 1632
intro 1633
dne 1634
mp 386 1142 1635
intro 1636
gen 1637
mp 1025 1142 1638
intro 1639
dne 1640
intro 1641
gen 1642
gen 1643
mp 1029 1503 1644
intro 1645
s 168
* 1647 127
s 1648
= 7 1649
imp 1650 89
all 1651
imp 1652 89
* 1 1649
+ 1654 5
= 375 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1653 1660
imp 1661 89
= 8 168
imp 1663 89
all 1664
imp 1665 89
imp 1662 1666
imp 744 1667
all 1668
imp 1000 1669
all 1670
= 2 17
imp 1672 89
all 1673
imp 1674 89
* 51 112
s 1676
= 7 1677
imp 1678 89
all 1679
imp 1680 89
* 1 1677
+ 1682 5
= 127 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1681 1688
imp 1689 89
= 8 0
imp 1691 89
all 1692
imp 1693 89
imp 1690 1694
imp 1675 1695
all 1696
ind 1000
spec 110 1 1142
spec 109 0 1699
= 230 1677
imp 1701 89
all 1702
imp 1703 89
+ 1682 0
= 127 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1704 1710
imp 1711 89
* 51 127
s 1713
= 169 1714
imp 1715 89
all 1716
imp 1717 89
* 1 1714
+ 1719 17
= 375 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1718 1725
imp 1726 89
= 7 1714
imp 1728 89
all 1729
imp 1730 89
+ 1719 5
= 375 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1731 1737
imp 1738 89
imp 1739 104
imp 1727 1740
* 51 375
s 1742
= 169 1743
imp 1744 89
all 1745
imp 1746 89
* 1 1743
+ 1748 17
= 519 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1747 1754
imp 1755 89
= 7 1743
imp 1757 89
all 1758
imp 1759 89
+ 1748 5
= 519 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
imp 1760 1766
imp 1767 89
imp 1768 104
imp 1756 1769
all 1770
* 294 519
s 1772
= 169 1773
imp 1774 89
all 1775
imp 1776 89
* 1 1773
+ 1778 17
= 526 1779
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
imp 1777 1784
imp 1785 89
= 7 1773
imp 1787 89
all 1788
imp 1789 89
+ 1778 5
= 526 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1790 1796
imp 1797 89
imp 1798 104
imp 1786 1799
all 1800
all 1801
= 694 469
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 467 1807
imp 1808 89
= 694 621
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 620 1814
imp 1815 89
imp 1816 104
imp 1809 1817
all 1818
all 1819
all 1820
spec 634 112 1142
spec 1821 17 1822
spec 1802 0 1823
spec 1771 1 1824
spec 1741 0 1825
mp 1690 1826 1142
mp 1712 1827 1142
mp 191 1700 1828
intro 1829
intro 1830
gen 1831
mp 1697 1698 1832
= 7 391
imp 1834 89
all 1835
imp 1836 89
+ 968 5
= 519 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1837 1843
imp 1844 89
imp 1845 89
all 1846
imp 535 89
all 1848
imp 1849 89
= 694 329
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 318 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
all 1860
spec 346 127 1142
spec 1861 112 1862
spec 1850 5 1863
= 25 294
imp 1865 89
all 1866
imp 1867 89
imp 195 108
= 8 294
imp 1870 89
all 1871
imp 1872 89
= 128 17
imp 1874 89
all 1875
imp 1876 89
imp 108 639
imp 1877 1878
all 1879
spec 125 5 1142
spec 1880 1 1881
spec 123 168 1882
mp 195 1142 1142
mp 108 1883 1884
= 113 294
imp 1886 89
all 1887
imp 1888 89
= 25 127
imp 1890 89
all 1891
imp 1892 89
imp 639 108
imp 1893 1894
spec 125 1 1142
spec 124 17 1896
spec 1895 168 1897
mp 275 1898 1142
spec 102 17 1142
mp 1889 1899 1900
mp 1873 1885 1901
mp 1868 1142 1902
intro 1903
= 8 565
imp 1905 89
all 1906
imp 1907 89
refl 5
law 1909
subst 1088 5 193 1142 1910
spec 175 1 1142
spec 174 17 1912
mp 275 1913 1142
subst 1908 193 5 1911 1914
mp 1868 1142 1915
intro 1916
mp 195 1904 1917
intro 1918
dne 1919
intro 1920
= 169 978
imp 1922 89
all 1923
imp 1924 89
+ 983 17
= 519 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1925 1931
imp 1932 89
= 566 375
imp 1934 89
all 1935
imp 1936 89
* 565 519
s 1938
= 169 1939
imp 1940 89
all 1941
imp 1942 89
* 1 1939
+ 1944 17
= 526 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1943 1950
imp 1951 89
s 565
* 1953 519
s 1954
= 7 1955
imp 1956 89
all 1957
imp 1958 89
* 1 1955
+ 1960 5
= 526 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1959 1966
imp 1967 89
imp 1968 849
imp 1952 1969
imp 1937 1970
+ 567 1
= 1972 519
imp 1973 89
all 1974
imp 1975 89
* 567 526
s 1977
= 169 1978
imp 1979 89
all 1980
imp 1981 89
* 1 1978
+ 1983 17
= 694 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1982 1989
imp 1990 89
* 903 526
s 1992
= 7 1993
imp 1994 89
all 1995
imp 1996 89
* 1 1993
+ 1998 5
= 694 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 1997 2004
imp 2005 89
imp 2006 849
imp 1991 2007
imp 1976 2008
all 2009
* 294 694
s 2011
= 169 2012
imp 2013 89
all 2014
imp 2015 89
* 1 2012
+ 2017 17
= 727 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
imp 2016 2023
imp 2024 89
* 831 694
s 2026
= 7 2027
imp 2028 89
all 2029
imp 2030 89
* 1 2027
+ 2032 5
= 727 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2031 2038
imp 2039 89
imp 2040 849
imp 2025 2041
imp 1010 2042
all 2043
all 2044
spec 2045 17 1142
spec 2010 1 2046
spec 1971 5 2047
mp 963 2048 1142
mp 1845 2049 1142
mp 1933 2050 1142
mp 1869 1921 2051
intro 2052
= 128 375
imp 2054 89
all 2055
imp 2056 89
= 7 1939
imp 2058 89
all 2059
imp 2060 89
+ 1944 5
= 526 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2061 2067
imp 2068 89
imp 2069 374
imp 2057 2070
spec 2071 1 1142
= 128 565
imp 2073 89
all 2074
imp 2075 89
= 566 5
imp 2077 89
all 2078
imp 2079 89
imp 2080 639
imp 2076 2081
= 1512 17
imp 2083 89
all 2084
imp 2085 89
= 1512 5
imp 2087 89
all 2088
imp 2089 89
imp 108 2090
imp 2086 2091
all 2092
spec 125 17 1142
spec 2093 168 2094
spec 2082 112 2095
mp 1889 2096 1900
mp 963 2097 1142
mp 1507 2072 2098
mp 1845 2099 1142
mp 275 2053 2100
mp 1868 1142 2101
intro 2102
gen 2103
mp 1847 1864 2104
intro 2105
dne 2106
intro 2107
intro 2108
gen 2109
intro 2110
gen 2111
mp 1671 1833 2112
intro 2113
intro 2114
gen 2115
gen 2116
gen 2117
mp 1006 1646 2118
intro 2119
s 519
s 2121
* 2122 5
s 2123
= 566 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 127
= 17 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
s 727
= 669 2138
imp 2139 89
all 2140
imp 2141 89
imp 2142 851
all 2143
all 2144
all 2145
imp 2146 89
imp 2137 2147
imp 2148 89
imp 2149 89
imp 826 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
s 526
s 2159
* 2160 5
s 2161
= 1972 2162
imp 2163 89
all 2164
imp 2165 89
* 1 2162
+ 2167 375
= 17 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2166 2173
imp 2174 89
v n10
s 2176
= 669 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 851
all 2182
all 2183
all 2184
imp 2185 89
imp 2175 2186
imp 2187 89
imp 2188 89
imp 826 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
= 169 2138
imp 2198 89
all 2199
imp 2200 89
= 7 388
imp 2202 89
all 2203
imp 2204 89
* 1 388
+ 2206 5
= 519 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2205 2212
imp 2213 89
imp 2214 336
imp 2201 2215
all 2216
all 2217
imp 2218 89
imp 2175 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
s 919
* 2227 5
s 2228
= 669 2229
imp 2230 89
all 2231
imp 2232 89
* 1 2229
+ 2234 112
= 17 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2233 2240
imp 2241 89
= 169 2177
imp 2243 89
all 2244
imp 2245 89
imp 535 336
imp 2246 2247
all 2248
all 2249
imp 2250 89
imp 2242 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
= 727 696
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 693 2264
imp 2265 89
imp 2266 336
imp 687 2267
all 2268
all 2269
imp 2270 89
imp 683 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
all 2279
all 2280
spec 719 5 1142
spec 2281 1 2282
spec 717 565 2283
spec 2259 17 2284
+ 2121 1
= 2286 2229
imp 2287 89
all 2288
imp 2289 89
+ 2234 519
= 17 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2290 2296
imp 2297 89
v n11
s 2299
= 669 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 851
all 2305
all 2306
all 2307
imp 2308 89
imp 2298 2309
imp 2310 89
imp 2311 89
imp 826 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
+ 2159 1
s 2138
* 2322 5
s 2323
= 2321 2324
imp 2325 89
all 2326
imp 2327 89
* 1 2324
+ 2329 526
= 17 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2328 2335
imp 2336 89
v n12
s 2338
= 669 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 851
all 2344
all 2345
all 2346
imp 2347 89
imp 2337 2348
imp 2349 89
imp 2350 89
imp 826 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
= 112 819
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 817 2364
imp 2365 89
= 112 2291
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2290 2371
imp 2372 89
= 519 469
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 467 2378
imp 2379 89
= 519 839
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 837 2385
imp 2386 89
imp 2387 849
imp 2380 2388
imp 2304 2389
all 2390
all 2391
all 2392
imp 2393 89
imp 2373 2394
imp 2395 89
imp 2396 89
imp 2366 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
spec 2357 5 1142
spec 2400 1 1142
= 230 2159
imp 2405 89
all 2406
imp 2407 89
= 230 919
imp 2409 89
all 2410
imp 2411 89
= 7 946
imp 2413 89
all 2414
imp 2415 89
+ 951 5
= 112 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 2416 2422
imp 2423 89
imp 1739 2424
imp 2412 2425
spec 2217 0 1142
spec 2426 0 2427
spec 234 519 1142
mp 2408 2428 2429
mp 1712 2430 1142
mp 826 1142 2431
mp 2175 1142 1142
= 17 727
imp 2434 89
= 669 2176
imp 2436 89
all 2437
imp 2438 89
* 831 519
s 2440
= 7 2441
imp 2442 89
all 2443
imp 2444 89
* 1 2441
+ 2446 5
= 526 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2445 2452
imp 2453 89
= 566 2299
imp 2455 89
all 2456
imp 2457 89
* 565 526
s 2459
= 669 2460
imp 2461 89
all 2462
imp 2463 89
* 1 2460
+ 2465 112
= 694 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2464 2471
imp 2472 89
* 1953 526
s 2474
= 7 2475
imp 2476 89
all 2477
imp 2478 89
* 1 2475
+ 2480 5
= 694 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2479 2486
imp 2487 89
= 1 168
imp 2489 89
imp 2490 275
imp 2488 2491
imp 2473 2492
imp 2458 2493
= 1972 2338
imp 2495 89
all 2496
imp 2497 89
* 567 694
s 2499
= 169 2500
imp 2501 89
all 2502
imp 2503 89
* 1 2500
+ 2505 17
= 727 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2504 2511
imp 2512 89
* 903 694
s 2514
= 7 2515
imp 2516 89
all 2517
imp 2518 89
* 1 2515
+ 2520 5
= 727 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 2519 2526
imp 2527 89
imp 2528 849
imp 2513 2529
imp 2498 2530
all 2531
v n13
= 669 2533
imp 2534 89
all 2535
imp 2536 89
* 294 727
s 2538
= 169 2539
imp 2540 89
all 2541
imp 2542 89
* 1 2539
+ 2544 17
= 2176 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2543 2550
imp 2551 89
* 831 727
s 2553
= 7 2554
imp 2555 89
all 2556
imp 2557 89
* 1 2554
+ 2559 5
= 2176 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2558 2565
imp 2566 89
imp 2567 849
imp 2552 2568
imp 2537 2569
all 2570
all 2571
spec 2572 17 1142
spec 2532 5 2573
spec 2494 1 2574
mp 2439 2575 1142
= 169 2339
imp 2577 89
all 2578
imp 2579 89
imp 2580 737
all 2581
all 2582
s 2533
= 169 2584
imp 2585 89
all 2586
imp 2587 89
* 168 727
s 2589
= 7 2590
imp 2591 89
all 2592
imp 2593 89
* 1 2590
+ 2595 5
= 2176 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2594 2601
imp 2602 89
imp 2603 703
imp 2588 2604
all 2605
all 2606
= 566 2300
imp 2608 89
all 2609
imp 2610 89
* 565 375
s 2612
= 7 2613
imp 2614 89
all 2615
imp 2616 89
* 1 2613
+ 2618 5
= 519 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2617 2624
imp 2625 89
= 7 2460
imp 2627 89
all 2628
imp 2629 89
+ 2465 5
= 694 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2630 2636
imp 2637 89
imp 2626 2638
imp 2611 2639
imp 2607 2640
v n14
s 2642
= 169 2643
imp 2644 89
all 2645
imp 2646 89
* 168 2176
s 2648
= 7 2649
imp 2650 89
all 2651
imp 2652 89
* 1 2649
+ 2654 5
= 2299 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2653 2660
imp 2661 89
imp 2662 736
imp 2647 2663
all 2664
all 2665
imp 535 736
imp 2580 2667
imp 2666 2668
all 2669
* 168 2299
s 2671
= 7 2672
imp 2673 89
all 2674
imp 2675 89
* 1 2672
+ 2677 5
= 2338 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2676 2683
imp 2684 89
imp 2685 2603
imp 518 2686
all 2687
all 2688
imp 703 2603
imp 744 2690
imp 2689 2691
all 2692
all 2693
* 168 2338
s 2695
= 7 2696
imp 2697 89
all 2698
imp 2699 89
* 1 2696
+ 2701 5
= 2533 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2700 2707
imp 2708 89
= 2299 528
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 525 2714
imp 2715 89
imp 2709 2716
imp 518 2717
all 2718
all 2719
= 727 647
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 645 2725
imp 2726 89
imp 2727 2662
imp 744 2728
imp 2720 2729
all 2730
all 2731
all 2732
* 168 2533
s 2734
= 7 2735
imp 2736 89
all 2737
imp 2738 89
* 1 2735
+ 2740 5
= 2642 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2739 2746
imp 2747 89
imp 2748 535
imp 518 2749
all 2750
all 2751
imp 751 2685
imp 744 2753
imp 2752 2754
all 2755
all 2756
all 2757
all 2758
v n15
= 2760 729
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 726 2765
imp 2766 89
imp 2767 535
imp 518 2768
all 2769
all 2770
= 2533 528
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 525 2776
imp 2777 89
imp 751 2778
imp 744 2779
imp 2771 2780
all 2781
all 2782
all 2783
all 2784
all 2785
spec 760 519 1142
spec 2786 375 2787
spec 2759 127 2788
spec 2733 112 2789
spec 2694 2138 2790
spec 2670 17 2791
spec 2641 5 2792
mp 2583 2793 1142
+ 2176 1
= 2795 2177
imp 2796 89
all 2797
imp 2798 89
+ 2299 1
= 2800 5
imp 2801 89
all 2802
imp 2803 89
imp 2804 2080
imp 2458 2805
= 1972 17
imp 2807 89
all 2808
imp 2809 89
= 1972 5
imp 2811 89
all 2812
imp 2813 89
imp 108 2814
imp 2810 2815
all 2816
spec 125 168 1142
spec 2817 727 2818
spec 2806 2138 2819
mp 2439 2820 1142
spec 102 727 1142
mp 2799 2821 2822
mp 2181 2794 2823
mp 476 2824 1142
mp 1786 2576 2825
+ 831 1
= 2827 2177
imp 2828 89
all 2829
imp 2830 89
+ 1953 1
= 2832 2300
imp 2833 89
all 2834
imp 2835 89
* 1953 375
s 2837
= 7 2838
imp 2839 89
all 2840
imp 2841 89
* 1 2838
+ 2843 5
= 519 2844
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 2842 2849
imp 2850 89
imp 2851 2488
imp 2836 2852
imp 2607 2853
spec 2670 168 2791
spec 2854 1 2855
mp 2583 2856 1142
= 2832 6
imp 2858 89
all 2859
imp 2860 89
imp 2080 2861
spec 175 168 1142
spec 2862 727 2863
mp 2439 2864 1142
mp 2831 2857 2865
mp 846 2866 1142
mp 2454 2826 2867
intro 2868
= 113 2176
imp 2870 89
all 2871
imp 2872 89
= 112 1
imp 2874 89
imp 2875 2080
imp 639 2876
spec 210 17 1142
spec 2877 727 2878
= 566 6
imp 2880 89
all 2881
imp 2882 89
imp 2883 639
spec 228 17 1142
spec 2884 727 2885
mp 2181 2886 1142
mp 2873 2879 2887
mp 2435 2888 1142
mp 2439 2869 2889
mp 849 1142 2890
intro 2891
+ 2138 1
* 2177 127
s 2894
= 2893 2895
imp 2896 89
all 2897
imp 2898 89
* 1 2895
+ 2900 727
= 375 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2899 2906
imp 2907 89
= 169 2895
imp 2909 89
all 2910
imp 2911 89
+ 2900 17
= 375 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2912 2918
imp 2919 89
* 2300 375
s 2921
= 669 2922
imp 2923 89
all 2924
imp 2925 89
* 1 2922
+ 2927 112
= 519 2928
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
imp 2926 2933
imp 2934 89
= 7 2922
imp 2936 89
all 2937
imp 2938 89
+ 2927 5
= 519 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2939 2945
imp 2946 89
= 17 1
imp 2947 2948
imp 2935 2949
* 2339 519
s 2951
= 169 2952
imp 2953 89
all 2954
imp 2955 89
* 1 2952
+ 2957 17
= 526 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2956 2963
imp 2964 89
= 7 2952
imp 2966 89
all 2967
imp 2968 89
+ 2957 5
= 526 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2969 2975
imp 2976 89
imp 2977 104
imp 2965 2978
all 2979
* 294 526
s 2981
= 169 2982
imp 2983 89
all 2984
imp 2985 89
* 1 2982
+ 2987 17
= 694 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2986 2993
imp 2994 89
= 7 2982
imp 2996 89
all 2997
imp 2998 89
+ 2987 5
= 694 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2999 3005
imp 3006 89
imp 3007 104
imp 2995 3008
all 3009
all 3010
= 727 469
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 467 3016
imp 3017 89
= 727 621
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 620 3023
imp 3024 89
imp 3025 104
imp 3018 3026
all 3027
all 3028
all 3029
spec 634 127 1142
spec 3030 112 3031
spec 3011 727 3032
spec 2980 5 3033
spec 2950 694 3034
* 6 375
s 3036
= 669 3037
imp 3038 89
all 3039
imp 3040 89
* 1 3037
+ 3042 112
= 519 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3041 3048
imp 3049 89
subst 3050 17 727 1142 1142
mp 2920 3035 3051
* 2177 519
s 3053
= 2893 3054
imp 3055 89
all 3056
imp 3057 89
* 1 3054
+ 3059 727
= 526 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3058 3065
imp 3066 89
+ 2177 1
= 3068 2177
imp 3069 89
all 3070
imp 3071 89
+ 2300 1
= 3073 2300
imp 3074 89
all 3075
imp 3076 89
* 2300 526
s 3078
= 7 3079
imp 3080 89
all 3081
imp 3082 89
* 1 3079
+ 3084 5
= 694 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3083 3090
imp 3091 89
imp 3092 2947
imp 3077 3093
spec 2582 727 1142
spec 3094 694 3095
spec 92 2138 1142
mp 3072 3096 3097
mp 3067 3098 1142
mp 2908 3052 3099
subst 1088 5 694 3100 1910
= 1 2138
imp 3102 89
= 8 2176
imp 3104 89
all 3105
imp 3106 89
imp 3103 3107
+ 919 1
s 2177
* 3110 127
s 3111
= 3109 3112
imp 3113 89
all 3114
imp 3115 89
* 1 3112
+ 3117 694
= 375 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3116 3123
imp 3124 89
= 7 3112
imp 3126 89
all 3127
imp 3128 89
+ 3117 5
= 375 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3129 3135
imp 3136 89
s 2300
* 3138 375
s 3139
= 169 3140
imp 3141 89
all 3142
imp 3143 89
* 1 3140
+ 3145 17
= 519 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3144 3151
imp 3152 89
= 7 3140
imp 3154 89
all 3155
imp 3156 89
+ 3145 5
= 519 3158
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
imp 3157 3163
imp 3164 89
imp 3165 104
imp 3153 3166
s 2339
* 3168 519
s 3169
= 169 3170
imp 3171 89
all 3172
imp 3173 89
* 1 3170
+ 3175 17
= 526 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 3174 3181
imp 3182 89
= 7 3170
imp 3184 89
all 3185
imp 3186 89
+ 3175 5
= 526 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3187 3193
imp 3194 89
imp 3195 104
imp 3183 3196
all 3197
spec 3011 2138 3032
spec 3198 1 3199
spec 3167 526 3200
* 766 375
s 3202
= 169 3203
imp 3204 89
all 3205
imp 3206 89
* 1 3203
+ 3208 17
= 519 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3207 3214
imp 3215 89
subst 3216 17 727 1142 1142
mp 3137 3201 3217
mp 3125 3218 1142
refl 1
law 3220
subst 1090 1 526 3219 3221
subst 3108 526 1 3222 1142
subst 1869 694 5 3101 3223
mp 849 1142 3224
intro 3225
mp 2435 2892 3226
intro 3227
dne 3228
intro 3229
intro 3230
intro 3231
gen 3232
gen 3233
gen 3234
mp 2185 2433 3235
intro 3236
mp 2188 2432 3237
intro 3238
mp 2191 2404 3239
intro 3240
mp 2402 2403 3241
intro 3242
intro 3243
mp 2218 1142 1142
intro 3245
intro 3246
mp 2220 1142 3247
intro 3248
dne 3249
mp 2218 3244 3250
intro 3251
intro 2433
intro 3253
mp 2220 1142 3254
intro 3255
dne 3256
mp 2175 3252 3257
intro 3258
mp 2221 3259 1142
mp 2359 1142 3260
intro 3261
gen 3262
mp 2223 1142 3263
intro 3264
dne 3265
mp 2320 1142 3266
intro 3267
gen 3268
mp 2226 2285 3269
intro 3270
dne 3271
intro 3272
mp 890 1142 1142
intro 3274
intro 3275
mp 892 1142 3276
intro 3277
dne 3278
mp 890 3273 3279
intro 3280
mp 882 1142 1142
intro 3282
intro 3283
mp 892 1142 3284
intro 3285
dne 3286
mp 882 3281 3287
intro 3288
mp 893 1142 1142
intro 3290
intro 3291
mp 895 1142 3292
intro 3293
dne 3294
mp 893 3289 3295
intro 3296
mp 895 1142 1623
intro 3298
dne 3299
mp 826 3297 3300
intro 3301
mp 896 3302 1142
mp 2197 1142 3303
intro 3304
gen 3305
mp 898 1142 3306
intro 3307
dne 3308
mp 2158 1142 3309
intro 3310
gen 3311
mp 901 1142 3312
intro 3313
dne 3314
intro 3315
intro 3316
gen 3317
gen 3318
gen 3319
mp 944 2120 3320
intro 3321
= 0 819
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 817 3327
imp 3328 89
= 0 469
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 467 3334
imp 3335 89
= 0 839
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 837 3341
imp 3342 89
imp 3343 849
imp 3336 3344
imp 830 3345
all 3346
all 3347
all 3348
imp 3349 89
imp 3329 3350
imp 3351 89
imp 3352 89
imp 3329 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
spec 865 0 1142
* 51 0
s 3360
= 230 3361
imp 3362 89
all 3363
imp 3364 89
* 1 3361
+ 3366 0
= 0 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3365 3372
imp 3373 89
* 294 0
s 3375
= 169 3376
imp 3377 89
all 3378
imp 3379 89
* 1 3376
+ 3381 17
= 0 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 3380 3387
imp 3388 89
* 831 0
s 3390
= 7 3391
imp 3392 89
all 3393
imp 3394 89
* 1 3391
+ 3396 5
= 0 3397
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 3395 3402
imp 3403 89
imp 3404 849
imp 3389 3405
imp 830 3406
all 3407
all 3408
all 3409
imp 3410 89
imp 3374 3411
imp 3412 89
imp 3413 89
imp 3374 3414
imp 3415 89
spec 3356 0 1142
spec 234 3360 1142
mp 3365 1142 3418
* 0 3361
+ 3420 0
= 0 3421
spec 3369 0 1142
= 1 3421
= 3421 1
+ 0 0
add0 0
law 3427
= 3421 1045
= 3420 1
* 0 51
spec 49 51 1142
= 3420 48
= 3361 193
mul0 51
law 3435
refl 3361
law 3437
subst 3434 3360 0 3436 3438
refl 3420
law 3440
subst 3433 3361 51 3439 3441
subst 3430 3431 0 3432 3442
refl 3421
law 3444
subst 3429 3420 0 3443 3445
subst 3425 3426 0 3428 3446
subst 3424 3421 0 3447 3445
mp 3422 3423 3448
intro 3449
mp 3371 3419 3450
intro 3451
mp 3374 1142 3452
= 669 112
imp 3454 89
all 3455
imp 3456 89
spec 181 17 1142
= 2 112
imp 3459 89
all 3460
imp 3461 89
= 566 0
imp 3463 89
all 3464
imp 3465 89
imp 97 2080
imp 3466 3467
spec 2817 0 2818
spec 3468 17 3469
mp 830 3470 1142
spec 97 17 1142
mp 3462 3471 3472
mp 3457 3458 3473
intro 3474
dne 3475
intro 3476
intro 3477
intro 3478
gen 3479
gen 3480
gen 3481
mp 3410 3453 3482
intro 3483
mp 3413 3453 3484
intro 3485
mp 3416 3417 3486
intro 3487
mp 3358 3359 3488
intro 3489
mp 867 3322 3490
intro 3491
+ 6 127
+ 3493 1
+ 17 127
= 3494 3495
imp 3496 89
all 3497
imp 3498 89
+ 168 5
+ 3500 1
= 3501 135
imp 3502 89
all 3503
imp 3504 89
imp 3505 744
+ 294 5
+ 3507 1
= 3508 18
imp 3509 89
all 3510
imp 3511 89
imp 3512 781
all 3513
spec 166 193 1142
spec 3514 5 3515
spec 3506 112 3516
+ 565 5
+ 3518 1
= 3519 3495
imp 3520 89
all 3521
imp 3522 89
= 3494 3518
imp 3524 89
all 3525
imp 3526 89
+ 168 375
+ 3528 1
+ 567 17
= 3529 3530
imp 3531 89
all 3532
imp 3533 89
+ 3530 1
= 3535 5
imp 3536 89
all 3537
imp 3538 89
= 3529 5
imp 3540 89
all 3541
imp 3542 89
imp 3539 3543
imp 3534 3544
+ 5 112
+ 294 519
+ 3547 1
= 3548 17
imp 3549 89
all 3550
imp 3551 89
= 3548 5
imp 3553 89
all 3554
imp 3555 89
imp 108 3556
imp 3552 3557
all 3558
+ 193 112
spec 125 3560 1142
spec 3559 669 3561
spec 3545 3546 3562
= 3560 669
= 3493 1
imp 3565 3543
spec 110 3560 1142
spec 3566 669 3567
+ 51 1331
= 1 3518
= 3518 1
+ 51 112
+ 3572 1
+ 51 127
+ 3574 5
= 3575 1
+ 51 113
+ 127 5
+ 51 3578
= 3579 230
+ 1 127
= 128 3581
spec 15 112 1142
spec 3582 1 3583
refl 3577
law 3585
subst 3580 113 1331 3584 3586
+ 3574 1
+ 51 128
= 3588 3589
+ 1159 1
= 3591 1162
all 3592
spec 23 51 1142
spec 3593 112 3594
spec 3590 1 3595
subst 3576 3577 3569 3587 3596
= 3518 13
= 565 1
+ 112 51
spec 3582 51 3583
+ 127 51
= 1 3602
= 3602 1
+ 112 0
s 3605
+ 127 0
s 3607
= 3608 193
add0 112
law 3610
refl 3606
law 3612
subst 3609 3605 112 3611 3613
addS 112 0
law 3615
subst 3604 3606 294 3614 3616
refl 3600
law 3618
subst 3603 3600 294 3617 3619
subst 3599 3600 3572 3601 3620
refl 669
law 3622
subst 3598 294 3572 3621 3623
subst 3571 3573 3569 3597 3624
subst 3570 669 3569 3625 3623
+ 230 112
spec 3593 1 3594
spec 3592 112 3628
= 3493 3581
refl 3560
law 3631
subst 3630 193 230 1248 3632
subst 3565 3627 3569 3629 3633
subst 3565 3569 669 3626 3634
mp 3564 3568 3635
mp 3527 3563 3636
= 134 3495
imp 3638 89
all 3639
imp 3640 89
= 3519 133
imp 3642 89
all 3643
imp 3644 89
+ 375 112
= 3535 3646
imp 3647 89
all 3648
imp 3649 89
+ 3646 1
= 3651 5
imp 3652 89
all 3653
imp 3654 89
imp 3655 3539
imp 3650 3656
+ 2121 112
+ 3658 1
= 3659 17
imp 3660 89
all 3661
imp 3662 89
= 3659 5
imp 3664 89
all 3665
imp 3666 89
imp 108 3667
imp 3663 3668
all 3669
spec 125 669 1142
spec 3670 135 3671
spec 3657 3546 3672
= 159 133
imp 3674 89
all 3675
imp 3676 89
= 3519 135
imp 3678 89
all 3679
imp 3680 89
= 3535 133
imp 3682 89
all 3683
imp 3684 89
= 134 5
imp 3686 89
all 3687
imp 3688 89
imp 3689 3539
imp 3685 3690
spec 3670 25 3671
spec 3691 135 3692
= 1972 127
imp 3694 89
all 3695
imp 3696 89
= 3535 3578
imp 3698 89
all 3699
imp 3700 89
imp 108 3701
imp 3697 3702
= 2286 375
imp 3704 89
all 3705
imp 3706 89
+ 2121 17
+ 3708 1
= 3709 482
imp 3710 89
all 3711
imp 3712 89
imp 108 3713
imp 3707 3714
all 3715
= 2321 112
imp 3717 89
all 3718
imp 3719 89
+ 2159 17
+ 3721 1
= 3722 135
imp 3723 89
all 3724
imp 3725 89
imp 108 3726
imp 3720 3727
all 3728
all 3729
spec 144 294 1142
spec 3730 17 3731
spec 3716 1 3732
spec 3703 1 3733
mp 803 3734 1142
spec 92 1 1142
mp 92 3735 3736
mp 3681 3693 3737
+ 796 1
s 133
= 3739 3740
imp 3741 89
all 3742
imp 3743 89
+ 3740 1
= 3745 6
imp 3746 89
all 3747
imp 3748 89
imp 3749 3689
spec 228 25 1142
spec 3750 135 3751
= 1512 3740
imp 3753 89
all 3754
imp 3755 89
= 3739 375
imp 3757 89
all 3758
imp 3759 89
= 3745 519
imp 3761 89
all 3762
imp 3763 89
+ 519 1
= 3765 5
imp 3766 89
all 3767
imp 3768 89
= 3745 5
imp 3770 89
all 3771
imp 3772 89
imp 3769 3773
imp 3764 3774
s 3646
+ 3776 1
= 3777 17
imp 3778 89
all 3779
imp 3780 89
= 3777 5
imp 3782 89
all 3783
imp 3784 89
imp 108 3785
imp 3781 3786
all 3787
spec 125 798 1142
spec 3788 127 3789
spec 3775 796 3790
= 796 1
imp 3792 3773
spec 110 798 1142
spec 3793 127 3794
mp 799 3795 1142
mp 3760 3791 3796
= 127 796
= 375 1
imp 3799 3769
spec 110 127 1142
spec 3800 796 3801
= 1 3740
refl 796
law 3804
subst 3803 796 127 1142 3805
mp 3798 3802 3806
mp 3756 3797 3807
mp 3744 3752 3808
mp 3677 3738 3809
mp 3645 3673 3810
= 135 3546
= 133 1
imp 3813 3655
spec 110 135 1142
spec 3814 3546 3815
spec 3582 5 3583
mp 3812 3816 3817
mp 3641 3811 3818
mp 3523 3637 3819
mp 3499 3517 3820
intro 3821
intro 3822
intro 3823
gen 3824
gen 3825
gen 3826
gen 3827
gen 3828
mp 811 3492 3829
intro 3830
+ 193 5
= 3832 17
spec 428 5 1142
+ 6 17
= 3835 1
+ 230 5
spec 3592 5 3628
= 3835 42
refl 3832
law 3840
subst 3839 193 230 1248 3841
subst 3836 3837 1151 3838 3842
subst 3836 1151 9 1207 3843
subst 3836 9 17 1142 3844
mp 3833 3834 3845
intro 3846
intro 3847
gen 3848
gen 3849
gen 3850
mp 795 3831 3851
intro 3852
imp 121 2080
imp 803 3854
spec 2817 5 2818
spec 3855 1 3856
mp 781 3857 1142
= 25 168
imp 3859 89
all 3860
imp 3861 89
imp 785 121
imp 1889 3863
spec 1880 6 1881
spec 3864 1 3865
spec 102 5 1142
mp 3862 3866 3867
mp 186 3868 1142
mp 108 3858 3869
intro 3870
intro 3871
gen 3872
gen 3873
gen 3874
mp 790 3853 3875
intro 3876
imp 2948 89
imp 3878 785
imp 121 3879
spec 210 5 1142
spec 3880 1 3881
mp 108 3882 1142
mp 187 3883 1142
intro 3884
intro 3885
gen 3886
gen 3887
mp 211 3877 3888
intro 3889
= 669 6
imp 3891 89
all 3892
imp 3893 89
imp 3894 121
spec 228 5 1142
spec 3895 1 3896
mp 173 3897 1142
intro 3898
gen 3899
gen 3900
mp 229 3890 3901
intro 3902
imp 121 3894
spec 175 5 1142
spec 3904 1 3905
mp 108 3906 1142
intro 3907
gen 3908
gen 3909
mp 176 3903 3910
intro 3911
imp 97 234
spec 175 0 1142
spec 3913 1 3914
spec 97 1 1142
mp 97 3915 3916
gen 3917
mp 235 3912 3918
intro 3919
+ 1647 1
= 3921 6
imp 3922 89
all 3923
imp 3924 89
imp 3925 186
spec 228 193 1142
spec 3926 5 3927
mp 771 3928 1142
intro 3929
gen 3930
gen 3931
mp 777 3920 3932
intro 3933
imp 186 3925
spec 175 193 1142
spec 3935 5 3936
mp 219 3937 1142
intro 3938
gen 3939
gen 3940
mp 774 3934 3941
intro 3942
spec 225 1 1142
spec 224 5 3944
mp 762 3945 1142
intro 3946
gen 3947
gen 3948
mp 765 3943 3949
intro 3950
imp 275 2948
imp 121 3952
spec 214 5 1142
spec 3953 1 3954
mp 108 3955 1142
mp 204 3956 1142
intro 3957
intro 3958
gen 3959
gen 3960
mp 215 3951 3961
intro 3962
imp 3007 89
all 3964
imp 736 89
all 3966
imp 3967 89
= 2176 329
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 318 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
all 3978
spec 346 519 1142
spec 3979 375 3980
spec 3968 5 3981
* 565 694
s 3983
= 7 3984
imp 3985 89
all 3986
imp 3987 89
* 1 3984
+ 3989 5
= 727 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3988 3995
imp 3996 89
imp 2069 104
imp 1952 3998
= 7 1978
imp 4000 89
all 4001
imp 4002 89
+ 1983 5
= 694 4004
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 4003 4009
imp 4010 89
imp 4011 104
imp 1991 4012
all 4013
= 7 2012
imp 4015 89
all 4016
imp 4017 89
+ 2017 5
= 727 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 4018 4024
imp 4025 89
imp 4026 104
imp 2025 4027
all 4028
all 4029
= 2176 469
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
imp 467 4035
imp 4036 89
= 2176 621
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 620 4042
imp 4043 89
imp 4044 104
imp 4037 4045
all 4046
all 4047
all 4048
spec 634 375 1142
spec 4049 127 4050
spec 4030 17 4051
spec 4014 1 4052
spec 3999 5 4053
imp 3997 2069
imp 1937 4055
imp 687 2604
all 4057
spec 4058 17 1142
spec 4056 1 4059
mp 963 4060 1142
mp 3007 4061 1142
mp 1845 4054 4062
mp 976 4063 1142
subst 3997 1 5 4064 1142
mp 2995 1142 4065
intro 4066
gen 4067
mp 3965 3982 4068
intro 4069
dne 4070
intro 4071
intro 4072
intro 4073
gen 4074
gen 4075
gen 4076
gen 4077
gen 4078
gen 4079
gen 4080
mp 761 3963 4081
intro 4082
imp 374 279
imp 243 4084
all 4085
+ 375 17
+ 4087 1
= 4088 5
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
imp 4086 4093
imp 4094 89
imp 4095 89
imp 243 4096
imp 4097 89
imp 4098 89
all 4099
+ 519 112
+ 4101 1
= 4102 5
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 282 4107
imp 4108 89
imp 4109 89
imp 243 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
spec 292 113 1142
spec 4115 5 4116
= 169 526
imp 4118 89
all 4119
imp 4120 89
imp 736 336
imp 4121 4122
all 4123
all 4124
imp 4125 89
imp 882 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 703 654
imp 687 4135
all 4136
all 4137
imp 4138 89
all 4139
imp 1535 279
imp 243 4141
all 4142
imp 736 654
imp 4121 4144
all 4145
all 4146
imp 4147 89
all 4148
imp 4149 89
imp 3769 4150
imp 4143 4151
imp 243 4152
+ 526 1
= 4154 5
imp 4155 89
all 4156
imp 4157 89
imp 2603 654
imp 518 4159
all 4160
all 4161
imp 4162 89
all 4163
imp 4164 89
imp 4158 4165
imp 282 4166
imp 243 4167
all 4168
+ 694 1
= 4170 5
imp 4171 89
all 4172
imp 4173 89
imp 2716 654
imp 518 4175
all 4176
all 4177
imp 4178 89
all 4179
imp 4180 89
imp 4174 4181
imp 282 4182
imp 243 4183
all 4184
all 4185
spec 667 127 1142
spec 4186 112 4187
spec 4169 17 4188
spec 4153 1 4189
mp 243 4190 1142
mp 4086 4191 1142
= 1512 4087
imp 4193 89
all 4194
imp 4195 89
= 3765 4101
imp 4197 89
all 4198
imp 4199 89
imp 4106 3769
imp 4200 4201
= 4154 17
imp 4203 89
all 4204
imp 4205 89
imp 108 4158
imp 4206 4207
all 4208
spec 125 127 1142
spec 4209 3578 4210
spec 4202 1 4211
= 3578 3578
spec 4194 5 1142
refl 3578
law 4215
mp 4213 4214 4216
intro 4217
mp 4196 4212 4218
mp 4092 4219 1142
mp 2090 4192 4220
* 2121 5
s 4222
= 1972 4223
imp 4224 89
all 4225
imp 4226 89
* 1 4223
+ 4228 375
= 17 4229
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4227 4234
imp 4235 89
= 169 694
imp 4237 89
all 4238
imp 4239 89
imp 2603 336
imp 4240 4241
all 4242
all 4243
imp 4244 89
imp 4236 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
* 567 112
s 4254
= 566 4255
imp 4256 89
all 4257
imp 4258 89
* 1 4255
+ 4260 127
= 5 4261
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
imp 4259 4266
imp 4267 89
= 127 2207
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 2205 4273
imp 4274 89
= 112 2207
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 2205 4280
imp 4281 89
imp 4275 4282
imp 4121 4283
all 4284
all 4285
imp 4286 89
imp 4268 4287
imp 4288 89
imp 4289 89
all 4290
imp 1535 423
imp 243 4292
all 4293
= 8 519
imp 4295 89
all 4296
imp 4297 89
imp 4298 504
imp 243 4299
all 4300
* 2121 127
s 4302
= 169 4303
imp 4304 89
all 4305
imp 4306 89
* 1 4303
+ 4308 17
= 5 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 4307 4314
imp 4315 89
= 375 528
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 525 4321
imp 4322 89
imp 4323 542
imp 4240 4324
all 4325
all 4326
imp 4327 89
imp 4316 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 275 4333
imp 4301 4334
imp 500 4335
imp 275 379
imp 243 4337
all 4338
= 5 969
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 967 4344
imp 4345 89
= 519 696
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 693 4351
imp 4352 89
= 112 696
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 693 4358
imp 4359 89
imp 4353 4360
imp 518 4361
all 4362
all 4363
imp 4364 89
imp 4346 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 374 4370
imp 4339 4371
imp 370 4372
all 4373
spec 558 1 1142
spec 557 5 4375
spec 4374 112 4376
spec 4336 17 4377
mp 239 4378 1142
mp 4294 4379 1142
= 4102 17
imp 4381 89
all 4382
imp 4383 89
= 113 4101
imp 4385 89
all 4386
imp 4387 89
+ 526 127
= 128 4389
imp 4390 89
all 4391
imp 4392 89
+ 4389 1
= 4394 5
imp 4395 89
all 4396
imp 4397 89
imp 4398 639
imp 4393 4399
spec 2093 4087 2094
spec 4400 5 4401
+ 17 375
= 4403 4087
spec 4386 375 1142
spec 1332 375 1333
mp 4404 4405 4406
intro 4407
mp 4388 4402 4408
mp 4384 4409 1142
mp 117 4380 4410
* 2159 5
s 4412
= 2286 4413
imp 4414 89
all 4415
imp 4416 89
* 1 4413
+ 4418 519
= 17 4419
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 4417 4424
imp 4425 89
= 169 727
imp 4427 89
all 4428
imp 4429 89
imp 2662 336
imp 4430 4431
all 4432
all 4433
imp 4434 89
imp 4426 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
spec 4441 1 1142
imp 736 4282
imp 4121 4445
all 4446
all 4447
imp 4448 89
imp 4268 4449
imp 4450 89
spec 4248 17 1142
mp 4268 1142 1142
= 375 1791
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 1790 4458
imp 4459 89
= 127 1791
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 1790 4465
imp 4466 89
imp 4460 4467
imp 886 4468
= 375 696
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 693 4474
imp 4475 89
imp 4353 4476
imp 4430 4477
all 4478
spec 4479 5 1142
spec 4469 1 4480
mp 4121 4481 1142
= 7 2539
imp 4483 89
all 4484
imp 4485 89
+ 2544 5
= 2176 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4486 4492
imp 4493 89
imp 4494 4460
imp 886 4495
imp 2662 4353
imp 4430 4497
all 4498
spec 4499 5 1142
spec 4496 1 4500
mp 4121 4501 1142
mp 736 4502 1142
mp 4275 4482 4503
intro 4504
intro 4505
gen 4506
gen 4507
mp 4448 4453 4508
intro 4509
mp 4451 4452 4510
intro 4511
mp 4250 4444 4512
intro 4513
intro 4514
mp 4286 1142 1142
intro 4516
intro 4517
mp 4288 1142 4518
intro 4519
dne 4520
mp 4286 4515 4521
intro 4522
intro 4453
intro 4524
mp 4288 1142 4525
intro 4526
dne 4527
mp 4268 4523 4528
intro 4529
mp 4289 4530 1142
mp 4443 1142 4531
intro 4532
gen 4533
mp 4291 4411 4534
intro 4535
dne 4536
mp 4253 1142 4537
intro 4538
gen 4539
mp 4140 4221 4540
intro 4541
dne 4542
intro 4543
mp 4092 1142 1142
intro 4545
intro 4546
mp 4094 1142 4547
intro 4548
dne 4549
mp 4092 4544 4550
intro 4551
mp 4086 1142 1142
intro 4553
intro 4554
mp 4094 1142 4555
intro 4556
dne 4557
mp 4086 4552 4558
intro 4559
mp 4095 1142 1142
intro 4561
intro 4562
mp 4097 1142 4563
intro 4564
dne 4565
mp 4095 4560 4566
intro 4567
mp 243 1142 1142
intro 4569
intro 4570
mp 4097 1142 4571
intro 4572
dne 4573
mp 243 4568 4574
intro 4575
mp 4098 4576 1142
mp 4134 1142 4577
intro 4578
gen 4579
mp 4100 4117 4580
intro 4581
dne 4582
gen 4583
gen 4584
gen 4585
gen 4586
mp 720 4083 4587
intro 4588
= 169 127
imp 4590 89
all 4591
imp 4592 89
imp 703 4282
imp 4593 4594
all 4595
all 4596
imp 4597 89
all 4598
imp 4599 89
imp 275 4600
all 4601
= 25 17
imp 4603 89
all 4604
imp 4605 89
spec 4601 5 1142
spec 92 5 1142
mp 4606 4607 4608
intro 4609
= 169 565
imp 4611 89
all 4612
imp 4613 89
imp 4614 4594
all 4615
all 4616
imp 4617 89
all 4618
imp 4619 89
imp 430 4620
imp 4601 4621
all 4622
= 169 0
imp 4624 89
all 4625
imp 4626 89
imp 4627 655
all 4628
all 4629
imp 4630 89
all 4631
imp 4632 89
imp 1675 4633
ind 4601
= 0 329
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 318 4640
imp 4641 89
imp 2214 4642
imp 4627 4643
all 4644
all 4645
spec 4631 0 1142
= 169 17
imp 4648 89
all 4649
imp 4650 89
spec 181 5 1142
imp 97 785
imp 830 4653
= 566 17
imp 4655 89
all 4656
imp 4657 89
imp 108 2080
imp 4658 4659
all 4660
spec 125 6 1142
spec 4661 0 4662
spec 4654 5 4663
mp 4627 4664 1142
spec 97 5 1142
mp 1675 4665 4666
mp 4651 4652 4667
intro 4668
dne 4669
intro 4670
intro 4671
gen 4672
gen 4673
mp 4646 4647 4674
intro 4675
intro 4676
mp 4634 4635 4677
mp 275 1142 1142
= 169 567
imp 4680 89
all 4681
imp 4682 89
imp 736 542
imp 4683 4684
all 4685
all 4686
imp 4687 89
all 4688
imp 4689 89
imp 1798 89
all 4691
imp 703 89
all 4693
imp 4694 89
= 727 329
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 318 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
all 4705
spec 346 375 1142
spec 4706 127 4707
spec 4695 5 4708
= 169 2121
imp 4710 89
all 4711
imp 4712 89
imp 2603 4360
imp 4713 4714
all 4715
all 4716
imp 4717 89
all 4718
imp 4719 89
= 169 2613
imp 4721 89
all 4722
imp 4723 89
+ 2618 17
= 5 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4724 4730
imp 4731 89
imp 4476 4360
imp 687 4733
all 4734
all 4735
imp 4736 89
imp 4732 4737
imp 4738 89
imp 4739 89
all 4740
= 230 375
imp 4742 89
all 4743
imp 4744 89
= 59 519
imp 4746 89
all 4747
imp 4748 89
imp 1535 4749
imp 243 4750
all 4751
* 567 519
s 4753
= 169 4754
imp 4755 89
all 4756
imp 4757 89
* 1 4754
+ 4759 17
= 5 4760
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 4758 4765
imp 4766 89
= 519 729
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 726 4772
imp 4773 89
= 112 729
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 726 4779
imp 4780 89
imp 4774 4781
imp 4121 4782
all 4783
all 4784
imp 4785 89
imp 4767 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 1535 4791
imp 4752 4792
imp 4745 4793
= 230 519
imp 4795 89
all 4796
imp 4797 89
= 59 526
imp 4799 89
all 4800
imp 4801 89
imp 275 4802
imp 243 4803
all 4804
= 5 2988
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 2986 4810
imp 4811 89
= 526 2596
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 2594 4817
imp 4818 89
= 112 2596
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 2594 4824
imp 4825 89
imp 4819 4826
imp 518 4827
all 4828
all 4829
imp 4830 89
imp 4812 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4298 4836
imp 4805 4837
imp 4798 4838
all 4839
= 694 528
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 525 4845
imp 4846 89
imp 4847 542
imp 518 4848
all 4849
all 4850
imp 4851 89
imp 514 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 275 4857
imp 507 4858
imp 500 4859
all 4860
all 4861
spec 558 5 1142
spec 4862 112 4863
spec 4840 17 4864
spec 4794 1 4865
mp 370 4866 1142
= 8 526
imp 4868 89
all 4869
imp 4870 89
imp 4871 4749
imp 243 4872
spec 4873 1 1142
mp 243 4874 1142
= 128 519
imp 4876 89
all 4877
imp 4878 89
= 25 375
imp 4880 89
all 4881
imp 4882 89
imp 2090 108
imp 4883 4884
spec 124 112 1896
spec 4885 375 4886
mp 374 4887 1142
mp 4879 4888 1142
mp 4298 4875 4889
intro 4890
intro 4891
gen 4892
mp 382 4867 4893
= 4154 127
imp 4895 89
all 4896
imp 4897 89
= 25 694
imp 4899 89
all 4900
imp 4901 89
imp 4174 108
imp 4902 4903
spec 124 519 1896
spec 4904 112 4905
= 8 694
imp 4907 89
all 4908
imp 4909 89
imp 2638 4910
= 8 727
imp 4912 89
all 4913
imp 4914 89
imp 736 4915
all 4916
imp 3975 3107
all 4918
all 4919
spec 563 519 1142
spec 4920 375 4921
spec 4917 17 4922
spec 4911 1 4923
mp 1798 4924 1142
mp 4871 4906 4925
mp 4898 4926 1142
mp 374 4894 4927
= 169 2159
imp 4929 89
all 4930
imp 4931 89
imp 2662 4781
imp 4932 4933
all 4934
all 4935
imp 4936 89
all 4937
imp 4938 89
spec 4937 1 1142
= 5 375
imp 4941 89
= 519 4019
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 4018 4947
imp 4948 89
= 127 4019
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 4018 4954
imp 4955 89
imp 4949 4956
imp 1010 4957
= 375 2596
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 2594 4963
imp 4964 89
imp 4819 4965
imp 4240 4966
all 4967
spec 4968 5 1142
spec 4958 1 4969
mp 687 4970 1142
* 294 2176
s 4972
= 7 4973
imp 4974 89
all 4975
imp 4976 89
* 1 4973
+ 4978 5
= 2299 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 4977 4984
imp 4985 89
imp 4986 4949
imp 1010 4987
imp 2685 4819
imp 4240 4989
all 4990
spec 4991 5 1142
spec 4988 1 4992
mp 687 4993 1142
mp 2603 4994 1142
mp 4476 4971 4995
intro 4996
spec 3880 375 3881
spec 3895 375 3896
mp 4713 4999 1142
mp 1541 4998 5000
mp 4942 5001 1142
mp 687 4997 5002
mp 4360 1142 5003
intro 5004
* 6 694
s 5006
= 169 5007
imp 5008 89
all 5009
imp 5010 89
* 1 5007
+ 5012 17
= 127 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5011 5018
imp 5019 89
subst 1088 5 375 1142 1910
* 2121 727
s 5022
= 7 5023
imp 5024 89
all 5025
imp 5026 89
* 1 5023
+ 5028 5
= 2176 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 5027 5034
imp 5035 89
* 2159 694
s 5037
= 7 5038
imp 5039 89
all 5040
imp 5041 89
* 1 5038
+ 5043 5
= 127 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5042 5049
imp 5050 89
= 566 5023
imp 5052 89
all 5053
imp 5054 89
+ 5028 127
= 2176 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5055 5061
imp 5062 89
* 2159 2176
s 5064
= 1972 5065
imp 5066 89
all 5067
imp 5068 89
* 1 5065
+ 5070 375
= 2299 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5069 5076
imp 5077 89
= 7 5065
imp 5079 89
all 5080
imp 5081 89
+ 5070 5
= 2299 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5082 5088
imp 5089 89
= 127 1
imp 5090 5091
imp 5078 5092
* 919 2299
s 5094
= 169 5095
imp 5096 89
all 5097
imp 5098 89
* 1 5095
+ 5100 17
= 2338 5101
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
imp 5099 5106
imp 5107 89
= 7 5095
imp 5109 89
all 5110
imp 5111 89
+ 5100 5
= 2338 5113
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 5112 5118
imp 5119 89
imp 5120 104
imp 5108 5121
all 5122
* 294 2338
s 5124
= 169 5125
imp 5126 89
all 5127
imp 5128 89
* 1 5125
+ 5130 17
= 2533 5131
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 5129 5136
imp 5137 89
= 7 5125
imp 5139 89
all 5140
imp 5141 89
+ 5130 5
= 2533 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 5142 5148
imp 5149 89
imp 5150 104
imp 5138 5151
all 5152
all 5153
= 2642 469
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 467 5159
imp 5160 89
= 2642 621
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 620 5166
imp 5167 89
imp 5168 104
imp 5161 5169
all 5170
all 5171
all 5172
spec 634 727 1142
spec 5173 694 5174
spec 5154 375 5175
spec 5123 112 5176
spec 5093 1 5177
mp 5063 5178 1142
mp 5036 5179 1142
subst 5051 112 1 5180 1142
intro 5181
* 6 2176
s 5183
= 169 5184
imp 5185 89
all 5186
imp 5187 89
* 1 5184
+ 5189 17
= 2299 5190
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 5188 5195
imp 5196 89
= 1 519
refl 375
law 5199
subst 5198 375 5 5021 5200
subst 5197 5 375 5201 1142
mp 5036 5182 5202
subst 5020 375 5 5021 5203
mp 4360 1142 5204
intro 5205
mp 4942 5005 5206
intro 5207
dne 5208
intro 5209
intro 5210
gen 5211
gen 5212
mp 4717 4940 5213
intro 5214
intro 5215
mp 4736 1142 1142
intro 5217
intro 5218
mp 4738 1142 5219
intro 5220
dne 5221
mp 4736 5216 5222
intro 5223
mp 4732 1142 1142
intro 5225
intro 5226
mp 4738 1142 5227
intro 5228
dne 5229
mp 4732 5224 5230
intro 5231
mp 4739 5232 1142
mp 4939 1142 5233
intro 5234
gen 5235
mp 4741 4928 5236
intro 5237
dne 5238
mp 4720 1142 5239
intro 5240
gen 5241
mp 4692 4709 5242
intro 5243
dne 5244
mp 4690 1142 5245
intro 5246
gen 5247
mp 4599 4679 5248
intro 5249
dne 5250
intro 5251
imp 186 108
imp 3862 5253
spec 124 193 1896
spec 5254 17 5255
spec 102 1 1142
mp 102 5256 5257
mp 430 5258 1142
mp 275 5252 5259
intro 5260
intro 5261
gen 5262
mp 4623 4678 5263
mp 4602 4610 5264
intro 5265
intro 5266
intro 5267
gen 5268
gen 5269
gen 5270
gen 5271
mp 668 4589 5272
intro 5273
+ 477 5
= 5275 375
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 620 5280
imp 5281 89
+ 477 17
= 5283 375
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 467 5288
imp 5289 89
= 669 2613
imp 5291 89
all 5292
imp 5293 89
* 2613 1
+ 5295 112
= 5296 519
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5294 5301
imp 5302 89
+ 5295 5
= 5304 519
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 2617 5309
imp 5310 89
imp 5311 2948
imp 5303 5312
* 4754 1
+ 5314 17
= 5315 526
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 4758 5320
imp 5321 89
= 7 4754
imp 5323 89
all 5324
imp 5325 89
+ 5314 5
= 5327 526
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5326 5332
imp 5333 89
imp 5334 104
imp 5322 5335
all 5336
= 591 694
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 590 5342
imp 5343 89
= 300 694
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
imp 298 5349
imp 5350 89
imp 5351 104
imp 5344 5352
all 5353
all 5354
spec 610 127 1142
spec 5355 313 5356
spec 5337 5 5357
spec 5313 1 5358
imp 2626 5311
* 521 1
+ 5361 5
= 5362 526
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 525 5367
imp 5368 89
imp 535 5369
all 5370
= 320 694
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
imp 318 5376
imp 5377 89
imp 1857 5378
all 5379
all 5380
spec 615 127 1142
spec 5381 112 5382
spec 5371 17 5383
spec 5360 5 5384
mp 476 5385 1142
mp 5290 5359 5386
spec 5360 1 5384
mp 628 5388 1142
mp 5282 5387 5389
intro 5390
intro 5391
gen 5392
gen 5393
gen 5394
gen 5395
gen 5396
mp 635 5274 5397
intro 5398
mp 318 1142 1142
intro 5400
intro 5401
mp 335 1142 5402
intro 5403
dne 5404
mp 318 1142 5405
mp 333 1142 1142
intro 5407
intro 5408
mp 335 1142 5409
intro 5410
dne 5411
spec 5285 1 1142
* 435 5
+ 5414 17
= 5415 1
= 1 375
refl 127
law 5418
subst 5417 127 329 1142 5419
= 5415 42
= 477 468
spec 66 314 1142
spec 5422 1 5423
refl 320
law 5425
subst 5421 319 328 5424 5426
subst 5416 329 127 5420 5427
mp 321 5413 5428
intro 5429
mp 5287 1142 5430
intro 5431
gen 5432
mp 332 5412 5433
intro 5434
dne 5435
mp 324 5406 5436
intro 5437
intro 5438
gen 5439
gen 5440
gen 5441
gen 5442
mp 616 5399 5443
intro 5444
imp 577 89
all 5446
= 112 17
+ 572 17
= 573 5449
= 3581 1331
= 127 112
imp 5451 5452
+ 1 375
= 5454 13
= 375 5
imp 5455 5456
all 5457
spec 46 112 1142
spec 5458 17 5459
spec 5453 572 5460
+ 1517 127
= 5462 1
= 519 1
* 567 1
+ 5465 112
+ 1517 112
= 5466 5467
= 669 567
imp 5469 89
all 5470
imp 5471 89
= 566 2121
imp 5473 89
all 5474
imp 5475 89
+ 868 112
= 5477 519
+ 5465 127
= 5479 519
imp 5480 204
imp 5478 5481
imp 5476 5482
= 1972 2159
imp 5484 89
all 5485
imp 5486 89
+ 4222 127
= 5488 526
* 2121 1
+ 5490 375
= 5491 526
imp 5492 204
imp 5489 5493
imp 5487 5494
all 5495
= 2286 919
imp 5497 89
all 5498
imp 5499 89
+ 4412 375
= 5501 694
* 2159 1
+ 5503 17
= 5504 694
imp 5505 204
imp 5502 5506
imp 5500 5507
all 5508
all 5509
= 566 2138
imp 5511 89
all 5512
imp 5513 89
* 919 5
+ 5515 112
= 5516 727
* 919 1
+ 5518 17
= 5519 727
imp 5520 204
imp 5517 5521
imp 5514 5522
all 5523
all 5524
all 5525
= 573 2176
= 576 2176
imp 5528 204
imp 5527 5529
imp 571 5530
all 5531
all 5532
all 5533
all 5534
spec 585 375 1142
spec 5535 127 5536
spec 5526 17 5537
spec 5510 112 5538
spec 5496 1 5539
spec 5483 5 5540
mp 5472 5541 1142
mp 577 5542 1142
mp 574 5543 1142
mp 108 3955 5544
= 1972 2121
imp 5546 89
all 5547
imp 5548 89
= 5462 519
= 5466 519
imp 5551 275
imp 5550 5552
imp 5549 5553
= 2286 2159
imp 5555 89
all 5556
imp 5557 89
+ 4222 375
= 5559 526
+ 5490 127
= 5561 526
imp 5562 204
imp 5560 5563
imp 5558 5564
all 5565
= 2321 919
imp 5567 89
all 5568
imp 5569 89
+ 4412 519
= 5571 694
imp 5572 5506
imp 5570 5573
all 5574
all 5575
spec 5526 112 5537
spec 5576 17 5577
spec 5566 5 5578
spec 5554 1 5579
mp 571 5580 1142
mp 574 5581 1142
mp 577 5582 1142
mp 204 5545 5583
subst 1088 5 1 5584 1910
subst 1090 1 5 5585 3221
refl 5449
law 5587
subst 5468 5 1 5586 5588
= 1 5477
refl 576
law 5591
subst 5590 576 375 1142 5592
subst 5464 576 5449 5589 5593
subst 5463 375 5449 5594 1142
mp 5450 5461 5595
mp 5448 1142 5596
intro 5597
gen 5598
mp 5447 1142 5599
intro 5600
dne 5601
mp 37 1142 5602
intro 5603
gen 5604
mp 594 1142 5605
intro 5606
dne 5607
intro 5608
mp 602 1142 1142
intro 5610
intro 5611
mp 604 1142 5612
intro 5613
dne 5614
mp 602 5609 5615
intro 5616
mp 298 1142 1142
intro 5618
intro 5619
mp 604 1142 5620
intro 5621
dne 5622
mp 298 5617 5623
intro 5624
mp 605 5625 1142
intro 5626
mp 595 1142 1142
intro 5628
intro 5629
mp 597 1142 5630
intro 5631
dne 5632
mp 595 5627 5633
intro 5634
mp 590 1142 1142
intro 5636
intro 5637
mp 597 1142 5638
intro 5639
dne 5640
mp 590 5635 5641
intro 5642
mp 598 5643 1142
intro 5644
intro 5645
gen 5646
gen 5647
gen 5648
gen 5649
mp 611 5445 5650
intro 5651
s 5462
+ 5653 1
= 5654 5462
imp 5655 89
all 5656
imp 5657 89
spec 181 573 1142
+ 5477 1
= 5660 5462
imp 5661 89
all 5662
imp 5663 89
= 5654 5477
imp 5665 89
all 5666
imp 5667 89
* 2121 112
+ 5669 375
s 5670
+ 5671 1
* 2121 17
+ 5673 127
= 5672 5674
imp 5675 89
all 5676
imp 5677 89
+ 5674 1
= 5679 5
imp 5680 89
all 5681
imp 5682 89
= 5672 5
imp 5684 89
all 5685
imp 5686 89
imp 5683 5687
imp 5678 5688
* 2159 127
+ 5690 519
s 5691
+ 5692 1
= 5693 17
imp 5694 89
all 5695
imp 5696 89
= 5693 5
imp 5698 89
all 5699
imp 5700 89
imp 108 5701
imp 5697 5702
all 5703
s 573
spec 125 5705 1142
spec 5704 576 5706
spec 5689 573 5707
+ 1517 567
+ 5709 1
= 5710 5477
imp 5711 89
all 5712
imp 5713 89
= 5654 5709
imp 5715 89
all 5716
imp 5717 89
+ 5669 2121
= 5672 5719
imp 5720 89
all 5721
imp 5722 89
+ 5719 1
= 5724 5
imp 5725 89
all 5726
imp 5727 89
imp 5728 5687
imp 5723 5729
+ 572 565
spec 5704 5731 5706
spec 5730 576 5732
+ 1517 565
+ 5734 1
= 5735 5709
imp 5736 89
all 5737
imp 5738 89
= 5654 5734
imp 5740 89
all 5741
imp 5742 89
+ 5669 567
= 5672 5744
imp 5745 89
all 5746
imp 5747 89
+ 5744 1
= 5749 5
imp 5750 89
all 5751
imp 5752 89
imp 5753 5687
imp 5748 5754
+ 572 294
spec 5704 5756 5706
spec 5755 5731 5757
= 5705 5756
= 5653 1
imp 5760 5687
spec 110 5705 1142
spec 5761 5756 5762
= 1 5734
addS 572 112
law 5765
refl 5756
law 5767
subst 5764 5756 5705 5766 5768
mp 5759 5763 5769
mp 5743 5758 5770
+ 1517 1
= 5772 1517
imp 5773 89
all 5774
imp 5775 89
+ 5669 1
= 5777 5669
imp 5778 89
all 5779
imp 5780 89
+ 5669 5
= 5749 5782
imp 5783 89
all 5784
imp 5785 89
imp 2814 5786
imp 5781 5787
+ 5690 1
= 5789 5690
imp 5790 89
all 5791
imp 5792 89
+ 5690 17
+ 5794 1
+ 5690 5
= 5795 5796
imp 5797 89
all 5798
imp 5799 89
imp 108 5800
imp 5793 5801
all 5802
* 919 375
+ 5804 1
= 5805 112
imp 5806 89
all 5807
imp 5808 89
+ 5804 17
+ 5810 1
= 5811 135
imp 5812 89
all 5813
imp 5814 89
imp 108 5815
imp 5809 5816
all 5817
all 5818
spec 144 572 1142
spec 5819 572 5820
spec 5803 294 5821
spec 5788 565 5822
spec 92 572 1142
mp 5776 5823 5824
mp 571 5825 1142
mp 5739 5771 5826
mp 5718 5733 5827
+ 868 1
= 5829 5477
imp 5830 89
all 5831
imp 5832 89
= 5710 868
imp 5834 89
all 5835
imp 5836 89
= 5724 5673
imp 5838 89
all 5839
imp 5840 89
+ 5673 1
= 5842 5
imp 5843 89
all 5844
imp 5845 89
imp 5846 5728
imp 5841 5847
+ 5690 2159
+ 5849 1
= 5850 17
imp 5851 89
all 5852
imp 5853 89
= 5850 5
imp 5855 89
all 5856
imp 5857 89
imp 108 5858
imp 5854 5859
all 5860
spec 125 5731 1142
spec 5861 575 5862
spec 5848 576 5863
* 567 168
+ 5865 1
= 5866 868
imp 5867 89
all 5868
imp 5869 89
= 5710 5865
imp 5871 89
all 5872
imp 5873 89
* 2121 294
= 5724 5875
imp 5876 89
all 5877
imp 5878 89
+ 5875 1
= 5880 5
imp 5881 89
all 5882
imp 5883 89
imp 5884 5728
imp 5879 5885
* 565 6
spec 5861 5887 5862
spec 5886 575 5888
= 5731 5887
= 5709 1
imp 5891 5728
spec 110 5731 1142
spec 5892 5887 5893
= 1 5865
mulS 565 5
law 5896
refl 5887
law 5898
subst 5895 5887 5731 5897 5899
mp 5890 5894 5900
mp 5874 5889 5901
= 1972 567
imp 5903 89
all 5904
imp 5905 89
= 2286 2121
imp 5907 89
all 5908
imp 5909 89
= 5880 4222
imp 5911 89
all 5912
imp 5913 89
imp 785 5914
imp 5910 5915
= 2321 2159
imp 5917 89
all 5918
imp 5919 89
* 2159 17
+ 5921 1
= 5922 4412
imp 5923 89
all 5924
imp 5925 89
imp 108 5926
imp 5920 5927
all 5928
= 3109 112
imp 5930 89
all 5931
imp 5932 89
* 919 17
+ 5934 1
= 5935 148
imp 5936 89
all 5937
imp 5938 89
imp 108 5939
imp 5933 5940
all 5941
all 5942
spec 157 565 1142
spec 5943 565 5944
spec 5929 6 5945
spec 5916 1 5946
spec 92 565 1142
mp 5906 5947 5948
mp 186 5949 1142
mp 5870 5902 5950
mp 5837 5864 5951
= 576 576
spec 5831 17 1142
mp 5953 5954 5592
intro 5955
mp 5833 5952 5956
mp 5714 5828 5957
mp 5668 5708 5958
= 576 573
= 5477 1
imp 5961 5683
spec 110 576 1142
spec 5962 573 5963
= 1 5462
refl 573
law 5966
subst 5965 573 375 1142 5967
subst 5961 375 573 5968 1142
mp 5960 5964 5969
mp 5664 5959 5970
mp 5658 5659 5971
intro 5972
imp 204 89
spec 221 1 1142
spec 220 5 5975
mp 5974 5976 1142
mp 186 5973 5977
intro 5978
dne 5979
intro 5980
intro 5981
intro 5982
gen 5983
gen 5984
gen 5985
gen 5986
gen 5987
gen 5988
mp 586 5652 5989
intro 5990
+ 5 328
= 5992 127
spec 4881 328 1142
* 5 435
+ 17 5995
= 5996 1
spec 1143 328 1144
subst 5997 329 127 5420 5998
mp 5993 5994 5999
intro 6000
mp 4883 1142 6001
intro 6002
gen 6003
mp 332 5412 6004
intro 6005
dne 6006
intro 6007
gen 6008
gen 6009
gen 6010
gen 6011
mp 564 5991 6012
intro 6013
= 7 127
imp 6015 89
all 6016
imp 6017 89
* 3037 1
* 2613 17
s 6020
= 6019 6021
imp 6022 89
all 6023
imp 6024 89
imp 6018 6025
all 6026
imp 6027 89
all 6028
imp 204 379
imp 243 6030
all 6031
* 6 519
s 6033
* 6034 1
* 1773 17
s 6036
= 6035 6037
imp 6038 89
all 6039
imp 6040 89
imp 430 6041
all 6042
imp 6043 89
all 6044
imp 6045 89
imp 6032 6046
imp 370 6047
spec 449 17 1142
spec 6048 5 6049
mp 500 6050 1142
mp 507 6051 1142
+ 2618 112
= 5 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 5294 6058
imp 6059 89
imp 703 4360
imp 687 6061
all 6062
all 6063
imp 6064 89
imp 6060 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
s 5414
* 434 375
+ 6072 17
* 6071 6073
+ 375 6074
= 6075 469
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 467 6080
imp 6081 89
* 4754 112
s 6083
* 4753 526
+ 6085 127
* 6084 6086
+ 526 6087
= 6088 528
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 525 6093
imp 6094 89
imp 535 6095
imp 518 6096
all 6097
all 6098
imp 6099 89
imp 6082 6100
imp 6101 89
s 319
* 313 127
+ 6104 5
* 6103 6105
+ 127 6106
spec 6068 6107 1142
= 25 434
imp 6109 89
all 6110
imp 6111 89
spec 3904 313 3905
= 128 434
imp 6114 89
all 6115
imp 6116 89
= 113 375
imp 6118 89
all 6119
imp 6120 89
imp 2090 121
imp 6121 6122
spec 1880 112 1881
spec 6123 313 6124
mp 1893 6125 1142
+ 1713 1
= 6127 434
imp 6128 89
all 6129
imp 6130 89
= 128 1713
imp 6132 89
all 6133
imp 6134 89
= 1512 1742
imp 6136 89
all 6137
imp 6138 89
+ 1742 1
= 6140 5
imp 6141 89
all 6142
imp 6143 89
imp 6144 2090
imp 6139 6145
= 3765 17
imp 6147 89
all 6148
imp 6149 89
imp 108 3769
imp 6150 6151
all 6152
spec 125 112 1142
spec 6153 1676 6154
spec 6146 313 6155
= 112 1676
imp 5091 2090
spec 110 112 1142
spec 6158 1676 6159
= 1 1713
spec 56 112 1142
refl 1676
law 6163
subst 6161 1676 112 6162 6164
mp 6157 6160 6165
mp 6135 6156 6166
= 230 294
imp 6168 89
all 6169
imp 6170 89
= 230 565
imp 6172 89
all 6173
imp 6174 89
= 6140 572
imp 6176 89
all 6177
imp 6178 89
imp 2090 6179
imp 6175 6180
= 230 567
imp 6182 89
all 6183
imp 6184 89
+ 945 1
= 6186 868
imp 6187 89
all 6188
imp 6189 89
imp 108 6190
imp 6185 6191
all 6192
= 6186 148
imp 6194 89
all 6195
imp 6196 89
imp 108 6197
imp 500 6198
all 6199
all 6200
spec 157 51 1142
spec 6201 168 6202
spec 6193 112 6203
spec 6181 112 6204
spec 234 17 1142
mp 6171 6205 6206
mp 1511 6207 1593
mp 6131 6167 6208
mp 6117 6126 6209
mp 6112 6113 6210
mp 467 1142 6211
* 1 6105
+ 6213 127
* 6214 314
+ 6215 5
= 6107 6216
spec 6077 6214 1142
s 477
* 6219 6073
+ 375 6220
* 1 6073
+ 6222 375
* 6223 435
+ 6224 17
= 6221 6225
s 5295
* 2612 519
+ 6228 5
* 6227 6229
+ 519 6230
* 1 6229
+ 6232 519
* 6233 2613
+ 6234 5
= 6231 6235
all 6236
s 5314
* 4753 17
+ 6239 5
* 6238 6240
+ 17 6241
* 1 6240
+ 6243 17
* 6244 4754
+ 6245 5
= 6242 6246
all 6247
all 6248
spec 462 313 1142
spec 6249 127 6250
spec 6237 5 6251
spec 6226 1 6252
mp 6217 6218 6253
intro 6254
mp 6079 6212 6255
intro 6256
mp 6082 1142 6257
= 5361 6087
imp 6259 89
all 6260
imp 6261 89
* 2982 1
= 6263 5
imp 6264 89
all 6265
imp 6266 89
+ 694 5
= 6268 2988
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 2986 6273
imp 6274 89
imp 6267 6275
imp 2995 6276
+ 6228 112
* 6021 6278
= 169 3984
imp 6280 89
all 6281
imp 6282 89
+ 3989 17
= 727 6284
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
imp 6283 6289
imp 6290 89
* 3984 1
= 6292 5
imp 6293 89
all 6294
imp 6295 89
+ 727 5
= 6297 6284
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6283 6302
imp 6303 89
imp 6296 6304
imp 6291 6305
all 6306
* 2539 1
= 6308 5
imp 6309 89
all 6310
imp 6311 89
+ 2176 5
= 6313 2545
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 2543 6318
imp 6319 89
imp 6312 6320
imp 2552 6321
all 6322
all 6323
= 2299 469
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 467 6329
imp 6330 89
+ 2299 5
= 6332 469
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 467 6337
imp 6338 89
imp 481 6339
imp 6331 6340
all 6341
all 6342
all 6343
spec 495 519 1142
spec 6344 375 6345
spec 6324 5 6346
spec 6307 1 6347
spec 6277 6279 6348
mp 535 6349 1142
= 5361 6084
imp 6351 89
all 6352
imp 6353 89
* 2121 526
s 6355
* 6356 127
s 6357
= 6263 6358
imp 6359 89
all 6360
imp 6361 89
* 6358 5
= 6263 6363
imp 6364 89
all 6365
imp 6366 89
imp 6362 6367
= 6292 17
imp 6369 89
all 6370
imp 6371 89
= 6292 69
imp 6373 89
all 6374
imp 6375 89
imp 6372 6376
all 6377
spec 263 3037 1142
spec 6378 6021 6379
spec 6368 6278 6380
= 7 519
imp 6382 89
all 6383
imp 6384 89
* 6 526
s 6386
* 6387 1
= 6388 6358
imp 6389 89
all 6390
imp 6391 89
imp 6385 6392
spec 6393 5 1142
mp 518 6394 1142
mp 6354 6381 6395
mp 6262 6350 6396
intro 6397
intro 6398
gen 6399
gen 6400
mp 6099 6258 6401
intro 6402
mp 6102 6108 6403
intro 6404
mp 6070 1142 6405
intro 6406
gen 6407
mp 6029 6052 6408
intro 6409
dne 6410
intro 6411
intro 6412
intro 6413
gen 6414
gen 6415
gen 6416
gen 6417
mp 559 6014 6418
intro 6419
mp 467 1142 1142
intro 6421
intro 6422
mp 475 1142 6423
intro 6424
dne 6425
mp 467 1142 6426
mp 473 1142 1142
intro 6428
intro 6429
mp 475 1142 6430
intro 6431
dne 6432
+ 519 17
= 6434 6053
imp 6435 89
all 6436
imp 6437 89
= 5295 17
imp 6439 89
all 6440
+ 526 112
+ 4759 127
= 6442 6443
imp 6444 89
all 6445
imp 6446 89
* 8 2613
+ 6448 112
= 6434 6449
spec 6445 8 1142
* 18 4754
+ 6452 127
= 1331 6453
* 5 2613
+ 6455 112
= 1 526
refl 519
law 6458
subst 6457 519 6456 1142 6459
* 17 4754
+ 6461 127
+ 6462 1
= 6463 6453
= 1 112
* 4754 5
= 1 6466
refl 5295
law 6468
subst 6467 5295 17 1142 6469
refl 17
law 6471
subst 6465 17 5295 6470 6472
+ 6462 6466
= 6474 1
* 127 375
* 1 6476
* 1 375
* 5 6476
* 5 375
+ 6480 112
+ 6479 6481
+ 5 6482
+ 6478 6483
+ 6477 6484
+ 1 6485
= 1 6453
= 6453 1
+ 6479 6480
+ 5 6489
+ 6478 6490
+ 6477 6491
+ 1 6492
+ 6493 112
* 375 519
* 5 6495
* 5 519
* 17 6495
* 17 519
+ 6498 6499
+ 17 6500
+ 6497 6501
+ 6496 6502
+ 5 6503
+ 6504 127
= 6505 1
+ 6492 112
+ 1 6507
+ 6503 127
+ 5 6509
= 6510 8
= 6509 1
+ 6491 112
+ 6477 6513
+ 6502 127
+ 6496 6515
+ 6496 1
= 6516 6517
= 6515 1
+ 6490 112
+ 6478 6520
+ 6501 127
+ 6497 6522
+ 6497 1
= 6523 6524
= 6522 1
+ 6489 112
+ 5 6527
+ 6500 127
+ 17 6529
= 6530 25
+ 6500 1
+ 6499 1
+ 6498 6533
= 6532 6534
* 519 526
* 112 6536
+ 6537 5
+ 6538 1
+ 6537 8
= 6539 6540
all 6541
spec 23 6479 1142
spec 6542 6480 6543
spec 6535 112 6544
refl 6528
law 6546
subst 6531 6527 6482 6545 6547
+ 6501 1
+ 17 6532
= 6549 6550
spec 1368 6489 1369
spec 6551 112 6552
subst 6526 6528 6483 6548 6553
refl 6521
law 6555
subst 6525 6520 6483 6554 6556
+ 6502 1
+ 6497 6549
= 6558 6559
* 17 526
+ 6561 5
+ 6562 1
+ 6561 8
= 6563 6564
all 6565
spec 23 6478 1142
spec 6566 6490 6567
spec 6560 112 6568
subst 6519 6521 6484 6557 6569
refl 6514
law 6571
subst 6518 6513 6484 6570 6572
+ 6503 1
+ 6496 6558
= 6574 6575
* 17 6536
+ 6577 5
+ 6578 1
+ 6577 8
= 6579 6580
all 6581
spec 23 6477 1142
spec 6582 6491 6583
spec 6576 112 6584
subst 6512 6514 6485 6573 6585
refl 6508
law 6587
subst 6511 6507 6485 6586 6588
+ 6504 1
+ 5 6574
= 6590 6591
spec 22 6492 1178
spec 6592 112 6593
subst 6506 6508 6486 6589 6594
= 6453 3581
= 6452 1
+ 6476 375
+ 51 6598
* 13 6599
+ 6495 519
+ 51 6601
* 1156 6602
= 6603 1
+ 6477 6478
+ 1 6605
+ 6606 6490
+ 6496 6497
+ 5 6608
+ 6609 6501
= 6610 1
+ 6605 6490
+ 1 6612
+ 6608 6501
+ 5 6614
= 6615 8
+ 6608 1
+ 6496 6524
= 6617 6618
spec 6582 6478 6583
spec 6619 6490 6620
refl 6613
law 6622
subst 6616 6612 6492 6621 6623
+ 6609 1
+ 5 6617
= 6625 6626
spec 22 6605 1178
spec 6627 6490 6628
subst 6611 6613 6493 6624 6629
* 1 6599
* 5 6599
+ 6631 6632
* 5 6602
* 17 6602
+ 6634 6635
= 6636 1
+ 6606 6632
+ 6609 6635
= 6639 6625
= 6635 1
* 5 6598
+ 1276 6642
* 17 6601
+ 1278 6644
= 6645 1
+ 5 6642
+ 17 6644
= 6648 25
+ 6495 1
* 17 6650
+ 6498 70
= 6651 6652
spec 1300 6476 1301
spec 6653 375 6654
refl 6647
law 6656
subst 6649 6642 6489 6655 6657
+ 1 6644
= 6645 6659
refl 6643
law 6661
subst 6660 1276 5 1289 6662
subst 6646 6647 6490 6658 6663
spec 1296 6598 1302
subst 6641 6643 6490 6664 6665
refl 6638
law 6667
subst 6640 6632 6490 6666 6668
+ 1 6635
= 6636 6670
= 6634 1
* 1 6598
+ 52 6673
* 5 6601
+ 1276 6675
= 6676 1
+ 1 6673
+ 5 6675
= 6679 8
* 5 6650
+ 6496 59
= 6681 6682
spec 74 1 1142
spec 73 6476 6684
spec 6683 375 6685
refl 6678
law 6687
subst 6680 6673 6605 6686 6688
+ 1 6675
= 6676 6690
spec 53 1 1142
refl 6674
law 6693
subst 6691 52 1 6692 6694
subst 6677 6678 6606 6689 6695
= 1271 1277
spec 73 51 6684
spec 6697 6598 6698
subst 6672 6674 6606 6696 6699
refl 6633
law 6701
subst 6671 6631 6606 6700 6702
subst 6637 6638 6607 6669 6703
* 1156 1
+ 59 70
= 6705 6706
spec 80 1 1142
spec 79 5 6708
spec 6707 6599 6709
subst 6604 6633 6607 6704 6710
subst 6604 6607 6493 6630 6711
* 13 2613
* 1156 4754
= 6714 6705
= 4754 1
+ 6598 51
+ 6601 51
= 6718 1
+ 51 375
+ 6476 6720
+ 6495 230
+ 51 6650
= 6722 6723
+ 6536 8
+ 6536 1
+ 5 6726
= 6725 6727
all 6728
spec 34 6476 1142
spec 6729 51 6730
spec 6724 375 6731
+ 375 51
+ 6476 6733
+ 519 51
+ 6495 6735
= 6736 6650
+ 1 519
= 3765 6738
spec 15 375 1142
spec 6739 51 6740
refl 6734
law 6742
subst 6737 6733 6720 6741 6743
+ 6601 1
+ 6495 3765
= 6745 6746
+ 6536 5
+ 6748 1
= 6749 6725
all 6750
spec 23 6476 1142
spec 6751 375 6752
spec 6747 51 6753
subst 6719 6734 6721 6744 6754
subst 6719 6721 6599 6732 6755
s 6598
= 1 6718
+ 6598 0
s 6759
+ 6601 0
s 6761
= 6762 193
add0 6598
law 6764
refl 6760
law 6766
subst 6763 6759 6598 6765 6767
addS 6598 0
law 6769
subst 6719 6760 6757 6768 6770
refl 6717
law 6772
subst 6758 6717 6757 6771 6773
= 4754 193
= 4753 1
* 3574 375
* 6720 519
= 6778 1
+ 375 6476
spec 6739 6476 6740
+ 1742 6476
* 51 519
+ 6783 6495
+ 1 6495
= 6784 6785
spec 56 375 1142
refl 6782
law 6788
subst 6786 1742 375 6787 6789
* 6720 1
* 375 1
+ 55 6792
= 6791 6793
* 1159 1
+ 55 59
= 6795 6796
all 6797
spec 80 51 1142
spec 6798 127 6799
spec 6794 375 6800
subst 6779 6782 6780 6790 6801
subst 6779 6780 6598 6781 6802
* 1 519
= 4753 6804
= 567 1
= 1512 5454
spec 15 127 1142
spec 6807 51 6808
= 1 6733
= 6733 1
+ 375 0
s 6812
= 6813 193
add0 127
law 6815
refl 3608
law 6817
subst 6814 3607 127 6816 6818
addS 127 0
law 6820
subst 6811 3608 565 6819 6821
refl 3602
law 6823
subst 6810 3602 565 6822 6824
subst 6806 3602 3574 6809 6825
refl 2612
law 6827
subst 6805 565 3574 6826 6828
subst 6776 6777 6598 6803 6829
refl 2613
law 6831
subst 6775 2612 6598 6830 6832
subst 6716 6757 6717 6774 6833
subst 6716 6717 6599 6756 6834
refl 6713
law 6836
subst 6715 2613 6599 6835 6837
= 6452 4759
refl 6448
law 6840
subst 6839 8 13 1145 6841
subst 6597 6713 6600 6838 6842
subst 6597 6600 6493 6712 6843
refl 6449
law 6845
subst 6596 6448 6493 6844 6846
subst 6488 6494 6486 6595 6847
subst 6487 6449 6486 6848 6846
+ 6483 6606
+ 6499 127
+ 6498 6851
+ 17 6852
+ 6853 6609
= 6854 1
+ 6478 6482
+ 6477 6856
+ 1 6857
+ 5 6858
+ 6497 6852
+ 6496 6860
+ 5 6861
+ 17 6862
= 6863 1
+ 5 6857
+ 1 6865
+ 17 6861
+ 5 6867
= 6868 8
= 6867 1
+ 5 6856
+ 6477 6871
+ 17 6860
+ 6496 6873
= 6874 6517
+ 17 6524
+ 6497 25
= 6876 6877
spec 1221 6478 1222
spec 6878 6482 6879
refl 6872
law 6881
subst 6875 6871 6484 6880 6882
+ 17 6517
+ 6496 25
= 6884 6885
spec 1221 6477 1222
spec 6886 6856 6887
subst 6870 6872 6485 6883 6888
refl 6866
law 6890
subst 6869 6865 6485 6889 6891
spec 32 6857 1356
subst 6864 6866 6486 6892 6893
+ 6482 6606
+ 5 6895
+ 6852 6609
+ 17 6897
= 6898 25
= 6897 1
+ 6478 6481
+ 6477 6901
+ 1 6902
+ 6479 6903
+ 6497 6851
+ 6496 6905
+ 5 6906
+ 6498 6907
= 6908 1
+ 6479 6902
+ 1 6910
+ 6498 6906
+ 5 6912
= 6913 8
= 6912 1
+ 6479 6901
+ 6477 6916
+ 6498 6905
+ 6496 6918
= 6919 6517
+ 6498 6524
+ 6498 1
+ 6497 6922
= 6921 6923
+ 6537 1
+ 5 6925
= 6540 6926
all 6927
spec 34 6479 1142
spec 6928 6478 6929
spec 6924 6481 6930
refl 6917
law 6932
subst 6920 6916 6856 6931 6933
+ 6498 6517
+ 6496 6922
= 6935 6936
spec 6928 6477 6929
spec 6937 6901 6938
subst 6915 6917 6857 6934 6939
refl 6911
law 6941
subst 6914 6910 6857 6940 6942
+ 6498 8
+ 5 6922
= 6944 6945
spec 6928 1 6929
spec 6946 6902 6947
subst 6909 6911 6858 6943 6948
+ 6481 6606
+ 6479 6950
+ 6851 6609
+ 6498 6952
= 6953 6922
= 6952 1
+ 6478 112
+ 6477 6956
+ 1 6957
+ 6480 6958
+ 6497 127
+ 6496 6960
+ 5 6961
+ 6499 6962
= 6963 1
+ 6480 6957
+ 1 6965
+ 6499 6961
+ 5 6967
= 6968 8
= 6967 1
+ 6480 6956
+ 6477 6971
+ 6499 6960
+ 6496 6973
= 6974 6517
+ 6499 6524
+ 6497 6533
= 6976 6977
* 112 526
+ 6979 8
+ 6979 1
+ 5 6981
= 6980 6982
all 6983
spec 34 6480 1142
spec 6984 6478 6985
spec 6978 112 6986
refl 6972
law 6988
subst 6975 6971 6901 6987 6989
+ 6499 6517
+ 6496 6533
= 6991 6992
spec 6984 6477 6985
spec 6993 6956 6994
subst 6970 6972 6902 6990 6995
refl 6966
law 6997
subst 6969 6965 6902 6996 6998
+ 6499 8
+ 5 6533
= 7000 7001
spec 6984 1 6985
spec 7002 6957 7003
subst 6964 6966 6903 6999 7004
+ 112 6606
+ 6480 7006
+ 127 6609
+ 6499 7008
= 7009 6533
= 7008 1
+ 112 6605
+ 1 7012
+ 127 6608
+ 5 7014
= 7015 8
= 7014 1
+ 112 6478
+ 6477 7018
+ 127 6497
+ 6496 7020
= 7021 6517
spec 3582 6478 3583
refl 7019
law 7024
subst 7022 7018 6956 7023 7025
+ 127 6517
+ 6496 128
= 7027 7028
+ 375 8
+ 5 1512
= 7030 7031
all 7032
spec 34 112 1142
spec 7033 6477 7034
spec 7029 6478 7035
subst 7017 7019 6957 7026 7036
refl 7013
law 7038
subst 7016 7012 6957 7037 7039
spec 7033 1 7034
spec 1340 6605 7041
subst 7011 7013 6958 7040 7042
refl 7007
law 7044
subst 7010 7006 6958 7043 7045
+ 6851 1
+ 6499 128
= 7047 7048
+ 6979 5
+ 7050 1
= 7051 6980
all 7052
spec 23 6480 1142
spec 7053 112 7054
spec 7049 6606 7055
subst 6955 7007 6959 7046 7056
subst 6955 6959 6903 7005 7057
refl 6951
law 7059
subst 6954 6950 6903 7058 7060
+ 6852 1
+ 6498 7047
= 7062 7063
spec 6542 6481 6543
spec 7064 6606 7065
subst 6900 6951 6904 7061 7066
subst 6900 6904 6858 6949 7067
refl 6896
law 7069
subst 6899 6895 6858 7068 7070
+ 6853 1
+ 17 7062
= 7072 7073
spec 1368 6482 1369
spec 7074 6606 7075
subst 6855 6896 6859 7071 7076
subst 6855 6859 6486 6894 7077
+ 6483 5295
+ 6853 6466
= 7080 7072
= 6466 1
* 6599 1
* 6602 5
= 7084 1
* 6598 1
+ 55 7086
* 6601 5
+ 812 7088
= 7089 1
+ 1 7086
+ 5 7088
= 7092 8
= 7088 1
* 6476 1
+ 7095 6792
* 6495 5
* 519 5
+ 7097 7098
= 7099 1
+ 6477 6792
+ 6496 7098
= 7102 6517
* 519 1
= 7104 6804
spec 66 375 1142
spec 7105 1 7106
refl 7101
law 7108
subst 7103 6792 6478 7107 7109
+ 1 7098
= 7099 7111
= 7097 1
* 127 6478
* 375 6497
= 7115 1
* 1 127
* 7117 375
* 6480 1
* 5 6792
= 7119 7120
spec 86 1 1142
spec 85 127 7122
spec 7121 375 7123
* 127 1
* 7125 375
* 375 5
* 7127 519
= 7128 6804
= 6792 6478
spec 66 127 1142
spec 7130 1 7131
refl 7126
law 7133
subst 7129 7125 7117 7132 7134
= 1 7128
* 7127 1
* 375 59
= 7137 7138
* 7098 1
* 519 59
= 7140 7141
all 7142
spec 86 127 1142
spec 7143 1 7144
spec 7139 375 7145
subst 7136 7126 7114 7146 7134
subst 7116 7126 7118 7135 7147
subst 7116 7118 6477 7124 7148
* 127 6792
* 375 7098
= 7151 6792
refl 7150
law 7153
subst 7152 6792 6478 7107 7154
* 6495 1
* 375 7104
= 7156 7157
spec 7143 375 7144
spec 7158 1 7159
subst 7113 7150 7114 7155 7160
subst 7113 7114 6477 7149 7161
refl 7096
law 7163
subst 7112 7095 6477 7162 7164
subst 7100 7101 6605 7110 7165
* 6601 1
+ 7156 7104
= 7167 7168
* 6748 1
* 6536 1
+ 7171 59
= 7170 7172
all 7173
spec 80 6476 1142
spec 7174 375 7175
spec 7169 1 7176
subst 7094 7096 6605 7166 7177
refl 7091
law 7179
subst 7093 7086 6605 7178 7180
+ 1 7088
= 7089 7182
spec 56 1 1142
refl 7087
law 7185
subst 7183 55 1 7184 7186
subst 7090 7091 6606 7181 7187
* 6602 1
+ 55 7167
= 7189 7190
spec 6798 6598 6799
spec 7191 1 7192
subst 7085 7087 6606 7188 7193
= 6466 64
subst 7195 2613 6599 6835 6469
subst 7082 7083 6606 7194 7196
refl 7079
law 7198
subst 7081 5295 6606 7197 7199
+ 1 6466
= 6474 7201
= 6462 1
= 6462 3581
= 6461 1
= 6461 70
refl 6455
law 7207
subst 7206 2613 6599 6835 7208
subst 7205 6632 6490 6666 7209
refl 6456
law 7211
subst 7204 6455 6490 7210 7212
subst 7203 6520 6483 6554 7213
+ 6456 5295
refl 7215
law 7216
subst 7202 6456 6483 7214 7217
subst 6475 7079 6850 7200 7218
subst 6475 6850 6486 7078 7219
subst 6475 6486 6449 6849 7220
subst 6464 5295 17 6473 7221
subst 6454 6456 519 6460 7222
mp 6450 6451 7223
intro 7224
mp 6447 1142 7225
intro 7226
gen 7227
mp 6441 1142 7228
intro 7229
dne 7230
mp 6438 1142 7231
intro 7232
gen 7233
mp 472 6433 7234
intro 7235
dne 7236
mp 486 6427 7237
intro 7238
intro 7239
intro 7240
gen 7241
gen 7242
gen 7243
gen 7244
gen 7245
mp 496 6420 7246
intro 7247
* 127 112
+ 7249 17
* 670 7250
+ 112 7251
= 7252 1
* 5 112
* 1 7254
* 17 112
* 1 7256
* 112 112
* 17 7258
* 1 7259
+ 17 7256
+ 5 7261
+ 7260 7262
+ 7257 7263
+ 7255 7264
+ 64 7265
* 5 7250
+ 7267 112
* 7268 565
+ 7269 17
= 1 7270
= 7270 1
+ 7260 7261
+ 7257 7273
+ 7255 7274
+ 64 7275
+ 7276 5
* 5 17
* 17 127
* 5 7279
* 112 127
* 5 7281
* 127 127
* 112 7283
* 5 7284
+ 112 7281
+ 7285 7286
+ 7282 7287
+ 7280 7288
+ 7278 7289
+ 7290 17
= 7291 1
+ 7275 5
+ 64 7293
+ 7289 17
+ 7278 7295
+ 7278 1
= 7296 7297
= 7295 1
+ 7274 5
+ 7255 7300
+ 7288 17
+ 7280 7302
+ 7280 1
= 7303 7304
= 7302 1
+ 7273 5
+ 7257 7307
+ 7287 17
+ 7282 7309
+ 7282 1
= 7310 7311
= 7309 1
+ 7261 5
+ 7260 7314
+ 7286 17
+ 7285 7316
+ 7285 1
= 7317 7318
= 7316 1
+ 5 7256
+ 17 7321
+ 112 25
= 7323 1365
spec 1341 5 1342
spec 7324 7256 7325
+ 7256 5
+ 17 7327
+ 7281 17
+ 112 7329
= 7330 113
+ 7281 1
+ 1 7281
= 7332 7333
spec 15 7256 1142
spec 7334 5 7335
refl 7328
law 7337
subst 7331 7327 7321 7336 7338
+ 7286 1
+ 112 7332
= 7340 7341
+ 3578 1
= 7343 1338
all 7344
spec 23 17 1142
spec 7345 7256 7346
spec 7342 5 7347
subst 7320 7328 7322 7339 7348
subst 7320 7322 7262 7326 7349
refl 7315
law 7351
subst 7319 7314 7262 7350 7352
+ 7287 1
+ 7285 7340
= 7354 7355
* 375 375
* 127 7357
* 17 7358
+ 7359 5
+ 7360 1
+ 7359 8
= 7361 7362
all 7363
spec 23 7260 1142
spec 7364 7261 7365
spec 7356 5 7366
subst 7313 7315 7263 7353 7367
refl 7308
law 7369
subst 7312 7307 7263 7368 7370
+ 7288 1
+ 7282 7354
= 7372 7373
* 17 6476
+ 7375 5
+ 7376 1
+ 7375 8
= 7377 7378
all 7379
spec 23 7257 1142
spec 7380 7273 7381
spec 7374 5 7382
subst 7306 7308 7264 7371 7383
refl 7301
law 7385
subst 7305 7300 7264 7384 7386
+ 7289 1
+ 7280 7372
= 7388 7389
* 112 375
* 17 7391
+ 7392 5
+ 7393 1
+ 7392 8
= 7394 7395
all 7396
spec 23 7255 1142
spec 7397 7274 7398
spec 7390 5 7399
subst 7299 7301 7265 7387 7400
refl 7294
law 7402
subst 7298 7293 7265 7401 7403
+ 7290 1
+ 7278 7388
= 7405 7406
+ 7327 1
+ 7256 8
= 7408 7409
all 7410
spec 23 64 1142
spec 7411 7275 7412
spec 7407 5 7413
subst 7292 7294 7266 7404 7414
= 7270 42
= 7269 1
+ 7257 17
+ 64 7418
* 7419 3572
+ 7282 112
+ 7278 7421
* 7422 3574
= 7423 1
+ 64 7255
+ 7425 7274
+ 7278 7280
+ 7427 1
+ 7278 7304
= 7428 7429
spec 7411 7255 7412
spec 7430 7274 7431
* 64 3572
* 7418 3572
+ 7433 7434
* 7278 3574
* 7421 3574
+ 7436 7437
= 7438 1
+ 7425 7434
+ 7427 7437
= 7441 7428
= 7437 1
+ 7257 7260
+ 7444 7261
+ 7282 7285
+ 7446 1
+ 7282 7318
= 7447 7448
spec 7380 7260 7381
spec 7449 7261 7450
* 7257 3572
* 17 3572
+ 7452 7453
* 7282 3574
* 112 3574
+ 7455 7456
= 7457 1
+ 7444 7453
+ 7446 7456
= 7460 7447
= 7456 1
+ 1278 7256
* 112 51
+ 7464 7281
= 7465 7333
spec 53 17 1142
refl 7463
law 7468
subst 7466 1278 17 7467 7469
* 112 230
+ 7464 252
= 7471 7472
* 127 8
* 127 5
+ 7475 7125
= 7474 7476
all 7477
spec 74 17 1142
spec 7478 51 7479
spec 7473 112 7480
subst 7462 7463 7261 7470 7481
refl 7459
law 7483
subst 7461 7453 7261 7482 7484
+ 1 7456
= 7457 7486
= 7455 1
* 7257 51
* 7257 112
+ 7489 7490
* 7282 51
* 7282 127
+ 7492 7493
= 7494 1
+ 7257 7490
+ 7282 7493
= 7497 7311
= 7493 1
* 7256 112
* 1 7500
* 7281 127
* 5 7502
= 7503 59
* 7281 1
* 112 7125
= 7505 7506
* 7475 1
* 127 59
= 7508 7509
all 7510
spec 86 17 1142
spec 7511 112 7512
spec 7507 112 7513
refl 7501
law 7515
subst 7504 7500 7259 7514 7516
* 7282 1
* 5 7505
= 7518 7519
spec 85 7256 7122
spec 7520 112 7521
subst 7499 7501 7260 7517 7522
refl 7496
law 7524
subst 7498 7490 7260 7523 7525
+ 1 7493
= 7494 7527
spec 53 7257 1142
refl 7491
law 7530
subst 7528 7489 7257 7529 7531
subst 7495 7496 7444 7526 7532
* 7282 230
+ 7492 7518
= 7534 7535
* 7375 8
* 7375 5
* 7375 1
+ 7538 7539
= 7537 7540
all 7541
spec 74 7257 1142
spec 7542 51 7543
spec 7536 112 7544
subst 7488 7491 7444 7533 7545
refl 7454
law 7547
subst 7487 7452 7444 7546 7548
subst 7458 7459 7445 7485 7549
* 7421 1
+ 7518 252
= 7551 7552
* 7376 1
+ 7539 59
= 7554 7555
all 7556
spec 80 7257 1142
spec 7557 17 7558
spec 7553 3572 7559
subst 7443 7454 7445 7550 7560
subst 7443 7445 7274 7451 7561
refl 7440
law 7563
subst 7442 7434 7274 7562 7564
+ 1 7437
= 7438 7566
= 7436 1
* 64 51
* 64 112
+ 7569 7570
* 7278 51
* 7278 127
+ 7572 7573
= 7574 1
+ 64 7570
+ 7278 7573
= 7577 7297
* 7278 1
* 5 70
= 7579 7580
spec 85 5 7122
spec 7581 112 7582
refl 7576
law 7584
subst 7578 7570 7255 7583 7585
+ 1 7573
= 7574 7587
spec 53 64 1142
refl 7571
law 7590
subst 7588 7569 64 7589 7591
subst 7575 7576 7425 7586 7592
* 7278 230
+ 7572 7579
= 7594 7595
* 7256 8
* 7256 5
* 7256 1
+ 7598 7599
= 7597 7600
all 7601
spec 74 64 1142
spec 7602 51 7603
spec 7596 112 7604
subst 7568 7571 7425 7593 7605
refl 7435
law 7607
subst 7567 7433 7425 7606 7608
subst 7439 7440 7426 7565 7609
* 7422 1
+ 7579 7551
= 7611 7612
* 7327 1
+ 7599 59
= 7614 7615
all 7616
spec 80 64 1142
spec 7617 7418 7618
spec 7613 3572 7619
subst 7424 7435 7426 7610 7620
subst 7424 7426 7276 7432 7621
* 7419 294
* 7422 565
= 7624 7611
refl 7623
law 7626
subst 7625 294 3572 3621 7627
* 1 565
= 7269 7629
= 7268 1
+ 64 7257
+ 7632 17
+ 7278 7282
+ 7634 1
+ 7278 7311
= 7635 7636
spec 7411 7257 7412
spec 7637 17 7638
= 7268 1331
= 7267 1
* 1 7321
* 5 25
+ 7278 59
= 7643 7644
spec 73 5 6684
spec 7645 7256 7646
= 7267 59
= 7250 1
= 7250 42
= 7125 7117
spec 66 112 1142
spec 7651 17 7652
refl 452
law 7654
subst 7650 359 7256 7653 7655
subst 7649 7327 7321 7336 7656
refl 455
law 7658
subst 7648 452 7321 7657 7659
subst 7641 7642 7632 7647 7660
refl 456
law 7662
subst 7640 455 7632 7661 7663
subst 7631 7633 7419 7639 7664
refl 457
law 7666
subst 7630 456 7419 7665 7667
subst 7417 7623 7420 7628 7668
subst 7417 7420 7276 7622 7669
refl 458
law 7671
subst 7416 457 7276 7670 7672
subst 7272 7277 7266 7415 7673
subst 7271 458 7266 7674 7672
+ 7260 7321
+ 7257 7676
+ 7255 7677
+ 64 7678
+ 17 7679
+ 17 7281
+ 7285 7681
+ 7282 7682
+ 7280 7683
+ 7278 7684
+ 112 7685
= 7686 1
+ 17 7678
+ 64 7688
+ 112 7684
+ 7278 7690
= 7691 7297
= 7690 1
+ 17 7677
+ 7255 7694
+ 112 7683
+ 7280 7696
= 7697 7304
= 7696 1
+ 17 7676
+ 7257 7700
+ 112 7682
+ 7282 7702
= 7703 7311
= 7702 1
+ 7260 7322
+ 112 7681
+ 7285 7707
= 7708 7318
refl 7706
law 7710
subst 7709 7322 7262 7326 7711
+ 112 7318
+ 7285 113
= 7713 7714
spec 1341 7260 1342
spec 7715 7321 7716
subst 7705 7706 7263 7712 7717
refl 7701
law 7719
subst 7704 7700 7263 7718 7720
+ 112 7311
+ 7282 113
= 7722 7723
spec 1341 7257 1342
spec 7724 7676 7725
subst 7699 7701 7264 7721 7726
refl 7695
law 7728
subst 7698 7694 7264 7727 7729
+ 112 7304
+ 7280 113
= 7731 7732
spec 1341 7255 1342
spec 7733 7677 7734
subst 7693 7695 7265 7730 7735
refl 7689
law 7737
subst 7692 7688 7265 7736 7738
+ 112 7297
+ 7278 113
= 7740 7741
spec 1341 64 1342
spec 7742 7678 7743
subst 7687 7689 7266 7739 7744
= 7252 113
= 7251 1
* 1 112
+ 1 7748
+ 51 7749
* 7750 7321
* 5 127
+ 5 7752
+ 51 7753
* 7754 7681
= 7755 1
+ 7255 7444
+ 64 7757
+ 7321 7758
+ 7280 7446
+ 7278 7760
+ 7681 7761
= 7762 1
+ 7260 7256
+ 7257 7764
+ 7255 7765
+ 64 7766
+ 5 7767
+ 7285 7281
+ 7282 7769
+ 7280 7770
+ 7278 7771
+ 17 7772
= 7773 1
+ 5 7766
+ 64 7775
+ 17 7771
+ 7278 7777
= 7778 7297
= 7777 1
+ 5 7765
+ 7255 7781
+ 17 7770
+ 7280 7783
= 7784 7304
= 7783 1
+ 5 7764
+ 7257 7787
+ 17 7769
+ 7282 7789
= 7790 7311
+ 17 7318
+ 7285 25
= 7792 7793
spec 1221 7260 1222
spec 7794 7256 7795
refl 7788
law 7797
subst 7791 7787 7676 7796 7798
+ 17 7311
+ 7282 25
= 7800 7801
spec 1221 7257 1222
spec 7802 7764 7803
subst 7786 7788 7677 7799 7804
refl 7782
law 7806
subst 7785 7781 7677 7805 7807
+ 17 7304
+ 7280 25
= 7809 7810
spec 1221 7255 1222
spec 7811 7765 7812
subst 7780 7782 7678 7808 7813
refl 7776
law 7815
subst 7779 7775 7678 7814 7816
+ 17 7297
+ 7278 25
= 7818 7819
spec 1221 64 1222
spec 7820 7766 7821
subst 7774 7776 7679 7817 7822
+ 7256 7758
+ 5 7824
+ 7281 7761
+ 17 7826
= 7827 25
= 7826 1
+ 7256 7757
+ 64 7830
+ 7281 7760
+ 7278 7832
= 7833 7297
= 7832 1
+ 7256 7444
+ 7255 7836
+ 7281 7446
+ 7280 7838
= 7839 7304
= 7838 1
+ 7256 7260
+ 7257 7842
+ 7281 7285
+ 7282 7844
= 7845 7311
spec 7334 7260 7335
refl 7843
law 7848
subst 7846 7842 7764 7847 7849
+ 7281 7311
+ 7282 7332
= 7851 7852
+ 6476 8
+ 6476 1
+ 5 7855
= 7854 7856
all 7857
spec 34 7256 1142
spec 7858 7257 7859
spec 7853 7260 7860
subst 7841 7843 7765 7850 7861
refl 7837
law 7863
subst 7840 7836 7765 7862 7864
+ 7281 7304
+ 7280 7332
= 7866 7867
spec 7858 7255 7859
spec 7868 7444 7869
subst 7835 7837 7766 7865 7870
refl 7831
law 7872
subst 7834 7830 7766 7871 7873
+ 7281 7297
+ 7278 7332
= 7875 7876
spec 7858 64 7859
spec 7877 7757 7878
subst 7829 7831 7767 7874 7879
refl 7825
law 7881
subst 7828 7824 7767 7880 7882
+ 7681 1
+ 17 7332
= 7884 7885
spec 1368 7256 1369
spec 7886 7758 7887
subst 7763 7825 7768 7883 7888
subst 7763 7768 7679 7823 7889
* 51 7321
* 7749 7321
+ 7891 7892
* 51 7681
* 7753 7681
+ 7894 7895
= 7896 1
+ 7321 7892
+ 7681 7895
= 7899 7884
= 7895 1
+ 7255 7260
+ 7632 7902
+ 7280 7285
+ 7634 7904
= 7905 1
+ 7257 7902
+ 64 7907
+ 7282 7904
+ 7278 7909
= 7910 7297
+ 7282 7304
+ 7280 7311
= 7912 7913
+ 7375 1
+ 5 7915
= 7378 7916
all 7917
spec 34 7257 1142
spec 7918 7255 7919
spec 7914 7260 7920
refl 7908
law 7922
subst 7911 7907 7757 7921 7923
spec 7637 7902 7638
subst 7906 7908 7758 7924 7925
* 7748 7321
+ 7642 7927
* 5 7681
* 7752 7681
+ 7929 7930
= 7931 1
+ 7632 7927
+ 7634 7930
= 7934 7635
= 7930 1
* 7748 5
* 7748 7256
+ 7937 7938
* 7752 17
* 7752 7281
+ 7940 7941
= 7942 1
+ 7255 7938
+ 7280 7941
= 7945 7304
= 7941 1
* 112 7256
* 1 7948
* 127 7281
* 5 7950
= 7951 59
= 7950 1
* 359 112
* 7249 127
= 7955 7117
refl 7954
law 7957
subst 7956 359 7256 7653 7958
= 1 7955
* 7249 1
* 127 252
= 7961 7962
all 7139
spec 86 112 1142
spec 7964 17 7965
spec 7963 112 7966
subst 7960 7954 7948 7967 7958
subst 7953 7954 7500 7959 7968
subst 7953 7500 7259 7514 7969
refl 7949
law 7971
subst 7952 7948 7259 7970 7972
* 7752 1
* 5 7125
= 7974 7975
spec 85 112 7122
spec 7976 7256 7977
subst 7947 7949 7260 7973 7978
refl 7944
law 7980
subst 7946 7938 7260 7979 7981
+ 1 7941
= 7942 7983
= 7940 1
* 1 148
* 5 146
= 7987 59
spec 7651 5 7652
refl 7986
law 7990
subst 7988 148 7254 7989 7991
spec 7976 5 7977
subst 7985 7986 7255 7992 7993
refl 7939
law 7995
subst 7984 7937 7255 7994 7996
subst 7943 7944 7902 7982 7997
* 7752 25
+ 7940 7974
= 7999 8000
* 17 375
* 8002 8
* 8002 5
* 8002 1
+ 8004 8005
= 8003 8006
all 8007
spec 74 7748 1142
spec 8008 5 8009
spec 8001 7256 8010
subst 7936 7939 7902 7998 8011
refl 7933
law 8013
subst 7935 7927 7902 8012 8014
+ 1 7930
= 7931 8016
refl 7928
law 8018
subst 8017 7642 7632 7647 8019
subst 7932 7933 7903 8015 8020
* 7753 1
+ 59 7974
= 8022 8023
spec 79 7748 6708
spec 8024 7321 8025
subst 7901 7928 7903 8021 8026
subst 7901 7903 7758 7926 8027
refl 7898
law 8029
subst 7900 7892 7758 8028 8030
+ 1 7895
= 7896 8032
= 7894 1
* 51 7256
+ 812 8035
* 51 7281
+ 945 8037
= 8038 1
+ 5 8035
+ 17 8037
= 8041 25
spec 56 7256 1142
refl 8040
law 8044
subst 8042 8035 7256 8043 8045
+ 1 8037
= 8038 8047
spec 56 5 1142
refl 8036
law 8050
subst 8048 812 5 8049 8051
subst 8039 8040 7321 8046 8052
* 51 25
+ 945 55
= 8054 8055
* 51 8
+ 812 55
= 8057 8058
all 8059
spec 74 51 1142
spec 8060 5 8061
spec 8056 7256 8062
subst 8034 8036 7321 8053 8063
refl 7893
law 8065
subst 8033 7891 7321 8064 8066
subst 7897 7898 7759 8031 8067
* 7754 1
+ 55 8022
= 8069 8070
spec 6798 7749 6799
spec 8071 7321 8072
subst 7756 7893 7759 8068 8073
subst 7756 7759 7679 7890 8074
* 7750 452
* 7754 7250
= 8077 8069
refl 8076
law 8079
subst 8078 452 7321 7657 8080
* 1 7250
= 7251 8082
= 670 1
+ 7749 51
+ 7753 51
= 8086 1
+ 51 7748
+ 1 8088
spec 1163 7748 1165
+ 7748 51
+ 1 8091
+ 7752 51
+ 5 8093
= 8094 8
+ 7752 1
+ 1 7752
= 8096 8097
spec 15 7748 1142
spec 8098 51 8099
refl 8092
law 8101
subst 8095 8091 8088 8100 8102
+ 7753 1
+ 5 8096
= 8104 8105
spec 22 7748 1178
spec 8106 51 8107
subst 8087 8092 8089 8103 8108
subst 8087 8089 7750 8090 8109
s 7749
= 1 8086
+ 7749 0
s 8113
+ 7753 0
s 8115
= 8116 193
add0 7749
law 8118
refl 8114
law 8120
subst 8117 8113 7749 8119 8121
addS 7749 0
law 8123
subst 8087 8114 8111 8122 8124
refl 8085
law 8126
subst 8112 8085 8111 8125 8127
= 670 193
= 572 1
* 3572 1
* 3574 5
= 8132 1
+ 55 252
+ 812 7475
= 8135 1
+ 1 252
+ 5 7475
= 8138 8
spec 7651 1 7652
refl 8137
law 8141
subst 8139 252 7748 8140 8142
+ 1 7475
= 8135 8144
refl 8134
law 8146
subst 8145 55 1 7184 8147
subst 8136 8137 7749 8143 8148
* 3574 1
+ 55 7125
= 8150 8151
spec 6798 112 6799
spec 8152 1 8153
subst 8133 8134 7749 8149 8154
= 572 64
refl 299
law 8157
subst 8156 294 3572 3621 8158
subst 8130 8131 7749 8155 8159
refl 451
law 8161
subst 8129 299 7749 8160 8162
subst 8084 8111 8085 8128 8163
subst 8084 8085 7750 8110 8164
refl 453
law 8166
subst 8083 451 7750 8165 8167
subst 7747 8076 7751 8081 8168
subst 7747 7751 7679 8075 8169
refl 454
law 8171
subst 7746 453 7679 8170 8172
subst 7253 7680 7266 7745 8173
subst 7253 7266 458 7675 8174
gen 8175
gen 8176
gen 8177
gen 8178
mp 463 7248 8179
intro 8180
imp 430 6025
all 8182
imp 8183 89
all 8184
imp 8185 89
imp 204 8186
all 8187
spec 8187 1 1142
mp 92 8189 3736
intro 8190
imp 298 6025
all 8192
imp 8193 89
all 8194
imp 8195 89
imp 219 8196
imp 8187 8197
all 8198
= 7 0
imp 8200 89
all 8201
imp 8202 89
imp 8203 441
all 8204
imp 8205 89
all 8206
imp 8207 89
imp 97 8208
ind 8187
* 6 112
s 8211
* 8212 1
* 314 0
s 8214
= 8213 8215
imp 8216 89
all 8217
imp 8218 89
imp 8203 8219
all 8220
spec 8206 0 1142
spec 181 1 1142
imp 97 186
imp 4627 8224
imp 108 785
imp 781 8226
all 8227
spec 125 193 1142
spec 8228 0 8229
spec 8225 1 8230
mp 8203 8231 1142
mp 97 8232 3916
mp 180 8223 8233
intro 8234
dne 8235
intro 8236
gen 8237
mp 8221 8222 8238
intro 8239
intro 8240
mp 8209 8210 8241
spec 5254 5 5255
mp 102 8243 5257
mp 219 8244 1142
mp 204 1142 8245
= 7 565
imp 8247 89
all 8248
imp 8249 89
* 4754 17
s 8251
= 6035 8252
imp 8253 89
all 8254
imp 8255 89
imp 8250 8256
all 8257
imp 8258 89
all 8259
imp 8260 89
* 391 5
= 8262 6227
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
= 113 112
imp 8269 89
all 8270
imp 8271 89
* 521 5
= 8273 6238
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 6018 8280
imp 1511 8281
imp 4752 8282
imp 4745 8283
imp 4298 4802
imp 243 8285
all 8286
* 689 5
s 6263
= 8288 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 219 8296
imp 4883 8297
imp 8287 8298
imp 4798 8299
all 8300
= 230 526
imp 8302 89
all 8303
imp 8304 89
= 59 694
imp 8306 89
all 8307
imp 8308 89
imp 374 8309
imp 243 8310
all 8311
* 722 5
* 2012 1
s 8314
= 8313 8315
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 219 8322
imp 386 8323
imp 8312 8324
imp 8305 8325
all 8326
all 8327
spec 407 112 1142
spec 8328 17 8329
spec 8301 17 8330
spec 8284 5 8331
mp 370 8332 1142
mp 382 8333 1142
spec 92 17 1142
mp 8272 8334 8335
mp 744 8336 1142
= 7 567
imp 8338 89
all 8339
imp 8340 89
* 6356 17
s 8342
= 6388 8343
imp 8344 89
all 8345
imp 8346 89
imp 8341 8347
all 8348
imp 8349 89
all 8350
imp 8351 89
= 7 2121
imp 8353 89
all 8354
imp 8355 89
* 5007 1
* 5038 17
s 8358
= 8357 8359
imp 8360 89
all 8361
imp 8362 89
imp 8356 8363
all 8364
imp 8365 89
all 8366
imp 8367 89
* 127 8343
+ 8369 17
* 6356 8370
s 8371
= 6388 8372
imp 8373 89
all 8374
imp 8375 89
imp 8341 8376
all 8377
* 17 6227
+ 8379 1
spec 8366 8380 1142
* 722 1
= 8382 5
imp 8383 89
all 8384
imp 8385 89
s 6466
* 6084 8387
* 112 8387
+ 8389 5
* 4754 8390
s 8391
= 1 8372
* 6356 1
s 8394
* 127 8395
+ 8396 1
* 6356 8397
s 8398
* 6358 8395
= 8399 8400
* 5038 1
s 8402
* 5 8403
+ 8404 1
* 5038 8405
s 8406
* 5038 5
s 8408
* 8409 8403
= 8407 8410
all 8411
spec 418 4754 1142
spec 8412 112 8413
spec 8401 5 8414
refl 8392
law 8416
subst 8393 8392 8388 8415 8417
= 1 127
imp 8419 89
* 6358 8343
= 6388 8421
imp 8422 89
all 8423
imp 8424 89
* 5038 375
s 8426
= 8382 8427
imp 8428 89
all 8429
imp 8430 89
* 8427 5
= 8382 8432
imp 8433 89
all 8434
imp 8435 89
imp 8431 8436
= 6308 17
imp 8438 89
all 8439
imp 8440 89
= 6308 69
imp 8442 89
all 8443
imp 8444 89
imp 8441 8445
all 8446
* 193 519
s 8448
spec 263 8449 1142
spec 8447 6084 8450
spec 8437 8387 8451
= 7 375
imp 8453 89
all 8454
imp 8455 89
= 8357 8427
imp 8457 89
all 8458
imp 8459 89
imp 6385 8460
spec 8461 1 1142
spec 210 1 1142
spec 209 127 8463
spec 228 1 1142
spec 227 127 8465
mp 8341 8466 1142
mp 1535 8464 8467
mp 8420 8468 1142
mp 8456 8462 8469
mp 6392 8452 8470
mp 8425 1142 8471
intro 8472
* 5038 112
s 8474
* 8427 8475
= 8357 8476
imp 8477 89
all 8478
imp 8479 89
subst 1090 1 127 1142 3221
* 2121 694
s 8482
* 8483 1
= 8484 5
imp 8485 89
all 8486
imp 8487 89
* 8387 6084
= 1 8421
* 6358 1
* 1 6358
= 8491 8492
spec 66 6084 1142
spec 8493 8387 8494
refl 8388
law 8496
subst 8490 8388 8489 8495 8497
* 1978 1
= 8499 8343
imp 8500 89
all 8501
imp 8502 89
= 8484 8475
imp 8504 89
all 8505
imp 8506 89
* 8475 5
= 8484 8508
imp 8509 89
all 8510
imp 8511 89
imp 8507 8512
* 2159 727
s 8514
* 8515 1
= 8516 17
imp 8517 89
all 8518
imp 8519 89
= 8516 69
imp 8521 89
all 8522
imp 8523 89
imp 8520 8524
all 8525
spec 263 1939 1142
spec 8526 8387 8527
spec 8513 6084 8528
* 1939 17
= 8530 8387
spec 8501 17 1142
mp 8531 8532 1142
intro 8533
mp 8503 8529 8534
subst 8488 8489 8388 8498 8535
subst 8480 127 1 8481 8536
mp 8425 1142 8537
intro 8538
mp 8420 8473 8539
intro 8540
dne 8541
subst 8386 8388 8392 8418 8542
intro 8543
gen 8544
mp 8378 8381 8545
intro 8546
mp 8368 1142 8547
intro 8548
gen 8549
mp 8265 1142 8550
intro 8551
dne 8552
mp 8352 1142 8553
intro 8554
gen 8555
mp 8268 8337 8556
intro 8557
dne 8558
mp 8261 1142 8559
intro 8560
gen 8561
mp 8185 8246 8562
intro 8563
dne 8564
intro 8565
intro 8566
gen 8567
mp 8199 8242 8568
mp 8188 8191 8569
intro 8570
intro 8571
gen 8572
gen 8573
mp 450 8181 8574
intro 8575
s 148
* 17 8577
+ 8578 5
* 112 8579
s 8580
= 8581 1
* 17 17
* 5 8583
* 1 8584
+ 1263 7278
+ 8585 8586
+ 51 8587
s 359
* 8589 8577
= 1 8590
= 8590 1
+ 51 7278
+ 51 1263
* 8593 8594
+ 51 7256
+ 51 7254
* 8596 8597
= 8598 1
+ 8585 7278
+ 8594 8600
* 5 7259
+ 8602 7256
+ 8597 8603
= 8604 1
+ 1263 8600
+ 51 8606
+ 7254 8603
+ 51 8608
= 8609 230
+ 8602 1
+ 7254 8611
+ 7254 1
+ 8602 8613
= 8612 8614
+ 7279 8
+ 7279 1
+ 5 8617
= 8616 8618
all 8619
spec 34 1263 1142
spec 8620 8585 8621
spec 8615 7278 8622
refl 8607
law 8624
subst 8610 8606 8587 8623 8625
+ 8597 1
+ 51 8613
= 8627 8628
spec 3593 1263 3594
spec 8629 8600 8630
subst 8605 8607 8588 8626 8631
* 51 8594
* 7278 8594
+ 8633 8634
* 51 8597
* 7256 8597
+ 8636 8637
= 8638 1
+ 8594 8634
+ 8597 8637
= 8641 8627
= 8637 1
+ 7278 8585
+ 7256 1
+ 1 7256
= 8645 8646
spec 15 7278 1142
spec 8647 8585 8648
* 7278 1263
+ 7572 8650
* 7256 51
* 7256 7254
+ 8652 8653
= 8654 1
+ 7278 8650
+ 7256 8653
= 8657 8645
= 8653 1
* 1 8583
* 5 8660
* 5 7258
* 17 8662
= 8663 1
* 64 8583
spec 7581 8583 7582
* 59 8583
* 69 7258
* 1 7258
= 8668 8669
refl 8667
law 8671
subst 8670 59 64 1266 8672
= 1 8668
* 148 1
* 112 59
= 8675 8676
all 8677
spec 86 5 1142
spec 8678 1 8679
spec 84 8583 8680
subst 8674 8667 8661 8681 8672
subst 8664 8667 8665 8673 8682
subst 8664 8665 8585 8666 8683
* 17 1263
* 5 8685
* 112 7254
* 17 8687
= 8688 70
= 8687 1
* 1263 17
* 7254 1
* 5 252
= 8692 8693
spec 85 17 7122
spec 8694 17 8695
* 70 17
* 148 112
= 8698 7748
= 252 7748
spec 66 17 1142
spec 8700 1 8701
refl 8697
law 8703
subst 8699 70 1263 8702 8704
= 1 8698
spec 7511 1 7512
spec 8677 17 8707
subst 8706 8697 8685 8708 8704
subst 8690 8697 8691 8705 8709
subst 8690 8691 8660 8696 8710
refl 8686
law 8712
subst 8689 8685 8660 8711 8713
* 17 252
= 7599 8715
spec 8678 17 8679
spec 8716 1263 8717
subst 8659 8686 8661 8714 8718
subst 8659 8661 8585 8684 8719
refl 8656
law 8721
subst 8658 8650 8585 8720 8722
+ 1 8653
= 8654 8724
spec 53 7278 1142
refl 8651
law 8727
subst 8725 7572 7278 8726 8728
subst 8655 8656 8644 8723 8729
* 7256 230
+ 8652 7599
= 8731 8732
* 7281 8
* 7281 5
+ 8735 7505
= 8734 8736
all 8737
spec 74 7278 1142
spec 8738 51 8739
spec 8733 1263 8740
subst 8643 8651 8644 8730 8741
subst 8643 8644 8600 8649 8742
refl 8640
law 8744
subst 8642 8634 8600 8743 8745
+ 1 8637
= 8638 8747
= 8636 1
* 51 51
* 51 1263
+ 8750 8751
* 51 7254
+ 8750 8753
= 8754 1
+ 51 8751
+ 51 8753
= 8757 230
spec 56 1263 1142
refl 8756
law 8760
subst 8758 8751 1263 8759 8761
+ 1 8753
= 8754 8763
spec 56 51 1142
refl 8752
law 8766
subst 8764 8750 51 8765 8767
subst 8755 8756 8594 8762 8768
* 51 230
+ 8750 55
= 8770 8771
spec 8060 51 8061
spec 8772 1263 8773
subst 8749 8752 8594 8769 8774
refl 8635
law 8776
subst 8748 8633 8594 8775 8777
subst 8639 8640 8601 8746 8778
* 8596 1
+ 55 7599
= 8780 8781
spec 6798 7278 6799
spec 8782 8594 8783
subst 8599 8635 8601 8779 8784
subst 8599 8601 8588 8632 8785
* 8593 409
* 8596 8577
= 8788 8780
= 8577 1
+ 1263 51
+ 1 7254
= 8613 8792
spec 15 1263 1142
spec 8793 51 8794
s 1263
+ 7254 51
= 1 8797
= 8797 1
+ 1263 0
s 8800
+ 7254 0
s 8802
= 8803 193
add0 1263
law 8805
refl 8801
law 8807
subst 8804 8800 1263 8806 8808
addS 1263 0
law 8810
subst 8799 8801 8796 8809 8811
refl 8791
law 8813
subst 8798 8791 8796 8812 8814
= 8577 193
refl 409
law 8817
subst 8816 70 1263 8702 8818
subst 8790 8796 8791 8815 8819
subst 8790 8791 8594 8795 8820
refl 8787
law 8822
subst 8789 409 8594 8821 8823
* 1 8577
= 8590 8825
= 8589 1
+ 7278 51
spec 8647 51 8648
s 7278
+ 7256 51
= 1 8831
= 8831 1
+ 7278 0
s 8834
+ 7256 0
s 8836
= 8837 193
add0 7278
law 8839
refl 8835
law 8841
subst 8838 8834 7278 8840 8842
addS 7278 0
law 8844
subst 8833 8835 8830 8843 8845
refl 8828
law 8847
subst 8832 8828 8830 8846 8848
= 8589 193
spec 8700 5 8701
refl 414
law 8852
subst 8850 69 7278 8851 8853
subst 8827 8830 8828 8849 8854
subst 8827 8828 8593 8829 8855
refl 415
law 8857
subst 8826 414 8593 8856 8858
subst 8592 8787 8595 8824 8859
subst 8592 8595 8588 8786 8860
subst 8591 415 8588 8861 8858
+ 8587 51
+ 7254 7256
+ 8602 8864
+ 8865 51
= 8866 1
+ 51 8586
+ 8585 8868
+ 8602 230
+ 51 8611
= 8870 8871
* 17 7284
+ 8873 8
+ 8873 1
+ 5 8875
= 8874 8876
all 8877
spec 34 8585 1142
spec 8878 51 8879
spec 8872 8586 8880
+ 8586 51
+ 8585 8882
+ 8864 51
+ 8602 8884
= 8885 8611
= 8884 1
+ 1263 8593
+ 7254 230
= 8889 8628
spec 8620 51 8621
spec 8890 7278 8891
+ 1263 8828
+ 7254 8831
= 8894 8613
refl 8893
law 8896
subst 8895 8828 8593 8829 8897
+ 8864 1
+ 7254 8645
= 8899 8900
+ 7279 5
+ 8902 1
= 8903 8616
all 8904
spec 23 1263 1142
spec 8905 7278 8906
spec 8901 51 8907
subst 8887 8893 8888 8898 8908
subst 8887 8888 8868 8892 8909
refl 8883
law 8911
subst 8886 8882 8868 8910 8912
+ 8865 1
+ 8602 8899
= 8914 8915
+ 8873 5
+ 8917 1
= 8918 8874
all 8919
spec 23 8585 1142
spec 8920 8586 8921
spec 8916 51 8922
subst 8867 8883 8869 8913 8923
subst 8867 8869 8588 8881 8924
s 8587
= 1 8866
+ 8587 0
s 8928
+ 8865 0
s 8930
= 8931 193
add0 8587
law 8933
refl 8929
law 8935
subst 8932 8928 8587 8934 8936
addS 8587 0
law 8938
subst 8867 8929 8926 8937 8939
refl 8863
law 8941
subst 8927 8863 8926 8940 8942
= 8581 193
= 8580 1
* 1 7278
+ 8946 5
+ 1 8947
* 17 8948
* 5 7256
+ 8950 17
+ 5 8951
* 112 8952
= 8953 1
* 17 8947
+ 70 8955
* 112 8951
+ 148 8957
= 8958 1
+ 1263 8955
+ 7254 8957
= 8961 8613
= 8957 1
* 17 8946
+ 8964 69
* 112 8950
+ 8966 359
= 8967 1
+ 8585 69
+ 8602 359
= 8970 8611
refl 8969
law 8972
subst 8971 69 7278 8851 8973
+ 1 359
= 8967 8975
= 8966 1
* 17 7278
* 1 8978
* 5 7948
= 8980 59
= 7948 1
* 7278 17
spec 8716 17 8717
* 69 17
= 7954 7748
refl 8985
law 8987
subst 8986 69 7278 8851 8988
= 1 7954
* 359 1
* 112 70
= 8991 8992
spec 7511 5 7512
spec 8993 17 8994
subst 8990 8985 8978 8995 8988
subst 8982 8985 8983 8989 8996
subst 8982 8983 8584 8984 8997
refl 8979
law 8999
subst 8981 8978 8584 8998 9000
* 1263 7278
spec 8694 7278 8695
* 70 7278
* 148 7256
= 9005 7257
refl 9004
law 9007
subst 9006 70 1263 8702 9008
= 1 9005
spec 8677 7278 8707
subst 9010 9004 8964 9011 9008
subst 8977 9004 9002 9009 9012
subst 8977 9002 8979 9003 9013
subst 8977 8979 8585 9001 9014
refl 8965
law 9016
subst 8976 8964 8585 9015 9017
subst 8968 8969 8600 8974 9018
+ 8950 1
* 112 9020
+ 8966 252
= 9021 9022
spec 7478 8946 7479
spec 9023 5 9024
subst 8963 8965 8600 9019 9025
refl 8960
law 9027
subst 8962 8955 8600 9026 9028
+ 1 8957
= 8958 9030
refl 8956
law 9032
subst 9031 70 1263 8702 9033
subst 8959 8960 8606 9029 9034
spec 7478 1 7479
spec 1299 8947 9036
subst 8954 8956 8606 9035 9037
subst 8954 8606 8587 8623 9038
= 8580 252
= 8579 1
+ 8947 1
+ 8951 5
= 9043 1
+ 8946 13
+ 8950 8
+ 5 9020
= 9046 9047
* 17 7281
+ 9049 8
+ 9049 1
+ 5 9051
= 9050 9052
all 9053
spec 34 8946 1142
spec 9054 1 9055
spec 9048 5 9056
+ 8946 8
+ 8950 18
= 9059 9020
refl 9058
law 9061
subst 9060 8 13 1145 9062
+ 8951 1
+ 8950 25
= 9064 9065
+ 9049 5
+ 9067 1
= 9068 9050
all 9069
spec 23 8946 1142
spec 9070 5 9071
spec 9066 1 9072
subst 9044 9058 9045 9063 9073
subst 9044 9045 8948 9057 9074
= 8579 13
= 8578 1
* 5 8594
* 17 8597
= 9079 1
+ 5 8946
spec 1143 8946 1144
* 5 1263
+ 1276 9083
* 17 7254
+ 1278 9085
= 9086 1
+ 5 9083
+ 17 9085
= 9089 25
= 9085 1
* 64 17
spec 7581 17 7582
* 59 17
* 69 112
= 9095 7748
refl 9094
law 9097
subst 9096 59 64 1266 9098
= 1 9095
spec 84 17 8680
subst 9100 9094 9083 9101 9098
subst 9091 9094 9092 9099 9102
subst 9091 9092 8946 9093 9103
refl 9088
law 9105
subst 9090 9083 8946 9104 9106
+ 1 9085
= 9086 9108
refl 9084
law 9110
subst 9109 1276 5 1289 9111
subst 9087 9088 9081 9107 9112
spec 1296 1263 1302
subst 9080 9084 9081 9113 9114
subst 9080 9081 8947 9082 9115
= 8578 70
refl 410
law 9118
subst 9117 409 8594 8821 9119
subst 9077 9078 8947 9116 9120
refl 411
law 9122
subst 9076 410 8947 9121 9123
subst 9041 9042 8948 9075 9124
refl 412
law 9126
subst 9040 411 8948 9125 9127
subst 8945 8949 8587 9039 9128
refl 413
law 9130
subst 8944 412 8587 9129 9131
subst 8582 8926 8863 8943 9132
subst 8582 8863 8588 8925 9133
subst 8582 8588 415 8862 9134
gen 9135
gen 9136
gen 9137
mp 419 8576 9138
intro 9139
* 1773 5
* 1939 1
s 9142
= 9141 9143
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
= 58 375
imp 9151 89
all 9152
spec 4751 193 1142
spec 234 1 1142
mp 234 9154 9155
imp 639 186
imp 4593 9157
spec 8228 17 8229
spec 9158 112 9159
= 1 3500
= 3500 1
+ 51 17
+ 9163 5
= 9164 1
+ 9163 1
= 9166 1216
spec 3593 5 3594
spec 9167 1 9168
subst 9165 1162 1151 1214 9169
= 3500 13
= 168 1
= 1 1169
= 1169 1
+ 17 0
s 9175
= 9176 193
add0 5
law 9178
refl 1235
law 9180
subst 9177 1234 5 9179 9181
addS 5 0
law 9183
subst 9174 1235 6 9182 9184
refl 1167
law 9186
subst 9173 1167 6 9185 9187
subst 9172 1167 1159 1172 9188
refl 7
law 9190
subst 9171 6 1159 9189 9191
subst 9162 3591 1151 9170 9192
subst 9161 7 1151 9193 9191
subst 3836 1151 7 9194 3843
subst 3836 7 17 1142 9195
mp 3833 3834 9196
intro 9197
mp 430 9160 9198
mp 1507 9199 1142
mp 6018 9156 9200
* 2460 5
s 8499
= 9202 9203
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
* 1773 1
* 1772 1772
* 1772 9212
s 9213
= 9211 9214
imp 9215 89
all 9216
= 230 1772
imp 9218 89
all 9219
imp 9220 89
spec 357 387 1142
= 230 572
imp 9223 89
all 9224
imp 9225 89
imp 243 9226
imp 6175 9227
spec 250 168 1142
spec 9228 375 9229
mp 6171 9230 6206
mp 4798 9231 1142
mp 9221 9222 9232
* 2500 5
s 8484
= 9234 9235
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
* 565 17
* 565 2459
* 9243 9244
+ 9245 5
* 2460 9246
= 9247 9203
imp 9248 89
all 9249
imp 9250 89
* 294 5
* 294 1772
* 9252 9253
+ 9254 1
spec 9240 9255 1142
* 1773 9255
* 1939 9254
s 9258
= 9257 9259
spec 9249 9254 1142
= 9247 1
* 1773 9254
+ 9263 9211
* 2460 9245
+ 9265 9202
= 9266 1
+ 9263 9214
* 2459 2459
* 2459 9269
s 9270
+ 9265 9271
= 9272 1
* 520 9254
s 9274
+ 9263 9275
* 2981 9245
s 9277
+ 9265 9278
= 9279 1
+ 1773 520
* 9281 9254
s 9282
+ 2460 2981
* 9284 9245
s 9285
* 1 9245
s 9287
= 9286 9288
= 1 1978
= 1978 1
+ 294 168
* 9292 519
s 9293
+ 565 294
* 9295 526
s 9296
= 9297 1
+ 1772 520
s 9299
= 1 9284
+ 2460 1
+ 2459 1
s 9303
= 9302 9304
spec 11 1772 1142
spec 9305 520 9306
refl 9281
law 9308
subst 9301 9281 9300 9307 9309
= 9297 193
* 9295 1
+ 575 299
= 9312 9313
+ 567 5
* 9315 1
+ 5465 59
= 9316 9317
all 9318
spec 80 294 1142
spec 9319 168 9320
spec 9314 519 9321
refl 9294
law 9323
subst 9311 9293 9299 9322 9324
subst 9298 9300 9281 9310 9325
* 1 526
s 9327
= 1978 9328
+ 294 17
s 9330
= 1 9295
addS 294 17
law 9333
refl 9292
law 9335
subst 9332 9292 9331 9334 9336
= 567 193
+ 565 112
= 1 9339
refl 9330
law 9341
subst 9340 9330 127 1142 9342
refl 565
law 9344
subst 9338 127 9330 9343 9345
subst 6806 9331 9292 9337 9346
refl 1939
law 9348
subst 9329 565 9292 9347 9349
subst 9291 9294 9281 9326 9350
subst 9290 1939 9281 9351 9349
refl 9283
law 9353
subst 9289 9281 1939 9352 9354
+ 9263 9274
s 9356
+ 9265 9277
s 9358
= 9359 193
= 1 9285
* 9284 1
* 2460 1
* 2981 1
+ 9363 9364
= 9362 9365
+ 2500 5
* 9367 1
* 2500 1
+ 9369 59
= 9368 9370
all 9371
spec 80 1773 1142
spec 9372 520 9373
spec 9366 9254 9374
refl 9282
law 9376
subst 9361 9282 9356 9375 9377
refl 9357
law 9379
subst 9360 9356 9282 9378 9380
addS 9263 9274
law 9382
subst 9280 9357 9283 9381 9383
subst 9280 9283 9259 9355 9384
+ 9265 193
= 9272 9386
= 1 9277
= 9277 1
* 168 9252
* 519 9253
* 9390 9391
* 526 9244
* 1 9393
= 9394 9270
* 294 9243
= 1 9396
= 9396 1
* 168 5
* 294 9399
* 294 17
* 565 9401
= 9402 575
refl 9400
law 9404
subst 9403 9399 519 1142 9405
+ 8950 7254
+ 7278 9407
+ 5 9408
= 1 9402
= 9402 1
+ 5 7278
* 3572 9412
* 3574 7261
= 9414 1
+ 9412 9407
+ 7261 1
+ 17 8645
= 9417 9418
spec 1368 7278 1369
spec 9419 9407 9420
* 51 9412
* 112 9412
+ 9422 9423
* 51 7261
* 127 7261
+ 9425 9426
= 9427 1
+ 9412 9423
+ 7261 9426
= 9430 9417
= 9426 1
+ 7254 8950
+ 1 7279
= 8617 9434
spec 15 7254 1142
spec 9435 8950 9436
* 112 7278
+ 148 9438
* 127 7256
+ 146 9440
= 9441 1
+ 7254 9438
+ 7279 9440
= 9444 8617
= 9440 1
* 5 359
* 17 7249
= 9448 70
refl 9447
law 9450
subst 9449 359 7256 7653 9451
* 7254 17
* 7279 1
* 17 7125
= 9454 9455
spec 8678 112 8679
spec 9456 17 9457
* 148 17
* 146 112
= 9460 7748
refl 9459
law 9462
subst 9461 148 7254 7989 9463
= 1 9460
* 146 1
* 127 70
= 9466 9467
spec 7964 5 7965
spec 9468 17 9469
subst 9465 9459 9438 9470 9463
subst 9446 9459 9453 9464 9471
subst 9446 9453 9447 9458 9472
subst 9446 9447 8950 9452 9473
refl 9443
law 9475
subst 9445 9438 8950 9474 9476
+ 1 9440
= 9441 9478
refl 9439
law 9480
subst 9479 148 7254 7989 9481
subst 9442 9443 9433 9477 9482
* 127 25
+ 146 7125
= 9484 9485
* 375 8
+ 7127 6792
= 9487 9488
all 9489
spec 74 112 1142
spec 9490 5 9491
spec 9486 7278 9492
subst 9432 9439 9433 9483 9493
subst 9432 9433 9407 9437 9494
refl 9429
law 9496
subst 9431 9423 9407 9495 9497
+ 1 9426
= 9427 9499
= 9425 1
* 51 7278
+ 812 9502
+ 945 8035
= 9504 1
+ 5 9502
+ 17 8035
= 9507 25
spec 56 7278 1142
refl 9506
law 9510
subst 9508 9502 7278 9509 9511
+ 1 8035
= 9504 9513
refl 9503
law 9515
subst 9514 812 5 8049 9516
subst 9505 9506 9412 9512 9517
spec 8056 7278 8062
subst 9501 9503 9412 9518 9519
refl 9424
law 9521
subst 9500 9422 9412 9520 9522
subst 9428 9429 9416 9498 9523
spec 8152 9412 8153
subst 9415 9424 9416 9524 9525
subst 9415 9416 9409 9421 9526
* 3572 9399
* 3574 9401
= 9529 8150
= 9401 1
* 9163 5
* 3572 17
= 9533 1
+ 812 69
+ 945 359
= 9536 1
+ 5 69
+ 17 359
= 9539 25
refl 9538
law 9541
subst 9540 69 7278 8851 9542
= 9536 8975
refl 9535
law 9545
subst 9544 812 5 8049 9546
subst 9537 9538 9412 9543 9547
= 8131 8134
spec 6798 17 6799
spec 9549 5 9550
subst 9534 9535 9412 9548 9551
= 9401 1263
= 294 1
spec 1332 51 1333
= 1 3600
= 3600 1
= 3606 193
add0 17
law 9559
refl 9176
law 9561
subst 9558 9175 17 9560 9562
addS 17 0
law 9564
subst 9557 9176 168 9563 9565
refl 1169
law 9567
subst 9556 1169 168 9566 9568
subst 9554 1169 9163 9555 9569
refl 9399
law 9571
subst 9553 168 9163 9570 9572
subst 9531 9532 9412 9552 9573
refl 9528
law 9575
subst 9530 9399 9412 9574 9576
* 1 9401
= 9402 9578
subst 9579 294 3572 3621 9405
subst 9411 9528 9413 9577 9580
subst 9411 9413 9409 9527 9581
subst 9410 9400 9409 9582 9405
+ 5 7254
* 9163 9584
+ 17 7279
* 3572 9586
= 9587 1
+ 7278 8950
+ 9584 9589
+ 7256 9049
+ 9586 9591
= 9592 1
+ 7254 9589
+ 5 9594
+ 7279 9591
+ 17 9596
= 9597 25
= 9596 1
+ 7278 9433
+ 7279 9049
+ 7256 9601
= 9602 8645
refl 9600
law 9604
subst 9603 9433 9407 9437 9605
+ 7279 8645
+ 7256 8617
= 9607 9608
+ 7391 8
+ 7391 1
+ 5 9611
= 9610 9612
all 9613
spec 34 7254 1142
spec 9614 7278 9615
spec 9609 8950 9616
subst 9599 9600 9408 9606 9617
refl 9595
law 9619
subst 9598 9594 9408 9618 9620
+ 9586 1
+ 17 8617
= 9622 9623
spec 1368 7254 1369
spec 9624 9589 9625
subst 9593 9595 9409 9621 9626
* 51 9584
* 17 9584
+ 9628 9629
* 51 9586
* 112 9586
+ 9631 9632
= 9633 1
+ 9584 9629
+ 9586 9632
= 9636 9622
= 9632 1
+ 69 9085
* 112 7279
+ 359 9640
= 9641 1
+ 7278 9085
+ 7256 9640
= 9644 8645
= 9640 1
* 7278 112
spec 8716 112 8717
* 359 127
= 9649 7117
refl 9095
law 9651
subst 9650 69 7278 8851 9652
= 1 9649
spec 8993 112 8994
subst 9654 9095 9085 9655 9652
subst 9646 9095 9647 9653 9656
subst 9646 9647 8950 9648 9657
refl 9643
law 9659
subst 9645 9085 8950 9658 9660
+ 1 9640
= 9641 9662
refl 9639
law 9664
subst 9663 69 7278 8851 9665
subst 9642 9643 9589 9661 9666
* 112 25
+ 359 252
= 9668 9669
spec 7478 5 7479
spec 9670 7254 9671
subst 9638 9639 9589 9667 9672
refl 9635
law 9674
subst 9637 9629 9589 9673 9675
+ 1 9632
= 9633 9677
= 9631 1
+ 812 8753
* 51 7279
+ 945 9681
= 9682 1
+ 5 8753
+ 17 9681
= 9685 25
spec 56 7254 1142
refl 9684
law 9688
subst 9686 8753 7254 9687 9689
+ 1 9681
= 9682 9691
refl 9680
law 9693
subst 9692 812 5 8049 9694
subst 9683 9684 9584 9690 9695
spec 8056 7254 8062
subst 9679 9680 9584 9696 9697
refl 9630
law 9699
subst 9678 9628 9584 9698 9700
subst 9634 9635 9590 9676 9701
spec 9549 9584 9550
subst 9588 9630 9590 9702 9703
subst 9588 9590 9409 9627 9704
* 9163 9252
* 3572 9243
= 9707 8131
= 9243 1
* 3572 5
* 3574 17
= 9711 1
+ 812 148
+ 945 146
= 9714 1
+ 5 148
+ 17 146
= 9717 25
refl 9716
law 9719
subst 9718 148 7254 7989 9720
+ 1 146
= 9714 9722
refl 9713
law 9724
subst 9723 812 5 8049 9725
subst 9715 9716 9584 9721 9726
spec 8152 5 8153
subst 9712 9713 9584 9727 9728
= 9243 1263
refl 9252
law 9731
subst 9730 294 3572 3621 9732
subst 9709 9710 9584 9729 9733
refl 9706
law 9735
subst 9708 9252 9584 9734 9736
* 1 9243
= 9396 9738
refl 9390
law 9740
subst 9739 168 9163 9570 9741
subst 9398 9706 9585 9737 9742
subst 9398 9585 9409 9705 9743
subst 9398 9409 9400 9583 9744
subst 9398 9400 1772 9406 9745
subst 9397 9390 1772 9746 9741
* 2459 1
= 9748 9270
= 1 9393
= 9393 1
* 519 294
* 9752 1772
* 526 565
* 9754 2459
* 1 2459
= 9755 9756
* 526 1
= 9758 9327
spec 66 519 1142
spec 9759 294 9760
refl 9753
law 9762
subst 9757 9752 1772 9761 9763
= 1 9755
* 9754 1
* 526 575
= 9766 9767
* 694 5
* 9769 1
* 694 59
= 9770 9771
all 9772
spec 86 519 1142
spec 9773 294 9774
spec 9768 1772 9775
subst 9765 9753 9391 9776 9763
subst 9751 9753 9212 9764 9777
refl 9391
law 9779
subst 9750 9391 9212 9778 9780
refl 9213
law 9782
subst 9749 9212 9391 9781 9783
subst 9395 1772 9390 9747 9784
* 9243 1
* 2981 9786
* 9396 9758
= 9787 9788
* 3983 59
* 694 1
* 572 9791
= 9790 9792
all 9793
* 1517 59
* 868 70
= 9795 9796
all 9797
all 9798
spec 365 168 1142
spec 9799 519 9800
spec 9794 9252 9801
spec 9789 9253 9802
subst 9389 9392 9213 9785 9803
refl 9274
law 9805
subst 9388 9274 9213 9804 9806
refl 9268
law 9808
subst 9387 9213 9274 9807 9809
subst 9273 9276 9259 9385 9810
+ 9265 1
= 9266 9812
refl 9264
law 9814
subst 9813 9211 9214 1142 9815
subst 9267 9268 9259 9811 9816
+ 9245 1
* 2460 9818
+ 9265 9363
= 9819 9820
* 2500 8
+ 9234 9369
= 9822 9823
all 9824
spec 74 1773 1142
spec 9825 9254 9826
spec 9821 1 9827
subst 9262 9264 9259 9817 9828
mp 9260 9261 9829
intro 9830
mp 9251 9256 9831
intro 9832
mp 9242 1142 9833
intro 9834
gen 9835
mp 9217 9233 9836
intro 9837
dne 9838
mp 9210 1142 9839
intro 9840
gen 9841
mp 9153 9201 9842
intro 9843
dne 9844
mp 9150 1142 9845
intro 9846
gen 9847
mp 218 1142 9848
intro 9849
dne 9850
intro 9851
intro 9852
intro 9853
intro 9854
gen 9855
gen 9856
gen 9857
gen 9858
mp 408 9140 9859
intro 9860
* 7249 69
= 9862 1
* 112 83
* 112 69
* 127 9865
= 9866 1
* 112 7580
* 146 148
= 1 9869
spec 9468 70 9469
refl 361
law 9872
subst 9870 361 9868 9871 9873
= 9866 7125
= 9865 1
* 17 148
= 1 9877
= 9877 1
= 9877 70
refl 7580
law 9881
subst 9880 70 1263 8702 9882
subst 9879 9083 8946 9104 9883
subst 9878 7580 8946 9884 9882
* 17 64
= 9438 1
* 1 69
= 9447 59
refl 9888
law 9890
subst 9889 69 7278 8851 9891
* 1263 5
spec 8694 5 8695
* 70 5
= 9459 1263
refl 9895
law 9897
subst 9896 70 1263 8702 9898
= 1 9459
spec 8677 5 8707
subst 9900 9895 9886 9901 9898
subst 9887 9895 9893 9899 9902
subst 9887 9893 9888 9894 9903
subst 9887 9888 8946 9892 9904
= 9865 252
refl 83
law 9907
subst 9906 59 64 1266 9908
subst 9876 9886 8946 9905 9909
subst 9876 8946 7580 9885 9910
refl 9864
law 9912
subst 9875 83 7580 9911 9913
subst 9867 9868 361 9874 9914
spec 7963 59 7966
subst 9863 9864 361 9915 9916
gen 9917
gen 9918
gen 9919
gen 9920
mp 366 9861 9921
intro 9922
spec 348 1 1142
mp 243 9924 1142
* 168 1
* 17 8583
s 9927
= 9926 9928
imp 9929 89
all 9930
imp 9931 89
s 59
* 6 9933
= 9934 352
spec 9930 9933 1142
s 64
* 193 9937
* 1 1
* 1 9939
s 9940
= 9938 9941
* 6 5
s 9943
* 766 9944
= 9945 1
+ 9939 9940
+ 9939 9947
+ 9939 9948
+ 1 9949
+ 1 9950
+ 1 9951
+ 51 9952
+ 51 9953
* 193 193
* 193 9955
s 9956
* 6 6
* 6 9958
s 9959
= 1 9960
= 9960 1
+ 9953 51
+ 350 351
+ 350 9964
+ 350 9965
+ 5 9966
+ 5 9967
+ 5 9968
+ 51 9969
+ 9970 51
= 9971 1
+ 9952 51
+ 51 9973
+ 9969 51
+ 51 9975
= 9976 230
= 9975 1
+ 51 9951
+ 1 9979
spec 1163 9951 1165
+ 9951 51
+ 1 9982
+ 9968 51
+ 5 9984
= 9985 8
= 9984 1
+ 51 9950
+ 1 9988
spec 1163 9950 1165
+ 9950 51
+ 1 9991
+ 9967 51
+ 5 9993
= 9994 8
= 9993 1
+ 51 9949
+ 1 9997
spec 1163 9949 1165
+ 9949 51
+ 1 10000
+ 9966 51
+ 5 10002
= 10003 8
= 10002 1
+ 51 9948
+ 9939 10006
+ 350 230
+ 350 1
+ 51 10009
= 10008 10010
+ 8583 8
+ 8583 1
+ 5 10013
= 10012 10014
all 10015
spec 34 9939 1142
spec 10016 51 10017
spec 10011 9948 10018
+ 9948 51
+ 9939 10020
+ 9965 51
+ 350 10022
= 10023 10009
= 10022 1
+ 51 9947
+ 9939 10026
spec 10011 9947 10018
+ 9947 51
+ 9939 10029
+ 9964 51
+ 350 10031
= 10032 10009
= 10031 1
+ 51 9940
+ 9939 10035
spec 10011 9940 10018
+ 9940 51
+ 9939 10038
+ 351 51
+ 350 10040
= 10041 10009
+ 351 1
+ 1 351
= 10043 10044
spec 15 9940 1142
spec 10045 51 10046
refl 10039
law 10048
subst 10042 10038 10035 10047 10049
+ 9964 1
+ 350 10043
= 10051 10052
+ 8583 5
+ 10054 1
= 10055 10012
all 10056
spec 23 9939 1142
spec 10057 9940 10058
spec 10053 51 10059
subst 10034 10039 10036 10050 10060
subst 10034 10036 10026 10037 10061
refl 10030
law 10063
subst 10033 10029 10026 10062 10064
+ 9965 1
+ 350 10051
= 10066 10067
spec 10057 9947 10058
spec 10068 51 10069
subst 10025 10030 10027 10065 10070
subst 10025 10027 10006 10028 10071
refl 10021
law 10073
subst 10024 10020 10006 10072 10074
+ 9966 1
+ 350 10066
= 10076 10077
spec 10057 9948 10058
spec 10078 51 10079
subst 10005 10021 10007 10075 10080
subst 10005 10007 9997 10019 10081
refl 10001
law 10083
subst 10004 10000 9997 10082 10084
+ 9967 1
+ 5 10076
= 10086 10087
spec 22 9949 1178
spec 10088 51 10089
subst 9996 10001 9998 10085 10090
subst 9996 9998 9988 9999 10091
refl 9992
law 10093
subst 9995 9991 9988 10092 10094
+ 9968 1
+ 5 10086
= 10096 10097
spec 22 9950 1178
spec 10098 51 10099
subst 9987 9992 9989 10095 10100
subst 9987 9989 9979 9990 10101
refl 9983
law 10103
subst 9986 9982 9979 10102 10104
+ 9969 1
+ 5 10096
= 10106 10107
spec 22 9951 1178
spec 10108 51 10109
subst 9978 9983 9980 10105 10110
subst 9978 9980 9953 9981 10111
refl 9974
law 10113
subst 9977 9973 9953 10112 10114
+ 9970 1
+ 51 10106
= 10116 10117
spec 3593 9952 3594
spec 10118 51 10119
subst 9972 9974 9954 10115 10120
s 9953
= 1 9971
+ 9953 0
s 10124
+ 9970 0
s 10126
= 10127 193
add0 9953
law 10129
refl 10125
law 10131
subst 10128 10124 9953 10130 10132
addS 9953 0
law 10134
subst 9972 10125 10122 10133 10135
refl 9963
law 10137
subst 10123 9963 10122 10136 10138
= 9960 193
= 9959 1
+ 1 9939
+ 1 10142
+ 51 10143
* 230 10144
+ 5 350
+ 5 10146
+ 51 10147
* 1159 10148
= 10149 1
+ 1 9948
+ 10144 10151
+ 5 9965
+ 10148 10153
= 10154 1
+ 10143 10151
+ 51 10156
+ 10147 10153
+ 51 10158
= 10159 230
= 10158 1
+ 10142 10151
+ 1 10162
+ 10146 10153
+ 5 10164
= 10165 8
= 10164 1
+ 9939 10151
+ 1 10168
+ 350 10153
+ 5 10170
= 10171 8
+ 350 8
+ 5 10009
= 10173 10174
spec 10016 1 10017
spec 10175 9948 10176
refl 10169
law 10178
subst 10172 10168 9950 10177 10179
+ 10146 1
= 10181 10174
spec 22 9939 1178
spec 10182 10151 10183
subst 10167 10169 9951 10180 10184
refl 10163
law 10186
subst 10166 10162 9951 10185 10187
+ 10147 1
+ 5 10181
= 10189 10190
spec 22 10142 1178
spec 10191 10151 10192
subst 10161 10163 9952 10188 10193
refl 10157
law 10195
subst 10160 10156 9952 10194 10196
+ 10148 1
+ 51 10189
= 10198 10199
spec 3593 10143 3594
spec 10200 10151 10201
subst 10155 10157 9953 10197 10202
* 51 10144
* 1 10144
+ 10204 10205
* 51 10148
* 5 10148
+ 10207 10208
= 10209 1
+ 10144 10205
+ 10148 10208
= 10212 10198
= 10208 1
* 1 10143
+ 52 10215
* 5 10147
+ 1276 10217
= 10218 1
+ 1 10215
+ 5 10217
= 10221 8
= 10217 1
* 1 10142
+ 9939 10224
* 5 10146
+ 350 10226
= 10227 10009
* 5 8
+ 350 59
= 10229 10230
spec 73 1 6684
spec 10231 9939 10232
refl 10225
law 10234
subst 10228 10224 9947 10233 10235
spec 10231 10142 10232
subst 10223 10225 9948 10236 10237
refl 10220
law 10239
subst 10222 10215 9948 10238 10240
+ 1 10217
= 10218 10242
refl 10216
law 10244
subst 10243 52 1 6692 10245
subst 10219 10220 10151 10241 10246
spec 6697 10143 6698
subst 10214 10216 10151 10247 10248
refl 10211
law 10250
subst 10213 10205 10151 10249 10251
+ 1 10208
= 10209 10253
= 10207 1
* 51 10143
+ 8750 10256
* 51 10147
+ 8750 10258
= 10259 1
+ 51 10256
+ 51 10258
= 10262 230
= 10258 1
* 51 10142
+ 55 10265
* 51 10146
+ 812 10267
= 10268 1
+ 1 10265
+ 5 10267
= 10271 8
= 10267 1
* 51 9939
+ 55 10274
* 51 350
+ 812 10276
= 10277 1
+ 1 10274
+ 5 10276
= 10280 8
spec 56 9939 1142
refl 10279
law 10283
subst 10281 10274 9939 10282 10284
+ 1 10276
= 10277 10286
refl 10275
law 10288
subst 10287 55 1 7184 10289
subst 10278 10279 10142 10285 10290
spec 8060 1 8061
spec 8059 9939 10292
subst 10273 10275 10142 10291 10293
refl 10270
law 10295
subst 10272 10265 10142 10294 10296
+ 1 10267
= 10268 10298
refl 10266
law 10300
subst 10299 55 1 7184 10301
subst 10269 10270 10143 10297 10302
spec 8059 10142 10292
subst 10264 10266 10143 10303 10304
refl 10261
law 10306
subst 10263 10256 10143 10305 10307
+ 1 10258
= 10259 10309
refl 10257
law 10311
subst 10310 8750 51 8765 10312
subst 10260 10261 10144 10308 10313
spec 8772 10143 8773
subst 10255 10257 10144 10314 10315
refl 10206
law 10317
subst 10254 10204 10144 10316 10318
subst 10210 10211 10152 10252 10319
spec 6798 1 6799
spec 6797 10144 10321
subst 10150 10206 10152 10320 10322
subst 10150 10152 9953 10203 10323
* 230 9955
* 1159 9958
= 10326 6795
= 9958 1
* 230 230
* 1159 1159
= 10330 1
+ 230 10142
spec 3592 10142 3628
* 1 230
+ 8770 10334
* 51 1159
* 5 1159
+ 10336 10337
= 10338 1
+ 230 10334
+ 1159 10337
= 10341 3591
= 10337 1
+ 52 9939
+ 1276 350
+ 1 350
= 10345 10346
refl 10344
law 10348
subst 10347 52 1 6692 10349
spec 6697 1 6698
subst 10343 10344 10142 10350 10351
refl 10340
law 10353
subst 10342 10334 10142 10352 10354
+ 1 10337
= 10338 10356
= 10336 1
+ 8750 812
= 10359 1
+ 51 55
+ 51 812
= 10362 230
refl 10361
law 10364
subst 10363 55 1 7184 10365
+ 1 812
= 10359 10367
refl 8771
law 10369
subst 10368 8750 51 8765 10370
subst 10360 10361 230 10366 10371
spec 8772 1 8773
subst 10358 8771 230 10372 10373
refl 10335
law 10375
subst 10357 8770 230 10374 10376
subst 10339 10340 10332 10355 10377
spec 6797 230 10321
subst 10331 10335 10332 10378 10379
subst 10331 10332 10144 10333 10380
* 230 193
* 1159 6
= 10383 6795
refl 10382
law 10385
subst 10384 193 230 1248 10386
* 1 6
= 9958 10388
refl 9955
law 10390
subst 10389 193 230 1248 10391
subst 10328 10382 10329 10387 10392
subst 10328 10329 10144 10381 10393
refl 10325
law 10395
subst 10327 9955 10144 10394 10396
* 1 9958
= 9959 10398
refl 9956
law 10400
subst 10399 193 230 1248 10401
subst 10141 10325 10145 10397 10402
subst 10141 10145 9953 10324 10403
refl 9957
law 10405
subst 10140 9956 9953 10404 10406
subst 9962 10122 9963 10139 10407
subst 9962 9963 9954 10121 10408
subst 9961 9957 9954 10409 10406
+ 51 230
+ 51 10142
* 10411 10412
+ 51 1159
+ 51 10146
* 10414 10415
= 10416 1
+ 1 10151
+ 51 10418
+ 10412 10419
+ 5 10153
+ 51 10421
+ 10415 10422
= 10423 1
+ 10142 10419
+ 51 10425
+ 10146 10422
+ 51 10427
= 10428 230
= 10427 1
+ 9939 10419
+ 1 10431
+ 350 10422
+ 5 10433
= 10434 8
= 10433 1
+ 9939 10418
+ 51 10437
+ 350 10421
+ 51 10439
= 10440 230
= 10439 1
spec 10175 10151 10176
subst 10442 10169 9951 10180 10443
refl 10438
law 10445
subst 10441 10437 9951 10444 10446
spec 10011 10418 10018
subst 10436 10438 9979 10447 10448
refl 10432
law 10450
subst 10435 10431 9979 10449 10451
spec 10182 10419 10183
subst 10430 10432 9980 10452 10453
subst 10430 9980 9953 9981 10454
refl 10426
law 10456
subst 10429 10425 9953 10455 10457
+ 10415 1
+ 51 10181
= 10459 10460
spec 3593 10142 3594
spec 10461 10419 10462
subst 10424 10426 9954 10458 10463
* 51 10412
* 230 10412
+ 10465 10466
* 51 10415
* 1159 10415
+ 10468 10469
= 10470 1
+ 10412 10466
+ 10415 10469
= 10473 10459
= 10469 1
+ 1 9947
+ 10412 10476
+ 5 9964
+ 10415 10478
= 10479 1
+ 10142 10476
+ 51 10481
+ 10146 10478
+ 51 10483
= 10484 230
= 10483 1
+ 9939 10476
+ 1 10487
+ 350 10478
+ 5 10489
= 10490 8
spec 10175 9947 10176
refl 10488
law 10493
subst 10491 10487 10151 10492 10494
spec 10182 10476 10183
subst 10486 10488 10418 10495 10496
refl 10482
law 10498
subst 10485 10481 10418 10497 10499
spec 10461 10476 10462
subst 10480 10482 10419 10500 10501
* 1 10412
+ 10465 10503
* 5 10415
+ 10468 10505
= 10506 1
+ 10412 10503
+ 10415 10505
= 10509 10459
= 10505 1
+ 52 10224
+ 1276 10226
= 10513 1
+ 1 10224
+ 5 10226
= 10516 8
refl 10515
law 10518
subst 10517 10224 9947 10233 10519
+ 1 10226
= 10513 10521
refl 10512
law 10523
subst 10522 52 1 6692 10524
subst 10514 10515 10476 10520 10525
spec 6697 10142 6698
subst 10511 10512 10476 10526 10527
refl 10508
law 10529
subst 10510 10503 10476 10528 10530
+ 1 10505
= 10506 10532
= 10468 1
+ 8750 10265
+ 8750 10267
= 10536 1
+ 51 10265
+ 51 10267
= 10539 230
refl 10538
law 10541
subst 10540 10265 10142 10294 10542
= 10536 10298
refl 10535
law 10545
subst 10544 8750 51 8765 10546
subst 10537 10538 10412 10543 10547
spec 8772 10142 8773
subst 10534 10535 10412 10548 10549
refl 10504
law 10551
subst 10533 10465 10412 10550 10552
subst 10507 10508 10477 10531 10553
spec 6797 10412 10321
subst 10475 10504 10477 10554 10555
subst 10475 10477 10419 10502 10556
refl 10472
law 10558
subst 10474 10466 10419 10557 10559
+ 1 10469
= 10470 10561
refl 10467
law 10563
subst 10562 10465 10412 10550 10564
subst 10471 10472 10420 10560 10565
* 10414 1
+ 55 6795
= 10567 10568
spec 6798 230 6799
spec 10569 10412 10570
subst 10417 10467 10420 10566 10571
subst 10417 10420 9954 10464 10572
* 193 1
s 10574
* 10411 10575
* 10414 9944
= 10577 10567
= 9944 1
+ 10142 51
+ 10146 51
= 10581 1
+ 51 9939
+ 1 10583
spec 1163 9939 1165
+ 9939 51
+ 1 10586
+ 350 51
+ 5 10588
= 10589 8
= 10009 10346
spec 15 9939 1142
spec 10591 51 10592
refl 10587
law 10594
subst 10590 10586 10583 10593 10595
spec 10182 51 10183
subst 10582 10587 10584 10596 10597
subst 10582 10584 10412 10585 10598
s 10142
= 1 10581
+ 10142 0
s 10602
+ 10146 0
s 10604
= 10605 193
add0 10142
law 10607
refl 10603
law 10609
subst 10606 10602 10142 10608 10610
addS 10142 0
law 10612
subst 10582 10603 10600 10611 10613
refl 10580
law 10615
subst 10601 10580 10600 10614 10616
= 9944 193
= 9943 1
* 230 1
* 1159 5
= 10621 1
+ 55 9939
+ 812 350
= 10624 10346
refl 10623
law 10626
subst 10625 55 1 7184 10627
spec 6797 1 10321
subst 10622 10623 10142 10628 10629
= 9943 64
refl 10574
law 10632
subst 10631 193 230 1248 10633
subst 10619 10620 10142 10630 10634
refl 10575
law 10636
subst 10618 10574 10142 10635 10637
subst 10579 10600 10580 10617 10638
subst 10579 10580 10412 10599 10639
refl 10576
law 10641
subst 10578 10575 10412 10640 10642
* 1 9944
= 9945 10644
s 193
= 766 1
+ 230 51
+ 1159 51
= 10649 1
+ 51 1228
+ 51 1167
= 10652 230
refl 10651
law 10654
subst 10653 1228 230 1230 10655
spec 3592 51 3628
subst 10650 10651 10411 10656 10657
s 230
= 1 10649
+ 230 0
s 10661
+ 1159 0
s 10663
= 10664 193
add0 230
law 10666
refl 10662
law 10668
subst 10665 10661 230 10667 10669
addS 230 0
law 10671
subst 10650 10662 10659 10670 10672
refl 10648
law 10674
subst 10660 10648 10659 10673 10675
= 766 193
refl 10646
law 10678
subst 10677 193 230 1248 10679
subst 10647 10659 10648 10676 10680
subst 10647 10648 10411 10658 10681
* 10646 10575
refl 10683
law 10684
subst 10645 10646 10411 10682 10685
subst 9946 10576 10413 10643 10686
subst 9946 10413 9954 10573 10687
subst 9946 9954 9957 10410 10688
subst 9942 193 5 1911 10689
mp 9935 9936 10690
intro 10691
mp 9932 1142 10692
intro 10693
gen 10694
mp 196 9925 10695
intro 10696
dne 10697
intro 10698
gen 10699
mp 358 9923 10700
intro 10701
spec 198 1 1142
= 0 1
imp 10704 89
imp 243 10705
spec 189 0 1142
spec 10706 1 10707
mp 243 10708 1142
subst 1090 1 0 1142 3221
mp 10704 10709 10710
intro 10711
mp 192 10703 10712
intro 10713
gen 10714
mp 349 10702 10715
intro 10716
imp 327 89
all 10718
= 5275 17
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 620 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
* 193 5
spec 311 10730 1142
spec 10729 17 10731
imp 628 89
all 10733
imp 10734 89
spec 10733 1 1142
imp 5282 628
* 388 1
+ 10738 5
= 10739 519
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
imp 2205 10744
imp 10745 89
imp 10746 2214
all 10747
= 320 526
imp 10749 89
all 10750
imp 10751 89
imp 10752 89
imp 318 10753
imp 10754 89
= 526 329
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 318 10760
imp 10761 89
imp 10755 10762
all 10763
all 10764
spec 340 112 1142
spec 10765 17 10766
spec 10748 5 10767
spec 10737 1 10768
mp 327 10769 1142
mp 336 10736 10770
intro 10771
mp 10735 1142 10772
intro 10773
gen 10774
mp 10719 10732 10775
intro 10776
dne 10777
gen 10778
gen 10779
gen 10780
mp 347 10717 10781
intro 10782
mp 326 1142 5402
intro 10784
dne 10785
mp 318 1142 10786
mp 324 1142 1142
intro 10788
intro 10789
mp 326 1142 10790
intro 10791
dne 10792
spec 471 1 1142
= 1 5415
subst 10795 320 127 1142 5426
subst 3799 320 329 5427 10796
mp 330 10794 10797
intro 10798
mp 473 1142 10799
intro 10800
gen 10801
mp 323 10793 10802
intro 10803
dne 10804
mp 333 10787 10805
intro 10806
intro 10807
gen 10808
gen 10809
gen 10810
gen 10811
mp 341 10783 10812
intro 10813
= 300 168
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
imp 298 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
imp 310 10824
all 10825
= 7 168
imp 10827 89
all 10828
imp 10829 89
+ 9926 5
= 10831 0
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
imp 10830 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
ind 310
+ 58 0
= 10843 0
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 234 10848
imp 10849 89
spec 10839 0 1142
mp 234 1142 9155
* 193 0
+ 10853 0
= 10854 0
spec 10845 0 1142
* 6 0
+ 10857 0
= 10858 1
mul0 193
law 10860
add0 10853
law 10862
subst 10859 10853 0 10861 10863
mp 10855 10856 10864
intro 10865
mp 10847 10852 10866
intro 10867
mp 10850 10851 10868
intro 10869
mp 10841 10842 10870
+ 575 5
= 10872 294
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
imp 8250 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
mp 304 1142 1142
intro 10883
intro 10884
mp 306 1142 10885
intro 10886
dne 10887
+ 5465 5
= 10889 565
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
imp 8341 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
= 6 294
imp 10900 89
= 3921 565
imp 10902 89
all 10903
imp 10904 89
+ 575 168
= 10906 294
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
imp 10905 10911
imp 10912 89
spec 10897 6 1142
imp 9172 89
= 2827 5
imp 10916 89
all 10917
imp 10918 89
imp 10915 10919
imp 785 10920
spec 210 6 1142
spec 10921 294 10922
mp 4614 10923 1142
mp 10901 10924 1142
mp 10905 1142 10925
+ 299 6
= 10927 168
spec 10908 1 1142
+ 572 168
= 10930 1
s 300
s 5449
= 10933 193
refl 10932
law 10935
subst 10934 300 17 1142 10936
addS 299 5
law 10938
subst 10931 10932 168 10937 10939
mp 10928 10929 10940
intro 10941
mp 10910 10926 10942
intro 10943
mp 10913 10914 10944
intro 10945
mp 10899 1142 10946
intro 10947
+ 575 0
= 10949 294
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 6175 10954
imp 10955 89
spec 10897 0 1142
spec 234 112 1142
mp 6175 1142 10958
* 294 193
+ 10960 0
= 10961 168
spec 10951 193 1142
+ 5887 0
= 10964 1
+ 299 294
= 5731 1
+ 64 1
+ 64 168
= 10968 10969
= 1 565
refl 6
law 10972
subst 2489 6 294 1142 10973
refl 294
law 10975
subst 10971 294 6 10974 10976
+ 58 6
refl 10978
law 10979
subst 10970 6 294 10977 10980
subst 10967 10927 168 10940 10981
mulS 294 1
law 10983
add0 10960
law 10985
subst 10965 10960 10966 10984 10986
subst 10965 10966 168 10982 10987
mp 10962 10963 10988
intro 10989
mp 10953 10959 10990
intro 10991
mp 10956 10957 10992
intro 10993
mp 10899 1142 10994
intro 10995
mp 10901 10948 10996
intro 10997
dne 10998
mp 10899 1142 10999
intro 11000
gen 11001
mp 303 10888 11002
intro 11003
dne 11004
intro 11005
mp 306 1142 5620
intro 11007
dne 11008
mp 298 11006 11009
mp 10882 1142 11010
intro 11011
gen 11012
mp 309 1142 11013
intro 11014
dne 11015
intro 11016
gen 11017
mp 10826 10871 11018
gen 11019
mp 312 10814 11020
intro 11021
imp 1873 279
imp 243 11023
all 11024
imp 11025 283
imp 11026 89
imp 11027 89
imp 243 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 291 11033
all 11034
imp 1694 279
imp 243 11036
all 11037
imp 11038 200
imp 11039 89
imp 11040 89
imp 243 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
ind 291
= 59 168
imp 11048 89
all 11049
imp 11050 89
imp 1694 11051
imp 243 11052
all 11053
imp 102 89
imp 11054 11055
imp 11056 89
imp 11057 89
imp 234 11058
imp 11059 89
spec 11044 193 1142
= 230 0
imp 11062 89
all 11063
imp 11064 89
spec 181 0 1142
imp 108 243
imp 239 11067
all 11068
spec 125 51 1142
spec 11069 1 11070
spec 11068 0 11071
mp 243 11072 1142
mp 1694 11073 1142
mp 11065 11066 11074
intro 11075
dne 11076
intro 11077
intro 11078
gen 11079
mp 11054 1142 11080
mp 102 11081 5257
intro 11082
mp 11057 10852 11083
intro 11084
mp 11060 11061 11085
intro 11086
mp 11046 11047 11087
imp 1908 279
imp 243 11089
all 11090
imp 639 89
imp 11091 11092
imp 11093 89
imp 11094 89
imp 243 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
* 5 168
= 230 11101
imp 11102 89
all 11103
imp 11104 89
* 17 294
= 59 11106
imp 11107 89
all 11108
imp 11109 89
imp 1873 11110
imp 243 11111
all 11112
= 113 11101
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
imp 11113 11118
imp 11119 89
imp 11120 89
imp 11105 11121
imp 11122 89
spec 11098 10388 1142
= 230 168
imp 11125 89
all 11126
imp 11127 89
spec 250 1 1142
spec 249 6 11129
mp 243 11130 1142
spec 234 5 1142
mp 11128 11131 11132
mp 11105 1142 11133
= 70 112
imp 11135 89
all 11136
imp 11137 89
= 70 148
imp 11139 89
all 11140
imp 11141 89
imp 11138 11142
spec 263 1 1142
spec 262 5 11144
spec 11143 168 11145
imp 374 423
imp 243 11147
spec 11148 1 1142
mp 243 11149 1142
spec 227 17 8465
spec 209 168 8463
mp 1873 11152 1142
mp 2490 11153 1142
mp 298 11151 11154
mp 275 11150 11155
mp 279 11146 11156
mp 11110 1142 11157
intro 11158
= 64 11101
spec 11108 5 1142
= 1263 11106
subst 1090 1 168 1142 3221
* 1 294
= 299 11164
spec 66 168 1142
spec 11165 5 11166
subst 11162 168 1 11163 11167
mp 11160 11161 11168
intro 11169
mp 11110 1142 11170
intro 11171
mp 2490 11159 11172
intro 11173
dne 11174
intro 11175
intro 11176
gen 11177
mp 11113 1142 11178
= 8 11101
imp 11180 89
all 11181
imp 11182 89
spec 2093 1 2094
spec 1879 10388 11184
mp 121 11185 1142
spec 270 1 1142
spec 269 6 11187
mp 11128 11188 11132
mp 11183 11186 11189
mp 11117 11179 11190
intro 11191
mp 11120 11134 11192
intro 11193
mp 11123 11124 11194
intro 11195
intro 11196
mp 121 1142 1142
intro 11198
intro 11199
mp 284 1142 11200
intro 11201
dne 11202
mp 121 11197 11203
intro 11204
mp 282 1142 1142
intro 11206
intro 11207
mp 284 1142 11208
intro 11209
dne 11210
mp 282 11205 11211
intro 11212
mp 285 1142 1142
intro 11214
intro 11215
mp 287 1142 11216
intro 11217
dne 11218
mp 285 11213 11219
intro 11220
mp 287 1142 4571
intro 11222
dne 11223
mp 243 11221 11224
intro 11225
mp 288 11226 1142
mp 11100 1142 11227
intro 11228
gen 11229
mp 290 1142 11230
intro 11231
dne 11232
intro 11233
gen 11234
mp 11035 11088 11235
gen 11236
mp 293 11022 11237
intro 11238
+ 1278 1
= 11240 69
imp 11241 89
all 11242
imp 11243 89
= 25 1278
imp 11245 89
all 11246
imp 11247 89
= 113 7464
imp 11249 89
all 11250
imp 11251 89
+ 7464 1
= 11253 5
imp 11254 89
all 11255
imp 11256 89
imp 11257 121
imp 11252 11258
spec 1880 1276 1881
spec 11259 59 11260
= 5 1276
imp 2948 121
spec 110 5 1142
spec 11263 1276 11264
= 1 1278
refl 1276
law 11267
subst 11266 1276 5 1289 11268
mp 11262 11265 11269
mp 11248 11261 11270
= 11253 148
imp 11272 89
all 11273
imp 11274 89
imp 243 11275
imp 8272 11276
= 147 7475
imp 11278 89
all 11279
imp 11280 89
imp 108 11281
imp 1511 11282
all 11283
= 1512 112
imp 11285 89
all 11286
imp 11287 89
* 375 17
+ 11289 1
= 11290 148
imp 11291 89
all 11292
imp 11293 89
imp 108 11294
imp 11288 11295
all 11296
all 11297
spec 157 5 1142
spec 11298 5 11299
spec 11284 51 11300
spec 11277 1 11301
mp 4606 11302 4608
mp 243 11303 1142
mp 11244 11271 11304
intro 11305
gen 11306
gen 11307
mp 271 11239 11308
intro 11309
= 7125 359
imp 11311 89
all 11312
imp 11313 89
* 112 64
= 11315 69
spec 11312 64 1142
* 127 7278
= 11318 1
* 252 5
* 7475 17
= 11321 1263
refl 11320
law 11323
subst 11322 252 17 1142 11324
= 1 11321
spec 7964 1 7965
spec 7510 5 11327
subst 11326 11320 11315 11328 11324
subst 11319 11320 69 11325 11329
mp 11316 11317 11330
intro 11331
mp 11314 1142 11332
intro 11333
gen 11334
mp 255 1142 11335
intro 11336
dne 11337
intro 11338
gen 11339
gen 11340
gen 11341
mp 264 11310 11342
intro 11343
+ 8750 1
= 11345 69
imp 11346 89
all 11347
imp 11348 89
= 230 8750
imp 11350 89
all 11351
imp 11352 89
= 11345 5
imp 11354 89
all 11355
imp 11356 89
imp 11357 243
imp 11353 11358
spec 11069 8750 11070
spec 11359 59 11360
= 51 8750
= 51 1
imp 11363 243
spec 110 51 1142
spec 11364 8750 11365
= 1 8750
refl 8750
law 11368
subst 11367 8750 51 8765 11369
mp 11362 11366 11370
mp 11353 11361 11371
= 11345 148
imp 11373 89
all 11374
imp 11375 89
imp 243 11376
imp 500 11377
= 6186 7475
imp 11379 89
all 11380
imp 11381 89
imp 108 11382
imp 370 11383
all 11384
spec 6201 5 6202
spec 11385 51 11386
spec 11378 1 11387
mp 239 11388 1142
mp 243 11389 1142
mp 11349 11372 11390
intro 11391
intro 11392
gen 11393
gen 11394
mp 251 11344 11395
intro 11396
mp 235 11397 3918
intro 11398
+ 1169 1
= 11400 1167
imp 11401 89
all 11402
imp 11403 89
= 7343 18
imp 11405 89
all 11406
imp 11407 89
imp 11408 1877
all 11409
spec 166 5 1142
spec 11410 1 11411
spec 164 51 11412
= 169 1167
imp 11414 89
all 11415
imp 11416 89
= 11400 168
imp 11418 89
all 11419
imp 11420 89
+ 3600 1
= 11422 294
imp 11423 89
all 11424
imp 11425 89
= 11422 5
imp 11427 89
all 11428
imp 11429 89
imp 785 11430
imp 11426 11431
+ 3602 1
= 11433 17
imp 11434 89
all 11435
imp 11436 89
= 11433 5
imp 11438 89
all 11439
imp 11440 89
imp 108 11441
imp 11437 11442
all 11443
spec 125 1167 1142
spec 11444 6 11445
spec 11432 1228 11446
= 1167 6
imp 9174 11430
spec 110 1167 1142
spec 11449 6 11450
subst 2489 6 1159 9189 10973
subst 9174 1159 6 11452 1172
mp 11448 11451 11453
mp 11421 11447 11454
= 7 1167
imp 11456 89
all 11457
imp 11458 89
= 669 168
imp 11460 89
all 11461
imp 11462 89
imp 11463 786
spec 4661 193 4662
spec 11464 1228 11465
mp 173 11466 1142
= 193 1228
imp 1227 186
spec 110 193 1142
spec 11469 1228 11470
subst 1231 1228 230 1230 1246
subst 1227 230 1228 11472 1248
mp 11468 11471 11473
mp 11459 11467 11474
mp 11417 11455 11475
mp 11404 11413 11476
intro 11477
gen 11478
gen 11479
mp 229 11399 11480
intro 11481
mp 186 1142 5977
intro 11483
dne 11484
intro 11485
gen 11486
gen 11487
mp 226 11482 11488
intro 11489
imp 1090 89
spec 209 5 8463
imp 283 275
spec 206 5 1142
spec 11493 1 11494
mp 200 11495 1142
mp 204 11492 11496
spec 11263 1 11264
subst 1090 1 5 1142 3221
mp 104 11498 11499
mp 108 1142 11500
intro 11501
mp 11491 11497 11502
intro 11503
gen 11504
gen 11505
mp 222 11490 11506
intro 11507
spec 4661 1 4662
spec 8227 5 11509
mp 186 11510 3884
mp 204 11511 1142
mp 4651 4652 11512
intro 11513
dne 11514
intro 11515
intro 11516
gen 11517
gen 11518
mp 215 11508 11519
intro 11520
mp 192 10703 1142
spec 801 1 1142
= 1 133
refl 135
law 11525
subst 11524 135 17 1142 11526
subst 6465 17 135 11527 6472
= 3518 128
+ 112 193
+ 127 6
= 1 11531
= 11531 1
+ 112 230
+ 127 1159
= 11535 1
+ 127 230
= 11537 3589
spec 7033 51 7034
spec 11538 1 11539
subst 11536 3577 3569 3587 11540
= 11531 128
refl 11530
law 11543
subst 11542 193 230 1248 11544
subst 11533 11534 3569 11541 11545
subst 11532 11530 3569 11546 11544
subst 3571 3569 11530 11547 3625
subst 11529 193 5 1911 11548
subst 3571 135 17 11528 11549
mp 778 11523 11550
intro 11551
mp 803 1142 11552
intro 11553
gen 11554
mp 196 11522 11555
intro 11556
dne 11557
mp 781 1142 11558
intro 11559
= 112 113
= 1 3605
refl 9175
law 11563
subst 11562 9175 17 9560 11564
subst 11561 0 1 10710 11565
subst 2874 25 5 1142 11566
mp 37 1142 11567
intro 11568
dne 11569
mp 781 1142 11570
intro 11571
mp 192 11560 11572
intro 11573
dne 11574
mp 781 1142 11575
intro 11576
gen 11577
mp 107 1142 11578
intro 11579
dne 11580
intro 11581
intro 11582
gen 11583
gen 11584
mp 211 11521 11585
intro 11586
imp 223 1666
all 11588
imp 206 11589
all 11590
imp 97 89
imp 11592 1694
all 11593
ind 206
mp 97 1142 3916
intro 11596
dne 11597
intro 11598
gen 11599
mp 11594 11595 11600
imp 11092 374
spec 11602 1 1142
imp 639 2883
spec 175 17 1142
spec 11604 1 11605
mp 121 11606 1142
subst 2080 193 5 1911 11607
mp 781 1142 11608
intro 11609
mp 283 11603 11610
mp 275 1913 11611
subst 1908 193 5 1911 11612
mp 1868 1142 11613
intro 11614
gen 11615
mp 196 11522 11616
intro 11617
dne 11618
mp 1666 1142 11619
intro 11620
spec 97 6 1142
subst 1873 0 1 10710 11622
mp 1666 1142 11623
intro 11624
mp 192 11621 11625
intro 11626
dne 11627
intro 11628
gen 11629
intro 11630
gen 11631
mp 11591 11601 11632
mp 207 11587 11633
intro 11634
= 193 0
imp 11636 89
= 6 193
imp 11638 89
all 11639
imp 11640 89
imp 11637 11641
imp 198 11642
all 11643
= 0 0
imp 11645 89
= 0 193
imp 11647 89
all 11648
imp 11649 89
imp 11646 11650
ind 198
refl 0
law 11653
mp 11645 1142 11654
intro 11655
dne 11656
intro 11657
mp 11651 11652 11658
= 193 193
spec 11639 1 1142
refl 193
law 11662
mp 11660 11661 11663
intro 11664
intro 11665
intro 11666
gen 11667
mp 11644 11659 11668
mp 199 11635 11669
intro 11670
mp 186 11510 1142
spec 109 5 1699
subst 1088 5 1 1142 1910
mp 1090 11673 11674
mp 204 11672 11675
mp 4651 4652 11676
intro 11677
intro 11678
gen 11679
gen 11680
mp 190 11671 11681
intro 11682
nz 1
law 11684
= 1036 1234
+ 1 6
= 11687 1045
= 6 0
imp 11688 11689
+ 1 168
= 11691 13
= 168 5
imp 11692 11693
all 11694
spec 46 193 1142
spec 11695 0 11696
spec 11690 5 11697
= 1 9175
refl 1234
law 11700
subst 11699 1234 5 9179 11701
subst 9162 5 1234 11702 1142
subst 1150 1151 7 9194 1252
subst 1150 7 1234 11703 11704
mp 11686 11698 11705
mp 11636 11685 11706
mp 89 1142 11707
intro 11708
gen 11709
mp 179 1142 11710
intro 11711
dne 11712
intro 11713
gen 11714
mp 182 11683 11715
intro 11716
spec 11461 1 1142
= 3507 193
= 1 135
refl 25
law 11721
subst 11720 25 5 1142 11722
subst 1088 5 25 11723 1910
= 3507 1
+ 51 42
= 1 796
+ 42 51
+ 3546 51
= 11729 1
+ 1 9163
spec 1163 17 1165
+ 1 1169
+ 5 3600
= 11734 8
refl 11733
law 11736
subst 11735 1169 9163 9555 11737
+ 3546 1
= 11739 1219
spec 22 17 1178
spec 11740 51 11741
subst 11730 11733 11731 11738 11742
subst 11730 11731 11726 11732 11743
s 42
= 1 11729
+ 42 0
s 11747
+ 3546 0
s 11749
= 11750 193
add0 42
law 11752
refl 11748
law 11754
subst 11751 11747 42 11753 11755
addS 42 0
law 11757
subst 11730 11748 11745 11756 11758
refl 11728
law 11760
subst 11746 11728 11745 11759 11761
= 796 193
refl 798
law 11764
subst 11763 25 42 1360 11765
subst 3792 11745 11728 11762 11766
subst 3792 11728 11726 11744 11767
subst 11727 798 11726 11768 11765
+ 3572 5
= 11770 1
+ 51 135
= 11772 230
refl 1216
law 11774
subst 11773 25 42 1360 11775
= 3573 3577
spec 3593 17 3594
spec 11777 1 11778
subst 11771 1216 11726 11776 11779
= 3507 13
refl 169
law 11782
subst 11781 168 9163 9570 11783
subst 11725 9166 11726 11780 11784
subst 11725 11726 798 11769 11785
subst 11719 25 5 11724 11786
mp 170 11718 11787
intro 11788
mp 11463 1142 11789
intro 11790
gen 11791
mp 107 1142 11792
intro 11793
dne 11794
intro 11795
gen 11796
gen 11797
mp 176 11717 11798
intro 11799
spec 130 1 1142
+ 113 5
= 11802 18
= 7343 113
= 3578 112
imp 11804 11805
= 4088 8
= 4087 5
imp 11807 11808
all 11809
spec 40 113 1142
spec 11810 17 11811
spec 11806 5 11812
+ 3578 17
= 11814 1
+ 1 3546
+ 133 5
= 1 11817
= 11817 1
+ 3495 5
= 11820 1
+ 5 1331
spec 32 112 1356
+ 17 3578
= 11824 25
refl 1219
law 11826
subst 11825 113 1331 3584 11827
+ 3495 1
+ 17 128
= 11829 11830
spec 1368 112 1369
spec 11831 1 11832
subst 11821 1219 11822 11828 11833
subst 11821 11822 11816 11823 11834
= 11817 13
refl 159
law 11837
subst 11836 135 3546 3817 11838
subst 11819 11739 11816 11835 11839
subst 11818 159 11816 11840 11838
+ 1331 5
+ 5 127
+ 11843 17
= 11844 1
+ 1 135
+ 5 133
= 11847 8
refl 11846
law 11849
subst 11848 135 3546 3817 11850
+ 11843 1
= 11852 1339
spec 22 112 1178
spec 11853 5 11854
subst 11845 11846 11816 11851 11855
= 11814 42
refl 11802
law 11858
subst 11857 113 1331 3584 11859
subst 11815 11842 11816 11856 11860
subst 11815 11816 159 11841 11861
subst 11815 159 18 1142 11862
mp 11803 11813 11863
mp 114 11801 11864
intro 11865
mp 132 1142 11866
intro 11867
gen 11868
mp 162 1142 11869
intro 11870
dne 11871
intro 11872
gen 11873
gen 11874
gen 11875
mp 167 11800 11876
intro 11877
* 375 112
+ 11879 1
= 11880 146
imp 11881 89
all 11882
imp 11883 89
* 519 127
+ 11885 1
= 11886 11879
imp 11887 89
all 11888
imp 11889 89
+ 7254 7125
+ 11879 11891
= 11892 146
spec 11888 11891 1142
+ 7279 64
+ 11885 11895
= 11896 7748
= 1 6434
refl 482
law 11899
subst 11898 482 127 1142 11900
subst 5417 127 482 11901 5419
* 6434 5
+ 7279 11903
+ 11885 11904
* 6434 1
= 11905 11906
= 1 3578
refl 113
law 11909
subst 11908 113 17 1142 11910
subst 6465 17 113 11911 6472
= 11905 1
+ 7254 7391
+ 6478 11914
+ 64 11915
* 482 113
* 6434 3578
= 1 11918
= 11918 1
+ 5 375
* 11921 1331
+ 17 519
* 11923 11843
= 11924 1
+ 64 7254
+ 6478 7391
+ 11926 11927
+ 7278 7279
* 127 519
+ 6497 11930
+ 11929 11931
= 11932 1
+ 7254 11927
+ 64 11934
+ 7279 11931
+ 7278 11936
= 11937 7297
+ 7279 6524
+ 6497 8617
= 11939 11940
spec 9614 6478 9615
spec 11941 7391 11942
refl 11935
law 11944
subst 11938 11934 11915 11943 11945
+ 11929 1
+ 7278 8617
= 11947 11948
spec 7411 7254 7412
spec 11949 11927 11950
subst 11933 11935 11916 11946 11951
* 5 1331
* 375 1331
+ 11953 11954
* 17 11843
* 519 11843
+ 11956 11957
= 11958 1
+ 11926 11954
+ 11929 11957
= 11961 11947
= 11957 1
+ 6792 11879
+ 7098 11885
= 11965 1
+ 6478 11879
+ 6497 11885
= 11968 6524
spec 7105 112 7106
refl 11967
law 11971
subst 11969 11879 7391 11970 11972
+ 1 11885
= 11965 11974
refl 11964
law 11976
subst 11975 6792 6478 7107 11977
subst 11966 11967 11927 11973 11978
* 519 8
+ 7098 7104
= 11980 11981
* 526 8
* 526 5
+ 11984 9758
= 11983 11985
all 11986
spec 74 375 1142
spec 11987 1 11988
spec 11982 112 11989
subst 11963 11964 11927 11979 11990
refl 11960
law 11992
subst 11962 11954 11927 11991 11993
+ 1 11957
= 11958 11995
= 11956 1
+ 59 7254
+ 69 7279
= 11999 9434
refl 11998
law 12001
subst 12000 59 64 1266 12002
spec 1300 1 1301
spec 72 112 12004
subst 11997 11998 11926 12003 12005
refl 11955
law 12007
subst 11996 11953 11926 12006 12008
subst 11959 11960 11928 11994 12009
* 11923 1
+ 70 7104
= 12011 12012
* 135 1
+ 252 59
= 12014 12015
all 12016
spec 80 5 1142
spec 12017 375 12018
spec 12013 1331 12019
subst 11925 11955 11928 12010 12020
subst 11925 11928 11916 11952 12021
* 11921 113
* 11923 3578
= 12024 12011
refl 12023
law 12026
subst 12025 113 1331 3584 12027
* 1 3578
= 11918 12029
spec 6739 5 6740
refl 11917
law 12032
subst 12030 482 11921 12031 12033
subst 11920 12023 11922 12028 12034
subst 11920 11922 11916 12022 12035
subst 11919 11917 11916 12036 12033
+ 6478 7254
+ 64 12038
+ 7391 12039
+ 6497 7279
+ 7278 12041
+ 11930 12042
= 12043 1
+ 7391 12038
+ 64 12045
+ 11930 12041
+ 7278 12047
= 12048 7297
= 12047 1
+ 7391 7254
+ 6478 12051
+ 11930 7279
+ 6497 12053
= 12054 6524
+ 11930 1
+ 1 11930
= 12056 12057
spec 15 7391 1142
spec 12058 7254 12059
refl 12052
law 12061
subst 12055 12051 11914 12060 12062
+ 11930 6524
+ 6497 12056
= 12064 12065
* 375 526
+ 12067 8
+ 12067 1
+ 5 12069
= 12068 12070
all 12071
spec 34 7391 1142
spec 12072 6478 12073
spec 12066 7254 12074
subst 12050 12052 11915 12063 12075
refl 12046
law 12077
subst 12049 12045 11915 12076 12078
+ 11930 7297
+ 7278 12056
= 12080 12081
spec 12072 64 12073
spec 12082 12038 12083
subst 12044 12046 11916 12079 12084
* 482 1
+ 7254 12086
+ 7391 12087
+ 11930 11904
= 12089 12056
= 11904 1
+ 64 6478
+ 7254 12092
+ 7278 6497
+ 7279 12094
= 12095 1
+ 7254 6478
+ 64 12097
+ 7279 6497
+ 7278 12099
= 12100 7297
spec 9435 6478 9436
refl 12098
law 12103
subst 12101 12097 12038 12102 12104
+ 7279 7297
= 12106 11948
spec 9614 64 9615
spec 12107 6478 12108
subst 12096 12098 12039 12105 12109
= 11904 8617
= 11903 1
* 11921 1
* 11923 5
= 12114 1
+ 59 6792
+ 69 7098
= 12117 1
+ 64 6792
+ 7278 7098
= 12120 7297
refl 12119
law 12122
subst 12121 6792 6478 7107 12123
= 12117 7111
refl 12116
law 12126
subst 12125 59 64 1266 12127
subst 12118 12119 12092 12124 12128
spec 12013 1 12019
subst 12115 12116 12092 12129 12130
= 11903 64
refl 12086
law 12133
subst 12132 482 11921 12031 12134
subst 12112 12113 12092 12131 12135
refl 12087
law 12137
subst 12111 12086 12092 12136 12138
subst 12091 12093 12039 12110 12139
refl 12088
law 12141
subst 12090 12087 12039 12140 12142
+ 1 11904
= 11905 12144
+ 11879 12087
refl 12146
law 12147
subst 12145 11879 7391 11970 12148
subst 11913 12088 12040 12143 12149
subst 11913 12040 11916 12085 12150
subst 11913 11916 11917 12037 12151
subst 11907 113 17 11912 12152
subst 11897 482 127 11902 12153
mp 11893 11894 12154
intro 12155
mp 11890 1142 12156
intro 12157
gen 12158
mp 116 1142 12159
intro 12160
dne 12161
mp 11884 1142 12162
intro 12163
gen 12164
mp 131 1142 12165
intro 12166
dne 12167
intro 12168
intro 12169
gen 12170
gen 12171
gen 12172
gen 12173
mp 158 11878 12174
intro 12175
= 3651 133
imp 12177 89
all 12178
imp 12179 89
+ 519 127
+ 12181 1
= 12182 3646
imp 12183 89
all 12184
imp 12185 89
+ 3646 8
= 12187 133
spec 12184 8 1142
+ 12181 18
= 12190 1331
+ 6434 1
= 12190 12192
= 12190 1
+ 112 375
+ 5 12195
+ 1 12196
+ 482 113
+ 6434 3578
= 1 12199
= 12199 1
+ 11921 1331
+ 11923 11843
= 12203 1
+ 1 12195
+ 5 12205
spec 32 12195 1356
+ 375 1331
+ 5 12208
+ 519 11843
+ 17 12210
= 12211 25
= 12210 1
+ 1 3646
+ 5 12181
= 12215 8
spec 6739 112 6740
refl 12214
law 12218
subst 12216 3646 12195 12217 12219
+ 519 8
+ 5 3765
= 12221 12222
+ 526 8
+ 5 4154
= 12224 12225
all 12226
spec 34 375 1142
spec 12227 1 12228
spec 12223 112 12229
subst 12213 12214 12205 12220 12230
refl 12209
law 12232
subst 12212 12208 12205 12231 12233
+ 11923 1
+ 17 3765
= 12235 12236
spec 1368 375 1369
spec 12237 1331 12238
subst 12204 12209 12206 12234 12239
subst 12204 12206 12197 12207 12240
+ 11921 113
+ 11923 3578
= 12243 12235
refl 12242
law 12245
subst 12244 113 1331 3584 12246
+ 1 3578
= 12199 12248
refl 12198
law 12250
subst 12249 482 11921 12031 12251
subst 12201 12242 12202 12247 12252
subst 12201 12202 12197 12241 12253
subst 12200 12198 12197 12254 12251
+ 12195 13
+ 127 519
+ 12257 1156
= 12258 1
+ 1 11921
+ 112 12260
+ 5 11923
+ 127 12262
= 12263 1
+ 112 11921
+ 1 12265
+ 127 11923
+ 5 12267
= 12268 8
+ 127 25
= 12270 11830
spec 7033 5 7034
spec 12271 375 12272
refl 12266
law 12274
subst 12269 12265 12196 12273 12275
spec 1340 11921 7041
subst 12264 12266 12197 12276 12277
+ 375 13
+ 112 12279
+ 519 1156
+ 127 12281
= 12282 128
= 12281 1
+ 1 482
+ 5 6434
= 12286 8
refl 12285
law 12288
subst 12287 482 11921 12031 12289
spec 12223 5 12229
subst 12284 12285 12260 12290 12291
refl 12280
law 12293
subst 12283 12279 12260 12292 12294
+ 12257 1
+ 127 3765
= 12296 12297
+ 482 1
= 12299 7030
all 12300
spec 23 112 1142
spec 12301 375 12302
spec 12298 13 12303
subst 12259 12280 12261 12295 12304
subst 12259 12261 12197 12278 12305
+ 12195 8
+ 12257 18
= 12308 12296
refl 12307
law 12310
subst 12309 8 13 1145 12311
= 12190 1328
refl 12187
law 12314
subst 12313 3646 12195 12217 12315
subst 12194 12307 12256 12312 12316
subst 12194 12256 12197 12306 12317
subst 12194 12197 12198 12255 12318
subst 12193 113 17 11912 12319
subst 12191 482 127 11902 12320
mp 12188 12189 12321
intro 12322
mp 12186 1142 12323
intro 12324
gen 12325
mp 116 1142 12326
intro 12327
dne 12328
mp 12180 1142 12329
intro 12330
gen 12331
mp 131 1142 12332
intro 12333
dne 12334
intro 12335
intro 12336
gen 12337
gen 12338
gen 12339
gen 12340
mp 145 12176 12341
intro 12342
= 1338 17
spec 11286 8 1142
+ 375 18
= 12346 1
= 12346 13
= 1 4087
subst 12349 3578 112 1142 4216
refl 112
law 12351
subst 8419 112 3578 12350 12352
+ 1 11843
+ 4087 5
= 1 12355
= 12355 1
+ 4403 5
= 12358 1
+ 5 3581
spec 32 127 1356
+ 17 482
= 12362 25
spec 6807 1 6808
refl 1339
law 12365
subst 12363 128 3581 12364 12366
+ 4403 1
+ 17 1512
= 12368 12369
spec 1368 127 1369
spec 12370 1 12371
subst 12359 1339 12360 12367 12372
subst 12359 12360 12354 12361 12373
= 12355 13
spec 6807 5 6808
refl 7343
law 12377
subst 12375 3578 11843 12376 12378
subst 12357 11852 12354 12374 12379
subst 12356 7343 12354 12380 12378
+ 127 13
+ 375 1156
= 12383 1
+ 5 4087
= 12385 8
refl 12248
law 12387
subst 12386 3578 11843 12376 12388
all 12223
spec 34 127 1142
spec 12390 1 12391
spec 7032 5 12392
subst 12384 12248 12354 12389 12393
= 12346 1512
refl 1338
law 12396
subst 12395 8 13 1145 12397
subst 12347 12382 12354 12394 12398
subst 12347 12354 7343 12381 12399
subst 12348 3578 112 12353 12400
subst 12347 113 17 11912 12401
mp 12344 12345 12402
intro 12403
mp 11288 1142 12404
intro 12405
gen 12406
mp 116 1142 12407
intro 12408
dne 12409
mp 1877 1142 12410
intro 12411
gen 12412
mp 116 1142 12413
intro 12414
dne 12415
intro 12416
intro 12417
gen 12418
gen 12419
gen 12420
mp 126 12343 12421
intro 12422
= 1234 1
spec 106 0 1142
= 9175 1
subst 12426 5 1 1142 9179
mp 12424 12425 12427
intro 12428
intro 12429
gen 12430
gen 12431
mp 111 12423 12432
intro 12433
= 1228 193
spec 100 51 1142
subst 847 193 230 1248 11663
subst 1232 230 193 12437 1230
mp 12435 12436 12438
intro 12439
gen 12440
mp 103 12434 12441
intro 12442
spec 95 1 1142
spec 3 1 1142
mp 3 12444 12445
intro 12446
gen 12447
mp 98 12443 12448
intro 12449
spec 90 0 1142
mp 1046 12451 1238
intro 12452
gen 12453
mp 93 12450 12454
intro 12455
* 69 193
* 17 1040
= 12457 12458
imp 84 12459
all 12460
* 59 0
* 5 1048
= 12462 12463
ind 84
* 69 0
= 12466 1
* 5 0
* 17 0
= 12469 70
= 1 12468
refl 1048
law 12472
subst 12471 1048 0 1387 12473
refl 12468
law 12475
subst 12470 0 1048 12474 12476
= 1 12469
mul0 5
law 12479
subst 12478 12468 0 12480 12476
subst 10704 12468 12463 12477 12481
mul0 59
law 12483
subst 12467 0 12463 12482 12484
mp 12464 12465 12485
* 359 6
= 12487 1
+ 82 69
* 359 5
+ 12490 359
= 12491 1
+ 83 69
+ 9865 359
= 12494 1
* 17 1041
* 112 1260
= 12497 252
= 1 1257
mulS 5 1
law 12500
subst 12499 1040 1041 12501 1308
refl 12496
law 12503
subst 12498 1041 1040 12502 12504
= 1 12497
+ 69 1
* 112 12507
+ 9865 252
= 12508 12509
spec 7478 59 7479
spec 12510 5 12511
subst 12506 12496 12493 12512 12504
subst 12495 12496 12458 12505 12513
= 12491 8975
refl 12489
law 12516
subst 12515 82 83 1142 12517
subst 12492 12493 12458 12514 12518
mulS 69 1
law 12520
subst 12488 12489 12458 12519 12521
intro 12522
gen 12523
mp 12461 12486 12524
gen 12525
gen 12526
mp 87 12456 12527
intro 12528
* 1318 5
= 12530 1
* 1 18
* 5 1318
= 12533 1
+ 1263 64
+ 7254 7278
= 12536 1
+ 70 64
+ 148 7278
+ 148 1
= 12539 12540
spec 66 1 1142
spec 65 5 12542
refl 12538
law 12544
subst 12541 64 59 12543 12545
+ 1 7278
= 12536 12547
spec 65 17 12542
refl 12535
law 12550
subst 12548 1263 70 12549 12551
subst 12537 12538 77 12546 12552
* 5 113
+ 7254 59
= 12554 12555
spec 73 17 6684
spec 12556 5 12557
subst 12534 12535 77 12553 12558
* 1318 1
* 1 1318
= 12560 12561
spec 66 18 1142
spec 12562 1 12563
subst 12531 12532 77 12559 12564
gen 12565
gen 12566
gen 12567
mp 81 12529 12568
intro 12569
* 17 1036
* 17 193
+ 69 12572
= 12571 12573
imp 72 12574
all 12575
* 5 1045
+ 59 12468
= 12577 12578
ind 72
* 17 1234
= 12581 1
= 69 1
+ 59 0
+ 69 0
= 12585 12507
refl 12584
law 12587
subst 12586 0 12468 12481 12588
= 1 12585
add0 59
law 12591
subst 12590 12584 59 12592 12588
subst 12583 12584 12578 12589 12593
= 12581 70
refl 12577
law 12596
subst 12595 1045 1 1238 12597
subst 12582 59 12578 12594 12598
mp 12579 12580 12599
* 112 1149
= 12601 1
* 17 9
* 112 1152
= 12604 1
+ 68 17
* 112 18
+ 12607 112
= 12608 1
+ 71 17
+ 359 148
+ 12611 112
= 12612 1
+ 70 17
+ 69 12614
+ 148 112
+ 359 12616
+ 359 1
= 12617 12618
* 112 6
= 1 12620
mulS 17 1
law 12622
refl 12572
law 12624
subst 12621 12572 12614 12623 12625
refl 12615
law 12627
subst 12619 12614 12572 12626 12628
+ 12611 1
+ 359 12540
= 12630 12631
+ 7249 5
+ 12633 1
+ 7249 8
= 12634 12635
all 12636
spec 23 69 1142
spec 12637 70 12638
spec 12632 17 12639
subst 12613 12615 12573 12629 12640
= 12608 1331
refl 12606
law 12643
subst 12642 68 71 1142 12644
subst 12609 12610 12573 12641 12645
mulS 17 8
law 12647
subst 12605 12606 12573 12646 12648
= 12601 252
addS 5 1
law 12651
refl 12571
law 12653
subst 12650 1036 9 12652 12654
subst 12602 12603 12573 12649 12655
intro 12656
gen 12657
mp 12576 12600 12658
gen 12659
gen 12660
mp 75 12570 12661
intro 12662
= 1040 10730
imp 65 12664
all 12665
= 1048 48
ind 65
= 12468 1
* 0 5
= 1 12670
spec 49 1 1142
refl 48
law 12673
subst 12671 48 0 12672 12674
subst 12669 0 48 12675 1387
mp 12667 12668 12676
= 1260 1
* 6 17
= 1 12679
spec 62 1 1142
spec 61 5 12681
refl 10730
law 12683
subst 12680 10730 1259 12682 12684
subst 1262 59 64 1142 1268
subst 12678 1259 10730 12685 12686
subst 1258 1041 10730 12687 12501
intro 12688
gen 12689
mp 12666 12677 12690
gen 12691
mp 67 12663 12692
intro 12693
* 6 193
+ 1040 193
= 12695 12696
imp 61 12697
all 12698
+ 1048 0
= 10853 12700
ind 61
= 10857 1
+ 12468 0
= 1 12704
add0 1048
law 12706
refl 12700
law 12708
subst 12705 12700 1048 12707 12709
subst 10704 1048 12700 12710 12474
subst 12703 0 12700 12711 10861
mp 12701 12702 12712
* 168 6
= 12714 1
+ 9399 168
= 12716 1
+ 60 6
+ 69 5
+ 12719 168
= 12720 1
+ 60 5
s 12722
+ 12719 17
s 12724
= 12725 1
+ 1041 1
s 12727
+ 1260 5
s 12729
= 12730 1
+ 1041 193
+ 1260 6
= 12733 11687
refl 12732
law 12735
subst 12734 1041 1040 12502 12736
= 1 12733
addS 1041 1
law 12739
subst 12738 12732 12728 12740 12736
subst 12731 12732 12696 12737 12741
= 12725 193
+ 12719 1
+ 12507 5
= 12744 12745
+ 452 1
+ 12618 5
= 12747 12748
all 12749
spec 29 59 1142
spec 12750 1 12751
spec 12746 5 12752
refl 12723
law 12754
subst 12743 12722 12727 12753 12755
subst 12726 12728 12696 12742 12756
addS 60 5
law 12758
subst 12721 12723 12696 12757 12759
= 12716 11691
subst 12761 58 60 1142 10980
subst 12717 12718 12696 12760 12762
mulS 6 1
law 12764
subst 12715 10978 12696 12763 12765
intro 12766
gen 12767
mp 12699 12713 12768
gen 12769
mp 63 12694 12770
intro 12771
* 51 193
= 12773 193
imp 56 12774
all 12775
= 3360 0
ind 56
mp 12777 12778 3436
* 51 6
= 12780 1
+ 55 51
+ 812 51
= 12783 1
+ 55 0
s 12785
+ 812 0
s 12787
= 12788 1
s 55
= 813 193
refl 12790
law 12792
subst 12791 55 1 1142 12793
= 12788 193
add0 55
law 12796
refl 12786
law 12798
subst 12795 12785 55 12797 12799
subst 12789 12790 193 12794 12800
addS 55 0
law 12802
subst 12784 12786 193 12801 12803
mulS 51 1
law 12805
subst 12781 12782 193 12804 12806
intro 12807
gen 12808
mp 12776 12779 12809
mp 57 12772 12810
intro 12811
= 1276 1
+ 1048 1
+ 12468 5
= 12815 1
= 12815 13
refl 12814
law 12818
subst 12817 1048 0 1387 12819
subst 12816 2 1 12445 12820
mulS 1 0
law 12822
subst 12813 12814 1 12821 12823
gen 12824
mp 54 12812 12825
intro 12826
* 0 193
= 12828 0
imp 49 12829
all 12830
* 0 0
= 12832 0
ind 49
mul0 0
law 12835
mp 12833 12834 12836
* 0 6
= 12838 1
+ 48 0
+ 12670 0
= 12841 1
add0 48
law 12843
subst 12842 48 0 1142 12844
mulS 0 1
law 12846
subst 12839 12840 0 12845 12847
intro 12848
gen 12849
mp 12831 12837 12850
mp 50 12827 12851
intro 12852
= 113 25
imp 12854 5448
= 128 8
= 127 5
imp 12856 12857
all 12858
spec 40 17 1142
spec 12859 5 12860
spec 12855 1 12861
= 135 1
= 3546 1
spec 14 5 1229
subst 12864 13 8 12865 1142
subst 12863 42 8 12866 1360
mp 36 12862 12867
intro 12868
gen 12869
gen 12870
gen 12871
mp 47 12853 12872
intro 12873
+ 17 193
= 12875 1036
imp 12876 37
imp 38 12877
all 12878
= 1234 1045
imp 12880 104
ind 38
subst 12426 1045 1 1238 1142
subst 2948 1234 1 12883 11702
intro 12884
mp 12881 12882 12885
= 798 9
inj 25 8
law 12888
+ 112 6
= 12890 1
subst 12891 1036 9 12652 1142
= 1 12890
addS 17 1
law 12894
refl 12875
law 12896
subst 12893 12875 798 12895 12897
subst 3792 12875 9 12892 12898
mp 12887 12889 12899
mp 36 1142 12900
intro 12901
intro 12902
gen 12903
mp 12879 12886 12904
gen 12905
gen 12906
mp 41 12874 12907
intro 12908
subst 1320 1176 31 1371 1377
= 1 1319
+ 1318 1
= 12912 7323
spec 7345 5 7346
spec 12913 1 12914
subst 12911 19 20 12915 1376
subst 1324 19 31 12910 12916
gen 12917
gen 12918
gen 12919
mp 35 12909 12920
intro 12921
+ 135 17
= 1 12923
spec 7345 1 7346
spec 1367 5 12925
refl 26
law 12927
subst 12924 26 1325 12926 12928
subst 1324 1325 26 12929 1349
subst 1320 20 26 12930 12915
gen 12931
gen 12932
gen 12933
mp 30 12922 12934
intro 12935
+ 18 193
+ 17 1036
= 12937 12938
imp 21 12939
all 12940
+ 8 0
+ 5 1045
= 12942 12943
ind 21
+ 18 0
= 12946 1
= 18 25
= 1 1234
refl 1045
law 12950
subst 12949 1045 1 1238 12951
refl 8
law 12953
subst 12948 1 1045 12952 12954
add0 8
law 12956
subst 12947 8 12943 12955 12957
mp 12944 12945 12958
+ 1318 6
= 12960 1
s 19
s 1319
= 12963 1
s 20
s 1322
= 12966 1
+ 17 9
+ 112 1152
= 12969 113
= 1 1149
subst 12971 1036 9 12652 1250
refl 12968
law 12973
subst 12970 9 1036 12972 12974
= 1 12969
addS 17 8
law 12977
subst 12976 12968 12965 12978 12974
subst 12967 12968 12938 12975 12979
= 12963 193
refl 12962
law 12982
subst 12981 19 20 1142 12983
subst 12964 12965 12938 12980 12984
addS 18 1
law 12986
subst 12961 12962 12938 12985 12987
intro 12988
gen 12989
mp 12941 12959 12990
gen 12991
gen 12992
mp 24 12936 12993
intro 12994
= 1036 3832
imp 14 12996
all 12997
= 1045 2
ind 14
+ 0 5
= 1 13001
refl 2
law 13003
subst 13002 2 1 12445 13004
subst 12424 1 2 13005 1238
mp 12999 13000 13006
= 1 3835
spec 11 1 1142
spec 10 5 13009
subst 13008 3832 1183 13010 3841
subst 1201 8 13 1142 1203
subst 1154 1183 3832 13011 13012
subst 1150 9 3832 13013 12652
intro 13014
gen 13015
mp 12998 13007 13016
gen 13017
mp 16 12995 13018
intro 13019
+ 6 193
s 1036
= 13021 13022
imp 10 13023
all 13024
+ 193 0
= 13026 1233
ind 10
+ 6 0
= 13029 1
subst 11638 1 1045 12952 11663
add0 193
law 13032
subst 13030 193 1233 13031 13033
mp 13027 13028 13034
+ 168 6
= 13036 1
s 7
s 3500
= 13039 1
s 9
s 1152
= 13042 193
refl 13041
law 13044
subst 13043 9 1036 12972 13045
= 13039 193
refl 13038
law 13048
subst 13047 7 9 1142 13049
subst 13040 13041 13022 13046 13050
addS 6 1
law 13052
subst 13037 13038 13022 13051 13053
intro 13054
gen 13055
mp 13025 13035 13056
gen 13057
mp 12 13020 13058
intro 13059
+ 0 193
= 13061 193
imp 3 13062
all 13063
= 3426 0
ind 3
mp 13065 13066 3428
+ 0 6
= 13068 1
s 2
s 13001
= 13071 193
refl 13070
law 13073
subst 13072 2 1 1142 13074
addS 0 1
law 13076
subst 13069 13070 193 13075 13077
intro 13078
gen 13079
mp 13064 13067 13080
mp 4 13060 13081"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 16
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 16 result7
    (link Peanis.Theory.pa target part7.rest 5 result8 bodyOk)))))))))
theorem exportedNegative :
    (((((((((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2)))))) → ((((∀ n0 : Nat, ((n0 + 0) = n0)) → ((∀ n0 : Nat, ((n0 * 0) = 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)))))) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)))))) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (n0 = n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ n0)) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((n0 = n1) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((Nat.succ (n1 + n3)) = n0) → (((Nat.succ (n2 + n4)) = n0) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n0 : Nat, (((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = 0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n4)) → False)) → False) → False)) → False) → (((n4 = (Nat.succ n3)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n3) → False)) → False)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((n7 = (Nat.succ n6)) → False) → ((∀ n8 : Nat, (((n7 + n8) = n6) → False)) → False)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n2 = (Nat.succ n1)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False)) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((n7 = (Nat.succ n6)) → False) → ((∀ n8 : Nat, (((n7 + n8) = n6) → False)) → False)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → (((n6 = (Nat.succ n5)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n5) → False)) → False)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2)))))) ∧ ((∀ n0 : Nat, ((n0 + 0) = n0)) ∧ (∀ n0 : Nat, ((n0 * 0) = 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1))) → ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1))) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → (n0 = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → False) → (∃ n2 : Nat, ((n0 + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n1))) → (∃ n2 : Nat, ((n0 + n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (((n0 = n1) → False) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((Nat.succ (n1 + n2)) = n0) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((Nat.succ (n1 + n3)) = n0) → (((Nat.succ (n2 + n4)) = n0) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (∃ n5 : Nat, (((Nat.succ n4) + n5) = n3))))))))))))))))))))) ∧ ((∃ n0 : Nat, (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) ∧ (((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) ∧ (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n2) + n5) = 0)) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n4)))) → (((n4 = (Nat.succ n3)) → False) → (∃ n5 : Nat, ((n4 + n5) = n3))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → (((n7 = (Nat.succ n6)) → False) → (∃ n8 : Nat, ((n7 + n8) = n6))))))))))))) → ((((n2 = (Nat.succ n1)) → False) → (∃ n3 : Nat, ((n2 + n3) = n1))) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → (((n7 = (Nat.succ n6)) → False) → (∃ n8 : Nat, ((n7 + n8) = n6)))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → (((n6 = (Nat.succ n5)) → False) → (∃ n7 : Nat, ((n6 + n7) = n5))))))))))))) → (∃ n2 : Nat, ((n1 + n2) = n0)))))))) :=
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
