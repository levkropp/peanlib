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


namespace Replay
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
imp 108 38"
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
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
v n3
+ 61 1
= 62 17
bot
imp 63 64
all 65
imp 66 64
= 1 17
imp 67 68
= 25 61
imp 70 64
all 71
imp 72 64
= 1 5
imp 73 74
imp 75 64
imp 69 76
imp 77 64
imp 78 69
all 79
all 80
all 81
imp 78 75
all 83
all 84
all 85
imp 86 64
imp 82 87
imp 88 64
s 1
+ 5 90
= 91 9
all 92
all 93
* 5 90
+ 44 5
= 95 96
all 97
all 98
+ 1 0
= 100 1
all 101
* 1 0
= 103 0
all 104
imp 105 64
imp 102 106
imp 107 64
imp 108 64
imp 24 109
imp 110 64
imp 111 64
imp 52 112
imp 113 64
imp 114 64
imp 99 115
imp 116 64
imp 117 64
imp 94 118
imp 119 64
imp 120 64
imp 16 121
imp 122 64
= 8 17
imp 73 124
= 1 0
imp 67 126
imp 127 64
imp 125 128
imp 129 64
imp 130 125
all 131
all 132
all 133
imp 130 127
all 135
all 136
all 137
imp 138 64
imp 134 139
imp 140 64
imp 141 64
imp 123 142
imp 143 64
hyp
+ 1 17
= 25 146
spec 15 5 145
spec 147 1 148
gen 149
gen 150
mp 16 145 151
+ 17 6
= 153 1
+ 39 13
s 18
= 1 156
= 156 1
+ 13 39
+ 5 17
+ 160 39
= 161 1
+ 39 5
+ 1 163
+ 39 1
+ 5 165
+ 39 8
= 166 167
spec 34 1 145
spec 33 39 169
spec 168 5 170
+ 5 39
+ 1 172
+ 17 39
+ 5 174
= 175 8
spec 147 39 148
refl 173
law 178
subst 176 172 163 177 179
+ 160 1
= 181 31
spec 23 1 145
spec 22 5 183
spec 182 39 184
subst 162 173 164 180 185
subst 162 164 155 171 186
s 13
= 1 161
+ 13 0
s 190
+ 160 0
s 192
= 193 90
add0 13
law 195
refl 191
law 197
subst 194 190 13 196 198
addS 13 0
law 200
subst 162 191 188 199 201
refl 159
law 203
subst 189 159 188 202 204
= 156 90
refl 9
law 207
subst 206 8 13 149 208
subst 158 188 159 205 209
subst 158 159 155 187 210
subst 157 9 155 211 208
+ 17 163
= 213 1
+ 39 18
= 215 165
refl 167
law 217
subst 216 8 13 149 218
+ 17 165
+ 39 25
= 220 221
+ 61 8
+ 5 62
= 223 224
all 225
spec 34 5 145
spec 226 39 227
spec 222 1 228
subst 214 167 155 219 229
= 153 25
= 6 1
+ 1 39
spec 15 1 145
spec 14 39 234
= 1 172
= 172 1
s 100
+ 5 0
s 239
= 240 90
add0 1
law 242
refl 238
law 244
subst 241 100 1 243 245
addS 1 0
law 247
subst 237 238 90 246 248
refl 233
law 250
subst 236 233 90 249 251
subst 232 233 165 235 252
refl 91
law 254
subst 231 90 165 253 255
subst 154 166 155 230 256
subst 154 155 9 212 257
gen 258
gen 259
mp 94 145 260
* 17 6
= 262 1
+ 49 5
+ 54 17
= 1 265
= 265 146
* 1 17
= 55 268
spec 51 5 145
spec 269 1 270
refl 96
law 272
subst 267 44 49 271 273
subst 266 96 264 274 273
* 5 165
* 17 163
= 277 1
+ 5 49
spec 147 49 148
* 5 39
+ 281 44
* 17 39
+ 283 54
= 284 1
+ 5 44
+ 17 54
= 287 25
refl 286
law 289
subst 288 44 49 271 290
+ 1 54
= 284 292
spec 41 5 145
refl 282
law 295
subst 293 281 5 294 296
subst 285 286 279 291 297
* 17 165
+ 283 55
= 299 300
* 61 8
* 61 5
* 61 1
+ 303 304
= 302 305
all 306
spec 59 5 145
spec 307 39 308
spec 301 1 309
subst 278 282 279 298 310
subst 278 279 264 280 311
= 262 55
refl 95
law 314
subst 313 90 165 253 315
subst 263 276 264 312 316
subst 263 264 96 275 317
gen 318
gen 319
mp 99 145 320
gen 271
gen 322
mp 52 145 323
+ 61 17
+ 325 5
= 326 1
+ 1 160
+ 61 18
= 1 329
= 329 1
+ 17 13
+ 61 160
= 333 1
+ 1 18
+ 5 325
= 336 8
+ 1 61
= 62 338
spec 15 17 145
spec 339 5 340
refl 335
law 342
subst 337 18 160 341 343
v n4
+ 345 8
+ 345 1
+ 5 347
= 346 348
all 349
spec 34 17 145
spec 350 1 351
spec 225 5 352
subst 334 335 328 344 353
= 329 62
refl 20
law 356
subst 355 8 13 149 357
subst 331 332 328 354 358
subst 330 20 328 359 357
+ 17 61
+ 361 5
= 362 1
+ 5 146
spec 226 1 227
spec 32 17 365
+ 61 5
+ 17 367
= 368 25
spec 339 1 340
refl 31
law 371
subst 369 25 146 370 372
+ 361 1
+ 17 62
= 374 375
+ 367 1
= 377 223
all 378
spec 23 5 145
spec 379 17 380
spec 376 1 381
subst 363 31 364 373 382
subst 363 364 328 366 383
= 326 13
refl 19
law 386
subst 385 18 160 341 387
subst 327 181 328 384 388
subst 327 328 20 360 389
gen 390
gen 391
gen 392
mp 24 145 393
gen 243
mp 102 145 395
mul0 1
law 397
gen 398
mp 105 396 399
intro 400
mp 108 394 401
intro 402
mp 111 324 403
intro 404
mp 114 321 405
intro 406
mp 117 261 407
intro 408
mp 120 152 409
intro 410
mp 123 145 411
mp 125 145 145
intro 413
intro 414
mp 129 145 415
intro 416
dne 417
mp 73 418 145
intro 419
intro 420
gen 421
gen 422
gen 423
mp 134 145 424
mp 127 145 145
intro 426
intro 427
mp 129 145 428
intro 429
dne 430
mp 67 431 145
intro 432
intro 433
gen 434
gen 435
gen 436
mp 138 425 437
intro 438
mp 141 412 439
intro 440
mp 144 145 441
mp 69 145 145
intro 443
intro 444
mp 77 145 445
intro 446
dne 447
mp 67 448 145
intro 449
intro 450
gen 451
gen 452
gen 453
mp 82 145 454
mp 75 145 145
intro 456
intro 457
mp 77 145 458
intro 459
dne 460
mp 73 461 145
intro 462
intro 463
gen 464
gen 465
gen 466
mp 86 455 467
intro 468
mp 89 442 469
intro 470
intro 471
* 17 91
* 17 90
+ 54 474
= 473 475
imp 57 476
all 477
* 5 100
* 5 0
+ 44 480
= 479 481
ind 57
* 17 239
= 484 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 488 489
* 17 0
= 1 491
mul0 5
law 493
refl 480
law 495
subst 492 480 0 494 496
refl 487
law 498
subst 490 0 480 497 499
= 1 488
add0 44
law 502
subst 501 487 44 503 499
subst 486 487 481 500 504
= 484 55
refl 479
law 507
subst 506 100 1 243 508
subst 485 44 481 505 509
mp 482 483 510
* 61 153
= 512 1
* 17 9
* 61 156
= 515 1
+ 53 17
* 61 18
+ 518 61
= 519 1
+ 56 17
* 61 17
+ 522 303
+ 523 61
= 524 1
+ 55 17
+ 54 526
+ 303 61
+ 522 528
+ 522 1
= 529 530
* 61 6
= 1 532
mulS 17 1
law 534
refl 474
law 536
subst 533 474 526 535 537
refl 527
law 539
subst 531 526 474 538 540
+ 523 1
+ 303 1
+ 522 543
= 542 544
* 345 61
+ 546 5
+ 547 1
+ 546 8
= 548 549
all 550
spec 23 54 145
spec 551 55 552
spec 545 17 553
subst 525 527 475 541 554
= 519 338
refl 517
law 557
subst 556 53 56 145 558
subst 520 521 475 555 559
mulS 17 8
law 561
subst 516 517 475 560 562
= 512 304
addS 5 1
law 565
refl 473
law 567
subst 564 91 9 566 568
subst 513 514 475 563 569
intro 570
gen 571
mp 478 511 572
gen 573
gen 574
mp 60 472 575
intro 576
* 90 5
= 95 578
imp 50 579
all 580
= 103 36
ind 50
= 480 1
* 0 5
= 1 585
spec 37 1 145
refl 36
law 588
subst 586 36 0 587 589
subst 584 0 36 590 398
mp 582 583 591
= 265 1
* 6 17
= 1 594
spec 47 1 145
spec 46 5 596
refl 578
law 598
subst 595 578 264 597 599
subst 267 44 49 145 273
subst 593 264 578 600 601
mulS 5 1
law 603
subst 263 96 578 602 604
intro 605
gen 606
mp 581 592 607
gen 608
mp 52 577 609
intro 610
* 6 90
+ 95 90
= 612 613
imp 46 614
all 615
* 90 0
+ 103 0
= 617 618
ind 46
* 6 0
= 621 1
= 0 1
+ 480 0
= 1 624
add0 103
law 626
refl 618
law 628
subst 625 618 103 627 629
= 1 480
refl 103
law 632
subst 631 103 0 398 633
subst 623 103 618 630 634
mul0 90
law 636
subst 622 0 618 635 637
mp 619 620 638
s 17
* 640 6
= 641 1
+ 43 6
* 640 5
+ 644 640
= 645 1
+ 45 6
+ 54 5
+ 648 640
= 649 1
+ 45 5
s 651
+ 648 17
s 653
= 654 1
+ 96 1
s 656
+ 265 5
s 658
= 659 1
+ 96 90
+ 265 6
+ 1 6
= 662 663
= 1 262
subst 665 95 96 604 315
refl 661
law 667
subst 664 96 95 666 668
= 1 662
addS 96 1
law 671
subst 670 661 657 672 668
subst 660 661 613 669 673
= 654 90
+ 648 1
+ 489 5
= 676 677
+ 522 5
+ 679 1
+ 530 5
= 680 681
all 682
spec 29 44 145
spec 683 1 684
spec 678 5 685
refl 652
law 687
subst 675 651 656 686 688
subst 655 657 613 674 689
addS 45 5
law 691
subst 650 652 613 690 692
+ 1 640
= 645 694
refl 643
law 696
subst 695 43 45 145 697
subst 646 647 613 693 698
mulS 6 1
law 700
subst 642 643 613 699 701
intro 702
gen 703
mp 616 639 704
gen 705
mp 48 611 706
intro 707
= 281 1
+ 103 1
+ 480 5
= 711 1
spec 3 1 145
= 711 13
refl 710
law 715
subst 714 103 0 398 716
subst 712 2 1 713 717
mulS 1 0
law 719
subst 709 710 1 718 720
gen 721
mp 42 708 722
intro 723
* 0 90
= 725 0
imp 37 726
all 727
* 0 0
= 729 0
ind 37
mul0 0
law 732
mp 730 731 733
* 0 6
= 735 1
+ 36 0
+ 585 0
= 738 1
add0 36
law 740
subst 739 36 0 145 741
mulS 0 1
law 743
subst 736 737 0 742 744
intro 745
gen 746
mp 728 734 747
mp 38 724 748
intro 749
subst 327 181 31 382 388
= 1 326
+ 325 1
+ 61 25
= 753 754
+ 345 5
+ 756 1
= 757 346
all 758
spec 23 17 145
spec 759 5 760
spec 755 1 761
subst 752 19 20 762 387
subst 331 19 31 751 763
gen 764
gen 765
gen 766
mp 35 750 767
intro 768
+ 367 17
= 1 770
spec 759 1 760
spec 378 5 772
refl 26
law 774
subst 771 26 332 773 775
subst 331 332 26 776 358
subst 327 20 26 777 762
gen 778
gen 779
gen 780
mp 30 769 781
intro 782
+ 18 90
+ 17 91
= 784 785
imp 21 786
all 787
+ 8 0
+ 5 100
= 789 790
ind 21
+ 18 0
= 793 1
= 18 25
= 1 239
refl 100
law 797
subst 796 100 1 243 798
refl 8
law 800
subst 795 1 100 799 801
add0 8
law 803
subst 794 8 790 802 804
mp 791 792 805
+ 325 6
= 807 1
s 19
s 326
= 810 1
s 20
s 329
= 813 1
+ 17 9
+ 61 156
= 816 62
= 1 153
subst 818 91 9 566 255
refl 815
law 820
subst 817 9 91 819 821
= 1 816
addS 17 8
law 824
subst 823 815 812 825 821
subst 814 815 785 822 826
= 810 90
refl 809
law 829
subst 828 19 20 145 830
subst 811 812 785 827 831
addS 18 1
law 833
subst 808 809 785 832 834
intro 835
gen 836
mp 788 806 837
gen 838
gen 839
mp 24 783 840
intro 841
+ 90 5
= 91 843
imp 14 844
all 845
= 100 2
ind 14
= 239 1
+ 0 5
= 1 850
refl 2
law 852
subst 851 2 1 713 853
subst 849 1 2 854 243
mp 847 848 855
+ 6 17
= 1 857
spec 11 1 145
spec 10 5 859
refl 843
law 861
subst 858 843 188 860 862
subst 206 8 13 145 208
subst 158 188 843 863 864
subst 154 9 843 865 566
intro 866
gen 867
mp 846 856 868
gen 869
mp 16 842 870
intro 871
+ 6 90
s 91
= 873 874
imp 10 875
all 876
+ 90 0
= 878 238
ind 10
+ 6 0
= 881 1
= 6 90
refl 90
law 884
subst 883 1 100 799 885
add0 90
law 887
subst 882 90 238 886 888
mp 879 880 889
+ 640 6
= 891 1
s 7
+ 640 5
s 894
= 895 1
s 9
s 156
= 898 90
refl 897
law 900
subst 899 9 91 819 901
= 895 90
refl 893
law 904
subst 903 7 9 145 905
subst 896 897 874 902 906
addS 6 1
law 908
subst 892 893 874 907 909
intro 910
gen 911
mp 877 890 912
gen 913
mp 12 872 914
intro 915
+ 0 90
= 917 90
imp 3 918
all 919
+ 0 0
= 921 0
ind 3
add0 0
law 924
mp 922 923 925
+ 0 6
= 927 1
s 2
s 850
= 930 90
refl 929
law 932
subst 931 2 1 145 933
addS 0 1
law 935
subst 928 929 90 934 936
intro 937
gen 938
mp 920 926 939
mp 4 916 940"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (((((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2)))))) → ((((∀ n0 : Nat, ((n0 + 0) = n0)) → ((∀ n0 : Nat, ((n0 * 0) = 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)))))) → False)) → False) → False)) → False) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = n0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + n1) = (n1 + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 + (Nat.succ n1)) = (Nat.succ (n0 + n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * (Nat.succ n1)) = ((n0 * n1) + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((n0 * n1) = (n1 * n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 + n1) + n2) = (n0 + (n1 + n2)))))) ∧ ((∀ n0 : Nat, ((n0 + 0) = n0)) ∧ (∀ n0 : Nat, ((n0 * 0) = 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1))) → ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n0)))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = n0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1))) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1)))))))) :=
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
