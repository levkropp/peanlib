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
s 1
+ 22 2
* 22 4
s 24
= 23 25
imp 26 8
all 27
imp 28 8
* 2 25
+ 30 1
= 12 31
imp 32 8
all 33
imp 34 8
imp 35 8
imp 29 36
imp 37 8
v n3
s 39
s 40
+ 41 2
v n7
= 42 43
imp 44 8
all 45
imp 46 8
s 12
+ 48 2
v n4
* 40 50
s 51
= 49 52
imp 53 8
all 54
imp 55 8
v n5
* 2 52
+ 58 12
= 57 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 56 64
imp 65 8
s 4
+ 67 2
* 41 50
s 69
= 68 70
imp 71 8
all 72
imp 73 8
* 2 70
+ 75 4
= 57 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 74 81
imp 82 8
+ 12 4
s 84
+ 85 2
s 41
* 87 50
s 88
= 86 89
imp 90 8
all 91
imp 92 8
* 2 89
+ 94 84
= 57 95
imp 96 8
all 97
imp 98 8
imp 99 8
imp 93 100
imp 101 8
imp 83 102
imp 66 103
imp 47 104
all 105
all 106
all 107
+ 40 2
s 50
* 110 4
s 111
= 109 112
imp 113 8
all 114
imp 115 8
* 2 112
+ 117 39
= 12 118
imp 119 8
all 120
imp 121 8
imp 122 8
imp 116 123
imp 124 8
imp 125 8
imp 108 126
imp 127 8
imp 128 8
imp 38 129
imp 130 8
imp 131 8
imp 21 132
imp 133 8
imp 134 8
all 135
imp 136 8
imp 137 8
all 138
imp 139 8
imp 140 8
all 141
imp 142 8
all 143
+ 12 2
= 145 40
imp 146 8
all 147
imp 148 8
v n8
= 42 150
imp 151 8
all 152
imp 153 8
imp 154 104
all 155
all 156
all 157
s 57
* 159 4
s 160
= 109 161
imp 162 8
all 163
imp 164 8
* 2 161
+ 166 39
= 12 167
imp 168 8
all 169
imp 170 8
imp 171 8
imp 165 172
imp 173 8
imp 174 8
imp 158 175
imp 176 8
imp 177 8
imp 38 178
imp 179 8
imp 180 8
imp 21 181
imp 182 8
imp 183 8
all 184
imp 185 8
imp 186 8
all 187
imp 188 8
+ 4 2
= 190 50
imp 191 8
all 192
imp 193 8
imp 189 194
all 195
= 145 159
imp 197 8
all 198
imp 199 8
= 190 57
imp 201 8
all 202
imp 203 8
= 145 50
imp 205 8
all 206
imp 207 8
imp 204 208
imp 200 209
imp 140 210
all 211
all 212
imp 213 8
imp 196 214
imp 215 8
imp 216 8
imp 149 217
imp 218 8
= 190 39
imp 220 8
all 221
imp 222 8
imp 140 223
imp 219 224
all 225
all 226
all 227
s 43
= 42 229
imp 230 8
all 231
imp 232 8
imp 233 104
all 234
all 235
all 236
s 110
* 238 4
s 239
= 109 240
imp 241 8
all 242
imp 243 8
* 2 240
+ 245 39
= 12 246
imp 247 8
all 248
imp 249 8
imp 250 8
imp 244 251
imp 252 8
imp 253 8
imp 237 254
imp 255 8
imp 256 8
imp 38 257
imp 258 8
imp 259 8
imp 21 260
imp 261 8
imp 262 8
all 263
imp 264 8
imp 265 8
all 266
imp 267 8
= 109 4
imp 269 8
all 270
imp 271 8
imp 268 272
imp 219 273
all 274
all 275
all 276
+ 39 2
= 278 110
imp 279 8
all 280
imp 281 8
v n9
= 42 283
imp 284 8
all 285
imp 286 8
imp 287 104
all 288
all 289
all 290
v n6
s 292
* 293 4
s 294
= 109 295
imp 296 8
all 297
imp 298 8
* 2 295
+ 300 39
= 12 301
imp 302 8
all 303
imp 304 8
imp 305 8
imp 299 306
imp 307 8
imp 308 8
imp 291 309
imp 310 8
imp 311 8
imp 38 312
imp 313 8
imp 314 8
imp 21 315
imp 316 8
imp 317 8
all 318
imp 319 8
imp 320 8
all 321
imp 322 8
imp 323 204
all 324
= 145 293
imp 326 8
all 327
imp 328 8
= 190 292
imp 330 8
all 331
imp 332 8
= 145 57
imp 334 8
all 335
imp 336 8
imp 333 337
imp 329 338
imp 140 339
all 340
all 341
imp 342 8
imp 325 343
imp 344 8
imp 345 8
imp 282 346
imp 347 8
= 145 39
imp 349 8
all 350
imp 351 8
imp 352 194
imp 194 352
imp 354 8
imp 353 355
imp 356 8
imp 140 357
imp 348 358
all 359
all 360
all 361
all 362
= 109 12
imp 364 8
all 365
imp 366 8
+ 110 2
= 368 4
imp 369 8
all 370
imp 371 8
imp 367 372
imp 372 367
imp 374 8
imp 373 375
imp 376 8
imp 140 377
imp 348 378
all 379
all 380
all 381
all 382
= 57 0
imp 384 8
+ 57 2
= 386 293
imp 387 8
all 388
imp 389 8
v n11
= 42 391
imp 392 8
all 393
imp 394 8
imp 395 104
all 396
all 397
all 398
s 150
* 400 4
s 401
= 109 402
imp 403 8
all 404
imp 405 8
* 2 402
+ 407 39
= 12 408
imp 409 8
all 410
imp 411 8
imp 412 8
imp 406 413
imp 414 8
imp 415 8
imp 399 416
imp 417 8
imp 418 8
imp 38 419
imp 420 8
imp 421 8
imp 21 422
imp 423 8
imp 424 8
all 425
imp 426 8
imp 427 8
all 428
imp 429 8
= 190 43
imp 431 8
all 432
imp 433 8
imp 430 434
all 435
= 145 400
imp 437 8
all 438
imp 439 8
= 190 150
imp 441 8
all 442
imp 443 8
= 145 43
imp 445 8
all 446
imp 447 8
imp 444 448
imp 440 449
imp 140 450
all 451
all 452
imp 453 8
imp 436 454
imp 455 8
imp 456 8
imp 390 457
imp 458 8
v n10
= 42 460
imp 461 8
all 462
imp 463 8
imp 464 104
all 465
all 466
all 467
+ 293 2
* 229 4
s 470
= 469 471
imp 472 8
all 473
imp 474 8
* 2 471
+ 476 292
= 12 477
imp 478 8
all 479
imp 480 8
imp 481 8
imp 475 482
imp 483 8
imp 484 8
imp 468 485
imp 486 8
imp 487 8
imp 38 488
imp 489 8
imp 490 8
imp 21 491
imp 492 8
imp 493 8
all 494
imp 495 8
imp 496 8
all 497
imp 498 8
+ 50 2
= 500 292
imp 501 8
all 502
imp 503 8
+ 39 12
= 505 57
imp 504 506
+ 292 2
= 508 50
imp 509 8
all 510
imp 511 8
= 12 0
imp 512 513
imp 514 8
imp 507 515
imp 516 8
= 23 57
imp 518 8
all 519
imp 520 8
= 23 50
imp 521 522
= 386 22
imp 524 8
all 525
imp 526 8
= 2 0
imp 527 528
imp 529 8
imp 523 530
imp 531 8
= 145 4
imp 533 8
all 534
imp 535 8
imp 532 536
imp 219 537
imp 517 538
imp 499 539
imp 459 540
imp 385 541
all 542
all 543
all 544
all 545
all 546
all 547
= 190 48
imp 549 8
all 550
imp 551 8
all 224
= 145 110
imp 554 8
all 555
imp 556 8
imp 557 354
imp 140 558
all 559
all 560
imp 561 8
imp 553 562
imp 563 8
imp 564 8
imp 552 565
imp 566 8
= 4 0
imp 528 568
imp 568 528
imp 570 8
imp 569 571
imp 572 8
imp 567 573
all 574
all 575
= 3 12
imp 577 8
all 578
imp 579 8
= 3 4
imp 581 8
all 582
imp 583 8
imp 140 584
imp 580 585
all 586
all 587
= 500 39
imp 589 8
all 590
imp 591 8
= 368 295
imp 593 8
all 594
imp 595 8
+ 300 50
= 12 597
imp 598 8
all 599
imp 600 8
imp 601 8
imp 596 602
imp 603 8
imp 604 8
imp 291 605
imp 606 8
imp 607 8
imp 38 608
imp 609 8
imp 610 8
imp 21 611
imp 612 8
imp 613 8
all 614
imp 615 8
imp 616 8
all 617
imp 618 8
imp 189 536
imp 619 620
imp 592 621
all 622
all 623
all 624
all 625
+ 283 22
= 42 627
imp 628 8
all 629
imp 630 8
imp 631 104
all 632
all 633
all 634
+ 159 2
+ 292 22
s 637
* 638 4
s 639
= 636 640
imp 641 8
all 642
imp 643 8
* 2 640
+ 645 57
= 12 646
imp 647 8
all 648
imp 649 8
imp 650 8
imp 644 651
imp 652 8
imp 653 8
imp 635 654
imp 655 8
imp 656 8
imp 38 657
imp 658 8
imp 659 8
imp 21 660
imp 661 8
imp 662 8
all 663
imp 664 8
imp 665 8
all 666
imp 667 8
+ 283 1
= 42 669
imp 670 8
all 671
imp 672 8
imp 673 104
all 674
all 675
all 676
+ 292 1
s 678
* 679 4
s 680
= 109 681
imp 682 8
all 683
imp 684 8
* 2 681
+ 686 39
= 12 687
imp 688 8
all 689
imp 690 8
imp 691 8
imp 685 692
imp 693 8
imp 694 8
imp 677 695
imp 696 8
imp 697 8
imp 38 698
imp 699 8
imp 700 8
imp 21 701
imp 702 8
imp 703 8
all 704
imp 705 8
imp 706 8
all 707
imp 708 8
= 12 190
imp 709 710
imp 619 711
imp 668 712
all 713
all 714
all 715
all 716
imp 717 8
imp 626 718
imp 719 8
imp 720 8
imp 588 721
imp 722 8
imp 723 8
imp 576 724
imp 725 8
imp 726 8
imp 548 727
imp 728 8
imp 729 8
imp 383 730
imp 731 8
imp 732 8
imp 363 733
imp 734 8
imp 735 8
imp 277 736
imp 737 8
imp 738 8
imp 228 739
imp 740 8
imp 741 8
imp 144 742
imp 743 8"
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
+ 51 1
* 51 5
s 217
= 216 218
imp 219 89
all 220
imp 221 89
* 1 218
+ 223 0
= 17 224
imp 225 89
all 226
imp 227 89
imp 228 89
imp 222 229
imp 230 89
s 51
+ 232 1
* 232 5
s 234
= 233 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 51
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
s 112
s 249
+ 250 1
= 251 0
imp 252 89
all 253
imp 254 89
* 249 127
s 256
= 169 257
imp 258 89
all 259
imp 260 89
v n5
* 1 257
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 261 269
imp 270 89
* 250 127
s 272
= 7 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 5
= 262 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
s 18
+ 287 1
s 250
* 289 127
s 290
= 288 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 18
= 262 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 286 304
imp 271 305
imp 255 306
all 307
all 308
all 309
imp 231 89
imp 310 311
imp 312 89
imp 313 89
imp 248 314
imp 315 89
imp 316 89
imp 231 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 322 89
all 323
imp 324 89
= 216 6
imp 326 89
all 327
imp 328 89
all 329
= 251 51
imp 331 89
all 332
imp 333 89
imp 334 306
all 335
all 336
all 337
imp 248 89
imp 338 339
imp 340 89
imp 341 89
imp 248 342
imp 343 89
imp 344 89
imp 231 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 350 89
all 351
imp 352 89
= 7 249
imp 354 89
all 355
imp 356 89
* 249 1
+ 358 5
= 359 17
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
imp 366 89
all 367
imp 368 89
all 369
all 370
* 168 112
s 372
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 127
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
* 1 373
+ 387 5
= 127 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 377 393
imp 394 89
imp 386 395
all 396
all 397
all 398
all 399
imp 395 89
all 401
imp 402 89
all 403
all 404
all 405
= 216 17
imp 407 89
all 408
imp 409 89
= 216 5
imp 411 89
all 412
imp 413 89
= 216 69
imp 415 89
all 416
imp 417 89
imp 414 418
imp 410 419
all 420
all 421
* 112 1
= 423 17
imp 424 89
all 425
imp 426 89
= 423 69
imp 428 89
all 429
imp 430 89
imp 427 431
all 432
all 433
all 434
imp 173 108
all 436
all 437
= 25 69
imp 439 89
all 440
imp 441 89
imp 414 442
all 443
all 444
= 8 112
imp 446 89
all 447
imp 448 89
= 59 17
imp 450 89
all 451
imp 452 89
imp 449 453
imp 414 454
all 455
imp 121 89
imp 456 457
imp 458 89
imp 459 89
imp 414 460
imp 461 89
imp 462 89
all 463
imp 464 89
all 465
all 466
imp 414 197
all 468
* 5 5
* 5 470
s 471
= 58 472
imp 473 89
all 474
imp 475 89
imp 414 476
all 477
* 112 17
* 479 59
* 148 70
= 480 481
all 482
all 483
all 484
all 485
= 216 127
imp 487 89
all 488
imp 489 89
= 8 127
imp 491 89
all 492
imp 493 89
= 59 262
imp 495 89
all 496
imp 497 89
imp 494 498
imp 414 499
all 500
= 25 112
imp 502 89
all 503
imp 504 89
= 7 17
imp 506 89
all 507
imp 508 89
* 168 262
s 510
* 511 5
* 249 262
s 513
* 514 1
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 509 523
imp 505 524
imp 501 525
imp 490 526
all 527
all 528
all 529
all 530
s 70
* 5 532
+ 533 1
* 17 534
s 535
s 69
* 537 532
= 536 538
all 539
all 540
all 541
= 59 112
imp 543 89
all 544
imp 545 89
imp 204 546
imp 414 547
all 548
= 7 112
imp 550 89
all 551
imp 552 89
* 6 127
s 554
* 555 1
* 257 17
s 557
= 556 558
imp 559 89
all 560
imp 561 89
imp 553 562
all 563
imp 564 89
all 565
imp 566 89
imp 549 567
imp 410 568
all 569
all 570
s 358
+ 479 5
* 572 573
+ 17 574
* 1 573
+ 576 17
* 577 249
+ 578 5
= 575 579
all 580
all 581
all 582
all 583
* 257 1
= 585 5
imp 586 89
all 587
imp 588 89
+ 262 5
= 590 264
imp 591 89
all 592
imp 593 89
imp 594 89
imp 261 595
imp 596 89
imp 589 597
imp 271 598
all 599
all 600
all 601
all 602
all 603
= 216 112
imp 605 89
all 606
imp 607 89
= 59 127
imp 609 89
all 610
imp 611 89
imp 449 612
imp 414 613
all 614
= 5 264
imp 616 89
all 617
imp 618 89
imp 619 89
imp 261 620
imp 621 89
= 169 262
imp 623 89
all 624
imp 625 89
v n6
* 168 627
s 628
= 7 629
imp 630 89
all 631
imp 632 89
v n7
* 1 629
+ 635 5
= 634 636
imp 637 89
all 638
imp 639 89
imp 640 89
imp 633 641
imp 642 89
= 112 636
imp 644 89
all 645
imp 646 89
imp 647 89
imp 633 648
imp 649 89
imp 643 650
imp 626 651
all 652
all 653
imp 654 89
imp 622 655
imp 656 89
imp 657 89
all 658
imp 659 89
imp 449 660
imp 615 661
imp 608 662
all 663
all 664
all 665
all 666
imp 395 494
all 668
all 669
all 670
all 671
imp 200 509
all 673
all 674
s 127
+ 676 1
s 262
= 677 678
imp 679 89
all 680
imp 681 89
* 676 5
+ 683 112
= 684 262
* 676 1
+ 686 17
= 687 262
imp 688 204
imp 685 689
imp 682 690
all 691
all 692
all 693
all 694
all 695
all 696
= 169 249
imp 698 89
all 699
imp 700 89
+ 358 17
= 702 127
imp 703 89
all 704
imp 705 89
imp 706 89
imp 701 707
imp 708 89
= 359 127
imp 710 89
all 711
imp 712 89
imp 713 89
imp 357 714
imp 715 89
imp 716 104
imp 709 717
all 718
all 719
all 720
all 721
imp 395 386
all 723
all 724
all 725
all 726
= 7 257
imp 728 89
all 729
imp 730 89
+ 263 5
= 262 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
imp 739 104
imp 271 740
all 741
all 742
all 743
all 744
all 745
= 128 5
imp 747 89
all 748
imp 749 89
* 168 127
s 751
= 7 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 5
= 112 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
imp 643 765
imp 626 766
all 767
all 768
imp 769 89
all 770
imp 771 89
imp 750 772
imp 456 773
imp 414 774
all 775
all 776
all 777
all 778
+ 249 1
s 683
= 780 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 112
= 17 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
= 169 627
imp 795 89
all 796
imp 797 89
* 168 634
s 799
= 7 800
imp 801 89
all 802
imp 803 89
v n8
* 1 800
+ 806 5
= 805 807
imp 808 89
all 809
imp 810 89
imp 811 89
imp 804 812
imp 813 89
imp 814 395
imp 798 815
all 816
all 817
imp 818 89
imp 794 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 824 89
all 825
imp 826 89
all 827
all 828
all 829
all 830
* 168 805
s 832
= 7 833
imp 834 89
all 835
imp 836 89
v n9
* 1 833
+ 839 5
= 838 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 837 845
imp 846 89
imp 847 643
imp 626 848
all 849
all 850
= 169 112
imp 852 89
all 853
imp 854 89
= 262 758
imp 856 89
all 857
imp 858 89
imp 859 89
imp 756 860
imp 861 89
imp 862 643
imp 855 863
imp 851 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
s 634
= 251 873
imp 874 89
all 875
imp 876 89
imp 877 306
all 878
all 879
all 880
s 676
* 882 5
s 883
= 780 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 112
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
imp 248 901
imp 902 89
imp 903 89
imp 231 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
= 251 805
imp 913 89
all 914
imp 915 89
imp 916 306
all 917
all 918
all 919
* 678 5
s 921
= 780 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 112
= 17 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
imp 935 89
imp 920 936
imp 937 89
imp 938 89
imp 248 939
imp 940 89
imp 941 89
imp 231 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
s 805
s 951
= 251 952
imp 953 89
all 954
imp 955 89
imp 956 306
all 957
all 958
all 959
+ 112 127
s 961
+ 962 1
s 678
s 964
* 965 5
s 966
= 963 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 961
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 960 981
imp 982 89
imp 983 89
imp 248 984
imp 985 89
imp 986 89
imp 231 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
imp 950 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 912 1001
all 1002
all 1003
imp 912 89
all 1005
imp 1006 89
all 1007
= 251 634
imp 1009 89
all 1010
imp 1011 89
imp 1012 306
all 1013
all 1014
all 1015
imp 794 89
imp 1016 1017
imp 1018 89
imp 1019 89
imp 248 1020
imp 1021 89
imp 1022 89
imp 231 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
all 1034
= 25 249
imp 1036 89
all 1037
imp 1038 89
imp 950 494
all 1040
= 25 678
imp 1042 89
all 1043
imp 1044 89
= 8 262
imp 1046 89
all 1047
imp 1048 89
= 25 127
imp 1050 89
all 1051
imp 1052 89
imp 1049 1053
imp 1045 1054
imp 1031 1055
all 1056
all 1057
imp 1058 89
imp 1041 1059
imp 1060 89
imp 1061 89
imp 1039 1062
imp 1063 89
imp 1031 449
imp 1064 1065
all 1066
all 1067
all 1068
= 677 112
imp 1070 89
all 1071
imp 1072 89
s 133
+ 1074 1
= 1075 135
imp 1076 89
all 1077
imp 1078 89
imp 108 1079
imp 1073 1080
all 1081
all 1082
all 1083
all 1084
= 780 235
imp 1086 89
all 1087
imp 1088 89
+ 240 112
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1089 1095
imp 1096 89
imp 1097 89
imp 338 1098
imp 1099 89
imp 1100 89
imp 248 1101
imp 1102 89
imp 1103 89
imp 231 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 1 51
imp 1112 1113
all 1114
= 780 218
imp 1116 89
all 1117
imp 1118 89
+ 223 112
= 17 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1119 1125
imp 1126 89
imp 1127 89
imp 310 1128
imp 1129 89
imp 1130 89
imp 248 1131
imp 1132 89
imp 1133 89
imp 231 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 1142 191
all 1143
s 873
= 251 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 306
all 1150
all 1151
all 1152
s 882
* 1154 5
s 1155
= 780 1156
imp 1157 89
all 1158
imp 1159 89
* 1 1156
+ 1161 112
= 17 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1160 1167
imp 1168 89
imp 1169 89
imp 1153 1170
imp 1171 89
imp 1172 89
imp 248 1173
imp 1174 89
imp 1175 89
imp 231 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
= 251 838
imp 1185 89
all 1186
imp 1187 89
imp 1188 306
all 1189
all 1190
all 1191
s 627
* 1193 5
s 1194
= 677 1195
imp 1196 89
all 1197
imp 1198 89
* 1 1195
+ 1200 127
= 17 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1199 1206
imp 1207 89
imp 1208 89
imp 1192 1209
imp 1210 89
imp 1211 89
imp 248 1212
imp 1213 89
imp 1214 89
imp 231 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
s 838
= 251 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 306
all 1229
all 1230
all 1231
s 1193
* 1233 5
s 1234
= 780 1235
imp 1236 89
all 1237
imp 1238 89
* 1 1235
+ 1240 112
= 17 1241
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
imp 1239 1246
imp 1247 89
imp 1248 89
imp 1232 1249
imp 1250 89
imp 1251 89
imp 248 1252
imp 1253 89
imp 1254 89
imp 231 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
= 17 8
imp 1264 89
imp 1263 1265
imp 1266 89
imp 1267 89
imp 1223 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1184 1276
all 1277
all 1278
= 677 922
imp 1280 89
all 1281
imp 1282 89
+ 927 127
= 17 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1283 1289
imp 1290 89
imp 1291 89
imp 920 1292
imp 1293 89
imp 1294 89
imp 248 1295
imp 1296 89
imp 1297 89
imp 231 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 950 104
imp 1306 1307
all 1308
all 1309
= 251 951
imp 1311 89
all 1312
imp 1313 89
imp 1314 306
all 1315
all 1316
all 1317
* 964 5
s 1319
= 677 1320
imp 1321 89
all 1322
imp 1323 89
* 1 1320
+ 1325 127
= 17 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1324 1331
imp 1332 89
imp 1333 89
imp 1318 1334
imp 1335 89
imp 1336 89
imp 248 1337
imp 1338 89
imp 1339 89
imp 231 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 780 1320
imp 1349 89
all 1350
imp 1351 89
+ 1325 112
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1318 1361
imp 1362 89
imp 1363 89
imp 248 1364
imp 1365 89
imp 1366 89
imp 231 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 104
imp 1348 1376
all 1377
all 1378
imp 1379 89
imp 1310 1380
imp 1381 89
all 1382
all 1310
+ 127 112
s 1385
+ 1386 1
= 1387 967
imp 1388 89
all 1389
imp 1390 89
+ 972 1385
= 17 1392
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
imp 1391 1397
imp 1398 89
imp 1399 89
imp 960 1400
imp 1401 89
imp 1402 89
imp 248 1403
imp 1404 89
imp 1405 89
imp 231 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1375 1414
imp 1306 1415
all 1416
all 1417
all 1418
+ 678 1
= 1420 1195
imp 1421 89
all 1422
imp 1423 89
+ 1200 262
= 17 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1424 1430
imp 1431 89
imp 1432 89
imp 1192 1433
imp 1434 89
imp 1435 89
imp 248 1436
imp 1437 89
imp 1438 89
imp 231 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
= 677 1235
imp 1448 89
all 1449
imp 1450 89
+ 1240 127
= 17 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1451 1457
imp 1458 89
imp 1459 89
imp 1232 1460
imp 1461 89
imp 1462 89
imp 248 1463
imp 1464 89
imp 1465 89
imp 231 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
s 1224
= 251 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 306
all 1480
all 1481
all 1482
s 1233
* 1484 5
s 1485
= 780 1486
imp 1487 89
all 1488
imp 1489 89
* 1 1486
+ 1491 112
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1490 1497
imp 1498 89
imp 1499 89
imp 1483 1500
imp 1501 89
imp 1502 89
imp 248 1503
imp 1504 89
imp 1505 89
imp 231 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
= 1 18
imp 1514 1515
imp 1474 1516
imp 1447 1517
all 1518
all 1519
all 1520
all 1521
imp 1375 108
imp 1306 1523
all 1524
all 1525
all 1526
imp 912 414
all 1528
all 1529
imp 1031 414
imp 410 1531
all 1532
all 1533
= 233 112
imp 1535 89
all 1536
imp 1537 89
imp 1375 186
imp 1306 1539
imp 1538 1540
all 1541
all 1542
all 1543
+ 5 51
= 25 1545
imp 1546 89
all 1547
imp 1548 89
imp 1031 1549
all 1550
all 1551
= 8 168
imp 1553 89
all 1554
imp 1555 89
all 1065
= 25 676
imp 1558 89
all 1559
imp 1560 89
imp 494 505
imp 1561 1562
imp 1031 1563
all 1564
all 1565
imp 1566 89
imp 1557 1567
imp 1568 89
imp 1569 89
imp 1556 1570
imp 1571 89
= 780 5
imp 1573 89
all 1574
imp 1575 89
imp 912 1576
all 1577
imp 1578 89
imp 1557 1579
imp 1580 89
imp 1572 1581
all 1582
all 1583
imp 1064 1577
all 1585
all 1586
all 1587
+ 838 634
= 251 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 306
all 1594
all 1595
all 1596
+ 627 127
s 1598
* 1599 5
s 1600
= 780 1601
imp 1602 89
all 1603
imp 1604 89
* 1 1601
+ 1606 112
= 17 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1605 1612
imp 1613 89
imp 1614 89
imp 1597 1615
imp 1616 89
imp 1617 89
imp 248 1618
imp 1619 89
imp 1620 89
imp 231 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 121
all 1630
all 1631
imp 1031 1632
all 1633
all 1634
imp 950 108
imp 1223 1636
imp 132 1637
all 1638
all 1639
all 1640
all 1641
imp 186 89
imp 1643 204
all 1644
all 1645
= 780 1195
imp 1647 89
all 1648
imp 1649 89
+ 1200 112
= 17 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1650 1656
imp 1657 89
imp 1658 89
imp 1192 1659
imp 1660 89
imp 1661 89
imp 248 1662
imp 1663 89
imp 1664 89
imp 231 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 1049
all 1674
= 1420 5
imp 1676 89
all 1677
imp 1678 89
imp 1263 1679
all 1680
imp 1681 89
imp 1675 1682
imp 1683 89
imp 505 494
imp 1562 89
imp 1685 1686
imp 1687 89
imp 1031 1688
imp 1684 1689
all 1690
all 1691
all 1692
all 1693
= 113 676
imp 1695 89
all 1696
imp 1697 89
= 25 1193
imp 1699 89
all 1700
imp 1701 89
= 8 627
imp 1703 89
all 1704
imp 1705 89
= 25 262
imp 1707 89
all 1708
imp 1709 89
imp 1706 1710
imp 1702 1711
imp 1031 1712
all 1713
all 1714
imp 1715 89
imp 1675 1716
imp 1717 89
imp 1718 89
imp 1698 1719
imp 1720 89
imp 1721 1689
all 1722
all 1723
all 1724
all 1725
= 780 17
imp 1727 89
all 1728
imp 1729 89
= 677 5
imp 1731 89
all 1732
imp 1733 89
imp 1730 1734
imp 1734 1730
imp 1736 89
imp 1735 1737
imp 1738 89
imp 1031 1739
imp 1684 1740
all 1741
all 1742
all 1743
all 1744
imp 1721 1740
all 1746
all 1747
all 1748
all 1749
= 262 0
imp 1751 89
v n11
= 251 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 306
all 1758
all 1759
all 1760
* 951 5
s 1762
= 780 1763
imp 1764 89
all 1765
imp 1766 89
* 1 1763
+ 1768 112
= 17 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 1767 1774
imp 1775 89
imp 1776 89
imp 1761 1777
imp 1778 89
imp 1779 89
imp 248 1780
imp 1781 89
imp 1782 89
imp 231 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
= 8 634
imp 1792 89
all 1793
imp 1794 89
imp 1791 1795
all 1796
s 1753
= 251 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 306
all 1803
all 1804
all 1805
* 952 5
s 1807
= 780 1808
imp 1809 89
all 1810
imp 1811 89
* 1 1808
+ 1813 112
= 17 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1812 1819
imp 1820 89
imp 1821 89
imp 1806 1822
imp 1823 89
imp 1824 89
imp 248 1825
imp 1826 89
imp 1827 89
imp 231 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
+ 873 1
= 1837 5
imp 1838 89
all 1839
imp 1840 89
imp 1836 1841
all 1842
imp 1843 89
imp 1797 1844
imp 1845 89
v n10
= 251 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 306
all 1852
all 1853
all 1854
+ 1193 1
* 873 5
s 1857
= 1856 1858
imp 1859 89
all 1860
imp 1861 89
* 1 1858
+ 1863 627
= 17 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1862 1869
imp 1870 89
imp 1871 89
imp 1855 1872
imp 1873 89
imp 1874 89
imp 248 1875
imp 1876 89
imp 1877 89
imp 231 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
= 128 627
imp 1887 89
all 1888
imp 1889 89
+ 112 17
= 1891 262
imp 1890 1892
+ 627 1
= 1894 127
imp 1895 89
all 1896
imp 1897 89
= 17 0
imp 1898 1899
imp 1900 89
imp 1893 1901
imp 1902 89
imp 1375 1734
all 1904
imp 1905 89
imp 1041 1906
imp 1907 89
= 233 262
imp 1909 89
all 1910
imp 1911 89
= 233 127
imp 1912 1913
+ 262 1
= 1915 232
imp 1916 89
all 1917
imp 1918 89
imp 1919 191
imp 1920 89
imp 1914 1921
imp 1922 89
imp 1923 108
imp 1908 1924
imp 1903 1925
imp 1886 1926
imp 1846 1927
imp 1752 1928
all 1929
all 1930
all 1931
all 1932
all 1933
all 1934
= 1915 1193
imp 1936 89
all 1937
imp 1938 89
= 25 951
imp 1940 89
all 1941
imp 1942 89
= 8 805
imp 1944 89
all 1945
imp 1946 89
= 25 634
imp 1948 89
all 1949
imp 1950 89
imp 1947 1951
imp 1943 1952
imp 1031 1953
all 1954
all 1955
imp 1956 89
imp 1797 1957
imp 1958 89
imp 1959 89
imp 1939 1960
imp 1961 89
imp 1064 1924
imp 1903 1963
imp 1886 1964
imp 1962 1965
imp 1752 1966
all 1967
all 1968
all 1969
all 1970
all 1971
all 1972
= 8 0
imp 1974 89
all 1975
imp 1976 89
imp 1977 191
all 1978
= 5 0
imp 191 1980
imp 1980 191
imp 1982 89
imp 1981 1983
imp 1984 89
imp 1581 1985
all 1986
all 1987
imp 1572 1985
all 1989
all 1990
+ 838 232
= 251 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 306
all 1997
all 1998
all 1999
+ 627 232
s 2001
* 2002 5
s 2003
= 1420 2004
imp 2005 89
all 2006
imp 2007 89
* 1 2004
+ 2009 262
= 17 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2008 2015
imp 2016 89
imp 2017 89
imp 2000 2018
imp 2019 89
imp 2020 89
imp 248 2021
imp 2022 89
imp 2023 89
imp 231 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
+ 838 51
= 251 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 306
all 2038
all 2039
all 2040
+ 627 51
s 2042
* 2043 5
s 2044
= 780 2045
imp 2046 89
all 2047
imp 2048 89
* 1 2045
+ 2050 112
= 17 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2049 2056
imp 2057 89
imp 2058 89
imp 2041 2059
imp 2060 89
imp 2061 89
imp 248 2062
imp 2063 89
imp 2064 89
imp 231 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 1264
imp 1223 2074
imp 2032 2075
all 2076
all 2077
all 2078
all 2079
imp 2080 89
imp 1642 2081
imp 2082 89
imp 2083 89
imp 1534 2084
imp 2085 89
imp 2086 89
imp 1991 2087
imp 2088 89
imp 2089 89
imp 1973 2090
imp 2091 89
imp 2092 89
imp 1750 2093
imp 2094 89
imp 2095 89
imp 1726 2096
imp 2097 89
imp 2098 89
imp 1588 2099
imp 2100 89
imp 2101 89
imp 1069 2102
imp 2103 89
hyp
mp 1035 2105 2105
mp 1069 2105 2105
mp 1588 2105 2105
mp 1726 2105 2105
mp 1750 2105 2105
mp 1973 2105 2105
mp 1991 2105 2105
mp 1534 2105 2105
mp 1642 2105 2105
mp 2080 2114 2105
intro 2115
mp 2083 2113 2116
intro 2117
mp 2086 2112 2118
intro 2119
mp 2089 2111 2120
intro 2121
mp 2092 2110 2122
intro 2123
mp 2095 2109 2124
intro 2125
mp 2098 2108 2126
intro 2127
mp 2101 2107 2128
intro 2129
mp 2104 2106 2130
intro 2131
intro 2132
= 1420 1486
imp 2134 89
all 2135
imp 2136 89
+ 1491 262
= 17 2138
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
imp 2137 2143
imp 2144 89
imp 2145 89
imp 1483 2146
imp 2147 89
imp 2148 89
imp 248 2149
imp 2150 89
imp 2151 89
imp 231 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
= 1420 1858
imp 2161 89
all 2162
imp 2163 89
+ 1863 262
= 17 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2164 2170
imp 2171 89
imp 2172 89
imp 1855 2173
imp 2174 89
imp 2175 89
imp 248 2176
imp 2177 89
imp 2178 89
imp 231 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
s 1847
= 251 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 306
all 2193
all 2194
all 2195
* 1145 5
s 2197
= 677 2198
imp 2199 89
all 2200
imp 2201 89
* 1 2198
+ 2203 127
= 17 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2202 2209
imp 2210 89
imp 2211 89
imp 2196 2212
imp 2213 89
imp 2214 89
imp 248 2215
imp 2216 89
imp 2217 89
imp 231 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
s 2188
= 251 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 306
all 2232
all 2233
all 2234
s 1145
* 2236 5
s 2237
= 780 2238
imp 2239 89
all 2240
imp 2241 89
* 1 2238
+ 2243 112
= 17 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2242 2249
imp 2250 89
imp 2251 89
imp 2235 2252
imp 2253 89
imp 2254 89
imp 248 2255
imp 2256 89
imp 2257 89
imp 231 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 1515
imp 2226 2267
imp 2187 2268
= 1856 1763
imp 2270 89
all 2271
imp 2272 89
+ 1768 627
= 17 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2273 2279
imp 2280 89
imp 2281 89
imp 1761 2282
imp 2283 89
imp 2284 89
imp 248 2285
imp 2286 89
imp 2287 89
imp 231 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
= 677 1808
imp 2297 89
all 2298
imp 2299 89
+ 1813 127
= 17 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2300 2306
imp 2307 89
imp 2308 89
imp 1806 2309
imp 2310 89
imp 2311 89
imp 248 2312
imp 2313 89
imp 2314 89
imp 231 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
s 1798
= 251 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 306
all 2329
all 2330
all 2331
s 952
* 2333 5
s 2334
= 780 2335
imp 2336 89
all 2337
imp 2338 89
* 1 2335
+ 2340 112
= 17 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2339 2346
imp 2347 89
imp 2348 89
imp 2332 2349
imp 2350 89
imp 2351 89
imp 248 2352
imp 2353 89
imp 2354 89
imp 231 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
= 1 135
imp 2363 2364
imp 2323 2365
imp 2296 2366
all 2367
v n12
= 251 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 306
all 2374
all 2375
all 2376
* 1224 5
s 2378
= 1420 2379
imp 2380 89
all 2381
imp 2382 89
* 1 2379
+ 2384 262
= 17 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2383 2390
imp 2391 89
imp 2392 89
imp 2377 2393
imp 2394 89
imp 2395 89
imp 248 2396
imp 2397 89
imp 2398 89
imp 231 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
s 2369
= 251 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 306
all 2413
all 2414
all 2415
* 1475 5
s 2417
= 677 2418
imp 2419 89
all 2420
imp 2421 89
* 1 2418
+ 2423 127
= 17 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2422 2429
imp 2430 89
imp 2431 89
imp 2416 2432
imp 2433 89
imp 2434 89
imp 248 2435
imp 2436 89
imp 2437 89
imp 231 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
s 2408
= 251 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 306
all 2452
all 2453
all 2454
s 1475
* 2456 5
s 2457
= 780 2458
imp 2459 89
all 2460
imp 2461 89
* 1 2458
+ 2463 112
= 17 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2462 2469
imp 2470 89
imp 2471 89
imp 2455 2472
imp 2473 89
imp 2474 89
imp 248 2475
imp 2476 89
imp 2477 89
imp 231 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 1515
imp 2446 2487
imp 2407 2488
all 2489
all 2490
spec 1521 112 2105
spec 2491 5 2492
spec 2368 1 2493
spec 2269 17 2494
mp 1223 2495 2105
= 251 627
imp 2497 89
all 2498
imp 2499 89
imp 2500 306
all 2501
all 2502
all 2503
* 249 5
s 2505
= 677 2506
imp 2507 89
all 2508
imp 2509 89
* 1 2506
+ 2511 127
= 17 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2510 2517
imp 2518 89
imp 2519 89
imp 2504 2520
imp 2521 89
imp 2522 89
imp 248 2523
imp 2524 89
imp 2525 89
imp 231 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
+ 112 51
+ 127 51
= 2536 1
+ 51 112
= 1 676
= 676 1
+ 1 127
= 128 2541
spec 15 112 2105
spec 2542 51 2543
= 1 2536
+ 112 0
s 2546
+ 127 0
s 2548
= 2549 193
add0 112
law 2551
refl 2547
law 2553
subst 2550 2546 112 2552 2554
addS 112 0
law 2556
subst 2537 2547 249 2555 2557
refl 2535
law 2559
subst 2545 2535 249 2558 2560
subst 2540 2535 2538 2544 2561
refl 249
law 2563
subst 2539 249 2538 2562 2564
subst 2537 2538 249 2565 2544
subst 2534 2535 249 2566 2105
mp 1263 2496 2567
= 1856 2506
imp 2569 89
all 2570
imp 2571 89
+ 2511 627
= 17 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2572 2578
imp 2579 89
imp 2580 89
imp 2504 2581
imp 2582 89
imp 2583 89
imp 248 2584
imp 2585 89
imp 2586 89
imp 231 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
+ 112 232
+ 127 232
= 2597 1
+ 51 2538
= 1 882
= 882 1
+ 2538 51
+ 51 127
+ 2603 51
= 2604 1
+ 51 2535
+ 51 2536
= 2607 216
refl 2606
law 2609
subst 2608 2535 2538 2544 2610
+ 2603 1
+ 51 128
= 2612 2613
+ 51 5
+ 2615 1
+ 51 8
= 2616 2617
all 2618
spec 23 51 2105
spec 2619 112 2620
spec 2614 51 2621
subst 2605 2606 2599 2611 2622
s 2538
= 1 2604
+ 2538 0
s 2626
+ 2603 0
s 2628
= 2629 193
add0 2538
law 2631
refl 2627
law 2633
subst 2630 2626 2538 2632 2634
addS 2538 0
law 2636
subst 2605 2627 2624 2635 2637
refl 2602
law 2639
subst 2625 2602 2624 2638 2640
= 882 193
refl 250
law 2643
subst 2642 249 2538 2562 2644
subst 2601 2624 2602 2641 2645
subst 2601 2602 2599 2623 2646
subst 2600 250 2599 2647 2644
+ 51 51
+ 112 2649
+ 127 2649
= 2651 1
+ 127 216
= 2653 2613
+ 262 8
+ 5 1915
= 2655 2656
all 2657
spec 34 112 2105
spec 2658 51 2659
spec 2654 51 2660
subst 2652 2606 2599 2611 2661
= 2597 128
= 1 2649
= 2649 1
+ 51 0
s 2666
= 2667 193
add0 51
law 2669
refl 2667
law 2671
subst 2668 2666 51 2670 2672
addS 51 0
law 2674
subst 2665 2667 232 2673 2675
refl 2649
law 2677
subst 2664 2649 232 2676 2678
refl 2596
law 2680
subst 2663 232 2649 2679 2681
subst 2598 2650 2599 2662 2682
subst 2598 2599 250 2648 2683
subst 2595 2596 250 2684 2105
mp 2160 2568 2685
intro 2686
intro 2687
intro 2688
gen 2689
gen 2690
gen 2691
gen 2692
mp 2080 2133 2693
intro 2694
imp 1031 494
all 2696
imp 912 1734
all 2698
imp 2699 89
imp 2697 2700
imp 2701 89
imp 191 1899
imp 1899 191
imp 2704 89
imp 2703 2705
imp 2706 89
imp 2702 2707
spec 1987 5 2105
spec 2708 1 2709
= 8 249
imp 2711 89
all 2712
imp 2713 89
imp 1049 505
imp 1045 2715
imp 1031 2716
all 2717
all 2718
imp 2719 89
imp 2697 2720
imp 2721 89
imp 2722 89
imp 2714 2723
imp 2724 89
imp 2725 2702
spec 1583 5 2105
spec 2726 1 2727
mp 1572 2728 2105
mp 1581 2710 2729
intro 2730
gen 2731
gen 2732
mp 1991 2695 2733
intro 2734
= 25 0
imp 2736 89
all 2737
imp 2738 89
spec 1978 5 2105
= 169 51
imp 2741 89
all 2742
imp 2743 89
= 780 6
imp 2745 89
all 2746
imp 2747 89
imp 2748 121
spec 437 5 2105
spec 2749 0 2750
= 251 1193
imp 2752 89
all 2753
imp 2754 89
imp 2755 306
all 2756
all 2757
all 2758
* 250 5
s 2760
= 233 2761
imp 2762 89
all 2763
imp 2764 89
* 1 2761
+ 2766 51
= 17 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2765 2772
imp 2773 89
imp 2774 89
imp 2759 2775
imp 2776 89
imp 2777 89
imp 248 2778
imp 2779 89
imp 2780 89
imp 231 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
mp 1578 2105 2105
intro 2790
intro 2791
mp 1580 2105 2792
intro 2793
dne 2794
spec 1577 51 2795
= 233 2506
imp 2797 89
all 2798
imp 2799 89
+ 2511 51
= 17 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2800 2806
imp 2807 89
imp 2808 89
imp 2504 2809
imp 2810 89
imp 2811 89
imp 248 2812
imp 2813 89
imp 2814 89
imp 231 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
= 51 193
= 1 5
refl 1
law 2826
subst 2825 1 0 2105 2827
refl 51
law 2829
subst 2824 0 1 2828 2830
subst 2823 51 193 2831 2105
mp 2789 2796 2832
mp 2744 2751 2833
mp 2739 2740 2834
intro 2835
mp 1981 2105 2836
spec 1034 1 2105
= 216 0
imp 2839 89
all 2840
imp 2841 89
spec 181 0 2105
imp 108 414
imp 410 2844
all 2845
spec 125 51 2105
spec 2846 1 2847
spec 2845 0 2848
imp 950 414
imp 608 2850
spec 1533 5 2105
spec 2851 1 2852
= 0 5
imp 2854 89
= 2 17
imp 2856 89
all 2857
imp 2858 89
= 0 1
imp 2860 89
imp 2861 414
imp 97 2862
spec 210 0 2105
spec 2863 5 2864
spec 97 5 2105
mp 2859 2865 2866
refl 0
law 2868
subst 191 0 5 2105 2869
mp 1980 2105 2870
intro 2871
mp 2855 2867 2872
mp 410 2853 2873
mp 1031 2874 2105
mp 414 2849 2875
mp 1041 2105 2105
intro 2877
intro 2878
mp 1907 2105 2879
intro 2880
dne 2881
spec 1040 1 2882
mp 1031 2883 2105
subst 108 17 0 2105 2884
mp 1977 2876 2885
mp 2842 2843 2886
mp 89 2105 2887
intro 2888
gen 2889
mp 1033 2838 2890
intro 2891
dne 2892
intro 2893
dne 2894
intro 2895
mp 1982 2837 2896
intro 2897
intro 2898
gen 2899
gen 2900
mp 1988 2735 2901
intro 2902
spec 214 1 2105
spec 213 0 2904
mp 1977 2905 2105
spec 97 1 2105
mp 97 2906 2907
intro 2908
gen 2909
mp 1979 2903 2910
intro 2911
= 627 0
imp 2913 89
= 780 2379
imp 2915 89
all 2916
imp 2917 89
+ 2384 112
= 17 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 2918 2924
imp 2925 89
imp 2926 89
imp 2377 2927
imp 2928 89
imp 2929 89
imp 248 2930
imp 2931 89
imp 2932 89
imp 231 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 1947
all 2942
= 780 2418
imp 2944 89
all 2945
imp 2946 89
+ 2423 112
= 17 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2947 2953
imp 2954 89
imp 2955 89
imp 2416 2956
imp 2957 89
imp 2958 89
imp 248 2959
imp 2960 89
imp 2961 89
imp 231 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
+ 951 1
= 2971 5
imp 2972 89
all 2973
imp 2974 89
imp 2970 2975
all 2976
imp 2977 89
imp 2943 2978
imp 2979 89
= 1837 1763
imp 2981 89
all 2982
imp 2983 89
+ 1768 634
= 17 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2984 2990
imp 2991 89
imp 2992 89
imp 1761 2993
imp 2994 89
imp 2995 89
imp 248 2996
imp 2997 89
imp 2998 89
imp 231 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
= 1915 634
imp 3008 89
all 3009
imp 3010 89
= 1385 627
imp 3011 3012
+ 634 1
= 3014 262
imp 3015 89
all 3016
imp 3017 89
= 112 0
imp 3018 3019
imp 3020 89
imp 3013 3021
imp 3022 89
= 233 627
imp 3024 89
all 3025
imp 3026 89
imp 3027 1909
= 1894 232
imp 3029 89
all 3030
imp 3031 89
imp 3032 191
imp 3033 89
imp 3028 3034
imp 3035 89
imp 3036 121
imp 1684 3037
imp 3023 3038
imp 3007 3039
imp 2980 3040
imp 2914 3041
= 634 0
imp 3043 89
v n13
= 251 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 306
all 3050
all 3051
all 3052
* 2188 5
s 3054
= 780 3055
imp 3056 89
all 3057
imp 3058 89
* 1 3055
+ 3060 112
= 17 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3059 3066
imp 3067 89
imp 3068 89
imp 3053 3069
imp 3070 89
imp 3071 89
imp 248 3072
imp 3073 89
imp 3074 89
imp 231 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
= 8 838
imp 3084 89
all 3085
imp 3086 89
imp 3083 3087
all 3088
s 3045
= 251 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 306
all 3095
all 3096
all 3097
* 2227 5
s 3099
= 780 3100
imp 3101 89
all 3102
imp 3103 89
* 1 3100
+ 3105 112
= 17 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3104 3111
imp 3112 89
imp 3113 89
imp 3098 3114
imp 3115 89
imp 3116 89
imp 248 3117
imp 3118 89
imp 3119 89
imp 231 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
+ 1224 1
= 3129 5
imp 3130 89
all 3131
imp 3132 89
imp 3128 3133
all 3134
imp 3135 89
imp 3089 3136
imp 3137 89
= 2971 2379
imp 3139 89
all 3140
imp 3141 89
+ 2384 805
= 17 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3142 3148
imp 3149 89
imp 3150 89
imp 2377 3151
imp 3152 89
imp 3153 89
imp 248 3154
imp 3155 89
imp 3156 89
imp 231 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
= 1894 805
imp 3166 89
all 3167
imp 3168 89
+ 262 127
= 3170 634
imp 3169 3171
+ 805 1
= 3173 627
imp 3174 89
all 3175
imp 3176 89
= 127 0
imp 3177 3178
imp 3179 89
imp 3172 3180
imp 3181 89
imp 950 1706
all 3183
= 1856 5
imp 3185 89
all 3186
imp 3187 89
imp 1375 3188
all 3189
imp 3190 89
imp 3184 3191
imp 3192 89
= 233 634
imp 3194 89
all 3195
imp 3196 89
imp 3197 3024
= 3014 232
imp 3199 89
all 3200
imp 3201 89
imp 3202 191
imp 3203 89
imp 3198 3204
imp 3205 89
imp 3206 108
imp 3193 3207
imp 3182 3208
imp 3165 3209
imp 3138 3210
imp 3044 3211
all 3212
= 805 0
imp 3214 89
v n14
= 251 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 306
all 3221
all 3222
all 3223
* 1798 5
s 3225
= 780 3226
imp 3227 89
all 3228
imp 3229 89
* 1 3226
+ 3231 112
= 17 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3230 3237
imp 3238 89
imp 3239 89
imp 3224 3240
imp 3241 89
imp 3242 89
imp 248 3243
imp 3244 89
imp 3245 89
imp 231 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
= 8 1847
imp 3255 89
all 3256
imp 3257 89
imp 3254 3258
all 3259
s 3216
= 251 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 306
all 3266
all 3267
all 3268
* 2324 5
s 3270
= 780 3271
imp 3272 89
all 3273
imp 3274 89
* 1 3271
+ 3276 112
= 17 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3275 3282
imp 3283 89
imp 3284 89
imp 3269 3285
imp 3286 89
imp 3287 89
imp 248 3288
imp 3289 89
imp 3290 89
imp 231 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
+ 2188 1
= 3300 5
imp 3301 89
all 3302
imp 3303 89
imp 3299 3304
all 3305
imp 3306 89
imp 3260 3307
imp 3308 89
= 3129 3055
imp 3310 89
all 3311
imp 3312 89
+ 3060 838
= 17 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3313 3319
imp 3320 89
imp 3321 89
imp 3053 3322
imp 3323 89
imp 3324 89
imp 248 3325
imp 3326 89
imp 3327 89
imp 231 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
= 3014 838
imp 3337 89
all 3338
imp 3339 89
+ 627 17
= 3341 805
imp 3340 3342
+ 838 1
= 3344 634
imp 3345 89
all 3346
imp 3347 89
imp 3348 1899
imp 3349 89
imp 3343 3350
imp 3351 89
= 233 805
imp 3353 89
all 3354
imp 3355 89
imp 3356 3194
= 3173 232
imp 3358 89
all 3359
imp 3360 89
imp 3361 191
imp 3362 89
imp 3357 3363
imp 3364 89
imp 3365 108
imp 1908 3366
imp 3352 3367
imp 3336 3368
imp 3309 3369
imp 3215 3370
all 3371
all 3372
= 838 0
imp 3374 89
v n15
= 251 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 306
all 3381
all 3382
all 3383
* 2408 5
s 3385
= 780 3386
imp 3387 89
all 3388
imp 3389 89
* 1 3386
+ 3391 112
= 17 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3390 3397
imp 3398 89
imp 3399 89
imp 3384 3400
imp 3401 89
imp 3402 89
imp 248 3403
imp 3404 89
imp 3405 89
imp 231 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
= 8 1753
imp 3415 89
all 3416
imp 3417 89
imp 3414 3418
all 3419
s 3376
= 251 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 306
all 3426
all 3427
all 3428
* 2447 5
s 3430
= 780 3431
imp 3432 89
all 3433
imp 3434 89
* 1 3431
+ 3436 112
= 17 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 3435 3442
imp 3443 89
imp 3444 89
imp 3429 3445
imp 3446 89
imp 3447 89
imp 248 3448
imp 3449 89
imp 3450 89
imp 231 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
+ 1798 1
= 3460 5
imp 3461 89
all 3462
imp 3463 89
imp 3459 3464
all 3465
imp 3466 89
imp 3420 3467
imp 3468 89
= 1856 3226
imp 3470 89
all 3471
imp 3472 89
+ 3231 627
= 17 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3473 3479
imp 3480 89
imp 3481 89
imp 3224 3482
imp 3483 89
imp 3484 89
imp 248 3485
imp 3486 89
imp 3487 89
imp 231 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
= 128 1847
imp 3497 89
all 3498
imp 3499 89
= 1891 838
imp 3500 3501
+ 1847 1
= 3503 127
imp 3504 89
all 3505
imp 3506 89
imp 3507 1899
imp 3508 89
imp 3502 3509
imp 3510 89
= 233 838
imp 3512 89
all 3513
imp 3514 89
imp 3515 3353
= 3344 232
imp 3517 89
all 3518
imp 3519 89
imp 3520 191
imp 3521 89
imp 3516 3522
imp 3523 89
imp 3524 108
imp 1908 3525
imp 3511 3526
imp 3496 3527
imp 3469 3528
imp 3375 3529
all 3530
all 3531
all 3532
= 1847 0
imp 3534 89
= 8 2369
imp 3536 89
all 3537
imp 3538 89
imp 1791 3539
all 3540
+ 2408 1
= 3542 5
imp 3543 89
all 3544
imp 3545 89
imp 1836 3546
all 3547
imp 3548 89
imp 3541 3549
imp 3550 89
= 128 1753
imp 3552 89
all 3553
imp 3554 89
= 1891 1847
imp 3555 3556
+ 1753 1
= 3558 127
imp 3559 89
all 3560
imp 3561 89
imp 3562 1899
imp 3563 89
imp 3557 3564
imp 3565 89
imp 3566 1925
imp 1886 3567
imp 3551 3568
imp 3535 3569
all 3570
all 3571
all 3572
all 3573
spec 1934 262 2105
spec 3574 127 3575
spec 3533 112 3576
spec 3373 17 3577
spec 3213 5 3578
spec 3042 1 3579
mp 1752 3580 2105
= 8 873
imp 3582 89
all 3583
imp 3584 89
imp 1031 1947
all 3586
= 25 1224
imp 3588 89
all 3589
imp 3590 89
imp 3087 505
imp 3591 3592
imp 1031 3593
all 3594
all 3595
imp 3596 89
imp 3587 3597
imp 3598 89
imp 3599 89
imp 3585 3600
imp 3601 89
imp 912 2975
all 3603
imp 3604 89
imp 3587 3605
imp 3606 89
imp 3602 3607
spec 1583 262 2105
spec 3608 127 3609
mp 1962 3610 2105
mp 1846 3581 3611
mp 1886 3612 2105
mp 1903 3613 2105
= 8 676
imp 3615 89
all 3616
imp 3617 89
imp 1031 1049
all 3619
imp 1706 505
imp 1702 3621
imp 1031 3622
all 3623
all 3624
imp 3625 89
imp 3620 3626
imp 3627 89
imp 3628 89
imp 3618 3629
imp 3630 89
imp 912 1679
all 3632
imp 3633 89
imp 3620 3634
imp 3635 89
imp 3631 3636
spec 1583 17 2105
spec 3637 5 3638
mp 1064 3639 2105
mp 1908 3614 3640
mp 1923 3641 2105
intro 3642
intro 3643
intro 3644
intro 3645
intro 3646
intro 3647
gen 3648
gen 3649
gen 3650
gen 3651
gen 3652
gen 3653
mp 1973 2912 3654
intro 3655
s 193
= 127 3657
spec 1034 193 2105
imp 2970 89
all 3660
spec 1034 678 2105
= 677 249
imp 3663 89
all 3664
imp 3665 89
= 1420 6
imp 3667 89
all 3668
imp 3669 89
= 1915 5
imp 3671 89
all 3672
imp 3673 89
imp 3670 3674
spec 437 112 2105
spec 3675 17 3676
= 1420 17
imp 3678 89
all 3679
imp 3680 89
imp 3666 3681
imp 3681 3666
imp 3683 89
imp 3682 3684
= 780 1858
imp 3686 89
all 3687
imp 3688 89
+ 1863 112
= 17 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3689 3695
imp 3696 89
imp 3697 89
imp 1855 3698
imp 3699 89
imp 3700 89
imp 248 3701
imp 3702 89
imp 3703 89
imp 231 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 1706
all 3713
= 780 2198
imp 3715 89
all 3716
imp 3717 89
+ 2203 112
= 17 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3718 3724
imp 3725 89
imp 3726 89
imp 2196 3727
imp 3728 89
imp 3729 89
imp 248 3730
imp 3731 89
imp 3732 89
imp 231 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 3188
all 3742
imp 3743 89
imp 3714 3744
imp 3745 89
= 1420 676
imp 3747 89
all 3748
imp 3749 89
imp 3750 3188
imp 3188 3750
imp 3752 89
imp 3751 3753
imp 3754 89
imp 1263 3755
imp 1846 3756
= 1856 17
imp 3758 89
all 3759
imp 3760 89
imp 3761 1841
imp 1841 3761
imp 3763 89
imp 3762 3764
imp 3765 89
imp 1031 3766
imp 2980 3767
all 3768
imp 1673 3087
all 3770
imp 1263 3133
all 3772
imp 3773 89
imp 3771 3774
imp 3775 89
imp 1730 2975
imp 2975 1730
imp 3778 89
imp 3777 3779
imp 3780 89
imp 1031 3781
imp 3776 3782
all 3783
all 3784
spec 1744 127 2105
spec 3785 112 3786
spec 3769 168 3787
spec 3757 5 3788
mp 3746 3789 2105
mp 1348 3790 2105
mp 3683 2105 2105
intro 3792
intro 3793
mp 3685 3791 3794
intro 3795
dne 3796
imp 1710 89
imp 457 553
spec 674 5 2105
spec 3799 127 3800
= 2971 805
imp 3802 89
all 3803
imp 3804 89
spec 181 634 2105
= 3129 17
imp 3807 89
all 3808
imp 3809 89
imp 108 3133
imp 3810 3811
= 3300 17
imp 3813 89
all 3814
imp 3815 89
imp 108 3304
imp 3816 3817
all 3818
spec 125 873 2105
spec 3819 1 3820
spec 3812 634 3821
mp 3135 2105 2105
intro 3823
intro 3824
mp 3137 2105 3825
intro 3826
dne 3827
spec 3134 1 3828
mp 2970 3829 2105
mp 2975 3822 3830
+ 17 627
+ 3832 1
= 3833 805
imp 3834 89
all 3835
imp 3836 89
= 8 3832
imp 3838 89
all 3839
imp 3840 89
+ 112 634
= 25 3842
imp 3843 89
all 3844
imp 3845 89
+ 3842 1
= 3847 5
imp 3848 89
all 3849
imp 3850 89
imp 3851 108
imp 3846 3852
+ 5 262
spec 125 1 2105
spec 124 3854 3855
spec 3853 634 3856
= 1 3854
spec 110 1 2105
spec 109 3854 3859
= 251 2333
imp 3861 89
all 3862
imp 3863 89
imp 3864 306
all 3865
all 3866
all 3867
s 965
* 3869 5
s 3870
= 780 3871
imp 3872 89
all 3873
imp 3874 89
* 1 3871
+ 3876 112
= 17 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3875 3882
imp 3883 89
imp 3884 89
imp 3868 3885
imp 3886 89
imp 3887 89
imp 248 3888
imp 3889 89
imp 3890 89
imp 231 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
= 2971 967
imp 3900 89
all 3901
imp 3902 89
+ 972 805
= 17 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 3903 3909
imp 3910 89
imp 3911 89
imp 960 3912
imp 3913 89
imp 3914 89
imp 248 3915
imp 3916 89
imp 3917 89
imp 231 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
= 1420 1235
imp 3927 89
all 3928
imp 3929 89
+ 1240 262
= 17 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3930 3936
imp 3937 89
imp 3938 89
imp 1232 3939
imp 3940 89
imp 3941 89
imp 248 3942
imp 3943 89
imp 3944 89
imp 231 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
= 3129 1486
imp 3954 89
all 3955
imp 3956 89
+ 1491 838
= 17 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 3957 3963
imp 3964 89
imp 3965 89
imp 1483 3966
imp 3967 89
imp 3968 89
imp 248 3969
imp 3970 89
imp 3971 89
imp 231 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
= 251 2456
imp 3981 89
all 3982
imp 3983 89
imp 3984 306
all 3985
all 3986
all 3987
s 1484
* 3989 5
s 3990
= 780 3991
imp 3992 89
all 3993
imp 3994 89
* 1 3991
+ 3996 112
= 17 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3995 4002
imp 4003 89
imp 4004 89
imp 3988 4005
imp 4006 89
imp 4007 89
imp 248 4008
imp 4009 89
imp 4010 89
imp 231 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
= 1 3832
imp 4019 4020
imp 3980 4021
imp 3953 4022
= 1856 2198
imp 4024 89
all 4025
imp 4026 89
+ 2203 627
= 17 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4027 4033
imp 4034 89
imp 4035 89
imp 2196 4036
imp 4037 89
imp 4038 89
imp 248 4039
imp 4040 89
imp 4041 89
imp 231 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
= 677 2238
imp 4051 89
all 4052
imp 4053 89
+ 2243 127
= 17 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4054 4060
imp 4061 89
imp 4062 89
imp 2235 4063
imp 4064 89
imp 4065 89
imp 248 4066
imp 4067 89
imp 4068 89
imp 231 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
s 2227
= 251 4078
imp 4079 89
all 4080
imp 4081 89
imp 4082 306
all 4083
all 4084
all 4085
s 2236
* 4087 5
s 4088
= 780 4089
imp 4090 89
all 4091
imp 4092 89
* 1 4089
+ 4094 112
= 17 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4093 4100
imp 4101 89
imp 4102 89
imp 4086 4103
imp 4104 89
imp 4105 89
imp 248 4106
imp 4107 89
imp 4108 89
imp 231 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 2364
imp 4077 4118
imp 4050 4119
all 4120
= 1420 1808
imp 4122 89
all 4123
imp 4124 89
+ 1813 262
= 17 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 4125 4131
imp 4132 89
imp 4133 89
imp 1806 4134
imp 4135 89
imp 4136 89
imp 248 4137
imp 4138 89
imp 4139 89
imp 231 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
= 677 2335
imp 4149 89
all 4150
imp 4151 89
+ 2340 127
= 17 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 4152 4158
imp 4159 89
imp 4160 89
imp 2332 4161
imp 4162 89
imp 4163 89
imp 248 4164
imp 4165 89
imp 4166 89
imp 231 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
s 2324
= 251 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 306
all 4181
all 4182
all 4183
s 2333
* 4185 5
s 4186
= 780 4187
imp 4188 89
all 4189
imp 4190 89
* 1 4187
+ 4192 112
= 17 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4191 4198
imp 4199 89
imp 4200 89
imp 4184 4201
imp 4202 89
imp 4203 89
imp 248 4204
imp 4205 89
imp 4206 89
imp 231 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 1515
imp 4175 4216
imp 4148 4217
all 4218
all 4219
spec 1521 168 2105
spec 4220 5 4221
spec 4121 262 4222
spec 4023 1 4223
mp 1348 4224 2105
= 3129 2506
imp 4226 89
all 4227
imp 4228 89
+ 2511 838
= 17 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 4229 4235
imp 4236 89
imp 4237 89
imp 2504 4238
imp 4239 89
imp 4240 89
imp 248 4241
imp 4242 89
imp 4243 89
imp 231 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
s 168
subst 4252 627 4253 2105 2105
mp 3926 4225 4254
s 4253
= 873 193
refl 1193
law 4258
subst 4257 627 4253 2105 4259
subst 2534 1193 4256 4260 2105
mp 3899 4255 4261
mp 3858 3860 4262
mp 3841 3857 4263
+ 262 627
+ 4265 1
= 4266 805
imp 4267 89
all 4268
imp 4269 89
= 3833 4265
imp 4271 89
all 4272
imp 4273 89
+ 627 634
= 3847 4275
imp 4276 89
all 4277
imp 4278 89
+ 4275 1
= 4280 5
imp 4281 89
all 4282
imp 4283 89
imp 4284 3851
imp 4279 4285
+ 127 805
+ 4287 1
= 4288 17
imp 4289 89
all 4290
imp 4291 89
= 4288 5
imp 4293 89
all 4294
imp 4295 89
imp 108 4296
imp 4292 4297
all 4298
+ 127 262
spec 125 3854 2105
spec 4299 4300 4301
spec 4286 634 4302
= 1894 627
imp 4304 89
all 4305
imp 4306 89
= 113 627
imp 4308 89
all 4309
imp 4310 89
= 3014 5
imp 4312 89
all 4313
imp 4314 89
+ 627 5
= 3847 4316
imp 4317 89
all 4318
imp 4319 89
imp 4315 4320
imp 4311 4321
= 128 634
imp 4323 89
all 4324
imp 4325 89
+ 634 5
= 134 4327
imp 4328 89
all 4329
imp 4330 89
imp 108 4331
imp 4326 4332
all 4333
= 1915 112
imp 4335 89
all 4336
imp 4337 89
+ 262 17
+ 4339 1
= 4340 135
imp 4341 89
all 4342
imp 4343 89
imp 108 4344
imp 4338 4345
all 4346
all 4347
spec 144 5 2105
spec 4348 127 4349
spec 4334 262 4350
spec 4322 262 4351
mp 1710 4352 2105
spec 92 262 2105
mp 4307 4353 4354
mp 4274 4303 4355
= 4300 634
= 4265 1
imp 4358 4284
spec 110 4300 2105
spec 4359 634 4360
mp 3172 2105 2105
intro 4362
intro 4363
mp 3181 2105 4364
intro 4365
dne 4366
mp 3089 2105 2105
intro 4368
intro 4369
mp 3137 2105 4370
intro 4371
dne 4372
spec 3088 262 4373
mp 3165 4374 2105
mp 3169 4367 4375
+ 627 262
= 1 4377
+ 1 627
= 1894 4379
spec 15 262 2105
spec 4380 127 4381
refl 3170
law 4383
subst 4378 3170 4300 4382 4384
subst 4358 3170 634 4376 4385
mp 4357 4361 4386
mp 4270 4356 4387
mp 3837 4264 4388
mp 1947 3831 4389
mp 3805 3806 4390
intro 4391
mp 3798 3801 4392
mp 3681 3797 4393
mp 3666 3677 4394
mp 132 2105 4395
intro 4396
gen 4397
mp 3661 3662 4398
intro 4399
dne 4400
mp 117 2105 4401
intro 4402
gen 4403
mp 1006 3659 4404
intro 4405
dne 4406
intro 4407
= 262 1
+ 232 5
= 4410 1
+ 51 216
s 6
= 1 4413
= 4413 1
+ 216 51
+ 2615 51
= 4417 1
+ 1 51
+ 51 4419
+ 51 1545
= 4421 216
spec 15 1 2105
spec 14 51 4423
refl 4420
law 4425
subst 4422 4419 216 4424 4426
spec 2619 1 2620
spec 2618 51 4428
subst 4418 4420 4412 4427 4429
s 216
= 1 4417
+ 216 0
s 4433
+ 2615 0
s 4435
= 4436 193
add0 216
law 4438
refl 4434
law 4440
subst 4437 4433 216 4439 4441
addS 216 0
law 4443
subst 4418 4434 4431 4442 4444
refl 4416
law 4446
subst 4432 4416 4431 4445 4447
= 4413 193
= 6 1
= 1 1545
= 1545 1
+ 1 0
s 4453
+ 5 0
s 4455
= 4456 193
add0 1
law 4458
refl 4454
law 4460
subst 4457 4453 1 4459 4461
addS 1 0
law 4463
subst 4452 4454 193 4462 4464
refl 4419
law 4466
subst 4451 4419 193 4465 4467
subst 4450 4419 216 4424 4468
refl 3657
law 4470
subst 4449 193 216 4469 4471
subst 4415 4431 4416 4448 4472
subst 4415 4416 4412 4430 4473
subst 4414 3657 4412 4474 4471
+ 2649 1
= 4476 4412
spec 2619 51 2620
spec 4477 1 4478
= 4410 13
refl 233
law 4481
subst 4480 232 2649 2679 4482
subst 4411 4476 4412 4479 4483
subst 4411 4412 3657 4475 4484
= 1 4410
mp 1914 2105 2105
intro 4487
intro 4488
mp 1922 2105 4489
intro 4490
dne 4491
= 216 627
imp 4493 89
all 4494
imp 4495 89
imp 1912 4496
imp 4496 1912
imp 4498 89
imp 4497 4499
= 251 232
imp 4501 89
all 4502
imp 4503 89
imp 4504 306
all 4505
all 4506
all 4507
s 232
* 4509 5
s 4510
= 233 4511
imp 4512 89
all 4513
imp 4514 89
* 1 4511
+ 4516 51
= 17 4517
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
imp 4515 4522
imp 4523 89
imp 4524 89
imp 4508 4525
imp 4526 89
imp 4527 89
imp 248 4528
imp 4529 89
imp 4530 89
imp 231 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
= 780 4511
imp 4540 89
all 4541
imp 4542 89
+ 4516 112
= 17 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4543 4549
imp 4550 89
imp 4551 89
imp 4508 4552
imp 4553 89
imp 4554 89
imp 248 4555
imp 4556 89
imp 4557 89
imp 231 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 3027 1795
imp 1795 3027
imp 4568 89
imp 4567 4569
imp 4570 89
imp 4566 4571
imp 2980 4572
imp 1951 1947
imp 1952 89
imp 4574 4575
imp 4576 89
imp 1031 4577
imp 3138 4578
all 4579
imp 1673 3258
all 4581
imp 1263 3304
all 4583
imp 4584 89
imp 4582 4585
imp 4586 89
imp 505 3087
imp 3592 89
imp 4588 4589
imp 4590 89
imp 1031 4591
imp 4587 4592
all 4593
all 4594
spec 1693 262 2105
spec 4595 127 4596
spec 4580 232 4597
spec 4573 51 4598
mp 1846 4599 2105
+ 0 51
spec 3 51 2105
+ 0 112
s 4603
+ 4604 1
= 4605 4511
imp 4606 89
all 4607
imp 4608 89
+ 4516 4603
= 17 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4609 4615
imp 4616 89
imp 4617 89
imp 4508 4618
imp 4619 89
imp 4620 89
imp 248 4621
imp 4622 89
imp 4623 89
imp 231 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 1112 4632
imp 325 4633
= 677 218
imp 4635 89
all 4636
imp 4637 89
+ 223 127
= 17 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4638 4644
imp 4645 89
imp 4646 89
imp 310 4647
imp 4648 89
imp 4649 89
imp 248 4650
imp 4651 89
imp 4652 89
imp 231 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
= 1387 4511
imp 4662 89
all 4663
imp 4664 89
+ 4516 1385
= 17 4666
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 4665 4671
imp 4672 89
imp 4673 89
imp 4508 4674
imp 4675 89
imp 4676 89
imp 248 4677
imp 4678 89
imp 4679 89
imp 231 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 1112 4688
imp 4661 4689
all 4690
spec 1418 0 2105
spec 4691 0 4692
spec 4634 51 4693
mp 325 4694 2105
mp 353 4695 2105
subst 4566 4601 51 4602 4696
mp 4539 4600 4697
mp 4498 2105 2105
intro 4699
intro 4700
mp 4500 4698 4701
intro 4702
dne 4703
= 0 262
imp 4705 89
= 2 627
imp 4707 89
all 4708
imp 4709 89
spec 2863 262 2864
spec 97 262 2105
mp 4710 4711 4712
subst 191 0 262 2105 2869
mp 1751 2105 4714
intro 4715
mp 4706 4713 4716
mp 4496 4704 4717
mp 1912 4492 4718
subst 4486 233 127 4719 4482
subst 4409 233 3657 4485 4720
mp 3658 4408 4721
intro 4722
mp 1912 4723 4718
intro 4724
intro 4725
intro 4726
intro 4727
intro 4728
intro 4729
gen 4730
gen 4731
gen 4732
gen 4733
gen 4734
gen 4735
mp 1935 3656 4736
intro 4737
imp 1073 1679
imp 1679 1073
imp 4740 89
imp 4739 4741
imp 4742 89
imp 950 4743
imp 3746 4744
imp 3681 3188
imp 3188 3681
imp 4747 89
imp 4746 4748
imp 4749 89
imp 1031 4750
imp 1846 4751
all 4752
imp 1673 1947
all 4754
imp 1263 2975
all 4756
imp 4757 89
imp 4755 4758
imp 4759 89
imp 1730 1841
imp 1841 1730
imp 4762 89
imp 4761 4763
imp 4764 89
imp 1031 4765
imp 4760 4766
all 4767
all 4768
spec 1744 112 2105
spec 4769 17 4770
spec 4753 5 4771
spec 4745 1 4772
= 8 678
imp 4774 89
all 4775
imp 4776 89
imp 1031 1706
all 4778
= 25 873
imp 4780 89
all 4781
imp 4782 89
imp 1795 505
imp 4783 4784
imp 1031 4785
all 4786
all 4787
imp 4788 89
imp 4779 4789
imp 4790 89
imp 4791 89
imp 4777 4792
imp 4793 89
imp 912 3188
all 4795
imp 4796 89
imp 4779 4797
imp 4798 89
imp 4794 4799
spec 1583 112 2105
spec 4800 17 4801
mp 1721 4802 2105
mp 1684 4773 4803
mp 1031 4804 2105
intro 4805
intro 4806
gen 4807
gen 4808
gen 4809
gen 4810
mp 1750 4738 4811
intro 4812
imp 494 89
spec 674 1 2105
spec 673 112 4815
= 780 112
imp 4817 89
all 4818
imp 4819 89
spec 181 17 2105
imp 121 1734
imp 1073 4822
imp 108 1679
imp 3681 4824
all 4825
spec 125 168 2105
spec 4826 5 4827
spec 4823 17 4828
mp 1730 4829 2105
= 113 127
imp 4831 89
all 4832
imp 4833 89
imp 4834 1049
imp 1049 4834
imp 4836 89
imp 4835 4837
imp 4838 89
imp 950 4839
imp 3746 4840
imp 1710 1706
imp 1711 89
imp 4842 4843
imp 4844 89
imp 1031 4845
imp 1846 4846
all 4847
imp 505 1795
imp 4784 89
imp 4849 4850
imp 4851 89
imp 1031 4852
imp 4760 4853
all 4854
all 4855
spec 1693 112 2105
spec 4856 17 4857
spec 4848 5 4858
spec 4841 1 4859
mp 1684 4860 2105
mp 1031 4861 2105
mp 1562 2105 2105
intro 4863
intro 4864
mp 1687 4862 4865
intro 4866
dne 4867
mp 494 4868 2105
mp 505 4830 4869
mp 4820 4821 4870
intro 4871
mp 4814 4816 4872
intro 4873
mp 1735 2105 4874
imp 505 89
spec 3799 17 3800
= 677 127
imp 4878 89
all 4879
imp 4880 89
spec 181 112 2105
imp 108 3188
imp 3761 4883
all 4884
spec 125 249 2105
spec 4885 1 4886
spec 4825 112 4887
mp 1734 4888 2105
mp 1685 2105 2105
intro 4890
intro 4891
mp 1687 4862 4892
intro 4893
dne 4894
mp 505 4895 2105
mp 494 4889 4896
mp 4881 4882 4897
intro 4898
mp 4876 4877 4899
intro 4900
mp 1736 4875 4901
intro 4902
intro 4903
intro 4904
gen 4905
gen 4906
gen 4907
gen 4908
mp 1745 4813 4909
intro 4910
mp 1684 4860 4803
mp 1031 4912 2105
intro 4913
intro 4914
gen 4915
gen 4916
gen 4917
gen 4918
mp 1726 4911 4919
intro 4920
imp 1673 89
all 4922
spec 1034 17 2105
= 128 17
imp 4925 89
all 4926
imp 4927 89
imp 108 750
imp 4928 4929
all 4930
spec 125 5 2105
spec 4931 1 4932
spec 123 127 4933
= 128 262
imp 4935 89
all 4936
imp 4937 89
imp 3712 121
imp 1447 4939
imp 4938 4940
= 1915 627
imp 4942 89
all 4943
imp 4944 89
= 677 1858
imp 4946 89
all 4947
imp 4948 89
+ 1863 127
= 17 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4949 4955
imp 4956 89
imp 4957 89
imp 1855 4958
imp 4959 89
imp 4960 89
imp 248 4961
imp 4962 89
imp 4963 89
imp 231 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 1791 108
imp 4972 4973
imp 4945 4974
all 4975
= 1894 112
imp 4977 89
all 4978
imp 4979 89
= 677 1763
imp 4981 89
all 4982
imp 4983 89
+ 1768 127
= 17 4985
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
imp 4984 4990
imp 4991 89
imp 4992 89
imp 1761 4993
imp 4994 89
imp 4995 89
imp 248 4996
imp 4997 89
imp 4998 89
imp 231 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 1636
imp 4980 5008
all 5009
all 5010
spec 1641 17 2105
spec 5011 112 5012
spec 4976 5 5013
spec 4941 1 5014
mp 4834 5015 2105
mp 1306 5016 2105
mp 1673 5017 2105
mp 108 4934 5018
mp 3714 2105 2105
intro 5020
intro 5021
mp 3745 2105 5022
intro 5023
dne 5024
spec 3713 1 5025
mp 1673 5026 2105
mp 1049 5019 5027
mp 1710 2105 5028
intro 5029
gen 5030
mp 4923 4924 5031
intro 5032
dne 5033
intro 5034
mp 1685 2105 5035
imp 1730 89
imp 1734 89
imp 5038 494
spec 1645 17 2105
spec 5039 5 5040
imp 1263 89
all 5042
spec 1034 168 2105
= 1420 262
imp 5045 89
all 5046
imp 5047 89
spec 181 127 2105
= 1837 17
imp 5050 89
all 5051
imp 5052 89
imp 108 1841
imp 5053 5054
all 5055
spec 125 676 2105
spec 5056 1 5057
spec 4884 127 5058
mp 3743 2105 2105
intro 5060
intro 5061
mp 3745 2105 5062
intro 5063
dne 5064
spec 3742 1 5065
mp 1263 5066 2105
mp 1679 5059 5067
imp 121 108
imp 505 5069
spec 124 5 3855
spec 5070 127 5071
= 1420 127
imp 5073 89
all 5074
imp 5075 89
imp 1673 108
imp 2226 5077
imp 5076 5078
= 1856 262
imp 5080 89
all 5081
imp 5082 89
imp 3712 108
imp 2323 5084
imp 5083 5085
all 5086
= 1837 112
imp 5088 89
all 5089
imp 5090 89
imp 2446 1636
imp 5091 5092
all 5093
all 5094
spec 1641 249 2105
spec 5095 17 5096
spec 5087 1 5097
spec 5079 5 5098
mp 1073 5099 2105
mp 1263 5100 2105
mp 1306 5101 2105
mp 204 5072 5102
mp 1710 5103 2105
mp 1049 5068 5104
mp 5048 5049 5105
mp 89 2105 5106
intro 5107
gen 5108
mp 5043 5044 5109
intro 5110
dne 5111
intro 5112
mp 5037 5041 5113
intro 5114
mp 1562 5036 5115
intro 5116
intro 5117
intro 5118
gen 5119
gen 5120
gen 5121
gen 5122
mp 1694 4921 5123
intro 5124
imp 204 89
spec 673 5 4815
mp 5126 5127 2105
mp 186 2105 5128
intro 5129
dne 5130
intro 5131
gen 5132
gen 5133
mp 1646 5125 5134
intro 5135
+ 1847 627
= 251 5137
imp 5138 89
all 5139
imp 5140 89
imp 5141 306
all 5142
all 5143
all 5144
+ 634 112
s 5146
* 5147 5
s 5148
= 677 5149
imp 5150 89
all 5151
imp 5152 89
* 1 5149
+ 5154 127
= 17 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 5153 5160
imp 5161 89
imp 5162 89
imp 5145 5163
imp 5164 89
imp 5165 89
imp 248 5166
imp 5167 89
imp 5168 89
imp 231 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
+ 1753 634
= 251 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 306
all 5183
all 5184
all 5185
+ 805 127
s 5187
* 5188 5
s 5189
= 780 5190
imp 5191 89
all 5192
imp 5193 89
* 1 5190
+ 5195 112
= 17 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5194 5201
imp 5202 89
imp 5203 89
imp 5186 5204
imp 5205 89
imp 5206 89
imp 248 5207
imp 5208 89
imp 5209 89
imp 231 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 750
+ 2369 634
= 251 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 306
all 5225
all 5226
all 5227
+ 838 127
s 5229
* 5230 5
s 5231
= 780 5232
imp 5233 89
all 5234
imp 5235 89
* 1 5232
+ 5237 112
= 17 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 5236 5243
imp 5244 89
imp 5245 89
imp 5228 5246
imp 5247 89
imp 5248 89
imp 248 5249
imp 5250 89
imp 5251 89
imp 231 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 3674
all 5261
+ 3045 634
= 251 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 306
all 5268
all 5269
all 5270
+ 1847 127
s 5272
* 5273 5
s 5274
= 780 5275
imp 5276 89
all 5277
imp 5278 89
* 1 5275
+ 5280 112
= 17 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5279 5286
imp 5287 89
imp 5288 89
imp 5271 5289
imp 5290 89
imp 5291 89
imp 248 5292
imp 5293 89
imp 5294 89
imp 231 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 121
all 5304
all 5305
imp 1791 5306
spec 1634 127 2105
spec 5307 17 5308
mp 2187 5309 2105
spec 5262 1 5310
spec 5219 5 5311
= 1420 2506
imp 5313 89
all 5314
imp 5315 89
+ 2511 262
= 17 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 5316 5322
imp 5323 89
imp 5324 89
imp 2504 5325
imp 5326 89
imp 5327 89
imp 248 5328
imp 5329 89
imp 5330 89
imp 231 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
= 1 590
refl 128
law 5341
subst 5340 128 112 2105 5342
subst 5339 112 128 5343 2105
mp 5177 5312 5344
mp 117 2105 5345
intro 5346
gen 5347
mp 131 2105 5348
intro 5349
dne 5350
intro 5351
intro 5352
intro 5353
gen 5354
gen 5355
gen 5356
gen 5357
mp 1642 5136 5358
intro 5359
+ 838 873
= 251 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 306
all 5366
all 5367
all 5368
+ 627 676
s 5370
* 5371 5
s 5372
= 780 5373
imp 5374 89
all 5375
imp 5376 89
* 1 5373
+ 5378 112
= 17 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 5377 5384
imp 5385 89
imp 5386 89
imp 5369 5387
imp 5388 89
imp 5389 89
imp 248 5390
imp 5391 89
imp 5392 89
imp 231 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 121
all 5402
imp 1631 5403
all 5404
+ 805 0
= 251 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 306
all 5411
all 5412
all 5413
+ 262 0
s 5415
* 5416 5
s 5417
= 780 5418
imp 5419 89
all 5420
imp 5421 89
* 1 5418
+ 5423 112
= 17 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5422 5429
imp 5430 89
imp 5431 89
imp 5414 5432
imp 5433 89
imp 5434 89
imp 248 5435
imp 5436 89
imp 5437 89
imp 231 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 108
all 5447
ind 1631
= 17 1
imp 5450 121
spec 110 5 2105
spec 5451 1 5452
imp 1673 5450
imp 1447 5454
imp 3712 104
imp 4972 5456
all 5457
spec 1310 17 2105
spec 5458 5 5459
spec 5455 1 5460
mp 1306 5461 2105
+ 17 0
add0 17
law 5464
subst 2534 5463 17 5465 2105
mp 950 5462 5466
mp 104 5453 5467
intro 5468
gen 5469
mp 5448 5449 5470
+ 1847 805
= 251 5472
imp 5473 89
all 5474
imp 5475 89
imp 5476 306
all 5477
all 5478
all 5479
+ 634 262
s 5481
* 5482 5
s 5483
= 780 5484
imp 5485 89
all 5486
imp 5487 89
* 1 5484
+ 5489 112
= 17 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5488 5495
imp 5496 89
imp 5497 89
imp 5480 5498
imp 5499 89
imp 5500 89
imp 248 5501
imp 5502 89
imp 5503 89
imp 231 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
spec 1034 135 2105
= 1915 17
imp 5516 89
all 5517
imp 5518 89
imp 108 3674
imp 5519 5520
= 1894 17
imp 5522 89
all 5523
imp 5524 89
= 1894 5
imp 5526 89
all 5527
imp 5528 89
imp 108 5529
imp 5525 5530
all 5531
spec 125 112 2105
spec 5532 1 5533
spec 5521 5 5534
+ 1753 838
= 251 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 306
all 5541
all 5542
all 5543
+ 805 627
s 5545
* 5546 5
s 5547
= 780 5548
imp 5549 89
all 5550
imp 5551 89
* 1 5548
+ 5553 112
= 17 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5552 5559
imp 5560 89
imp 5561 89
imp 5544 5562
imp 5563 89
imp 5564 89
imp 248 5565
imp 5566 89
imp 5567 89
imp 231 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 3674
spec 5577 1 2105
mp 5512 5578 2105
mp 750 5535 5579
s 5472
= 251 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 306
all 5586
all 5587
all 5588
s 5482
* 5590 5
s 5591
= 677 5592
imp 5593 89
all 5594
imp 5595 89
* 1 5592
+ 5597 127
= 17 5598
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
imp 5596 5603
imp 5604 89
imp 5605 89
imp 5589 5606
imp 5607 89
imp 5608 89
imp 248 5609
imp 5610 89
imp 5611 89
imp 231 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
= 677 5548
imp 5621 89
all 5622
imp 5623 89
+ 5553 127
= 17 5625
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 5624 5630
imp 5631 89
imp 5632 89
imp 5544 5633
imp 5634 89
imp 5635 89
imp 248 5636
imp 5637 89
imp 5638 89
imp 231 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
s 5536
= 251 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 306
all 5653
all 5654
all 5655
s 5546
* 5657 5
s 5658
= 780 5659
imp 5660 89
all 5661
imp 5662 89
* 1 5659
+ 5664 112
= 17 5665
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 5663 5670
imp 5671 89
imp 5672 89
imp 5656 5673
imp 5674 89
imp 5675 89
imp 248 5676
imp 5677 89
imp 5678 89
imp 231 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 108
imp 5647 5688
+ 2369 1847
= 251 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 306
all 5695
all 5696
all 5697
s 1589
* 5699 5
s 5700
= 677 5701
imp 5702 89
all 5703
imp 5704 89
* 1 5701
+ 5706 127
= 17 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 5705 5712
imp 5713 89
imp 5714 89
imp 5698 5715
imp 5716 89
imp 5717 89
imp 248 5718
imp 5719 89
imp 5720 89
imp 231 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
s 5690
= 251 5730
imp 5731 89
all 5732
imp 5733 89
imp 5734 306
all 5735
all 5736
all 5737
s 5699
* 5739 5
s 5740
= 780 5741
imp 5742 89
all 5743
imp 5744 89
* 1 5741
+ 5746 112
= 17 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5745 5752
imp 5753 89
imp 5754 89
imp 5738 5755
imp 5756 89
imp 5757 89
imp 248 5758
imp 5759 89
imp 5760 89
imp 231 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 108
imp 5729 5770
all 5771
spec 1526 133 2105
spec 5772 1 5773
spec 5689 5 5774
mp 5512 5775 2105
+ 127 168
+ 262 249
= 5778 1
+ 17 127
+ 51 5780
+ 262 112
s 5782
= 1 5783
= 5783 1
+ 5780 51
+ 112 262
+ 5787 51
= 5788 1
+ 17 2603
+ 112 216
+ 51 113
= 5791 5792
+ 127 8
+ 5 128
= 5794 5795
all 5796
spec 34 17 2105
spec 5797 51 5798
spec 5793 127 5799
+ 17 2536
+ 262 51
+ 112 5802
= 5803 113
+ 1 262
= 1915 5805
spec 15 127 2105
spec 5806 51 5807
refl 5801
law 5809
subst 5804 2536 2603 5808 5810
+ 5787 1
+ 112 1915
= 5812 5813
+ 127 5
+ 5815 1
= 5816 5794
all 5817
spec 23 17 2105
spec 5818 127 5819
spec 5814 51 5820
subst 5789 5801 5790 5811 5821
subst 5789 5790 5781 5800 5822
s 5780
= 1 5788
+ 5780 0
s 5826
+ 5787 0
s 5828
= 5829 193
add0 5780
law 5831
refl 5827
law 5833
subst 5830 5826 5780 5832 5834
addS 5780 0
law 5836
subst 5789 5827 5824 5835 5837
refl 5786
law 5839
subst 5825 5786 5824 5838 5840
= 5783 193
spec 5806 17 5807
refl 1074
law 5844
subst 5842 133 5780 5843 5845
subst 5785 5824 5786 5841 5846
subst 5785 5786 5781 5823 5847
subst 5784 1074 5781 5848 5845
+ 51 17
+ 127 5850
+ 262 2538
= 5852 1
+ 51 133
+ 51 5782
= 5855 216
refl 5854
law 5857
subst 5856 133 5780 5843 5858
+ 262 216
+ 51 1915
= 5860 5861
+ 627 8
+ 5 1894
= 5863 5864
all 5865
spec 34 127 2105
spec 5866 51 5867
spec 5862 17 5868
subst 5853 5854 5781 5859 5869
= 5778 1915
= 249 1
+ 17 51
+ 1 112
= 113 5874
spec 15 17 2105
spec 5875 51 5876
= 1 2535
= 2535 1
s 5463
= 2547 193
refl 5880
law 5882
subst 5881 5463 17 5465 5883
addS 17 0
law 5885
subst 5879 5880 168 5884 5886
refl 5873
law 5888
subst 5878 5873 168 5887 5889
subst 5872 5873 5850 5877 5890
refl 5777
law 5892
subst 5871 168 5850 5891 5893
subst 5779 5851 5781 5870 5894
subst 5779 5781 1074 5849 5895
subst 5339 5777 1074 5896 2105
mp 5620 5776 5897
mp 204 5580 5898
mp 4928 2105 5899
intro 5900
gen 5901
mp 5514 5515 5902
intro 5903
dne 5904
intro 5905
gen 5906
intro 5907
gen 5908
mp 5405 5471 5909
intro 5910
gen 5911
gen 5912
mp 1635 5360 5913
intro 5914
mp 1905 2105 2105
intro 5916
intro 5917
mp 1907 3640 5918
intro 5919
dne 5920
spec 1904 1 5921
mp 912 5922 2105
intro 5923
intro 5924
gen 5925
gen 5926
gen 5927
mp 1588 5915 5928
intro 5929
mp 1569 2105 2105
intro 5931
intro 5932
mp 1571 2105 5933
intro 5934
dne 5935
mp 1557 2105 2105
intro 5937
intro 5938
mp 1568 5936 5939
intro 5940
dne 5941
mp 1557 2105 5942
imp 449 89
spec 673 17 4815
= 169 17
imp 5946 89
all 5947
imp 5948 89
spec 181 5 2105
= 780 676
imp 5951 89
all 5952
imp 5953 89
imp 494 4820
imp 5954 5955
imp 1375 5956
mp 1061 2105 2105
intro 5958
intro 5959
mp 1063 2105 5960
intro 5961
dne 5962
mp 1058 2105 2105
intro 5964
intro 5965
mp 1060 5963 5966
intro 5967
dne 5968
spec 1057 6 5969
spec 5957 1 5970
mp 912 5971 2105
= 780 168
imp 5973 89
all 5974
imp 5975 89
imp 186 1576
imp 5976 5977
= 677 17
imp 5979 89
all 5980
imp 5981 89
imp 108 1734
imp 5982 5983
all 5984
spec 125 6 2105
spec 5985 193 5986
spec 5978 168 5987
= 169 168
imp 5989 89
all 5990
imp 5991 89
= 780 249
imp 5993 89
all 5994
imp 5995 89
imp 1576 1576
imp 5996 5997
spec 5985 6 5986
spec 5998 193 5999
= 6 6
= 168 1
imp 6002 1576
spec 110 6 2105
spec 6003 6 6004
refl 6
law 6006
mp 6001 6005 6007
mp 5992 6000 6008
+ 1545 1
= 6010 6
imp 6011 89
all 6012
imp 6013 89
= 169 1545
imp 6015 89
all 6016
imp 6017 89
= 780 5873
imp 6019 89
all 6020
imp 6021 89
+ 5873 1
= 6023 5
imp 6024 89
all 6025
imp 6026 89
imp 6027 1576
imp 6022 6028
spec 5985 4419 5986
spec 6029 193 6030
= 780 1545
imp 6032 89
all 6033
imp 6034 89
imp 1375 6035
spec 1551 6 2105
spec 6036 1 6037
mp 912 6038 2105
mp 6018 6031 6039
= 4419 193
imp 4452 6027
spec 110 4419 2105
spec 6042 193 6043
= 1 6
refl 193
law 6046
subst 6045 193 216 4469 6047
subst 4452 216 193 6048 4424
mp 6041 6044 6049
mp 6014 6040 6050
mp 173 6009 6051
mp 173 5988 6052
spec 175 1 2105
spec 174 17 6054
mp 449 6055 2105
mp 357 6053 6056
mp 701 5972 6057
mp 449 6058 2105
mp 5949 5950 6059
intro 6060
mp 5944 5945 6061
intro 6062
gen 6063
mp 1578 5943 6064
intro 6065
intro 6066
gen 6067
gen 6068
mp 1584 5930 6069
intro 6070
imp 912 6018
all 6072
imp 1551 6073
all 6074
= 2 1545
imp 6076 89
all 6077
imp 6078 89
imp 1142 6079
all 6080
ind 1551
spec 97 4419 2105
intro 6083
gen 6084
mp 6081 6082 6085
subst 4451 4419 216 4424 4467
subst 4450 216 4419 6087 4469
imp 121 2748
spec 175 5 2105
spec 6089 1 6090
= 25 51
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 950 89
all 6097
spec 1034 5 2105
= 6010 17
imp 6100 89
all 6101
imp 6102 89
= 113 1545
imp 6104 89
all 6105
imp 6106 89
= 128 5873
imp 6108 89
all 6109
imp 6110 89
imp 6027 750
imp 6111 6112
all 5521
spec 125 17 2105
spec 6114 4419 6115
spec 6113 5 6116
= 128 1545
imp 6118 89
all 6119
imp 6120 89
imp 1673 6121
spec 6122 1 2105
mp 950 6123 2105
mp 6107 6117 6124
imp 1913 89
all 6126
imp 6127 89
imp 1263 186
imp 1223 6129
imp 6128 6130
imp 3741 186
imp 4972 6132
imp 1912 6133
all 6134
spec 1543 17 2105
spec 6135 1 6136
spec 6131 5 6137
= 113 51
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 750 89
= 7 127
imp 6145 89
all 6146
imp 6147 89
imp 6144 6148
spec 674 17 2105
spec 6149 51 6150
mp 6143 6151 2105
mp 1538 6138 6152
mp 950 6153 2105
mp 1348 6154 2105
subst 449 193 4419 6088 6155
mp 6103 6125 6156
mp 117 2105 6157
intro 6158
gen 6159
mp 6098 6099 6160
intro 6161
dne 6162
mp 108 2105 6163
intro 6164
imp 414 121
imp 6142 6166
spec 4931 51 4932
spec 6167 1 6168
mp 6095 6169 2105
= 216 168
imp 6171 89
all 6172
imp 6173 89
= 216 249
imp 6175 89
all 6176
imp 6177 89
imp 1375 414
imp 6178 6179
spec 1533 6 2105
spec 6180 1 6181
spec 329 5 2105
mp 6174 6182 6183
mp 912 6184 2105
mp 414 6170 6185
mp 108 2105 6186
intro 6187
mp 6096 6165 6188
intro 6189
dne 6190
mp 108 6091 6191
subst 1576 193 4419 6088 6192
intro 6193
gen 6194
intro 6195
gen 6196
mp 6075 6086 6197
mp 1552 6071 6198
intro 6199
= 112 193
imp 6201 89
all 6202
spec 468 17 2105
= 216 232
imp 6205 89
all 6206
imp 6207 89
= 233 5
imp 6209 89
all 6210
imp 6211 89
imp 6212 414
imp 6208 6213
spec 2846 232 2847
spec 6214 17 6215
spec 102 51 2105
mp 6208 6216 6217
mp 1538 6218 2105
mp 608 6204 6219
+ 0 127
s 6221
+ 6222 1
= 6223 112
imp 6224 89
all 6225
imp 6226 89
= 677 6222
imp 6228 89
all 6229
imp 6230 89
+ 0 262
s 6232
= 1420 6233
imp 6234 89
all 6235
imp 6236 89
+ 6233 1
= 6238 5
imp 6239 89
all 6240
imp 6241 89
imp 6242 1679
imp 6237 6243
spec 4885 4604 4886
spec 6244 17 6245
= 249 4604
imp 2540 1679
spec 110 249 2105
spec 6248 4604 6249
= 1 6222
= 6222 1
= 6222 193
spec 3 112 2105
refl 4604
law 6255
subst 6253 4603 112 6254 6256
subst 6252 249 2535 2561 6257
subst 6252 2535 2538 2544 6258
subst 6251 4604 2538 6259 6256
subst 2540 2538 4604 6260 2562
mp 6247 6250 6261
mp 6231 6246 6262
+ 5 127
+ 6264 1
= 6265 112
imp 6266 89
all 6267
imp 6268 89
= 6223 6264
imp 6270 89
all 6271
imp 6272 89
+ 17 262
= 6238 6274
imp 6275 89
all 6276
imp 6277 89
+ 6274 1
= 6279 5
imp 6280 89
all 6281
imp 6282 89
imp 6283 6242
imp 6278 6284
+ 0 627
s 6286
+ 6287 1
= 6288 17
imp 6289 89
all 6290
imp 6291 89
= 6288 5
imp 6293 89
all 6294
imp 6295 89
imp 108 6296
imp 6292 6297
all 6298
spec 125 4604 2105
spec 6299 5874 6300
spec 6285 17 6301
= 128 127
imp 6303 89
all 6304
imp 6305 89
= 6238 18
imp 6307 89
all 6308
imp 6309 89
imp 3674 6310
imp 410 6311
+ 0 17
s 6313
+ 6314 1
= 6315 135
imp 6316 89
all 6317
imp 6318 89
imp 108 6319
imp 608 6320
all 6321
all 6322
spec 1084 0 2105
spec 6323 1 6324
spec 6322 112 6325
spec 6312 112 6326
= 233 168
imp 6328 89
all 6329
imp 6330 89
= 233 6
imp 6332 89
all 6333
imp 6334 89
imp 6335 414
spec 437 51 2105
spec 6336 5 6337
subst 6212 127 6 2105 2105
mp 6331 6338 6339
mp 410 2853 6340
mp 1031 6341 2105
mp 414 6327 6342
spec 92 112 2105
mp 6306 6343 6344
mp 6273 6302 6345
= 5874 17
= 6264 1
imp 6348 6283
spec 110 5874 2105
spec 6349 17 6350
= 1 112
= 1420 1156
imp 6353 89
all 6354
imp 6355 89
+ 1161 262
= 17 6357
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
imp 6356 6362
imp 6363 89
imp 6364 89
imp 1153 6365
imp 6366 89
imp 6367 89
imp 248 6368
imp 6369 89
imp 6370 89
imp 231 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
= 1856 884
imp 6380 89
all 6381
imp 6382 89
+ 889 627
= 17 6384
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
imp 6383 6389
imp 6390 89
imp 6391 89
imp 881 6392
imp 6393 89
imp 6394 89
imp 248 6395
imp 6396 89
imp 6397 89
imp 231 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
= 1837 1320
imp 6407 89
all 6408
imp 6409 89
+ 1325 634
= 17 6411
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
imp 6410 6416
imp 6417 89
imp 6418 89
imp 1318 6419
imp 6420 89
imp 6421 89
imp 248 6422
imp 6423 89
imp 6424 89
imp 231 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
= 780 967
imp 6434 89
all 6435
imp 6436 89
+ 972 112
= 17 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 6437 6443
imp 6444 89
imp 6445 89
imp 960 6446
imp 6447 89
imp 6448 89
imp 248 6449
imp 6450 89
imp 6451 89
imp 231 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
= 1 6264
imp 6460 6461
imp 6433 6462
imp 1306 6463
all 2269
all 6465
spec 1521 5 2105
spec 6466 1 6467
spec 1519 112 6468
spec 6464 17 6469
mp 1031 6470 2105
= 1837 2506
imp 6472 89
all 6473
imp 6474 89
+ 2511 634
= 17 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 6475 6481
imp 6482 89
imp 6483 89
imp 2504 6484
imp 6485 89
imp 6486 89
imp 248 6487
imp 6488 89
imp 6489 89
imp 231 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
subst 6498 127 6 2105 2105
mp 6406 6471 6499
= 678 193
refl 676
law 6502
subst 6501 127 6 2105 6503
subst 2595 676 4413 6504 2105
mp 6379 6500 6505
refl 17
law 6507
subst 6352 17 5874 6506 6508
mp 6347 6351 6509
mp 6269 6346 6510
mp 6227 6263 6511
mp 1073 2105 6512
intro 6513
gen 6514
mp 1033 2838 6515
intro 6516
dne 6517
mp 1730 2105 6518
intro 6519
gen 6520
mp 6203 6220 6521
intro 6522
dne 6523
intro 6524
intro 6525
intro 6526
gen 6527
gen 6528
gen 6529
mp 1544 6200 6530
intro 6531
= 17 193
imp 6533 89
all 6534
spec 468 5 2105
mp 410 6536 2105
= 677 2761
imp 6538 89
all 6539
imp 6540 89
+ 2766 127
= 17 6542
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 6541 6547
imp 6548 89
imp 6549 89
imp 2759 6550
imp 6551 89
imp 6552 89
imp 248 6553
imp 6554 89
imp 6555 89
imp 231 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
spec 1529 1 2105
spec 1528 5 6565
subst 5339 17 193 2105 2105
mp 6564 6566 6567
mp 410 2105 6568
intro 6569
gen 6570
mp 6535 6537 6571
intro 6572
dne 6573
intro 6574
intro 6575
gen 6576
gen 6577
mp 1534 6532 6578
intro 6579
imp 1184 414
all 6581
imp 1529 6582
all 6583
imp 1112 414
all 6585
ind 1529
spec 1114 1 2105
mp 1112 6588 2105
subst 2825 1 51 6589 2827
spec 92 51 2105
subst 414 51 1 6590 6591
intro 6592
gen 6593
mp 6586 6587 6594
imp 1375 89
all 6596
spec 1034 6 2105
spec 2845 5 2848
imp 1263 414
spec 6600 1 2105
mp 1375 6601 2105
mp 414 6599 6602
= 677 967
imp 6604 89
all 6605
imp 6606 89
+ 972 127
= 17 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6607 6613
imp 6614 89
imp 6615 89
imp 960 6616
imp 6617 89
imp 6618 89
imp 248 6619
imp 6620 89
imp 6621 89
imp 231 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 1514 108
imp 1474 6631
imp 2266 108
imp 2226 6633
all 6634
spec 1526 168 2105
spec 6635 1 6636
spec 6632 5 6637
mp 1375 6638 2105
mp 6630 6639 2105
mp 204 6603 6640
mp 410 2105 6641
intro 6642
gen 6643
mp 6597 6598 6644
intro 6645
dne 6646
intro 6647
gen 6648
intro 6649
gen 6650
mp 6584 6595 6651
mp 1530 6580 6652
intro 6653
imp 1899 89
spec 198 17 2105
mp 6655 6656 2105
spec 130 1 2105
= 5815 1
spec 2542 1 2543
subst 6659 5874 17 6509 6660
mp 114 6658 6661
intro 6662
mp 132 2105 6663
intro 6664
gen 6665
mp 1033 2838 6666
intro 6667
dne 6668
mp 117 2105 6669
intro 6670
gen 6671
mp 6203 6657 6672
intro 6673
dne 6674
mp 108 2105 6675
intro 6676
= 1 17
spec 1143 5 2105
subst 5339 17 0 2105 2105
mp 4661 6679 6680
refl 5
law 6682
subst 6678 5 0 6681 6683
subst 204 0 5 6684 2907
mp 108 2105 6685
intro 6686
mp 6655 6677 6687
intro 6688
dne 6689
intro 6690
intro 6691
gen 6692
gen 6693
gen 6694
mp 1527 6654 6695
intro 6696
s 3170
+ 6698 1
= 6699 1486
imp 6700 89
all 6701
imp 6702 89
+ 1491 3170
= 17 6704
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 6703 6709
imp 6710 89
imp 6711 89
imp 1483 6712
imp 6713 89
imp 6714 89
imp 248 6715
imp 6716 89
imp 6717 89
imp 231 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 2266 104
imp 4077 6727
imp 2363 104
imp 4175 6729
all 6730
spec 1310 250 2105
spec 6731 1 6732
spec 6728 18 6733
mp 1514 6734 2105
+ 627 112
s 6736
+ 6737 1
= 6738 2238
imp 6739 89
all 6740
imp 6741 89
+ 2243 6736
= 17 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 6742 6748
imp 6749 89
imp 6750 89
imp 2235 6751
imp 6752 89
imp 6753 89
imp 248 6754
imp 6755 89
imp 6756 89
imp 231 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 3741 6765
imp 1886 6766
= 1387 2335
imp 6768 89
all 6769
imp 6770 89
+ 2340 1385
= 17 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 6771 6777
imp 6778 89
imp 6779 89
imp 2332 6780
imp 6781 89
imp 6782 89
imp 248 6783
imp 6784 89
imp 6785 89
imp 231 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 1836 6794
imp 5007 6795
all 6796
spec 1418 112 2105
spec 6797 17 6798
spec 6767 5 6799
mp 1447 6800 2105
mp 1474 6801 2105
mp 6726 6735 6802
intro 6803
intro 6804
intro 6805
gen 6806
gen 6807
gen 6808
gen 6809
mp 1522 6697 6810
intro 6811
= 963 1486
imp 6813 89
all 6814
imp 6815 89
+ 1491 961
= 17 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 6816 6822
imp 6823 89
imp 6824 89
imp 1483 6825
imp 6826 89
imp 6827 89
imp 248 6828
imp 6829 89
imp 6830 89
imp 231 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 1673 6840
imp 6841 89
imp 6842 89
all 6843
= 963 2238
imp 6845 89
all 6846
imp 6847 89
+ 2243 961
= 17 6849
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 6848 6854
imp 6855 89
imp 6856 89
imp 2235 6857
imp 6858 89
imp 6859 89
imp 248 6860
imp 6861 89
imp 6862 89
imp 231 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 3712 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 1263 6877
spec 1003 17 2105
spec 6878 1 6879
mp 1375 6880 2105
s 5787
+ 6882 1
= 6883 2238
imp 6884 89
all 6885
imp 6886 89
+ 2243 5787
= 17 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6887 6893
imp 6894 89
imp 6895 89
imp 2235 6896
imp 6897 89
imp 6898 89
imp 248 6899
imp 6900 89
imp 6901 89
imp 231 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 1791 104
imp 5007 6911
all 6912
spec 1310 112 2105
spec 6913 1 6914
spec 5457 17 6915
mp 1673 2105 2105
intro 6917
intro 6918
mp 6841 2105 6919
intro 6920
dne 6921
mp 1673 6916 6922
mp 1447 6923 2105
mp 6839 2105 2105
intro 6925
intro 6926
mp 6841 2105 6927
intro 6928
dne 6929
subst 6910 1 17 6924 6930
mp 6726 2105 6931
intro 6932
gen 6933
mp 6844 6881 6934
intro 6935
dne 6936
intro 6937
intro 6938
gen 6939
gen 6940
gen 6941
mp 1419 6812 6942
intro 6943
spec 1382 1 2105
mp 1310 2105 2105
intro 6946
intro 6947
mp 1381 6945 6948
intro 6949
dne 6950
gen 6951
mp 1384 6944 6952
intro 6953
imp 6460 104
imp 6630 6955
all 6956
all 6957
imp 6958 89
imp 1379 6959
imp 6960 89
imp 1382 6961
all 6962
imp 1142 104
imp 4661 6964
all 6965
all 6966
= 677 235
imp 6968 89
all 6969
imp 6970 89
+ 240 127
= 17 6972
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 6971 6977
imp 6978 89
imp 6979 89
imp 338 6980
imp 6981 89
imp 6982 89
imp 248 6983
imp 6984 89
imp 6985 89
imp 231 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 1112 104
imp 6994 6995
all 6996
all 6997
imp 6998 89
imp 6967 6999
imp 7000 89
ind 1382
spec 1143 1 2105
mp 1142 7003 2105
subst 2825 1 0 7004 2827
mp 4661 6679 2105
subst 5450 0 1 7005 7006
intro 7007
intro 7008
gen 7009
gen 7010
mp 6967 2105 7011
spec 1114 5 2105
mp 6994 7013 2105
subst 5450 51 1 6590 7014
intro 7015
intro 7016
gen 7017
gen 7018
mp 6998 7012 7019
intro 7020
mp 7001 7002 7021
mp 1379 2105 2105
intro 7023
intro 7024
mp 1381 2105 7025
intro 7026
dne 7027
mp 1379 2105 7028
= 112 8
imp 7030 89
imp 3741 7031
imp 7032 89
imp 7033 89
imp 4972 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 1836 1265
imp 7042 89
imp 7043 89
imp 5007 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 1514 7052
spec 1278 17 2105
spec 7053 5 7054
mp 6630 7055 2105
= 112 17
= 677 2379
imp 7058 89
all 7059
imp 7060 89
+ 2384 127
= 17 7062
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
imp 7061 7067
imp 7068 89
imp 7069 89
imp 2377 7070
imp 7071 89
imp 7072 89
imp 248 7073
imp 7074 89
imp 7075 89
imp 231 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
= 127 8
imp 7085 89
imp 2970 7086
imp 7087 89
imp 7088 89
imp 7084 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
= 1420 2238
imp 7097 89
all 7098
imp 7099 89
+ 2243 262
= 17 7101
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 7100 7106
imp 7107 89
imp 7108 89
imp 2235 7109
imp 7110 89
imp 7111 89
imp 248 7112
imp 7113 89
imp 7114 89
imp 231 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
= 677 3055
imp 7124 89
all 7125
imp 7126 89
+ 3060 127
= 17 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 7127 7133
imp 7134 89
imp 7135 89
imp 3053 7136
imp 7137 89
imp 7138 89
imp 248 7139
imp 7140 89
imp 7141 89
imp 231 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 3128 1265
imp 7151 89
imp 7152 89
imp 7150 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 2363 7161
spec 1278 127 2105
spec 7162 17 7163
mp 7123 7164 2105
= 127 112
= 262 127
= 627 1
= 1385 1
= 1 262
refl 127
law 7171
subst 7170 127 8 2105 7172
= 5874 18
= 1 127
= 1856 2379
imp 7176 89
all 7177
imp 7178 89
+ 2384 627
= 17 7180
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 7179 7185
imp 7186 89
imp 7187 89
imp 2377 7188
imp 7189 89
imp 7190 89
imp 248 7191
imp 7192 89
imp 7193 89
imp 231 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
= 1837 3055
imp 7203 89
all 7204
imp 7205 89
+ 3060 634
= 17 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 7206 7212
imp 7213 89
imp 7214 89
imp 3053 7215
imp 7216 89
imp 7217 89
imp 248 7218
imp 7219 89
imp 7220 89
imp 231 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
= 127 1
imp 3083 7230
imp 7229 7231
= 677 3226
imp 7233 89
all 7234
imp 7235 89
+ 3231 127
= 17 7237
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 7236 7242
imp 7243 89
imp 7244 89
imp 3224 7245
imp 7246 89
imp 7247 89
imp 248 7248
imp 7249 89
imp 7250 89
imp 231 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 3254 104
imp 7259 7260
all 7261
all 7262
= 677 3271
imp 7264 89
all 7265
imp 7266 89
+ 3276 127
= 17 7268
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 7267 7273
imp 7274 89
imp 7275 89
imp 3269 7276
imp 7277 89
imp 7278 89
imp 248 7279
imp 7280 89
imp 7281 89
imp 231 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 3299 104
imp 7290 7291
all 7292
all 7293
imp 7294 89
imp 7263 7295
mp 7263 2105 2105
intro 7297
intro 7298
mp 7296 2105 7299
intro 7300
dne 7301
spec 7262 112 7302
spec 7232 5 7303
mp 7202 7304 2105
mp 7084 7305 2105
refl 112
law 7307
subst 7175 112 5 7306 7308
= 25 18
= 1420 2418
imp 7311 89
all 7312
imp 7313 89
+ 2423 262
= 17 7315
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 7314 7320
imp 7321 89
imp 7322 89
imp 2416 7323
imp 7324 89
imp 7325 89
imp 248 7326
imp 7327 89
imp 7328 89
imp 231 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
= 1856 3100
imp 7338 89
all 7339
imp 7340 89
+ 3105 627
= 17 7342
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
imp 7341 7347
imp 7348 89
imp 7349 89
imp 3098 7350
imp 7351 89
imp 7352 89
imp 248 7353
imp 7354 89
imp 7355 89
imp 231 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
= 112 1
imp 3128 7365
imp 7364 7366
mp 7294 2105 2105
intro 7368
intro 7369
mp 7296 2105 7370
intro 7371
dne 7372
spec 7293 17 7373
spec 7367 1 7374
mp 7337 7375 2105
mp 2970 7376 2105
subst 6352 17 1 7377 6508
refl 8
law 7379
subst 7310 1 17 7378 7380
subst 7174 5 112 7309 7381
subst 7169 8 127 7173 7382
subst 7168 1891 127 7383 2105
intro 7384
mp 7085 2105 2105
intro 7386
intro 7387
mp 7087 2105 7388
intro 7389
dne 7390
mp 7085 7385 7391
intro 7392
mp 2970 2105 2105
intro 7394
intro 7395
mp 7087 2105 7396
intro 7397
dne 7398
mp 2970 7393 7399
intro 7400
mp 7088 2105 2105
intro 7402
intro 7403
mp 7090 2105 7404
intro 7405
dne 7406
mp 7088 7401 7407
intro 7408
mp 7084 2105 2105
intro 7410
intro 7411
mp 7090 2105 7412
intro 7413
dne 7414
mp 7084 7409 7415
intro 7416
mp 7091 7417 2105
mp 7167 2105 7418
intro 7419
gen 7420
mp 7093 2105 7421
intro 7422
dne 7423
mp 7166 2105 7424
intro 7425
gen 7426
mp 7096 7165 7427
intro 7428
dne 7429
intro 7430
mp 7030 2105 2105
intro 7432
intro 7433
mp 7032 2105 7434
intro 7435
dne 7436
mp 7030 7431 7437
intro 7438
mp 3741 2105 2105
intro 7440
intro 7441
mp 7032 2105 7442
intro 7443
dne 7444
mp 3741 7439 7445
intro 7446
mp 7033 2105 2105
intro 7448
intro 7449
mp 7035 2105 7450
intro 7451
dne 7452
mp 7033 7447 7453
intro 7454
mp 4972 2105 2105
intro 7456
intro 7457
mp 7035 2105 7458
intro 7459
dne 7460
mp 4972 7455 7461
intro 7462
mp 7036 7463 2105
mp 7057 2105 7464
intro 7465
gen 7466
mp 7038 2105 7467
intro 7468
dne 7469
mp 37 2105 7470
intro 7471
gen 7472
mp 7041 7056 7473
intro 7474
dne 7475
intro 7476
intro 7477
gen 7478
gen 7479
mp 6958 7029 7480
intro 7481
intro 7482
gen 7483
mp 6963 7022 7484
mp 1383 6954 7485
intro 7486
imp 7041 89
imp 1836 7086
imp 7489 89
imp 7490 89
imp 5007 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
* 678 17
s 7500
= 7 7501
imp 7502 89
all 7503
imp 7504 89
* 1 7501
+ 7506 5
= 112 7507
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 7505 7512
imp 7513 89
imp 7514 89
all 7515
= 262 388
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 377 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
all 7526
spec 405 5 2105
spec 7527 1 7528
spec 403 112 7529
= 262 8
imp 7531 89
imp 2970 7532
imp 7533 89
imp 7534 89
imp 7084 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
* 1233 112
s 7544
= 7 7545
imp 7546 89
all 7547
imp 7548 89
* 1 7545
+ 7550 5
= 127 7551
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 7549 7556
imp 7557 89
imp 7558 89
all 7559
imp 862 89
all 7561
imp 7562 89
= 627 388
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
imp 377 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
all 7573
spec 405 17 2105
spec 7574 5 7575
spec 7563 676 7576
= 627 8
imp 7578 89
imp 3128 7579
imp 7580 89
imp 7581 89
imp 7150 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
= 262 25
imp 7591 89
imp 2970 7592
imp 7593 89
imp 7594 89
imp 2407 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
spec 7588 5 2105
spec 7598 1 2105
= 262 224
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 222 7607
imp 7608 89
= 262 241
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
imp 239 7614
imp 7615 89
= 805 264
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 261 7621
imp 7622 89
= 805 279
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 277 7628
imp 7629 89
= 805 297
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 295 7635
imp 7636 89
imp 7630 7637
imp 7623 7638
imp 1851 7639
all 7640
all 7641
all 7642
= 262 3690
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 3689 7648
imp 7649 89
imp 7650 89
imp 7643 7651
imp 7652 89
imp 7653 89
imp 7616 7654
imp 7655 89
imp 7656 89
imp 7609 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
spec 5005 112 2105
* 51 112
s 7664
= 216 7665
imp 7666 89
all 7667
imp 7668 89
* 1 7665
+ 7670 0
= 127 7671
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
imp 7669 7676
imp 7677 89
* 232 112
s 7679
= 233 7680
imp 7681 89
all 7682
imp 7683 89
* 1 7680
+ 7685 51
= 127 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 7684 7691
imp 7692 89
* 249 627
s 7694
= 169 7695
imp 7696 89
all 7697
imp 7698 89
* 1 7695
+ 7700 17
= 634 7701
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 7699 7706
imp 7707 89
* 250 627
s 7709
= 7 7710
imp 7711 89
all 7712
imp 7713 89
* 1 7710
+ 7715 5
= 634 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7714 7721
imp 7722 89
* 289 627
s 7724
= 288 7725
imp 7726 89
all 7727
imp 7728 89
* 1 7725
+ 7730 18
= 634 7731
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 7729 7736
imp 7737 89
imp 7723 7738
imp 7708 7739
imp 1188 7740
all 7741
all 7742
all 7743
* 1193 112
s 7745
= 169 7746
imp 7747 89
all 7748
imp 7749 89
* 1 7746
+ 7751 17
= 127 7752
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 7750 7757
imp 7758 89
imp 7759 89
imp 7744 7760
imp 7761 89
imp 7762 89
imp 7693 7763
imp 7764 89
imp 7765 89
imp 7678 7766
imp 7767 89
spec 7660 17 2105
mp 7678 2105 2105
mp 7693 2105 2105
+ 882 1
= 7772 2227
imp 7773 89
all 7774
imp 7775 89
* 676 634
s 7777
= 780 7778
imp 7779 89
all 7780
imp 7781 89
* 1 7778
+ 7783 112
= 805 7784
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 7782 7789
imp 7790 89
* 882 634
s 7792
= 7 7793
imp 7794 89
all 7795
imp 7796 89
* 1 7793
+ 7798 5
= 805 7799
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 7797 7804
imp 7805 89
s 135
+ 7807 1
* 1154 634
s 7809
= 7808 7810
imp 7811 89
all 7812
imp 7813 89
* 1 7810
+ 7815 135
= 805 7816
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 7814 7821
imp 7822 89
imp 7806 7823
imp 7791 7824
imp 7776 7825
+ 964 1
= 7827 2324
imp 7828 89
all 7829
imp 7830 89
* 678 805
s 7832
= 169 7833
imp 7834 89
all 7835
imp 7836 89
* 1 7833
+ 7838 17
= 838 7839
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 7837 7844
imp 7845 89
* 964 805
s 7847
= 7 7848
imp 7849 89
all 7850
imp 7851 89
* 1 7848
+ 7853 5
= 838 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7852 7859
imp 7860 89
* 965 805
s 7862
= 288 7863
imp 7864 89
all 7865
imp 7866 89
* 1 7863
+ 7868 18
= 838 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7867 7874
imp 7875 89
imp 7861 7876
imp 7846 7877
imp 7831 7878
all 7879
* 249 838
s 7881
= 169 7882
imp 7883 89
all 7884
imp 7885 89
* 1 7882
+ 7887 17
= 1847 7888
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
imp 7886 7893
imp 7894 89
* 250 838
s 7896
= 7 7897
imp 7898 89
all 7899
imp 7900 89
* 1 7897
+ 7902 5
= 1847 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7901 7908
imp 7909 89
* 289 838
s 7911
= 288 7912
imp 7913 89
all 7914
imp 7915 89
* 1 7912
+ 7917 18
= 1847 7918
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
imp 7916 7923
imp 7924 89
imp 7910 7925
imp 7895 7926
imp 2451 7927
all 7928
all 7929
spec 7930 17 2105
spec 7880 5 7931
spec 7826 1 7932
= 3344 1475
imp 7934 89
all 7935
imp 7936 89
= 7772 1847
imp 7938 89
all 7939
imp 7940 89
= 3503 5
imp 7942 89
all 7943
imp 7944 89
= 7772 5
imp 7946 89
all 7947
imp 7948 89
imp 7945 7949
imp 7941 7950
= 7827 17
imp 7952 89
all 7953
imp 7954 89
= 7827 5
imp 7956 89
all 7957
imp 7958 89
imp 108 7959
imp 7955 7960
all 7961
spec 125 4253 2105
spec 7962 805 7963
spec 7951 952 7964
mp 1188 7965 2105
= 3129 1475
imp 7967 89
all 7968
imp 7969 89
= 3344 1224
imp 7971 89
all 7972
imp 7973 89
= 3503 2188
imp 7975 89
all 7976
imp 7977 89
imp 3304 7945
imp 7978 7979
= 3558 17
imp 7981 89
all 7982
imp 7983 89
= 3558 5
imp 7985 89
all 7986
imp 7987 89
imp 108 7988
imp 7984 7989
all 7990
spec 125 805 2105
spec 7991 951 7992
spec 7980 952 7993
spec 102 805 2105
mp 7974 7994 7995
= 3129 1224
imp 7997 89
all 7998
imp 7999 89
= 3300 2188
imp 8001 89
all 8002
imp 8003 89
imp 3304 3304
imp 8004 8005
= 3460 17
imp 8007 89
all 8008
imp 8009 89
imp 108 3464
imp 8010 8011
all 8012
spec 125 951 2105
spec 8013 951 8014
spec 8006 952 8015
spec 92 951 2105
mp 8000 8016 8017
spec 102 951 2105
mp 7970 8018 8019
mp 7970 7996 8020
mp 7937 7966 8021
mp 1479 7933 8022
mp 7708 8023 2105
mp 7723 8024 2105
intro 8025
intro 8026
intro 8027
gen 8028
gen 8029
gen 8030
mp 7744 2105 8031
mp 7759 8032 2105
intro 8033
mp 7762 7771 8034
intro 8035
mp 7765 7770 8036
intro 8037
mp 7768 7769 8038
intro 8039
mp 7662 7663 8040
intro 8041
mp 5007 2105 8042
imp 2192 7639
all 8044
all 8045
all 8046
= 169 2198
imp 8048 89
all 8049
imp 8050 89
+ 2203 17
= 262 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 8051 8057
imp 8058 89
imp 8059 89
imp 8047 8060
imp 8061 89
imp 8062 89
imp 7616 8063
imp 8064 89
imp 8065 89
imp 7609 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
spec 1834 112 2105
imp 1228 7740
all 8073
all 8074
all 8075
imp 8076 7559
imp 8077 89
imp 8078 89
imp 7693 8079
imp 8080 89
imp 8081 89
imp 7678 8082
imp 8083 89
spec 8069 17 2105
= 7772 2188
imp 8086 89
all 8087
imp 8088 89
imp 3304 7949
imp 8089 8090
spec 7962 951 7963
spec 8091 952 8092
mp 1228 8093 2105
mp 7970 8094 8019
mp 1479 7933 8095
mp 7708 8096 2105
mp 7723 8097 2105
intro 8098
intro 8099
intro 8100
gen 8101
gen 8102
gen 8103
mp 8076 2105 8104
mp 7558 8105 2105
intro 8106
mp 8078 7771 8107
intro 8108
mp 8081 7770 8109
intro 8110
mp 8084 8085 8111
intro 8112
mp 8071 8072 8113
intro 8114
mp 1836 2105 8115
* 1484 112
s 8117
= 288 8118
imp 8119 89
all 8120
imp 8121 89
* 1 8118
+ 8123 18
= 127 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8122 8129
imp 8130 89
= 1420 8118
imp 8132 89
all 8133
imp 8134 89
+ 8123 262
= 127 8136
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
imp 8135 8141
imp 8142 89
* 2236 127
s 8144
= 1856 8145
imp 8146 89
all 8147
imp 8148 89
* 1 8145
+ 8150 627
= 262 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 8149 8156
imp 8157 89
= 7 8145
imp 8159 89
all 8160
imp 8161 89
+ 8150 5
= 262 8163
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
imp 8162 8168
imp 8169 89
imp 8170 4409
imp 8158 8171
* 2333 262
s 8173
= 169 8174
imp 8175 89
all 8176
imp 8177 89
* 1 8174
+ 8179 17
= 627 8180
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
imp 8178 8185
imp 8186 89
= 7 8174
imp 8188 89
all 8189
imp 8190 89
+ 8179 5
= 627 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8191 8197
imp 8198 89
imp 8199 104
imp 8187 8200
all 8201
= 7 7695
imp 8203 89
all 8204
imp 8205 89
+ 7700 5
= 634 8207
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 8206 8212
imp 8213 89
imp 8214 104
imp 7708 8215
all 8216
all 8217
= 805 732
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 731 8223
imp 8224 89
imp 8225 104
imp 7623 8226
all 8227
all 8228
all 8229
spec 745 112 2105
spec 8230 17 8231
spec 8218 964 8232
spec 8202 127 8233
spec 8172 8 8234
mp 8143 8235 2105
+ 1233 1
= 8237 1233
imp 8238 89
all 8239
imp 8240 89
+ 1145 1
= 8242 1145
imp 8243 89
all 8244
imp 8245 89
* 873 127
s 8247
= 780 8248
imp 8249 89
all 8250
imp 8251 89
* 1 8248
+ 8253 112
= 262 8254
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 8252 8259
imp 8260 89
* 1145 127
s 8262
= 7 8263
imp 8264 89
all 8265
imp 8266 89
* 1 8263
+ 8268 5
= 262 8269
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
imp 8267 8274
imp 8275 89
= 7808 8145
imp 8277 89
all 8278
imp 8279 89
+ 8150 135
= 262 8281
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 8280 8286
imp 8287 89
imp 8276 8288
imp 8261 8289
imp 8246 8290
+ 952 1
= 8292 952
imp 8293 89
all 8294
imp 8295 89
* 951 262
s 8297
= 169 8298
imp 8299 89
all 8300
imp 8301 89
* 1 8298
+ 8303 17
= 627 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8302 8309
imp 8310 89
* 952 262
s 8312
= 7 8313
imp 8314 89
all 8315
imp 8316 89
* 1 8313
+ 8318 5
= 627 8319
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 8317 8324
imp 8325 89
= 288 8174
imp 8327 89
all 8328
imp 8329 89
+ 8179 18
= 627 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8330 8336
imp 8337 89
imp 8326 8338
imp 8311 8339
imp 8296 8340
all 8341
imp 1479 7740
all 8343
all 8344
spec 8345 262 2105
spec 8342 5 8346
spec 8291 1 8347
spec 92 964 2105
mp 8241 8348 8349
mp 7759 8350 2105
mp 7558 8351 2105
mp 8131 8236 8352
mp 7085 8116 8353
intro 8354
mp 7490 8043 8355
intro 8356
mp 7493 7602 8357
intro 8358
mp 7600 7601 8359
intro 8360
mp 7590 2105 8361
intro 8362
gen 8363
mp 7560 7577 8364
intro 8365
dne 8366
mp 7543 2105 8367
intro 8368
gen 8369
mp 7516 7530 8370
intro 8371
dne 8372
intro 8373
mp 1169 2105 2105
intro 8375
intro 8376
mp 1171 2105 8377
intro 8378
dne 8379
mp 1169 8374 8380
intro 8381
mp 1153 2105 2105
intro 8383
intro 8384
mp 1171 2105 8385
intro 8386
dne 8387
mp 1153 8382 8388
intro 8389
mp 1172 2105 2105
intro 8391
intro 8392
mp 1174 2105 8393
intro 8394
dne 8395
mp 1172 8390 8396
intro 8397
mp 248 2105 2105
intro 8399
intro 8400
mp 1174 2105 8401
intro 8402
dne 8403
mp 248 8398 8404
intro 8405
mp 1175 2105 2105
intro 8407
intro 8408
mp 1177 2105 8409
intro 8410
dne 8411
mp 1175 8406 8412
intro 8413
mp 231 2105 2105
intro 8415
intro 8416
mp 1177 2105 8417
intro 8418
dne 8419
mp 231 8414 8420
intro 8421
mp 1178 8422 2105
mp 7499 2105 8423
intro 8424
gen 8425
mp 1180 2105 8426
intro 8427
dne 8428
mp 7488 2105 8429
intro 8430
gen 8431
mp 1183 2105 8432
intro 8433
dne 8434
intro 8435
gen 8436
gen 8437
mp 1279 7487 8438
intro 8439
* 51 17
s 8441
= 677 8442
imp 8443 89
all 8444
imp 8445 89
* 1 8442
+ 8447 127
= 112 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 8446 8453
imp 8454 89
= 7 8442
imp 8456 89
all 8457
imp 8458 89
+ 8447 5
= 112 8460
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 8459 8465
imp 8466 89
imp 8467 7365
imp 8455 8468
= 169 7665
imp 8470 89
all 8471
imp 8472 89
+ 7670 17
= 127 8474
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
imp 8473 8479
imp 8480 89
= 7 7665
imp 8482 89
all 8483
imp 8484 89
+ 7670 5
= 127 8486
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 8485 8491
imp 8492 89
imp 8493 104
imp 8481 8494
all 8495
= 627 264
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 261 8501
imp 8502 89
= 627 732
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 731 8508
imp 8509 89
imp 8510 104
imp 8503 8511
all 8512
all 8513
all 8514
spec 745 5 2105
spec 8515 1 8516
spec 743 0 8517
spec 8496 17 8518
spec 8469 0 8519
mp 1127 8520 2105
mp 231 8521 2105
intro 8522
mp 1127 2105 2105
intro 8524
intro 8525
mp 1129 2105 8526
intro 8527
dne 8528
mp 1127 8523 8529
intro 8530
mp 310 2105 2105
intro 8532
intro 8533
mp 1129 2105 8534
intro 8535
dne 8536
mp 310 8531 8537
intro 8538
mp 1130 2105 2105
intro 8540
intro 8541
mp 1132 2105 8542
intro 8543
dne 8544
mp 1130 8539 8545
intro 8546
mp 1132 2105 8401
intro 8548
dne 8549
mp 248 8547 8550
intro 8551
mp 1133 2105 2105
intro 8553
intro 8554
mp 1135 2105 8555
intro 8556
dne 8557
mp 1133 8552 8558
intro 8559
mp 1135 2105 8417
intro 8561
dne 8562
mp 231 8560 8563
intro 8564
mp 1136 8565 2105
mp 1899 2105 8566
intro 8567
gen 8568
mp 1138 2105 8569
intro 8570
dne 8571
mp 1980 2105 8572
intro 8573
gen 8574
mp 1141 2105 8575
intro 8576
dne 8577
intro 8578
gen 8579
mp 1144 8440 8580
intro 8581
= 5 51
= 17 51
* 232 17
s 8585
= 677 8586
imp 8587 89
all 8588
imp 8589 89
* 1 8586
+ 8591 127
= 112 8592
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
= 112 8604
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 8603 8609
imp 8610 89
imp 8611 7365
imp 8599 8612
= 169 7680
imp 8614 89
all 8615
imp 8616 89
+ 7685 17
= 127 8618
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 8617 8623
imp 8624 89
= 7 7680
imp 8626 89
all 8627
imp 8628 89
+ 7685 5
= 127 8630
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
imp 8629 8635
imp 8636 89
imp 8637 104
imp 8625 8638
all 8639
spec 743 51 8517
spec 8640 17 8641
spec 8613 51 8642
mp 1097 8643 2105
mp 248 8644 2105
intro 8645
mp 1097 2105 2105
intro 8647
intro 8648
mp 1099 2105 8649
intro 8650
dne 8651
mp 1097 8646 8652
intro 8653
mp 338 2105 2105
intro 8655
intro 8656
mp 1099 2105 8657
intro 8658
dne 8659
mp 338 8654 8660
intro 8661
mp 1100 2105 2105
intro 8663
intro 8664
mp 1102 2105 8665
intro 8666
dne 8667
mp 1100 8662 8668
intro 8669
mp 1102 2105 8401
intro 8671
dne 8672
mp 248 8670 8673
intro 8674
mp 1103 2105 2105
intro 8676
intro 8677
mp 1105 2105 8678
intro 8679
dne 8680
mp 1103 8675 8681
intro 8682
mp 1105 2105 8417
intro 8684
dne 8685
mp 231 8683 8686
intro 8687
mp 1106 8688 2105
mp 8584 2105 8689
intro 8690
gen 8691
mp 1108 2105 8692
intro 8693
dne 8694
mp 8583 2105 8695
intro 8696
gen 8697
mp 1111 2105 8698
intro 8699
dne 8700
intro 8701
gen 8702
mp 1115 8582 8703
intro 8704
+ 676 17
+ 8706 1
= 8707 135
imp 8708 89
all 8709
imp 8710 89
= 1075 8706
imp 8712 89
all 8713
imp 8714 89
+ 5783 1
+ 678 112
= 8716 8717
imp 8718 89
all 8719
imp 8720 89
+ 8717 1
= 8722 5
imp 8723 89
all 8724
imp 8725 89
= 8716 5
imp 8727 89
all 8728
imp 8729 89
imp 8726 8730
imp 8721 8731
+ 1599 1
= 8733 17
imp 8734 89
all 8735
imp 8736 89
= 8733 5
imp 8738 89
all 8739
imp 8740 89
imp 108 8741
imp 8737 8742
all 8743
+ 249 5
spec 125 7807 2105
spec 8744 8745 8746
spec 8732 25 8747
= 7807 8745
= 1074 1
imp 8750 8730
spec 110 7807 2105
spec 8751 8745 8752
= 1 8706
s 128
= 677 8755
spec 11 112 2105
spec 8756 5 8757
refl 8745
law 8759
subst 8754 8745 7807 8758 8760
mp 8749 8753 8761
mp 8715 8748 8762
= 8722 5815
imp 8764 89
all 8765
imp 8766 89
imp 121 8767
imp 5076 8768
+ 1193 17
+ 8770 1
= 8771 590
imp 8772 89
all 8773
imp 8774 89
imp 108 8775
imp 5083 8776
all 8777
+ 873 17
+ 8779 1
= 8780 135
imp 8781 89
all 8782
imp 8783 89
imp 108 8784
imp 5091 8785
all 8786
all 8787
spec 144 249 2105
spec 8788 17 8789
spec 8778 5 8790
spec 8769 1 8791
mp 1073 8792 2105
mp 108 8793 2105
mp 8711 8763 8794
intro 8795
intro 8796
gen 8797
gen 8798
gen 8799
gen 8800
mp 1085 8705 8801
intro 8802
mp 1060 5963 2879
intro 8804
dne 8805
spec 1040 1 8806
mp 1031 8807 2105
intro 8808
intro 8809
gen 8810
gen 8811
gen 8812
mp 1069 8803 8813
intro 8814
imp 1034 1007
all 8816
imp 1142 89
all 8818
imp 8819 89
ind 1034
spec 8818 0 2105
mp 325 8822 2105
intro 8823
mp 8820 8821 8824
spec 1007 1 2105
intro 8826
gen 8827
mp 8817 8825 8828
mp 1035 8815 8829
intro 8830
imp 1184 89
all 8832
imp 8833 89
imp 1007 8834
all 8835
imp 1112 89
all 8837
imp 8838 89
ind 1007
spec 8837 51 2105
mp 353 8841 2105
intro 8842
mp 8839 8840 8843
imp 6460 89
all 8845
imp 8846 89
imp 6844 89
imp 1375 8848
spec 1003 5 2105
spec 8849 1 8850
mp 912 8851 2105
imp 1514 89
all 8853
imp 8854 89
spec 8853 13 2105
mp 995 2105 2105
intro 8857
intro 8858
mp 997 2105 8859
intro 8860
dne 8861
mp 995 8856 8862
intro 8863
mp 8855 2105 8864
intro 8865
gen 8866
mp 1000 8852 8867
intro 8868
dne 8869
mp 8847 2105 8870
intro 8871
gen 8872
mp 1006 2105 8873
intro 8874
dne 8875
intro 8876
gen 8877
mp 8836 8844 8878
mp 1008 8831 8879
intro 8880
= 6883 1486
imp 8882 89
all 8883
imp 8884 89
+ 1491 5787
= 17 8886
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
imp 8885 8891
imp 8892 89
imp 8893 89
imp 1483 8894
imp 8895 89
imp 8896 89
imp 248 8897
imp 8898 89
imp 8899 89
imp 231 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 1673 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
+ 112 627
s 8915
+ 8916 1
= 8917 2238
imp 8918 89
all 8919
imp 8920 89
+ 2243 8915
= 17 8922
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
imp 8921 8927
imp 8928 89
imp 8929 89
imp 2235 8930
imp 8931 89
imp 8932 89
imp 248 8933
imp 8934 89
imp 8935 89
imp 231 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 3712 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
s 3842
+ 8951 1
= 8952 2335
imp 8953 89
all 8954
imp 8955 89
+ 2340 3842
= 17 8957
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
imp 8956 8962
imp 8963 89
imp 8964 89
imp 2332 8965
imp 8966 89
imp 8967 89
imp 248 8968
imp 8969 89
imp 8970 89
imp 231 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
imp 1791 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
spec 8983 1 2105
= 127 224
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 222 8991
imp 8992 89
= 127 241
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
imp 239 8998
imp 8999 89
= 634 264
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
imp 261 9005
imp 9006 89
= 634 279
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 277 9012
imp 9013 89
= 634 297
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
imp 295 9019
imp 9020 89
imp 9014 9021
imp 9007 9022
imp 1188 9023
all 9024
all 9025
all 9026
= 169 1195
imp 9028 89
all 9029
imp 9030 89
+ 1200 17
= 127 9032
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
imp 9031 9037
imp 9038 89
imp 9039 89
imp 9027 9040
imp 9041 89
imp 9042 89
imp 9000 9043
imp 9044 89
imp 9045 89
imp 8993 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
spec 3710 17 2105
= 216 8442
imp 9053 89
all 9054
imp 9055 89
+ 8447 0
= 112 9057
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
imp 9056 9062
imp 9063 89
= 233 8586
imp 9065 89
all 9066
imp 9067 89
+ 8591 51
= 112 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 9068 9074
imp 9075 89
= 169 514
imp 9077 89
all 9078
imp 9079 89
* 1 514
+ 9081 17
= 627 9082
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
imp 9080 9087
imp 9088 89
* 250 262
s 9090
= 7 9091
imp 9092 89
all 9093
imp 9094 89
* 1 9091
+ 9096 5
= 627 9097
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
imp 9095 9102
imp 9103 89
* 289 262
s 9105
= 288 9106
imp 9107 89
all 9108
imp 9109 89
* 1 9106
+ 9111 18
= 627 9112
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
imp 9110 9117
imp 9118 89
imp 9104 9119
imp 9089 9120
imp 916 9121
all 9122
all 9123
all 9124
imp 9125 7515
imp 9126 89
imp 9127 89
imp 9076 9128
imp 9129 89
imp 9130 89
imp 9064 9131
imp 9132 89
spec 9049 5 2105
mp 9064 2105 2105
mp 9076 2105 2105
= 7772 1224
imp 9137 89
all 9138
imp 9139 89
* 676 627
s 9141
= 780 9142
imp 9143 89
all 9144
imp 9145 89
* 1 9142
+ 9147 112
= 634 9148
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
imp 9146 9153
imp 9154 89
* 882 627
s 9156
= 7 9157
imp 9158 89
all 9159
imp 9160 89
* 1 9157
+ 9162 5
= 634 9163
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
imp 9161 9168
imp 9169 89
* 1154 627
s 9171
= 7808 9172
imp 9173 89
all 9174
imp 9175 89
* 1 9172
+ 9177 135
= 634 9178
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
imp 9176 9183
imp 9184 89
imp 9170 9185
imp 9155 9186
imp 9140 9187
= 7827 2188
imp 9189 89
all 9190
imp 9191 89
* 678 634
s 9193
= 169 9194
imp 9195 89
all 9196
imp 9197 89
* 1 9194
+ 9199 17
= 805 9200
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 9198 9205
imp 9206 89
* 964 634
s 9208
= 7 9209
imp 9210 89
all 9211
imp 9212 89
* 1 9209
+ 9214 5
= 805 9215
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
imp 9213 9220
imp 9221 89
* 965 634
s 9223
= 288 9224
imp 9225 89
all 9226
imp 9227 89
* 1 9224
+ 9229 18
= 805 9230
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
imp 9228 9235
imp 9236 89
imp 9222 9237
imp 9207 9238
imp 9192 9239
all 9240
* 249 805
s 9242
= 169 9243
imp 9244 89
all 9245
imp 9246 89
* 1 9243
+ 9248 17
= 838 9249
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
imp 9247 9254
imp 9255 89
* 250 805
s 9257
= 7 9258
imp 9259 89
all 9260
imp 9261 89
* 1 9258
+ 9263 5
= 838 9264
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
imp 9262 9269
imp 9270 89
* 289 805
s 9272
= 288 9273
imp 9274 89
all 9275
imp 9276 89
* 1 9273
+ 9278 18
= 838 9279
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 9277 9284
imp 9285 89
imp 9271 9286
imp 9256 9287
imp 1802 9288
all 9289
all 9290
spec 9291 17 2105
spec 9241 5 9292
spec 9188 1 9293
= 3173 951
imp 9295 89
all 9296
imp 9297 89
= 7772 838
imp 9299 89
all 9300
imp 9301 89
= 3344 5
imp 9303 89
all 9304
imp 9305 89
imp 9306 7949
imp 9302 9307
spec 7962 634 7963
spec 9308 873 9309
mp 916 9310 2105
spec 102 634 2105
mp 9298 9311 9312
mp 1314 9294 9313
mp 9089 9314 2105
mp 9104 9315 2105
intro 9316
intro 9317
intro 9318
gen 9319
gen 9320
gen 9321
mp 9125 2105 9322
mp 7514 9323 2105
intro 9324
mp 9127 9136 9325
intro 9326
mp 9130 9135 9327
intro 9328
mp 9133 9134 9329
intro 9330
mp 9051 9052 9331
intro 9332
mp 3712 2105 9333
= 169 1475
imp 9335 89
all 9336
imp 9337 89
imp 643 395
imp 9338 9339
all 9340
all 9341
imp 9342 89
imp 8929 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
= 169 2227
imp 9351 89
all 9352
imp 9353 89
imp 9354 815
all 9355
all 9356
imp 9357 89
imp 2348 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 847 395
imp 798 9367
all 9368
all 9369
imp 9370 89
imp 794 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
all 9379
= 1847 807
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 804 9385
imp 9386 89
imp 9387 395
imp 798 9388
all 9389
all 9390
imp 9391 89
imp 794 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
all 9400
all 9401
spec 830 17 2105
spec 9402 5 9403
spec 9380 882 9404
spec 9366 5874 9405
+ 127 634
s 9407
+ 9408 1
= 9409 2335
imp 9410 89
all 9411
imp 9412 89
+ 2340 9407
= 17 9414
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
imp 9413 9419
imp 9420 89
imp 9421 89
imp 2332 9422
imp 9423 89
imp 9424 89
imp 248 9425
imp 9426 89
imp 9427 89
imp 231 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
+ 262 805
s 9437
+ 9438 1
= 9439 2458
imp 9440 89
all 9441
imp 9442 89
+ 2463 9437
= 17 9444
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
imp 9443 9449
imp 9450 89
imp 9451 89
imp 2455 9452
imp 9453 89
imp 9454 89
imp 248 9455
imp 9456 89
imp 9457 89
imp 231 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
= 112 224
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 222 9471
imp 9472 89
= 112 241
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
imp 239 9478
imp 9479 89
= 627 279
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
imp 277 9485
imp 9486 89
= 627 297
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 295 9492
imp 9493 89
imp 9487 9494
imp 8503 9495
imp 2328 9496
all 9497
all 9498
all 9499
= 112 9414
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
imp 9413 9505
imp 9506 89
imp 9507 89
imp 9500 9508
imp 9509 89
imp 9510 89
imp 9480 9511
imp 9512 89
imp 9513 89
imp 9473 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
spec 9464 5 2105
spec 9517 1 2105
* 51 127
s 9522
= 216 9523
imp 9524 89
all 9525
imp 9526 89
* 1 9523
+ 9528 0
= 262 9529
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 9527 9534
imp 9535 89
= 216 1145
imp 9537 89
all 9538
imp 9539 89
= 216 952
imp 9541 89
all 9542
imp 9543 89
* 51 262
s 9545
= 7 9546
imp 9547 89
all 9548
imp 9549 89
* 1 9546
+ 9551 5
= 627 9552
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 9550 9557
imp 9558 89
imp 9559 8467
imp 9544 9560
spec 9341 0 2105
spec 9561 0 9562
spec 329 1193 2105
mp 9540 9563 9564
mp 9536 9565 2105
mp 231 2105 9566
* 232 127
s 9568
= 233 9569
imp 9570 89
all 9571
imp 9572 89
* 1 9569
+ 9574 51
= 262 9575
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 9573 9580
imp 9581 89
= 233 1145
imp 9583 89
all 9584
imp 9585 89
= 233 952
imp 9587 89
all 9588
imp 9589 89
* 232 262
s 9591
= 7 9592
imp 9593 89
all 9594
imp 9595 89
* 1 9592
+ 9597 5
= 627 9598
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 9596 9603
imp 9604 89
imp 9605 8611
imp 9590 9606
spec 9341 51 2105
spec 9607 51 9608
= 216 873
imp 9610 89
all 9611
imp 9612 89
imp 414 6335
spec 175 51 2105
spec 9614 1193 9615
spec 329 627 2105
mp 9613 9616 9617
mp 9586 9609 9618
mp 9582 9619 2105
mp 248 2105 9620
= 17 838
imp 9622 89
* 289 634
s 9624
= 288 9625
imp 9626 89
all 9627
imp 9628 89
* 1 9625
+ 9630 18
= 805 9631
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
imp 9629 9636
imp 9637 89
+ 289 1
= 9639 2227
imp 9640 89
all 9641
imp 9642 89
+ 1154 1
= 9644 2324
imp 9645 89
all 9646
imp 9647 89
* 1154 805
s 9649
= 7 9650
imp 9651 89
all 9652
imp 9653 89
* 1 9650
+ 9655 5
= 838 9656
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
imp 9654 9661
imp 9662 89
* 1154 262
s 9664
= 7 9665
imp 9666 89
all 9667
imp 9668 89
* 1 9665
+ 9670 5
= 627 9671
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
imp 9669 9676
imp 9677 89
imp 9663 9678
imp 9648 9679
= 169 2447
imp 9681 89
all 9682
imp 9683 89
* 168 838
s 9685
= 7 9686
imp 9687 89
all 9688
imp 9689 89
* 1 9686
+ 9691 5
= 1847 9692
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
imp 9690 9697
imp 9698 89
imp 9699 643
imp 9684 9700
all 9701
spec 9702 4253 2105
spec 9680 8 9703
= 9644 6
imp 9705 89
all 9706
imp 9707 89
imp 7949 9708
spec 175 4253 2105
spec 9709 1224 9710
mp 2192 9711 2105
mp 9643 9704 9712
* 250 634
s 9714
= 7 9715
imp 9716 89
all 9717
imp 9718 89
* 1 9715
+ 9720 5
= 805 9721
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
imp 9719 9726
imp 9727 89
* 249 634
s 9729
= 169 9730
imp 9731 89
all 9732
imp 9733 89
* 1 9730
+ 9735 17
= 805 9736
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
imp 9734 9741
imp 9742 89
= 7772 1798
imp 9744 89
all 9745
imp 9746 89
* 676 805
s 9748
= 780 9749
imp 9750 89
all 9751
imp 9752 89
* 1 9749
+ 9754 112
= 838 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
imp 9753 9760
imp 9761 89
* 882 805
s 9763
= 7 9764
imp 9765 89
all 9766
imp 9767 89
* 1 9764
+ 9769 5
= 838 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 9768 9775
imp 9776 89
= 7808 9650
imp 9778 89
all 9779
imp 9780 89
+ 9655 135
= 838 9782
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
imp 9781 9787
imp 9788 89
imp 9777 9789
imp 9762 9790
imp 9747 9791
= 7827 2408
imp 9793 89
all 9794
imp 9795 89
* 678 838
s 9797
= 169 9798
imp 9799 89
all 9800
imp 9801 89
* 1 9798
+ 9803 17
= 1847 9804
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
imp 9802 9809
imp 9810 89
* 964 838
s 9812
= 7 9813
imp 9814 89
all 9815
imp 9816 89
* 1 9813
+ 9818 5
= 1847 9819
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
imp 9817 9824
imp 9825 89
* 965 838
s 9827
= 288 9828
imp 9829 89
all 9830
imp 9831 89
* 1 9828
+ 9833 18
= 1847 9834
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 9832 9839
imp 9840 89
imp 9826 9841
imp 9811 9842
imp 9796 9843
all 9844
* 249 1847
s 9846
= 169 9847
imp 9848 89
all 9849
imp 9850 89
* 1 9847
+ 9852 17
= 1753 9853
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
imp 9851 9858
imp 9859 89
* 250 1847
s 9861
= 7 9862
imp 9863 89
all 9864
imp 9865 89
* 1 9862
+ 9867 5
= 1753 9868
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
imp 9866 9873
imp 9874 89
* 289 1847
s 9876
= 288 9877
imp 9878 89
all 9879
imp 9880 89
* 1 9877
+ 9882 18
= 1753 9883
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
imp 9881 9888
imp 9889 89
imp 9875 9890
imp 9860 9891
imp 3094 9892
all 9893
all 9894
spec 9895 17 2105
spec 9845 5 9896
spec 9792 1 9897
mp 2192 9898 2105
= 780 2227
imp 9900 89
all 9901
imp 9902 89
all 9702
s 3090
= 169 9905
imp 9906 89
all 9907
imp 9908 89
* 168 1847
s 9910
= 7 9911
imp 9912 89
all 9913
imp 9914 89
* 1 9911
+ 9916 5
= 1753 9917
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
imp 9915 9922
imp 9923 89
imp 9924 814
imp 9909 9925
all 9926
all 9927
= 677 2324
imp 9929 89
all 9930
imp 9931 89
* 676 262
s 9933
= 7 9934
imp 9935 89
all 9936
imp 9937 89
* 1 9934
+ 9939 5
= 627 9940
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9938 9945
imp 9946 89
= 7 9749
imp 9948 89
all 9949
imp 9950 89
+ 9754 5
= 838 9952
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 9951 9957
imp 9958 89
imp 9947 9959
imp 9932 9960
imp 9928 9961
s 3261
= 169 9963
imp 9964 89
all 9965
imp 9966 89
* 168 1753
s 9968
= 7 9969
imp 9970 89
all 9971
imp 9972 89
* 1 9969
+ 9974 5
= 2369 9975
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
imp 9973 9980
imp 9981 89
imp 9982 847
imp 9967 9983
all 9984
all 9985
imp 643 9699
imp 9684 9987
imp 9986 9988
all 9989
* 168 2369
s 9991
= 7 9992
imp 9993 89
all 9994
imp 9995 89
* 1 9992
+ 9997 5
= 3045 9998
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
imp 9996 10003
imp 10004 89
imp 10005 9699
imp 626 10006
all 10007
all 10008
imp 814 9924
imp 855 10010
imp 10009 10011
all 10012
all 10013
* 168 3045
s 10015
= 7 10016
imp 10017 89
all 10018
imp 10019 89
* 1 10016
+ 10021 5
= 3216 10022
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
imp 10020 10027
imp 10028 89
= 1753 636
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
imp 633 10034
imp 10035 89
imp 10029 10036
imp 626 10037
all 10038
all 10039
= 838 758
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
imp 756 10045
imp 10046 89
imp 10047 9982
imp 855 10048
imp 10040 10049
all 10050
all 10051
all 10052
* 168 3216
s 10054
= 7 10055
imp 10056 89
all 10057
imp 10058 89
* 1 10055
+ 10060 5
= 3376 10061
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 10059 10066
imp 10067 89
imp 10068 643
imp 626 10069
all 10070
all 10071
imp 862 10005
imp 855 10073
imp 10072 10074
all 10075
all 10076
all 10077
all 10078
v n16
= 10080 840
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
imp 837 10085
imp 10086 89
imp 10087 643
imp 626 10088
all 10089
all 10090
= 3216 636
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
imp 633 10096
imp 10097 89
imp 862 10098
imp 855 10099
imp 10091 10100
all 10101
all 10102
all 10103
all 10104
all 10105
spec 871 634 2105
spec 10106 627 10107
spec 10079 127 10108
spec 10053 112 10109
spec 10014 1475 10110
spec 9990 17 10111
spec 9962 5 10112
mp 9904 10113 2105
= 780 250
imp 10115 89
all 10116
imp 10117 89
= 677 882
imp 10119 89
all 10120
imp 10121 89
imp 7949 1734
imp 10122 10123
spec 4826 4253 4827
spec 10124 1475 10125
spec 102 168 2105
mp 10118 10126 10127
mp 2231 10128 2105
mp 9903 10114 10129
mp 271 10130 2105
mp 9743 9899 10131
= 7772 2324
imp 10133 89
all 10134
imp 10135 89
* 882 262
s 10137
= 7 10138
imp 10139 89
all 10140
imp 10141 89
* 1 10138
+ 10143 5
= 627 10144
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
imp 10142 10149
imp 10150 89
imp 10151 9777
imp 10136 10152
imp 9928 10153
spec 9990 168 10111
spec 10154 1 10155
mp 9904 10156 2105
mp 2231 10157 2105
mp 286 10158 2105
mp 9728 10132 10159
mp 9638 9713 10160
intro 10161
= 780 1847
imp 10163 89
all 10164
imp 10165 89
= 7772 6
imp 10167 89
all 10168
imp 10169 89
imp 1734 10170
spec 175 168 2105
spec 10171 838 10172
= 113 1847
imp 10174 89
all 10175
imp 10176 89
imp 7365 89
imp 10178 1734
imp 750 10179
spec 210 17 2105
spec 10180 838 10181
= 780 2188
imp 10183 89
all 10184
imp 10185 89
= 677 6
imp 10187 89
all 10188
imp 10189 89
imp 10190 750
spec 437 17 2105
spec 10191 838 10192
imp 10170 1734
spec 437 168 2105
spec 10194 1224 10195
mp 2231 10196 2105
mp 10186 10193 10197
mp 10177 10182 10198
mp 9623 10199 2105
mp 10166 10173 10200
mp 2192 10162 10201
mp 304 2105 10202
intro 10203
s 1891
+ 10205 1
s 4413
* 10207 262
s 10208
= 10206 10209
imp 10210 89
all 10211
imp 10212 89
* 1 10209
+ 10214 1891
= 627 10215
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
imp 10213 10220
imp 10221 89
subst 6352 17 838 2105 6508
+ 5 17
s 10224
+ 10225 1
* 4176 262
s 10227
= 10226 10228
imp 10229 89
all 10230
imp 10231 89
* 1 10228
+ 10233 10224
= 627 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 10232 10239
imp 10240 89
* 2188 127
s 10242
= 169 10243
imp 10244 89
all 10245
imp 10246 89
* 1 10243
+ 10248 17
= 262 10249
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 10247 10254
imp 10255 89
= 1856 10243
imp 10257 89
all 10258
imp 10259 89
+ 10248 627
= 262 10261
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
imp 10260 10266
imp 10267 89
* 1798 262
s 10269
= 1837 10270
imp 10271 89
all 10272
imp 10273 89
* 1 10270
+ 10275 634
= 627 10276
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
imp 10274 10281
imp 10282 89
= 7 10270
imp 10284 89
all 10285
imp 10286 89
+ 10275 5
= 627 10288
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 10287 10293
imp 10294 89
imp 10295 7168
imp 10283 10296
* 2408 627
s 10298
= 169 10299
imp 10300 89
all 10301
imp 10302 89
* 1 10299
+ 10304 17
= 634 10305
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 10303 10310
imp 10311 89
= 7 10299
imp 10313 89
all 10314
imp 10315 89
+ 10304 5
= 634 10317
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
imp 10316 10322
imp 10323 89
imp 10324 104
imp 10312 10325
all 10326
= 7 9730
imp 10328 89
all 10329
imp 10330 89
+ 9735 5
= 805 10332
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
imp 10331 10337
imp 10338 89
imp 10339 104
imp 9743 10340
all 10341
all 10342
= 838 264
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
imp 261 10348
imp 10349 89
= 838 732
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
imp 731 10355
imp 10356 89
imp 10357 104
imp 10350 10358
all 10359
all 10360
all 10361
spec 745 127 2105
spec 10362 112 10363
spec 10343 838 10364
spec 10327 262 10365
spec 10297 5 10366
* 2188 634
s 10368
= 1856 10369
imp 10370 89
all 10371
imp 10372 89
* 1 10369
+ 10374 627
= 805 10375
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
imp 10373 10380
imp 10381 89
= 3300 2227
imp 10383 89
all 10384
imp 10385 89
= 3460 2324
imp 10387 89
all 10388
imp 10389 89
* 1798 805
s 10391
= 7 10392
imp 10393 89
all 10394
imp 10395 89
* 1 10392
+ 10397 5
= 838 10398
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
imp 10396 10403
imp 10404 89
imp 10405 10295
imp 10390 10406
spec 9702 838 2105
spec 10407 262 10408
= 3460 1798
imp 10410 89
all 10411
imp 10412 89
imp 3464 3464
imp 10413 10414
= 3542 17
imp 10416 89
all 10417
imp 10418 89
imp 108 3546
imp 10419 10420
all 10421
spec 125 1224 2105
spec 10422 1224 10423
spec 10415 1475 10424
spec 92 1224 2105
mp 8004 10425 10426
spec 102 1224 2105
mp 10386 10427 10428
mp 10386 10409 10429
mp 10382 10430 2105
mp 10268 10367 10431
* 6 262
s 10433
= 780 10434
imp 10435 89
all 10436
imp 10437 89
* 1 10434
+ 10439 112
= 627 10440
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
imp 10438 10445
imp 10446 89
subst 10447 17 838 2105 2105
mp 10256 10432 10448
s 4327
+ 10450 1
= 10451 10228
imp 10452 89
all 10453
imp 10454 89
+ 10233 4327
= 627 10456
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
imp 10455 10461
imp 10462 89
* 2227 127
s 10464
= 7 10465
imp 10466 89
all 10467
imp 10468 89
* 1 10465
+ 10470 5
= 262 10471
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
imp 10469 10476
imp 10477 89
= 3129 10465
imp 10479 89
all 10480
imp 10481 89
+ 10470 838
= 262 10483
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
imp 10482 10488
imp 10489 89
* 2324 262
s 10491
= 3300 10492
imp 10493 89
all 10494
imp 10495 89
* 1 10492
+ 10497 1847
= 627 10498
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
imp 10496 10503
imp 10504 89
= 7 10492
imp 10506 89
all 10507
imp 10508 89
+ 10497 5
= 627 10510
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
imp 10509 10515
imp 10516 89
= 838 1
imp 10517 10518
imp 10505 10519
* 2447 627
s 10521
= 169 10522
imp 10523 89
all 10524
imp 10525 89
* 1 10522
+ 10527 17
= 634 10528
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 10526 10533
imp 10534 89
= 7 10522
imp 10536 89
all 10537
imp 10538 89
+ 10527 5
= 634 10540
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
imp 10539 10545
imp 10546 89
imp 10547 104
imp 10535 10548
all 10549
spec 10343 1224 10364
spec 10550 805 10551
spec 10520 1 10552
* 2227 634
s 10554
= 3129 10555
imp 10556 89
all 10557
imp 10558 89
* 1 10555
+ 10560 838
= 805 10561
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
imp 10559 10566
imp 10567 89
+ 2227 1
= 10569 2227
imp 10570 89
all 10571
imp 10572 89
+ 2324 1
= 10574 2324
imp 10575 89
all 10576
imp 10577 89
* 2324 805
s 10579
= 7 10580
imp 10581 89
all 10582
imp 10583 89
* 1 10580
+ 10585 5
= 838 10586
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
imp 10584 10591
imp 10592 89
imp 10593 10517
imp 10578 10594
spec 9702 1224 2105
spec 10595 805 10596
spec 92 1475 2105
mp 10573 10597 10598
mp 10568 10599 2105
mp 10490 10553 10600
* 4413 262
s 10602
= 169 10603
imp 10604 89
all 10605
imp 10606 89
* 1 10603
+ 10608 17
= 627 10609
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
imp 10607 10614
imp 10615 89
subst 10616 17 838 2105 2105
mp 10478 10601 10617
subst 10463 805 1 10618 2105
subst 10241 262 5 10449 10619
subst 10222 838 17 10223 10620
mp 304 2105 10621
intro 10622
mp 9623 10204 10623
intro 10624
dne 10625
intro 10626
intro 10627
intro 10628
gen 10629
gen 10630
gen 10631
mp 2235 2105 10632
mp 8929 10633 2105
intro 10634
mp 8932 9621 10635
intro 10636
mp 8935 9567 10637
intro 10638
mp 8938 9521 10639
intro 10640
mp 9519 9520 10641
intro 10642
intro 10643
mp 9342 2105 2105
intro 10645
intro 10646
mp 9344 2105 10647
intro 10648
dne 10649
mp 9342 10644 10650
intro 10651
mp 8929 2105 2105
intro 10653
intro 10654
mp 9344 2105 10655
intro 10656
dne 10657
mp 8929 10652 10658
intro 10659
mp 9345 10660 2105
mp 9466 2105 10661
intro 10662
gen 10663
mp 9347 2105 10664
intro 10665
dne 10666
mp 9436 2105 10667
intro 10668
gen 10669
mp 9350 9406 10670
intro 10671
dne 10672
mp 8944 9334 10673
intro 10674
mp 8947 8986 10675
intro 10676
mp 8985 2105 10677
intro 10678
gen 10679
mp 7516 7530 10680
intro 10681
dne 10682
intro 10683
mp 897 2105 2105
intro 10685
intro 10686
mp 899 2105 10687
intro 10688
dne 10689
mp 897 10684 10690
intro 10691
mp 881 2105 2105
intro 10693
intro 10694
mp 899 2105 10695
intro 10696
dne 10697
mp 881 10692 10698
intro 10699
mp 900 2105 2105
intro 10701
intro 10702
mp 902 2105 10703
intro 10704
dne 10705
mp 900 10700 10706
intro 10707
mp 902 2105 8401
intro 10709
dne 10710
mp 248 10708 10711
intro 10712
mp 903 2105 2105
intro 10714
intro 10715
mp 905 2105 10716
intro 10717
dne 10718
mp 903 10713 10719
intro 10720
mp 905 2105 8417
intro 10722
dne 10723
mp 231 10721 10724
intro 10725
mp 906 10726 2105
mp 8950 2105 10727
intro 10728
gen 10729
mp 908 2105 10730
intro 10731
dne 10732
mp 8914 2105 10733
intro 10734
gen 10735
mp 911 2105 10736
intro 10737
dne 10738
intro 10739
gen 10740
gen 10741
mp 1004 8881 10742
intro 10743
imp 10339 89
all 10745
imp 847 89
all 10747
imp 10748 89
= 1847 388
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
imp 377 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
all 10759
spec 405 627 2105
spec 10760 262 10761
spec 10749 5 10762
= 7 514
imp 10764 89
all 10765
imp 10766 89
+ 9081 5
= 627 10768
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
imp 10767 10773
imp 10774 89
= 169 9142
imp 10776 89
all 10777
imp 10778 89
+ 9147 17
= 634 10780
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
imp 10779 10785
imp 10786 89
= 7 9142
imp 10788 89
all 10789
imp 10790 89
+ 9147 5
= 634 10792
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
imp 10791 10797
imp 10798 89
imp 10799 104
imp 10787 10800
= 7 9194
imp 10802 89
all 10803
imp 10804 89
+ 9199 5
= 805 10806
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10805 10811
imp 10812 89
imp 10813 104
imp 9207 10814
all 10815
= 7 9243
imp 10817 89
all 10818
imp 10819 89
+ 9248 5
= 838 10821
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
imp 10820 10826
imp 10827 89
imp 10828 104
imp 9256 10829
all 10830
all 10831
= 1847 264
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 261 10837
imp 10838 89
= 1847 732
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
imp 731 10844
imp 10845 89
imp 10846 104
imp 10839 10847
all 10848
all 10849
all 10850
spec 745 262 2105
spec 10851 127 10852
spec 10832 17 10853
spec 10816 1 10854
spec 10801 5 10855
= 780 127
imp 10857 89
all 10858
imp 10859 89
= 677 262
imp 10861 89
all 10862
imp 10863 89
imp 9959 10799
imp 10864 10865
imp 9699 814
imp 798 10867
all 10868
spec 10869 17 2105
spec 10866 1 10870
mp 10860 10871 2105
mp 10339 10872 2105
mp 10775 10856 10873
mp 9089 10874 2105
subst 9959 1 5 10875 2105
mp 9743 2105 10876
intro 10877
gen 10878
mp 10746 10763 10879
intro 10880
dne 10881
intro 10882
intro 10883
intro 10884
gen 10885
gen 10886
gen 10887
gen 10888
gen 10889
gen 10890
gen 10891
mp 872 10744 10892
intro 10893
imp 494 453
imp 414 10895
all 10896
= 4340 5
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 10897 10902
imp 10903 89
imp 10904 89
imp 414 10905
imp 10906 89
imp 10907 89
all 10908
+ 6736 1
= 10910 5
imp 10911 89
all 10912
imp 10913 89
imp 10914 89
imp 456 10915
imp 10916 89
imp 10917 89
imp 414 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
spec 466 113 2105
spec 10923 5 10924
= 169 634
imp 10926 89
all 10927
imp 10928 89
imp 10929 9367
all 10930
all 10931
imp 10932 89
imp 1291 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
all 10939
imp 10940 89
imp 814 765
imp 798 10942
all 10943
all 10944
imp 10945 89
all 10946
imp 1049 453
imp 414 10948
all 10949
imp 847 765
imp 10929 10951
all 10952
all 10953
imp 10954 89
all 10955
imp 10956 89
imp 5529 10957
imp 10950 10958
imp 414 10959
imp 9699 765
imp 626 10961
all 10962
all 10963
imp 10964 89
all 10965
imp 10966 89
imp 4315 10967
imp 456 10968
imp 414 10969
all 10970
= 3173 5
imp 10972 89
all 10973
imp 10974 89
imp 10036 765
imp 626 10976
all 10977
all 10978
imp 10979 89
all 10980
imp 10981 89
imp 10975 10982
imp 456 10983
imp 414 10984
all 10985
all 10986
spec 778 127 2105
spec 10987 112 10988
spec 10971 17 10989
spec 10960 1 10990
mp 414 10991 2105
mp 10897 10992 2105
= 1915 4339
imp 10994 89
all 10995
imp 10996 89
= 1894 6736
imp 10998 89
all 10999
imp 11000 89
imp 10914 5529
imp 11001 11002
= 3014 17
imp 11004 89
all 11005
imp 11006 89
imp 108 4315
imp 11007 11008
all 11009
spec 125 127 2105
spec 11010 5815 11011
spec 11003 1 11012
= 5815 5815
spec 10995 5 2105
refl 5815
law 11016
mp 11014 11015 11017
intro 11018
mp 10997 11013 11019
mp 10901 11020 2105
mp 3674 10993 11021
= 169 805
imp 11023 89
all 11024
imp 11025 89
imp 9699 395
imp 11026 11027
all 11028
all 11029
imp 11030 89
imp 1432 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
* 678 112
s 11040
= 677 11041
imp 11042 89
all 11043
imp 11044 89
* 1 11041
+ 11046 127
= 5 11047
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
imp 11045 11052
imp 11053 89
= 7 511
imp 11055 89
all 11056
imp 11057 89
* 1 511
+ 11059 5
= 127 11060
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 11058 11065
imp 11066 89
= 112 11060
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
imp 11058 11072
imp 11073 89
imp 11067 11074
imp 10929 11075
all 11076
all 11077
imp 11078 89
imp 11054 11079
imp 11080 89
imp 11081 89
all 11082
imp 1049 546
imp 414 11084
all 11085
imp 1706 612
imp 414 11087
all 11088
* 1193 127
s 11090
= 169 11091
imp 11092 89
all 11093
imp 11094 89
* 1 11091
+ 11096 17
= 5 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11095 11102
imp 11103 89
= 262 636
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
imp 633 11109
imp 11110 89
imp 11111 650
imp 11026 11112
all 11113
all 11114
imp 11115 89
imp 11104 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 449 11121
imp 11089 11122
imp 608 11123
imp 449 498
imp 414 11125
all 11126
= 5 9082
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 9080 11132
imp 11133 89
= 627 807
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
imp 804 11139
imp 11140 89
= 112 807
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
imp 804 11146
imp 11147 89
imp 11141 11148
imp 626 11149
all 11150
all 11151
imp 11152 89
imp 11134 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
imp 494 11158
imp 11127 11159
imp 490 11160
all 11161
spec 666 1 2105
spec 665 5 11163
spec 11162 112 11164
spec 11124 17 11165
mp 410 11166 2105
mp 11086 11167 2105
= 10910 17
imp 11169 89
all 11170
imp 11171 89
= 113 6736
imp 11173 89
all 11174
imp 11175 89
+ 634 127
= 128 11177
imp 11178 89
all 11179
imp 11180 89
+ 11177 1
= 11182 5
imp 11183 89
all 11184
imp 11185 89
imp 11186 750
imp 11181 11187
spec 6114 4339 6115
spec 11188 5 11189
= 6274 4339
spec 11174 262 2105
spec 5875 262 5876
mp 11191 11192 11193
intro 11194
mp 11176 11190 11195
mp 11172 11196 2105
mp 117 11168 11197
= 169 838
imp 11199 89
all 11200
imp 11201 89
imp 9924 395
imp 11202 11203
all 11204
all 11205
imp 11206 89
imp 1871 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
spec 11213 1 2105
imp 847 11074
imp 10929 11217
all 11218
all 11219
imp 11220 89
imp 11054 11221
imp 11222 89
spec 11034 17 2105
mp 11054 2105 2105
= 780 805
imp 11226 89
all 11227
imp 11228 89
= 262 8207
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 8206 11234
imp 11235 89
= 127 8207
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
imp 8206 11241
imp 11242 89
imp 11236 11243
imp 11229 11244
= 262 807
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
imp 804 11250
imp 11251 89
imp 11141 11252
imp 11202 11253
all 11254
spec 11255 5 2105
spec 11245 1 11256
mp 10929 11257 2105
= 7 7882
imp 11259 89
all 11260
imp 11261 89
+ 7887 5
= 1847 11263
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
imp 11262 11268
imp 11269 89
imp 11270 11236
imp 11229 11271
imp 9924 11141
imp 11202 11273
all 11274
spec 11275 5 2105
spec 11272 1 11276
mp 10929 11277 2105
mp 847 11278 2105
mp 11067 11258 11279
intro 11280
intro 11281
gen 11282
gen 11283
mp 11220 11225 11284
intro 11285
mp 11223 11224 11286
intro 11287
mp 11036 11216 11288
intro 11289
intro 11290
mp 11078 2105 2105
intro 11292
intro 11293
mp 11080 2105 11294
intro 11295
dne 11296
mp 11078 11291 11297
intro 11298
intro 11225
intro 11300
mp 11080 2105 11301
intro 11302
dne 11303
mp 11054 11299 11304
intro 11305
mp 11081 11306 2105
mp 11215 2105 11307
intro 11308
gen 11309
mp 11083 11198 11310
intro 11311
dne 11312
mp 11039 2105 11313
intro 11314
gen 11315
mp 10947 11022 11316
intro 11317
dne 11318
intro 11319
mp 10901 2105 2105
intro 11321
intro 11322
mp 10903 2105 11323
intro 11324
dne 11325
mp 10901 11320 11326
intro 11327
mp 10897 2105 2105
intro 11329
intro 11330
mp 10903 2105 11331
intro 11332
dne 11333
mp 10897 11328 11334
intro 11335
mp 10904 2105 2105
intro 11337
intro 11338
mp 10906 2105 11339
intro 11340
dne 11341
mp 10904 11336 11342
intro 11343
mp 414 2105 2105
intro 11345
intro 11346
mp 10906 2105 11347
intro 11348
dne 11349
mp 414 11344 11350
intro 11351
mp 10907 11352 2105
mp 10941 2105 11353
intro 11354
gen 11355
mp 10909 10925 11356
intro 11357
dne 11358
gen 11359
gen 11360
gen 11361
gen 11362
mp 831 10894 11363
intro 11364
= 169 127
imp 11366 89
all 11367
imp 11368 89
imp 814 11074
imp 11369 11370
all 11371
all 11372
imp 11373 89
all 11374
imp 11375 89
imp 449 11376
all 11377
= 25 17
imp 11379 89
all 11380
imp 11381 89
spec 11377 5 2105
spec 92 5 2105
mp 11382 11383 11384
intro 11385
= 169 676
imp 11387 89
all 11388
imp 11389 89
imp 11390 11370
all 11391
all 11392
imp 11393 89
all 11394
imp 11395 89
imp 553 11396
imp 11377 11397
all 11398
= 169 0
imp 11400 89
all 11401
imp 11402 89
imp 11403 766
all 11404
all 11405
imp 11406 89
all 11407
imp 11408 89
imp 2859 11409
ind 11377
= 627 11060
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 11058 11416
imp 11417 89
= 0 388
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
imp 377 11423
imp 11424 89
imp 11418 11425
imp 11403 11426
all 11427
all 11428
spec 11407 0 2105
= 780 0
imp 11431 89
all 11432
imp 11433 89
imp 97 1576
imp 11434 11435
spec 5985 0 5986
spec 11436 5 11437
mp 11403 11438 2105
mp 2859 11439 2866
mp 5949 5950 11440
intro 11441
dne 11442
intro 11443
intro 11444
gen 11445
gen 11446
mp 11429 11430 11447
intro 11448
intro 11449
mp 11410 11411 11450
mp 449 2105 2105
= 169 678
imp 11453 89
all 11454
imp 11455 89
imp 847 650
imp 11456 11457
all 11458
all 11459
imp 11460 89
all 11461
imp 11462 89
imp 8214 89
all 11464
imp 814 89
all 11466
imp 11467 89
= 838 388
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
imp 377 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
all 11478
spec 405 262 2105
spec 11479 127 11480
spec 11468 5 11481
= 169 1193
imp 11483 89
all 11484
imp 11485 89
imp 9699 11148
imp 11486 11487
all 11488
all 11489
imp 11490 89
all 11491
imp 11492 89
= 169 9934
imp 11494 89
all 11495
imp 11496 89
+ 9939 17
= 5 11498
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
imp 11497 11503
imp 11504 89
imp 11252 11148
imp 798 11506
all 11507
all 11508
imp 11509 89
imp 11505 11510
imp 11511 89
imp 11512 89
all 11513
= 216 262
imp 11515 89
all 11516
imp 11517 89
= 59 627
imp 11519 89
all 11520
imp 11521 89
imp 1049 11522
imp 414 11523
all 11524
* 678 627
s 11526
= 169 11527
imp 11528 89
all 11529
imp 11530 89
* 1 11527
+ 11532 17
= 5 11533
imp 11534 89
all 11535
imp 11536 89
imp 11537 89
imp 11531 11538
imp 11539 89
= 627 840
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
imp 837 11545
imp 11546 89
= 112 840
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 837 11552
imp 11553 89
imp 11547 11554
imp 10929 11555
all 11556
all 11557
imp 11558 89
imp 11540 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 1049 11564
imp 11525 11565
imp 11518 11566
= 59 634
imp 11568 89
all 11569
imp 11570 89
imp 449 11571
imp 414 11572
all 11573
= 5 9736
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 9734 11579
imp 11580 89
= 634 9692
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
imp 9690 11586
imp 11587 89
= 112 9692
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
imp 9690 11593
imp 11594 89
imp 11588 11595
imp 626 11596
all 11597
all 11598
imp 11599 89
imp 11581 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
imp 1706 11605
imp 11574 11606
imp 4496 11607
all 11608
= 805 636
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
imp 633 11614
imp 11615 89
imp 11616 650
imp 626 11617
all 11618
all 11619
imp 11620 89
imp 622 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 449 11626
imp 615 11627
imp 608 11628
all 11629
all 11630
spec 666 5 2105
spec 11631 112 11632
spec 11609 17 11633
spec 11567 1 11634
mp 490 11635 2105
imp 1795 11522
imp 414 11637
spec 11638 1 2105
mp 414 11639 2105
imp 3674 108
imp 1710 11641
spec 124 112 3855
spec 11642 262 11643
mp 494 11644 2105
mp 1890 11645 2105
mp 1706 11640 11646
intro 11647
intro 11648
gen 11649
mp 501 11636 11650
= 3014 127
imp 11652 89
all 11653
imp 11654 89
= 25 805
imp 11656 89
all 11657
imp 11658 89
imp 10975 108
imp 11659 11660
spec 124 627 3855
spec 11661 112 11662
= 7 7778
imp 11664 89
all 11665
imp 11666 89
+ 7783 5
= 805 11668
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
imp 11667 11673
imp 11674 89
imp 11675 1947
imp 847 3087
all 11677
imp 10756 3258
all 11679
all 11680
spec 671 627 2105
spec 11681 262 11682
spec 11678 17 11683
spec 11676 1 11684
mp 8214 11685 2105
mp 1795 11663 11686
mp 11655 11687 2105
mp 494 11651 11688
= 169 873
imp 11690 89
all 11691
imp 11692 89
imp 9924 11554
imp 11693 11694
all 11695
all 11696
imp 11697 89
all 11698
imp 11699 89
spec 11698 1 2105
= 5 262
imp 11702 89
= 780 634
imp 11704 89
all 11705
imp 11706 89
= 627 10821
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
imp 10820 11712
imp 11713 89
= 127 10821
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
imp 10820 11719
imp 11720 89
imp 11714 11721
imp 11707 11722
= 262 9692
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
imp 9690 11728
imp 11729 89
imp 11588 11730
imp 11026 11731
all 11732
spec 11733 5 2105
spec 11723 1 11734
mp 798 11735 2105
= 7 9847
imp 11737 89
all 11738
imp 11739 89
+ 9852 5
= 1753 11741
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
imp 11740 11746
imp 11747 89
imp 11748 11714
imp 11707 11749
imp 9982 11588
imp 11026 11751
all 11752
spec 11753 5 2105
spec 11750 1 11754
mp 798 11755 2105
mp 9699 11756 2105
mp 11252 11736 11757
intro 11758
= 25 627
imp 11760 89
all 11761
imp 11762 89
imp 5450 89
imp 11764 1576
imp 121 11765
spec 210 5 2105
spec 11766 262 11767
spec 2749 262 2750
mp 11486 11769 2105
mp 11763 11768 11770
mp 11703 11771 2105
mp 798 11759 11772
mp 11148 2105 11773
intro 11774
* 6 805
s 11776
= 169 11777
imp 11778 89
all 11779
imp 11780 89
* 1 11777
+ 11782 17
= 127 11783
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
imp 11781 11788
imp 11789 89
subst 6678 5 262 2105 6683
* 1193 838
s 11792
= 7 11793
imp 11794 89
all 11795
imp 11796 89
* 1 11793
+ 11798 5
= 1847 11799
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
imp 11797 11804
imp 11805 89
* 873 805
s 11807
= 7 11808
imp 11809 89
all 11810
imp 11811 89
* 1 11808
+ 11813 5
= 127 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11812 11819
imp 11820 89
= 677 11793
imp 11822 89
all 11823
imp 11824 89
+ 11798 127
= 1847 11826
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 11825 11831
imp 11832 89
* 873 1847
s 11834
= 1420 11835
imp 11836 89
all 11837
imp 11838 89
* 1 11835
+ 11840 262
= 1753 11841
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
imp 11839 11846
imp 11847 89
= 7 11835
imp 11849 89
all 11850
imp 11851 89
+ 11840 5
= 1753 11853
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
imp 11852 11858
imp 11859 89
imp 11860 7230
imp 11848 11861
* 951 1753
s 11863
= 169 11864
imp 11865 89
all 11866
imp 11867 89
* 1 11864
+ 11869 17
= 2369 11870
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 11868 11875
imp 11876 89
= 7 11864
imp 11878 89
all 11879
imp 11880 89
+ 11869 5
= 2369 11882
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
imp 11881 11887
imp 11888 89
imp 11889 104
imp 11877 11890
all 11891
* 249 2369
s 11893
= 169 11894
imp 11895 89
all 11896
imp 11897 89
* 1 11894
+ 11899 17
= 3045 11900
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
imp 11898 11905
imp 11906 89
= 7 11894
imp 11908 89
all 11909
imp 11910 89
+ 11899 5
= 3045 11912
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
imp 11911 11917
imp 11918 89
imp 11919 104
imp 11907 11920
all 11921
all 11922
= 3216 264
imp 11924 89
all 11925
imp 11926 89
imp 11927 89
imp 261 11928
imp 11929 89
= 3216 732
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
imp 731 11935
imp 11936 89
imp 11937 104
imp 11930 11938
all 11939
all 11940
all 11941
spec 745 838 2105
spec 11942 805 11943
spec 11923 262 11944
spec 11892 112 11945
spec 11862 1 11946
mp 11833 11947 2105
mp 11806 11948 2105
subst 11821 112 1 11949 2105
intro 11950
* 6 1847
s 11952
= 169 11953
imp 11954 89
all 11955
imp 11956 89
* 1 11953
+ 11958 17
= 1753 11959
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
imp 11957 11964
imp 11965 89
= 1 627
refl 262
law 11968
subst 11967 262 5 11791 11969
subst 11966 5 262 11970 2105
mp 11806 11951 11971
subst 11790 262 5 11791 11972
mp 11148 2105 11973
intro 11974
mp 11703 11775 11975
intro 11976
dne 11977
intro 11978
intro 11979
gen 11980
gen 11981
mp 11490 11701 11982
intro 11983
intro 11984
mp 11509 2105 2105
intro 11986
intro 11987
mp 11511 2105 11988
intro 11989
dne 11990
mp 11509 11985 11991
intro 11992
mp 11505 2105 2105
intro 11994
intro 11995
mp 11511 2105 11996
intro 11997
dne 11998
mp 11505 11993 11999
intro 12000
mp 11512 12001 2105
mp 11700 2105 12002
intro 12003
gen 12004
mp 11514 11689 12005
intro 12006
dne 12007
mp 11493 2105 12008
intro 12009
gen 12010
mp 11465 11482 12011
intro 12012
dne 12013
mp 11463 2105 12014
intro 12015
gen 12016
mp 11375 11452 12017
intro 12018
dne 12019
intro 12020
= 25 168
imp 12022 89
all 12023
imp 12024 89
imp 186 108
imp 12025 12026
spec 124 193 3855
spec 12027 17 12028
spec 102 1 2105
mp 102 12029 12030
mp 553 12031 2105
mp 449 12021 12032
intro 12033
intro 12034
gen 12035
mp 11399 11451 12036
mp 11378 11386 12037
intro 12038
intro 12039
intro 12040
gen 12041
gen 12042
gen 12043
gen 12044
mp 779 11365 12045
intro 12046
+ 585 5
= 12048 262
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
imp 731 12053
imp 12054 89
+ 585 17
= 12056 262
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
imp 261 12061
imp 12062 89
= 780 9934
imp 12064 89
all 12065
imp 12066 89
* 9934 1
+ 12068 112
= 12069 627
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 12067 12074
imp 12075 89
+ 12068 5
= 12077 627
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
imp 9938 12082
imp 12083 89
imp 12084 5450
imp 12076 12085
* 11527 1
+ 12087 17
= 12088 634
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
imp 11531 12093
imp 12094 89
= 7 11527
imp 12096 89
all 12097
imp 12098 89
+ 12087 5
= 12100 634
imp 12101 89
all 12102
imp 12103 89
imp 12104 89
imp 12099 12105
imp 12106 89
imp 12107 104
imp 12095 12108
all 12109
= 702 805
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
imp 701 12115
imp 12116 89
= 359 805
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
imp 357 12122
imp 12123 89
imp 12124 104
imp 12117 12125
all 12126
all 12127
spec 721 127 2105
spec 12128 372 12129
spec 12110 5 12130
spec 12086 1 12131
imp 9947 12084
* 629 1
+ 12134 5
= 12135 634
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
imp 633 12140
imp 12141 89
imp 643 12142
all 12143
= 805 388
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
imp 377 12149
imp 12150 89
= 379 805
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
imp 377 12156
imp 12157 89
imp 12151 12158
all 12159
all 12160
spec 726 127 2105
spec 12161 112 12162
spec 12144 17 12163
spec 12133 5 12164
mp 271 12165 2105
mp 12063 12132 12166
spec 12133 1 12164
mp 739 12168 2105
mp 12055 12167 12169
intro 12170
intro 12171
gen 12172
gen 12173
gen 12174
gen 12175
gen 12176
mp 746 12047 12177
intro 12178
mp 377 2105 2105
intro 12180
intro 12181
mp 394 2105 12182
intro 12183
dne 12184
mp 377 2105 12185
mp 392 2105 2105
intro 12187
intro 12188
mp 394 2105 12189
intro 12190
dne 12191
spec 12058 1 2105
* 257 5
+ 12194 17
= 12195 1
subst 7170 127 388 2105 7172
= 12195 42
= 585 263
spec 66 373 2105
spec 12199 1 12200
refl 379
law 12202
subst 12198 378 387 12201 12203
subst 12196 388 127 12197 12204
mp 380 12193 12205
intro 12206
mp 12060 2105 12207
intro 12208
gen 12209
mp 391 12192 12210
intro 12211
dne 12212
mp 383 12186 12213
intro 12214
intro 12215
gen 12216
gen 12217
gen 12218
gen 12219
mp 727 12179 12220
intro 12221
imp 688 89
all 12223
+ 683 17
= 684 12225
= 2541 5874
imp 12227 7166
= 5805 13
= 262 5
imp 12229 12230
all 12231
spec 46 112 2105
spec 12232 17 12233
spec 12228 683 12234
+ 7500 127
= 12236 1
* 678 1
+ 12238 112
+ 7500 112
= 12239 12240
imp 449 5450
imp 121 12242
spec 214 5 2105
spec 12243 1 12244
= 780 678
imp 12246 89
all 12247
imp 12248 89
= 677 1193
imp 12250 89
all 12251
imp 12252 89
+ 921 112
= 12254 627
+ 12238 127
= 12256 627
imp 12257 204
imp 12255 12258
imp 12253 12259
= 1420 873
imp 12261 89
all 12262
imp 12263 89
+ 1194 127
= 12265 634
* 1193 1
+ 12267 262
= 12268 634
imp 12269 204
imp 12266 12270
imp 12264 12271
all 12272
= 1856 951
imp 12274 89
all 12275
imp 12276 89
+ 1857 262
= 12278 805
* 873 1
+ 12280 17
= 12281 805
imp 12282 204
imp 12279 12283
imp 12277 12284
all 12285
all 12286
= 677 1224
imp 12288 89
all 12289
imp 12290 89
+ 1762 112
= 12292 838
* 951 1
+ 12294 17
= 12295 838
imp 12296 204
imp 12293 12297
imp 12291 12298
all 12299
all 12300
all 12301
= 684 1847
= 687 1847
imp 12304 204
imp 12303 12305
imp 682 12306
all 12307
all 12308
all 12309
all 12310
spec 696 262 2105
spec 12311 127 12312
spec 12302 17 12313
spec 12287 112 12314
spec 12273 1 12315
spec 12260 5 12316
mp 12249 12317 2105
mp 688 12318 2105
mp 685 12319 2105
mp 108 12245 12320
= 1420 1193
imp 12322 89
all 12323
imp 12324 89
= 12236 627
= 12239 627
imp 12327 449
imp 12326 12328
imp 12325 12329
= 1856 873
imp 12331 89
all 12332
imp 12333 89
+ 1194 262
= 12335 634
+ 12267 127
= 12337 634
imp 12338 204
imp 12336 12339
imp 12334 12340
all 12341
= 1837 951
imp 12343 89
all 12344
imp 12345 89
+ 1857 627
= 12347 805
imp 12348 12283
imp 12346 12349
all 12350
all 12351
spec 12302 112 12313
spec 12352 17 12353
spec 12342 5 12354
spec 12330 1 12355
mp 682 12356 2105
mp 685 12357 2105
mp 688 12358 2105
mp 204 12321 12359
subst 6678 5 1 12360 6683
subst 2825 1 5 12361 2827
refl 12225
law 12363
subst 12241 5 1 12362 12364
= 1 12254
refl 687
law 12367
subst 12366 687 262 2105 12368
subst 7168 687 12225 12365 12369
subst 12237 262 12225 12370 2105
mp 12226 12235 12371
mp 7057 2105 12372
intro 12373
gen 12374
mp 12224 2105 12375
intro 12376
dne 12377
mp 37 2105 12378
intro 12379
gen 12380
mp 705 2105 12381
intro 12382
dne 12383
intro 12384
mp 713 2105 2105
intro 12386
intro 12387
mp 715 2105 12388
intro 12389
dne 12390
mp 713 12385 12391
intro 12392
mp 357 2105 2105
intro 12394
intro 12395
mp 715 2105 12396
intro 12397
dne 12398
mp 357 12393 12399
intro 12400
mp 716 12401 2105
intro 12402
mp 706 2105 2105
intro 12404
intro 12405
mp 708 2105 12406
intro 12407
dne 12408
mp 706 12403 12409
intro 12410
mp 701 2105 2105
intro 12412
intro 12413
mp 708 2105 12414
intro 12415
dne 12416
mp 701 12411 12417
intro 12418
mp 709 12419 2105
intro 12420
intro 12421
gen 12422
gen 12423
gen 12424
gen 12425
mp 722 12222 12426
intro 12427
s 12236
+ 12429 1
= 12430 12236
imp 12431 89
all 12432
imp 12433 89
spec 181 684 2105
+ 12254 1
= 12436 12236
imp 12437 89
all 12438
imp 12439 89
= 12430 12254
imp 12441 89
all 12442
imp 12443 89
+ 7745 262
s 12445
+ 12446 1
* 1193 17
+ 12448 127
= 12447 12449
imp 12450 89
all 12451
imp 12452 89
+ 12449 1
= 12454 5
imp 12455 89
all 12456
imp 12457 89
= 12447 5
imp 12459 89
all 12460
imp 12461 89
imp 12458 12462
imp 12453 12463
+ 8247 627
s 12465
+ 12466 1
= 12467 17
imp 12468 89
all 12469
imp 12470 89
= 12467 5
imp 12472 89
all 12473
imp 12474 89
imp 108 12475
imp 12471 12476
all 12477
s 684
spec 125 12479 2105
spec 12478 687 12480
spec 12464 684 12481
+ 7500 678
+ 12483 1
= 12484 12254
imp 12485 89
all 12486
imp 12487 89
= 12430 12483
imp 12489 89
all 12490
imp 12491 89
+ 7745 1193
= 12447 12493
imp 12494 89
all 12495
imp 12496 89
+ 12493 1
= 12498 5
imp 12499 89
all 12500
imp 12501 89
imp 12502 12462
imp 12497 12503
+ 683 676
spec 12478 12505 12480
spec 12504 687 12506
+ 7500 676
+ 12508 1
= 12509 12483
imp 12510 89
all 12511
imp 12512 89
= 12430 12508
imp 12514 89
all 12515
imp 12516 89
+ 7745 678
= 12447 12518
imp 12519 89
all 12520
imp 12521 89
+ 12518 1
= 12523 5
imp 12524 89
all 12525
imp 12526 89
imp 12527 12462
imp 12522 12528
+ 683 249
spec 12478 12530 12480
spec 12529 12505 12531
= 12479 12530
= 12429 1
imp 12534 12462
spec 110 12479 2105
spec 12535 12530 12536
= 1 12508
addS 683 112
law 12539
refl 12530
law 12541
subst 12538 12530 12479 12540 12542
mp 12533 12537 12543
mp 12517 12532 12544
+ 7500 1
= 12546 7500
imp 12547 89
all 12548
imp 12549 89
+ 7745 1
= 12551 7745
imp 12552 89
all 12553
imp 12554 89
+ 7745 5
= 12523 12556
imp 12557 89
all 12558
imp 12559 89
imp 1679 12560
imp 12555 12561
+ 8247 1
= 12563 8247
imp 12564 89
all 12565
imp 12566 89
+ 8247 17
+ 12568 1
+ 8247 5
= 12569 12570
imp 12571 89
all 12572
imp 12573 89
imp 108 12574
imp 12567 12575
all 12576
+ 8297 1
= 12578 112
imp 12579 89
all 12580
imp 12581 89
+ 8297 17
+ 12583 1
= 12584 135
imp 12585 89
all 12586
imp 12587 89
imp 108 12588
imp 12582 12589
all 12590
all 12591
spec 144 683 2105
spec 12592 683 12593
spec 12577 249 12594
spec 12562 676 12595
spec 92 683 2105
mp 12550 12596 12597
mp 682 12598 2105
mp 12513 12545 12599
mp 12492 12507 12600
+ 921 1
= 12602 12254
imp 12603 89
all 12604
imp 12605 89
= 12484 921
imp 12607 89
all 12608
imp 12609 89
= 12498 12448
imp 12611 89
all 12612
imp 12613 89
+ 12448 1
= 12615 5
imp 12616 89
all 12617
imp 12618 89
imp 12619 12502
imp 12614 12620
+ 8247 873
+ 12622 1
= 12623 17
imp 12624 89
all 12625
imp 12626 89
= 12623 5
imp 12628 89
all 12629
imp 12630 89
imp 108 12631
imp 12627 12632
all 12633
spec 125 12505 2105
spec 12634 686 12635
spec 12621 687 12636
* 678 168
+ 12638 1
= 12639 921
imp 12640 89
all 12641
imp 12642 89
= 12484 12638
imp 12644 89
all 12645
imp 12646 89
* 1193 249
= 12498 12648
imp 12649 89
all 12650
imp 12651 89
+ 12648 1
= 12653 5
imp 12654 89
all 12655
imp 12656 89
imp 12657 12502
imp 12652 12658
* 676 6
spec 12634 12660 12635
spec 12659 686 12661
= 12505 12660
= 12483 1
imp 12664 12502
spec 110 12505 2105
spec 12665 12660 12666
= 1 12638
mulS 676 5
law 12669
refl 12660
law 12671
subst 12668 12660 12505 12670 12672
mp 12663 12667 12673
mp 12647 12662 12674
= 1420 678
imp 12676 89
all 12677
imp 12678 89
= 1856 1193
imp 12680 89
all 12681
imp 12682 89
= 12653 1194
imp 12684 89
all 12685
imp 12686 89
imp 1576 12687
imp 12683 12688
= 1837 873
imp 12690 89
all 12691
imp 12692 89
* 873 17
+ 12694 1
= 12695 1857
imp 12696 89
all 12697
imp 12698 89
imp 108 12699
imp 12693 12700
all 12701
= 2971 112
imp 12703 89
all 12704
imp 12705 89
* 951 17
+ 12707 1
= 12708 148
imp 12709 89
all 12710
imp 12711 89
imp 108 12712
imp 12706 12713
all 12714
all 12715
spec 157 676 2105
spec 12716 676 12717
spec 12702 6 12718
spec 12689 1 12719
spec 92 676 2105
mp 12679 12720 12721
mp 186 12722 2105
mp 12643 12675 12723
mp 12610 12637 12724
= 687 687
spec 12604 17 2105
mp 12726 12727 12368
intro 12728
mp 12606 12725 12729
mp 12488 12601 12730
mp 12444 12482 12731
= 687 684
= 12254 1
imp 12734 12458
spec 110 687 2105
spec 12735 684 12736
= 1 12236
refl 684
law 12739
subst 12738 684 262 2105 12740
subst 12734 262 684 12741 2105
mp 12733 12737 12742
mp 12440 12732 12743
mp 12434 12435 12744
intro 12745
mp 186 12746 5128
intro 12747
dne 12748
intro 12749
intro 12750
intro 12751
gen 12752
gen 12753
gen 12754
gen 12755
gen 12756
gen 12757
mp 697 12428 12758
intro 12759
imp 2825 89
spec 210 1 2105
spec 209 5 12762
imp 457 449
spec 206 5 2105
spec 12764 1 12765
mp 200 12766 2105
mp 204 12763 12767
subst 2825 1 5 2105 2827
mp 104 5453 12769
mp 108 2105 12770
intro 12771
mp 12761 12768 12772
intro 12773
gen 12774
gen 12775
mp 675 12760 12776
intro 12777
+ 5 387
= 12779 127
spec 1708 387 2105
* 5 257
+ 17 12782
= 12783 1
= 25 42
spec 15 5 2105
spec 12785 387 12786
subst 12784 388 127 12197 12787
mp 12780 12781 12788
intro 12789
mp 1710 2105 12790
intro 12791
gen 12792
mp 391 12192 12793
intro 12794
dne 12795
intro 12796
gen 12797
gen 12798
gen 12799
gen 12800
mp 672 12778 12801
intro 12802
* 10434 1
* 9934 17
s 12805
= 12804 12806
imp 12807 89
all 12808
imp 12809 89
imp 6148 12810
all 12811
imp 12812 89
all 12813
imp 204 498
imp 414 12815
all 12816
* 6 627
s 12818
* 12819 1
* 7695 17
s 12821
= 12820 12822
imp 12823 89
all 12824
imp 12825 89
imp 553 12826
all 12827
imp 12828 89
all 12829
imp 12830 89
imp 12817 12831
imp 490 12832
spec 570 17 2105
spec 12833 5 12834
mp 608 12835 2105
mp 615 12836 2105
+ 9939 112
= 5 12838
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
imp 12067 12843
imp 12844 89
imp 814 11148
imp 798 12846
all 12847
all 12848
imp 12849 89
imp 12845 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
s 12194
* 256 262
+ 12857 17
* 12856 12858
+ 262 12859
= 12860 264
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 261 12865
imp 12866 89
* 11527 112
s 12868
* 11526 634
+ 12870 127
* 12869 12871
+ 634 12872
= 12873 636
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
imp 633 12878
imp 12879 89
imp 643 12880
imp 626 12881
all 12882
all 12883
imp 12884 89
imp 12867 12885
imp 12886 89
s 378
* 372 127
+ 12889 5
* 12888 12890
+ 127 12891
spec 12853 12892 2105
= 25 256
imp 12894 89
all 12895
imp 12896 89
spec 6089 372 6090
= 128 256
imp 12899 89
all 12900
imp 12901 89
= 113 262
imp 12903 89
all 12904
imp 12905 89
imp 3674 121
imp 12906 12907
spec 4931 112 4932
spec 12908 372 12909
mp 1053 12910 2105
+ 9522 1
= 12912 256
imp 12913 89
all 12914
imp 12915 89
= 128 9522
imp 12917 89
all 12918
imp 12919 89
= 1915 9545
imp 12921 89
all 12922
imp 12923 89
+ 9545 1
= 12925 5
imp 12926 89
all 12927
imp 12928 89
imp 12929 3674
imp 12924 12930
spec 5532 7664 5533
spec 12931 372 12932
= 112 7664
imp 7230 3674
spec 110 112 2105
spec 12935 7664 12936
= 1 9522
spec 56 112 2105
refl 7664
law 12940
subst 12938 7664 112 12939 12941
mp 12934 12937 12942
mp 12920 12933 12943
= 216 676
imp 12945 89
all 12946
imp 12947 89
= 12925 683
imp 12949 89
all 12950
imp 12951 89
imp 3674 12952
imp 12948 12953
= 216 678
imp 12955 89
all 12956
imp 12957 89
+ 8441 1
= 12959 921
imp 12960 89
all 12961
imp 12962 89
imp 108 12963
imp 12958 12964
all 12965
= 12959 148
imp 12967 89
all 12968
imp 12969 89
imp 108 12970
imp 608 12971
all 12972
all 12973
spec 157 51 2105
spec 12974 168 12975
spec 12966 112 12976
spec 12954 112 12977
spec 329 17 2105
mp 6178 12978 12979
mp 6306 12980 6344
mp 12916 12944 12981
mp 12902 12911 12982
mp 12897 12898 12983
mp 261 2105 12984
* 1 12890
+ 12986 127
* 12987 373
+ 12988 5
= 12892 12989
spec 12862 12987 2105
s 585
* 12992 12858
+ 262 12993
* 1 12858
+ 12995 262
* 12996 257
+ 12997 17
= 12994 12998
s 12068
* 9933 627
+ 13001 5
* 13000 13002
+ 627 13003
* 1 13002
+ 13005 627
* 13006 9934
+ 13007 5
= 13004 13008
all 13009
s 12087
* 11526 17
+ 13012 5
* 13011 13013
+ 17 13014
* 1 13013
+ 13016 17
* 13017 11527
+ 13018 5
= 13015 13019
all 13020
all 13021
spec 583 372 2105
spec 13022 127 13023
spec 13010 5 13024
spec 12999 1 13025
mp 12990 12991 13026
intro 13027
mp 12864 12985 13028
intro 13029
mp 12867 2105 13030
= 12134 12872
imp 13032 89
all 13033
imp 13034 89
* 9730 1
= 13036 5
imp 13037 89
all 13038
imp 13039 89
+ 805 5
= 13041 9736
imp 13042 89
all 13043
imp 13044 89
imp 13045 89
imp 9734 13046
imp 13047 89
imp 13040 13048
imp 9743 13049
+ 13001 112
* 12806 13051
= 169 9749
imp 13053 89
all 13054
imp 13055 89
+ 9754 17
= 838 13057
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 13056 13062
imp 13063 89
* 9749 1
= 13065 5
imp 13066 89
all 13067
imp 13068 89
+ 838 5
= 13070 13057
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 13056 13075
imp 13076 89
imp 13069 13077
imp 13064 13078
all 13079
* 7882 1
= 13081 5
imp 13082 89
all 13083
imp 13084 89
+ 1847 5
= 13086 7888
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
imp 7886 13091
imp 13092 89
imp 13085 13093
imp 7895 13094
all 13095
all 13096
= 1753 264
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
imp 261 13102
imp 13103 89
+ 1753 5
= 13105 264
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
imp 261 13110
imp 13111 89
imp 589 13112
imp 13104 13113
all 13114
all 13115
all 13116
spec 603 627 2105
spec 13117 262 13118
spec 13097 5 13119
spec 13080 1 13120
spec 13050 13052 13121
mp 643 13122 2105
= 12134 12869
imp 13124 89
all 13125
imp 13126 89
* 1193 634
s 13128
* 13129 127
s 13130
= 13036 13131
imp 13132 89
all 13133
imp 13134 89
* 13131 5
= 13036 13136
imp 13137 89
all 13138
imp 13139 89
imp 13135 13140
= 13065 17
imp 13142 89
all 13143
imp 13144 89
= 13065 69
imp 13146 89
all 13147
imp 13148 89
imp 13145 13149
all 13150
spec 434 10434 2105
spec 13151 12806 13152
spec 13141 13051 13153
= 7 627
imp 13155 89
all 13156
imp 13157 89
* 6 634
s 13159
* 13160 1
= 13161 13131
imp 13162 89
all 13163
imp 13164 89
imp 13158 13165
spec 13166 5 2105
mp 626 13167 2105
mp 13127 13154 13168
mp 13035 13123 13169
intro 13170
intro 13171
gen 13172
gen 13173
mp 12884 13031 13174
intro 13175
mp 12887 12893 13176
intro 13177
mp 12855 2105 13178
intro 13179
gen 13180
mp 12814 12837 13181
intro 13182
dne 13183
intro 13184
intro 13185
intro 13186
gen 13187
gen 13188
gen 13189
gen 13190
mp 667 12803 13191
intro 13192
mp 261 2105 2105
intro 13194
intro 13195
mp 270 2105 13196
intro 13197
dne 13198
mp 261 2105 13199
mp 268 2105 2105
intro 13201
intro 13202
mp 270 2105 13203
intro 13204
dne 13205
= 3341 12838
imp 13207 89
all 13208
imp 13209 89
= 12068 17
imp 13211 89
all 13212
+ 11532 127
= 5146 13214
imp 13215 89
all 13216
imp 13217 89
* 8 9934
+ 13219 112
= 3341 13220
spec 13216 8 2105
* 18 11527
+ 13223 127
= 5874 13224
* 5 9934
+ 13226 112
= 1 634
refl 627
law 13229
subst 13228 627 13227 2105 13230
* 17 11527
+ 13232 127
+ 13233 1
= 13234 13224
* 11527 5
= 1 13236
refl 12068
law 13238
subst 13237 12068 17 2105 13239
subst 6352 17 12068 13240 6508
+ 13233 13236
= 13242 1
* 127 262
* 1 13244
* 1 262
* 5 13244
* 5 262
+ 13248 112
+ 13247 13249
+ 5 13250
+ 13246 13251
+ 13245 13252
+ 1 13253
= 1 13224
= 13224 1
+ 13247 13248
+ 5 13257
+ 13246 13258
+ 13245 13259
+ 1 13260
+ 13261 112
* 262 627
* 5 13263
* 5 627
* 17 13263
* 17 627
+ 13266 13267
+ 17 13268
+ 13265 13269
+ 13264 13270
+ 5 13271
+ 13272 127
= 13273 1
+ 13260 112
+ 1 13275
+ 13271 127
+ 5 13277
= 13278 8
= 13277 1
+ 13259 112
+ 13245 13281
+ 13270 127
+ 13264 13283
+ 13264 1
= 13284 13285
= 13283 1
+ 13258 112
+ 13246 13288
+ 13269 127
+ 13265 13290
+ 13265 1
= 13291 13292
= 13290 1
+ 13257 112
+ 5 13295
+ 13268 127
+ 17 13297
= 13298 25
+ 13268 1
+ 13267 1
+ 13266 13301
= 13300 13302
* 627 634
* 112 13304
+ 13305 5
+ 13306 1
+ 13305 8
= 13307 13308
all 13309
spec 23 13247 2105
spec 13310 13248 13311
spec 13303 112 13312
refl 13296
law 13314
subst 13299 13295 13250 13313 13315
+ 13269 1
+ 17 13300
= 13317 13318
+ 112 8
= 159 13320
all 13321
spec 23 5 2105
spec 13322 13257 13323
spec 13319 112 13324
subst 13294 13296 13251 13316 13325
refl 13289
law 13327
subst 13293 13288 13251 13326 13328
+ 13270 1
+ 13265 13317
= 13330 13331
* 17 634
+ 13333 5
+ 13334 1
+ 13333 8
= 13335 13336
all 13337
spec 23 13246 2105
spec 13338 13258 13339
spec 13332 112 13340
subst 13287 13289 13252 13329 13341
refl 13282
law 13343
subst 13286 13281 13252 13342 13344
+ 13271 1
+ 13264 13330
= 13346 13347
* 17 13304
+ 13349 5
+ 13350 1
+ 13349 8
= 13351 13352
all 13353
spec 23 13245 2105
spec 13354 13259 13355
spec 13348 112 13356
subst 13280 13282 13253 13345 13357
refl 13276
law 13359
subst 13279 13275 13253 13358 13360
+ 13272 1
+ 5 13346
= 13362 13363
spec 23 1 2105
spec 22 13260 13365
spec 13364 112 13366
subst 13274 13276 13254 13361 13367
= 13224 2541
= 13223 1
+ 13244 262
+ 51 13371
* 13 13372
+ 13263 627
+ 51 13374
* 10224 13375
= 13376 1
+ 13245 13246
+ 1 13378
+ 13379 13258
+ 13264 13265
+ 5 13381
+ 13382 13269
= 13383 1
+ 13378 13258
+ 1 13385
+ 13381 13269
+ 5 13387
= 13388 8
+ 13381 1
+ 13264 13292
= 13390 13391
spec 13354 13246 13355
spec 13392 13258 13393
refl 13386
law 13395
subst 13389 13385 13260 13394 13396
+ 13382 1
+ 5 13390
= 13398 13399
spec 22 13378 13365
spec 13400 13258 13401
subst 13384 13386 13261 13397 13402
* 1 13372
* 5 13372
+ 13404 13405
* 5 13375
* 17 13375
+ 13407 13408
= 13409 1
+ 13379 13405
+ 13382 13408
= 13412 13398
= 13408 1
* 5 51
* 5 13371
+ 13415 13416
* 17 51
* 17 13374
+ 13418 13419
= 13420 1
+ 5 13416
+ 17 13419
= 13423 25
+ 13263 1
* 17 13425
+ 13266 70
= 13426 13427
* 112 8
+ 148 423
= 13429 13430
all 13431
spec 74 5 2105
spec 13432 13244 13433
spec 13428 262 13434
refl 13422
law 13436
subst 13424 13416 13257 13435 13437
+ 1 13419
= 13420 13439
spec 53 5 2105
refl 13417
law 13442
subst 13440 13415 5 13441 13443
subst 13421 13422 13258 13438 13444
* 17 216
+ 13418 70
= 13446 13447
spec 13432 51 13433
spec 13448 13371 13449
subst 13414 13417 13258 13445 13450
refl 13411
law 13452
subst 13413 13405 13258 13451 13453
+ 1 13408
= 13409 13455
= 13407 1
* 1 13371
+ 52 13458
* 5 13374
+ 13415 13460
= 13461 1
+ 1 13458
+ 5 13460
= 13464 8
* 5 13425
+ 13264 59
= 13466 13467
spec 74 1 2105
spec 73 13244 13469
spec 13468 262 13470
refl 13463
law 13472
subst 13465 13458 13378 13471 13473
+ 1 13460
= 13461 13475
spec 53 1 2105
refl 13459
law 13478
subst 13476 52 1 13477 13479
subst 13462 13463 13379 13474 13480
* 5 216
+ 13415 59
= 13482 13483
spec 73 51 13469
spec 13484 13371 13485
subst 13457 13459 13379 13481 13486
refl 13406
law 13488
subst 13456 13404 13379 13487 13489
subst 13410 13411 13380 13454 13490
* 10224 1
+ 59 70
= 13492 13493
spec 80 1 2105
spec 79 5 13495
spec 13494 13372 13496
subst 13377 13406 13380 13491 13497
subst 13377 13380 13261 13403 13498
* 13 9934
* 10224 11527
= 13501 13492
= 11527 1
+ 13371 51
+ 13374 51
= 13505 1
+ 51 262
+ 13244 13507
+ 13263 216
+ 51 13425
= 13509 13510
+ 13304 8
+ 13304 1
+ 5 13513
= 13512 13514
all 13515
spec 34 13244 2105
spec 13516 51 13517
spec 13511 262 13518
+ 13244 5802
+ 13263 2042
= 13521 13425
spec 4380 51 4381
refl 13520
law 13524
subst 13522 5802 13507 13523 13525
+ 13374 1
+ 13263 1894
= 13527 13528
+ 13304 5
+ 13530 1
= 13531 13512
all 13532
spec 23 13244 2105
spec 13533 262 13534
spec 13529 51 13535
subst 13506 13520 13508 13526 13536
subst 13506 13508 13372 13519 13537
s 13371
= 1 13505
+ 13371 0
s 13541
+ 13374 0
s 13543
= 13544 193
add0 13371
law 13546
refl 13542
law 13548
subst 13545 13541 13371 13547 13549
addS 13371 0
law 13551
subst 13506 13542 13539 13550 13552
refl 13504
law 13554
subst 13540 13504 13539 13553 13555
= 11527 193
= 11526 1
* 2603 262
* 13507 627
= 13560 1
+ 262 13244
spec 4380 13244 4381
+ 9545 13244
* 51 627
+ 13565 13263
+ 1 13263
= 13566 13567
spec 56 262 2105
refl 13564
law 13570
subst 13568 9545 262 13569 13571
* 13507 1
* 262 1
+ 55 13574
= 13573 13575
* 2615 1
+ 55 59
= 13577 13578
all 13579
spec 80 51 2105
spec 13580 127 13581
spec 13576 262 13582
subst 13561 13564 13562 13572 13583
subst 13561 13562 13371 13563 13584
* 1 627
= 11526 13586
= 678 1
= 1 5802
= 5802 1
= 5416 193
add0 127
law 13592
refl 2549
law 13594
subst 13591 2548 127 13593 13595
addS 127 0
law 13597
subst 13590 2549 676 13596 13598
refl 2536
law 13600
subst 13589 2536 676 13599 13601
subst 13588 2536 2603 5808 13602
refl 9933
law 13604
subst 13587 676 2603 13603 13605
subst 13558 13559 13371 13585 13606
refl 9934
law 13608
subst 13557 9933 13371 13607 13609
subst 13503 13539 13504 13556 13610
subst 13503 13504 13372 13538 13611
refl 13500
law 13613
subst 13502 9934 13372 13612 13614
= 13223 11532
spec 12785 1 12786
refl 13219
law 13618
subst 13616 8 13 13617 13619
subst 13370 13500 13373 13615 13620
subst 13370 13373 13261 13499 13621
refl 13220
law 13623
subst 13369 13219 13261 13622 13624
subst 13256 13262 13254 13368 13625
subst 13255 13220 13254 13626 13624
+ 13251 13379
+ 13267 127
+ 13266 13629
+ 17 13630
+ 13631 13382
= 13632 1
+ 13246 13250
+ 13245 13634
+ 1 13635
+ 5 13636
+ 13265 13630
+ 13264 13638
+ 5 13639
+ 17 13640
= 13641 1
+ 5 13635
+ 1 13643
+ 17 13639
+ 5 13645
= 13646 8
= 13645 1
+ 5 13634
+ 13245 13649
+ 17 13638
+ 13264 13651
= 13652 13285
+ 17 13292
+ 13265 25
= 13654 13655
+ 5 113
= 13320 13657
all 13658
spec 34 5 2105
spec 13659 13246 13660
spec 13656 13250 13661
refl 13650
law 13663
subst 13653 13649 13252 13662 13664
+ 17 13285
+ 13264 25
= 13666 13667
spec 13659 13245 13660
spec 13668 13634 13669
subst 13648 13650 13253 13665 13670
refl 13644
law 13672
subst 13647 13643 13253 13671 13673
spec 13659 1 13660
spec 32 13635 13675
subst 13642 13644 13254 13674 13676
+ 13250 13379
+ 5 13678
+ 13630 13382
+ 17 13680
= 13681 25
= 13680 1
+ 13246 13249
+ 13245 13684
+ 1 13685
+ 13247 13686
+ 13265 13629
+ 13264 13688
+ 5 13689
+ 13266 13690
= 13691 1
+ 13247 13685
+ 1 13693
+ 13266 13689
+ 5 13695
= 13696 8
= 13695 1
+ 13247 13684
+ 13245 13699
+ 13266 13688
+ 13264 13701
= 13702 13285
+ 13266 13292
+ 13266 1
+ 13265 13705
= 13704 13706
+ 13305 1
+ 5 13708
= 13308 13709
all 13710
spec 34 13247 2105
spec 13711 13246 13712
spec 13707 13249 13713
refl 13700
law 13715
subst 13703 13699 13634 13714 13716
+ 13266 13285
+ 13264 13705
= 13718 13719
spec 13711 13245 13712
spec 13720 13684 13721
subst 13698 13700 13635 13717 13722
refl 13694
law 13724
subst 13697 13693 13635 13723 13725
+ 13266 8
+ 5 13705
= 13727 13728
spec 13711 1 13712
spec 13729 13685 13730
subst 13692 13694 13636 13726 13731
+ 13249 13379
+ 13247 13733
+ 13629 13382
+ 13266 13735
= 13736 13705
= 13735 1
+ 13246 112
+ 13245 13739
+ 1 13740
+ 13248 13741
+ 13265 127
+ 13264 13743
+ 5 13744
+ 13267 13745
= 13746 1
+ 13248 13740
+ 1 13748
+ 13267 13744
+ 5 13750
= 13751 8
= 13750 1
+ 13248 13739
+ 13245 13754
+ 13267 13743
+ 13264 13756
= 13757 13285
+ 13267 13292
+ 13265 13301
= 13759 13760
* 112 634
+ 13762 8
+ 13762 1
+ 5 13764
= 13763 13765
all 13766
spec 34 13248 2105
spec 13767 13246 13768
spec 13761 112 13769
refl 13755
law 13771
subst 13758 13754 13684 13770 13772
+ 13267 13285
+ 13264 13301
= 13774 13775
spec 13767 13245 13768
spec 13776 13739 13777
subst 13753 13755 13685 13773 13778
refl 13749
law 13780
subst 13752 13748 13685 13779 13781
+ 13267 8
+ 5 13301
= 13783 13784
spec 13767 1 13768
spec 13785 13740 13786
subst 13747 13749 13686 13782 13787
+ 112 13379
+ 13248 13789
+ 127 13382
+ 13267 13791
= 13792 13301
= 13791 1
+ 112 13378
+ 1 13795
+ 127 13381
+ 5 13797
= 13798 8
= 13797 1
+ 112 13246
+ 13245 13801
+ 127 13265
+ 13264 13803
= 13804 13285
spec 2542 13246 2543
refl 13802
law 13807
subst 13805 13801 13739 13806 13808
+ 127 13285
+ 13264 128
= 13810 13811
spec 2658 13245 2659
spec 13812 13246 13813
subst 13800 13802 13740 13809 13814
refl 13796
law 13816
subst 13799 13795 13740 13815 13817
spec 2658 1 2659
spec 5796 13378 13819
subst 13794 13796 13741 13818 13820
refl 13790
law 13822
subst 13793 13789 13741 13821 13823
+ 13629 1
+ 13267 128
= 13825 13826
+ 13762 5
+ 13828 1
= 13829 13763
all 13830
spec 23 13248 2105
spec 13831 112 13832
spec 13827 13379 13833
subst 13738 13790 13742 13824 13834
subst 13738 13742 13686 13788 13835
refl 13734
law 13837
subst 13737 13733 13686 13836 13838
+ 13630 1
+ 13266 13825
= 13840 13841
spec 13310 13249 13311
spec 13842 13379 13843
subst 13683 13734 13687 13839 13844
subst 13683 13687 13636 13732 13845
refl 13679
law 13847
subst 13682 13678 13636 13846 13848
+ 13631 1
+ 17 13840
= 13850 13851
spec 13322 13250 13323
spec 13852 13379 13853
subst 13633 13679 13637 13849 13854
subst 13633 13637 13254 13677 13855
+ 13251 12068
+ 13631 13236
= 13858 13850
= 13236 1
* 13372 1
* 13375 5
= 13862 1
* 13371 1
+ 55 13864
* 13374 5
+ 217 13866
= 13867 1
+ 1 13864
+ 5 13866
= 13870 8
= 13866 1
* 13244 1
+ 13873 13574
* 13263 5
* 627 5
+ 13875 13876
= 13877 1
+ 13245 13574
+ 13264 13876
= 13880 13285
* 627 1
= 13882 13586
spec 66 262 2105
spec 13883 1 13884
refl 13879
law 13886
subst 13881 13574 13246 13885 13887
+ 1 13876
= 13877 13889
= 13875 1
* 127 13246
* 262 13265
= 13893 1
* 1 127
* 13895 262
* 13248 1
* 5 13574
= 13897 13898
spec 86 1 2105
spec 85 127 13900
spec 13899 262 13901
* 127 1
* 13903 262
* 262 5
* 13905 627
= 13906 13586
= 13574 13246
spec 66 127 2105
spec 13908 1 13909
refl 13904
law 13911
subst 13907 13903 13895 13910 13912
= 1 13906
* 13905 1
* 262 59
= 13915 13916
* 13876 1
* 627 59
= 13918 13919
all 13920
spec 86 127 2105
spec 13921 1 13922
spec 13917 262 13923
subst 13914 13904 13892 13924 13912
subst 13894 13904 13896 13913 13925
subst 13894 13896 13245 13902 13926
* 127 13574
* 262 13876
= 13929 13574
refl 13928
law 13931
subst 13930 13574 13246 13885 13932
* 13263 1
* 262 13882
= 13934 13935
spec 13921 262 13922
spec 13936 1 13937
subst 13891 13928 13892 13933 13938
subst 13891 13892 13245 13927 13939
refl 13874
law 13941
subst 13890 13873 13245 13940 13942
subst 13878 13879 13378 13888 13943
* 13374 1
+ 13934 13882
= 13945 13946
* 13530 1
* 13304 1
+ 13949 59
= 13948 13950
all 13951
spec 80 13244 2105
spec 13952 262 13953
spec 13947 1 13954
subst 13872 13874 13378 13944 13955
refl 13869
law 13957
subst 13871 13864 13378 13956 13958
+ 1 13866
= 13867 13960
spec 56 1 2105
refl 13865
law 13963
subst 13961 55 1 13962 13964
subst 13868 13869 13379 13959 13965
* 13375 1
+ 55 13945
= 13967 13968
spec 13580 13371 13581
spec 13969 1 13970
subst 13863 13865 13379 13966 13971
= 13236 64
subst 13973 9934 13372 13612 13239
subst 13860 13861 13379 13972 13974
refl 13857
law 13976
subst 13859 12068 13379 13975 13977
+ 1 13236
= 13242 13979
= 13233 1
= 13233 2541
= 13232 1
= 13232 70
refl 13226
law 13985
subst 13984 9934 13372 13612 13986
subst 13983 13405 13258 13451 13987
refl 13227
law 13989
subst 13982 13226 13258 13988 13990
subst 13981 13288 13251 13326 13991
+ 13227 12068
refl 13993
law 13994
subst 13980 13227 13251 13992 13995
subst 13243 13857 13628 13978 13996
subst 13243 13628 13254 13856 13997
subst 13243 13254 13220 13627 13998
subst 13235 12068 17 13241 13999
subst 13225 13227 627 13231 14000
mp 13221 13222 14001
intro 14002
mp 13218 2105 14003
intro 14004
gen 14005
mp 13213 2105 14006
intro 14007
dne 14008
mp 13210 2105 14009
intro 14010
gen 14011
mp 267 13206 14012
intro 14013
dne 14014
mp 594 13200 14015
intro 14016
intro 14017
intro 14018
gen 14019
gen 14020
gen 14021
gen 14022
gen 14023
mp 604 13193 14024
intro 14025
* 127 112
+ 14027 17
* 781 14028
+ 112 14029
= 14030 1
* 5 112
* 1 14032
* 17 112
* 1 14034
* 112 112
* 17 14036
* 1 14037
+ 17 14034
+ 5 14039
+ 14038 14040
+ 14035 14041
+ 14033 14042
+ 64 14043
* 5 14028
+ 14045 112
* 14046 676
+ 14047 17
= 1 14048
= 14048 1
+ 14038 14039
+ 14035 14051
+ 14033 14052
+ 64 14053
+ 14054 5
* 5 17
* 17 127
* 5 14057
* 112 127
* 5 14059
* 127 127
* 112 14061
* 5 14062
+ 112 14059
+ 14063 14064
+ 14060 14065
+ 14058 14066
+ 14056 14067
+ 14068 17
= 14069 1
+ 14053 5
+ 64 14071
+ 14067 17
+ 14056 14073
+ 14056 1
= 14074 14075
= 14073 1
+ 14052 5
+ 14033 14078
+ 14066 17
+ 14058 14080
+ 14058 1
= 14081 14082
= 14080 1
+ 14051 5
+ 14035 14085
+ 14065 17
+ 14060 14087
+ 14060 1
= 14088 14089
= 14087 1
+ 14039 5
+ 14038 14092
+ 14064 17
+ 14063 14094
+ 14063 1
= 14095 14096
= 14094 1
+ 5 14034
+ 17 14099
+ 112 25
+ 17 113
= 14101 14102
spec 5797 5 5798
spec 14103 14034 14104
+ 14034 5
+ 17 14106
+ 14059 17
+ 112 14108
= 14109 113
+ 14059 1
+ 1 14059
= 14111 14112
spec 15 14034 2105
spec 14113 5 14114
refl 14107
law 14116
subst 14110 14106 14099 14115 14117
+ 14064 1
+ 112 14111
= 14119 14120
spec 5818 14034 5819
spec 14121 5 14122
subst 14098 14107 14100 14118 14123
subst 14098 14100 14040 14105 14124
refl 14093
law 14126
subst 14097 14092 14040 14125 14127
+ 14065 1
+ 14063 14119
= 14129 14130
* 262 262
* 127 14132
* 17 14133
+ 14134 5
+ 14135 1
+ 14134 8
= 14136 14137
all 14138
spec 23 14038 2105
spec 14139 14039 14140
spec 14131 5 14141
subst 14091 14093 14041 14128 14142
refl 14086
law 14144
subst 14090 14085 14041 14143 14145
+ 14066 1
+ 14060 14129
= 14147 14148
* 17 13244
+ 14150 5
+ 14151 1
+ 14150 8
= 14152 14153
all 14154
spec 23 14035 2105
spec 14155 14051 14156
spec 14149 5 14157
subst 14084 14086 14042 14146 14158
refl 14079
law 14160
subst 14083 14078 14042 14159 14161
+ 14067 1
+ 14058 14147
= 14163 14164
* 112 262
* 17 14166
+ 14167 5
+ 14168 1
+ 14167 8
= 14169 14170
all 14171
spec 23 14033 2105
spec 14172 14052 14173
spec 14165 5 14174
subst 14077 14079 14043 14162 14175
refl 14072
law 14177
subst 14076 14071 14043 14176 14178
+ 14068 1
+ 14056 14163
= 14180 14181
+ 14106 1
+ 14034 8
= 14183 14184
all 14185
spec 23 64 2105
spec 14186 14053 14187
spec 14182 5 14188
subst 14070 14072 14044 14179 14189
= 14048 42
= 14047 1
+ 14035 17
+ 64 14193
* 14194 2538
+ 14060 112
+ 14056 14196
* 14197 2603
= 14198 1
+ 64 14033
+ 14200 14052
+ 14056 14058
+ 14202 1
+ 14056 14082
= 14203 14204
spec 14186 14033 14187
spec 14205 14052 14206
* 64 2538
* 14193 2538
+ 14208 14209
* 14056 2603
* 14196 2603
+ 14211 14212
= 14213 1
+ 14200 14209
+ 14202 14212
= 14216 14203
= 14212 1
+ 14035 14038
+ 14219 14039
+ 14060 14063
+ 14221 1
+ 14060 14096
= 14222 14223
spec 14155 14038 14156
spec 14224 14039 14225
* 14035 2538
* 17 2538
+ 14227 14228
* 14060 2603
* 112 2603
+ 14230 14231
= 14232 1
+ 14219 14228
+ 14221 14231
= 14235 14222
= 14231 1
+ 13418 14034
* 112 51
+ 14239 14059
= 14240 14112
spec 53 17 2105
refl 14238
law 14243
subst 14241 13418 17 14242 14244
* 112 216
+ 14239 423
= 14246 14247
* 127 8
* 127 5
+ 14250 13903
= 14249 14251
all 14252
spec 74 17 2105
spec 14253 51 14254
spec 14248 112 14255
subst 14237 14238 14039 14245 14256
refl 14234
law 14258
subst 14236 14228 14039 14257 14259
+ 1 14231
= 14232 14261
= 14230 1
* 14035 51
* 14035 112
+ 14264 14265
* 14060 51
* 14060 127
+ 14267 14268
= 14269 1
+ 14035 14265
+ 14060 14268
= 14272 14089
= 14268 1
* 14034 112
* 1 14275
* 14059 127
* 5 14277
= 14278 59
* 14059 1
* 112 13903
= 14280 14281
* 14250 1
* 127 59
= 14283 14284
all 14285
spec 86 17 2105
spec 14286 112 14287
spec 14282 112 14288
refl 14276
law 14290
subst 14279 14275 14037 14289 14291
* 14060 1
* 5 14280
= 14293 14294
spec 85 14034 13900
spec 14295 112 14296
subst 14274 14276 14038 14292 14297
refl 14271
law 14299
subst 14273 14265 14038 14298 14300
+ 1 14268
= 14269 14302
spec 53 14035 2105
refl 14266
law 14305
subst 14303 14264 14035 14304 14306
subst 14270 14271 14219 14301 14307
* 14060 216
+ 14267 14293
= 14309 14310
* 14150 8
* 14150 5
* 14150 1
+ 14313 14314
= 14312 14315
all 14316
spec 74 14035 2105
spec 14317 51 14318
spec 14311 112 14319
subst 14263 14266 14219 14308 14320
refl 14229
law 14322
subst 14262 14227 14219 14321 14323
subst 14233 14234 14220 14260 14324
* 14196 1
+ 14293 423
= 14326 14327
* 14151 1
+ 14314 59
= 14329 14330
all 14331
spec 80 14035 2105
spec 14332 17 14333
spec 14328 2538 14334
subst 14218 14229 14220 14325 14335
subst 14218 14220 14052 14226 14336
refl 14215
law 14338
subst 14217 14209 14052 14337 14339
+ 1 14212
= 14213 14341
= 14211 1
* 64 51
* 64 112
+ 14344 14345
* 14056 51
* 14056 127
+ 14347 14348
= 14349 1
+ 64 14345
+ 14056 14348
= 14352 14075
* 14056 1
* 5 70
= 14354 14355
spec 85 5 13900
spec 14356 112 14357
refl 14351
law 14359
subst 14353 14345 14033 14358 14360
+ 1 14348
= 14349 14362
spec 53 64 2105
refl 14346
law 14365
subst 14363 14344 64 14364 14366
subst 14350 14351 14200 14361 14367
* 14056 216
+ 14347 14354
= 14369 14370
* 14034 8
* 14034 5
* 14034 1
+ 14373 14374
= 14372 14375
all 14376
spec 74 64 2105
spec 14377 51 14378
spec 14371 112 14379
subst 14343 14346 14200 14368 14380
refl 14210
law 14382
subst 14342 14208 14200 14381 14383
subst 14214 14215 14201 14340 14384
* 14197 1
+ 14354 14326
= 14386 14387
* 14106 1
+ 14374 59
= 14389 14390
all 14391
spec 80 64 2105
spec 14392 14193 14393
spec 14388 2538 14394
subst 14199 14210 14201 14385 14395
subst 14199 14201 14054 14207 14396
* 14194 249
* 14197 676
= 14399 14386
refl 14398
law 14401
subst 14400 249 2538 2562 14402
* 1 676
= 14047 14404
= 14046 1
+ 64 14035
+ 14407 17
+ 14056 14060
+ 14409 1
+ 14056 14089
= 14410 14411
spec 14186 14035 14187
spec 14412 17 14413
= 14046 5874
= 14045 1
* 1 14099
* 5 25
+ 14056 59
= 14418 14419
spec 73 5 13469
spec 14420 14034 14421
= 14045 59
= 14028 1
= 14028 42
= 13903 13895
spec 66 112 2105
spec 14426 17 14427
refl 573
law 14429
subst 14425 479 14034 14428 14430
subst 14424 14106 14099 14115 14431
refl 576
law 14433
subst 14423 573 14099 14432 14434
subst 14416 14417 14407 14422 14435
refl 577
law 14437
subst 14415 576 14407 14436 14438
subst 14406 14408 14194 14414 14439
refl 578
law 14441
subst 14405 577 14194 14440 14442
subst 14192 14398 14195 14403 14443
subst 14192 14195 14054 14397 14444
refl 579
law 14446
subst 14191 578 14054 14445 14447
subst 14050 14055 14044 14190 14448
subst 14049 579 14044 14449 14447
+ 14038 14099
+ 14035 14451
+ 14033 14452
+ 64 14453
+ 17 14454
+ 17 14059
+ 14063 14456
+ 14060 14457
+ 14058 14458
+ 14056 14459
+ 112 14460
= 14461 1
+ 17 14453
+ 64 14463
+ 112 14459
+ 14056 14465
= 14466 14075
= 14465 1
+ 17 14452
+ 14033 14469
+ 112 14458
+ 14058 14471
= 14472 14082
= 14471 1
+ 17 14451
+ 14035 14475
+ 112 14457
+ 14060 14477
= 14478 14089
= 14477 1
+ 14038 14100
+ 112 14456
+ 14063 14482
= 14483 14096
refl 14481
law 14485
subst 14484 14100 14040 14105 14486
+ 112 14096
+ 14063 113
= 14488 14489
spec 5797 14038 5798
spec 14490 14099 14491
subst 14480 14481 14041 14487 14492
refl 14476
law 14494
subst 14479 14475 14041 14493 14495
+ 112 14089
+ 14060 113
= 14497 14498
spec 5797 14035 5798
spec 14499 14451 14500
subst 14474 14476 14042 14496 14501
refl 14470
law 14503
subst 14473 14469 14042 14502 14504
+ 112 14082
+ 14058 113
= 14506 14507
spec 5797 14033 5798
spec 14508 14452 14509
subst 14468 14470 14043 14505 14510
refl 14464
law 14512
subst 14467 14463 14043 14511 14513
+ 112 14075
+ 14056 113
= 14515 14516
spec 5797 64 5798
spec 14517 14453 14518
subst 14462 14464 14044 14514 14519
= 14030 113
= 14029 1
* 1 112
+ 1 14523
+ 51 14524
* 14525 14099
* 5 127
+ 5 14527
+ 51 14528
* 14529 14456
= 14530 1
+ 14033 14219
+ 64 14532
+ 14099 14533
+ 14058 14221
+ 14056 14535
+ 14456 14536
= 14537 1
+ 14038 14034
+ 14035 14539
+ 14033 14540
+ 64 14541
+ 5 14542
+ 14063 14059
+ 14060 14544
+ 14058 14545
+ 14056 14546
+ 17 14547
= 14548 1
+ 5 14541
+ 64 14550
+ 17 14546
+ 14056 14552
= 14553 14075
= 14552 1
+ 5 14540
+ 14033 14556
+ 17 14545
+ 14058 14558
= 14559 14082
= 14558 1
+ 5 14539
+ 14035 14562
+ 17 14544
+ 14060 14564
= 14565 14089
+ 17 14096
+ 14063 25
= 14567 14568
spec 13659 14038 13660
spec 14569 14034 14570
refl 14563
law 14572
subst 14566 14562 14451 14571 14573
+ 17 14089
+ 14060 25
= 14575 14576
spec 13659 14035 13660
spec 14577 14539 14578
subst 14561 14563 14452 14574 14579
refl 14557
law 14581
subst 14560 14556 14452 14580 14582
+ 17 14082
+ 14058 25
= 14584 14585
spec 13659 14033 13660
spec 14586 14540 14587
subst 14555 14557 14453 14583 14588
refl 14551
law 14590
subst 14554 14550 14453 14589 14591
+ 17 14075
+ 14056 25
= 14593 14594
spec 13659 64 13660
spec 14595 14541 14596
subst 14549 14551 14454 14592 14597
+ 14034 14533
+ 5 14599
+ 14059 14536
+ 17 14601
= 14602 25
= 14601 1
+ 14034 14532
+ 64 14605
+ 14059 14535
+ 14056 14607
= 14608 14075
= 14607 1
+ 14034 14219
+ 14033 14611
+ 14059 14221
+ 14058 14613
= 14614 14082
= 14613 1
+ 14034 14038
+ 14035 14617
+ 14059 14063
+ 14060 14619
= 14620 14089
spec 14113 14038 14114
refl 14618
law 14623
subst 14621 14617 14539 14622 14624
+ 14059 14089
+ 14060 14111
= 14626 14627
+ 13244 8
+ 13244 1
+ 5 14630
= 14629 14631
all 14632
spec 34 14034 2105
spec 14633 14035 14634
spec 14628 14038 14635
subst 14616 14618 14540 14625 14636
refl 14612
law 14638
subst 14615 14611 14540 14637 14639
+ 14059 14082
+ 14058 14111
= 14641 14642
spec 14633 14033 14634
spec 14643 14219 14644
subst 14610 14612 14541 14640 14645
refl 14606
law 14647
subst 14609 14605 14541 14646 14648
+ 14059 14075
+ 14056 14111
= 14650 14651
spec 14633 64 14634
spec 14652 14532 14653
subst 14604 14606 14542 14649 14654
refl 14600
law 14656
subst 14603 14599 14542 14655 14657
+ 14456 1
+ 17 14111
= 14659 14660
spec 13322 14034 13323
spec 14661 14533 14662
subst 14538 14600 14543 14658 14663
subst 14538 14543 14454 14598 14664
* 51 14099
* 14524 14099
+ 14666 14667
* 51 14456
* 14528 14456
+ 14669 14670
= 14671 1
+ 14099 14667
+ 14456 14670
= 14674 14659
= 14670 1
+ 14033 14038
+ 14407 14677
+ 14058 14063
+ 14409 14679
= 14680 1
+ 14035 14677
+ 64 14682
+ 14060 14679
+ 14056 14684
= 14685 14075
+ 14060 14082
+ 14058 14089
= 14687 14688
+ 14150 1
+ 5 14690
= 14153 14691
all 14692
spec 34 14035 2105
spec 14693 14033 14694
spec 14689 14038 14695
refl 14683
law 14697
subst 14686 14682 14532 14696 14698
spec 14412 14677 14413
subst 14681 14683 14533 14699 14700
* 14523 14099
+ 14417 14702
* 5 14456
* 14527 14456
+ 14704 14705
= 14706 1
+ 14407 14702
+ 14409 14705
= 14709 14410
= 14705 1
* 14523 5
* 14523 14034
+ 14712 14713
* 14527 17
* 14527 14059
+ 14715 14716
= 14717 1
+ 14033 14713
+ 14058 14716
= 14720 14082
= 14716 1
* 112 14034
* 1 14723
* 127 14059
* 5 14725
= 14726 59
= 14725 1
* 479 112
* 14027 127
= 14730 13895
refl 14729
law 14732
subst 14731 479 14034 14428 14733
= 1 14730
* 14027 1
* 127 423
= 14736 14737
all 13917
spec 86 112 2105
spec 14739 17 14740
spec 14738 112 14741
subst 14735 14729 14723 14742 14733
subst 14728 14729 14275 14734 14743
subst 14728 14275 14037 14289 14744
refl 14724
law 14746
subst 14727 14723 14037 14745 14747
* 14527 1
* 5 13903
= 14749 14750
spec 85 112 13900
spec 14751 14034 14752
subst 14722 14724 14038 14748 14753
refl 14719
law 14755
subst 14721 14713 14038 14754 14756
+ 1 14716
= 14717 14758
= 14715 1
* 1 148
* 5 146
= 14762 59
spec 14426 5 14427
refl 14761
law 14765
subst 14763 148 14032 14764 14766
spec 14751 5 14752
subst 14760 14761 14033 14767 14768
refl 14714
law 14770
subst 14759 14712 14033 14769 14771
subst 14718 14719 14677 14757 14772
* 14527 25
+ 14715 14749
= 14774 14775
* 17 262
* 14777 8
* 14777 5
* 14777 1
+ 14779 14780
= 14778 14781
all 14782
spec 74 14523 2105
spec 14783 5 14784
spec 14776 14034 14785
subst 14711 14714 14677 14773 14786
refl 14708
law 14788
subst 14710 14702 14677 14787 14789
+ 1 14705
= 14706 14791
refl 14703
law 14793
subst 14792 14417 14407 14422 14794
subst 14707 14708 14678 14790 14795
* 14528 1
+ 59 14749
= 14797 14798
spec 79 14523 13495
spec 14799 14099 14800
subst 14676 14703 14678 14796 14801
subst 14676 14678 14533 14701 14802
refl 14673
law 14804
subst 14675 14667 14533 14803 14805
+ 1 14670
= 14671 14807
= 14669 1
* 51 14034
+ 217 14810
* 51 14059
+ 8441 14812
= 14813 1
+ 5 14810
+ 17 14812
= 14816 25
spec 56 14034 2105
refl 14815
law 14819
subst 14817 14810 14034 14818 14820
+ 1 14812
= 14813 14822
spec 56 5 2105
refl 14811
law 14825
subst 14823 217 5 14824 14826
subst 14814 14815 14099 14821 14827
* 51 25
+ 8441 55
= 14829 14830
* 51 8
+ 217 55
= 14832 14833
all 14834
spec 74 51 2105
spec 14835 5 14836
spec 14831 14034 14837
subst 14809 14811 14099 14828 14838
refl 14668
law 14840
subst 14808 14666 14099 14839 14841
subst 14672 14673 14534 14806 14842
* 14529 1
+ 55 14797
= 14844 14845
spec 13580 14524 13581
spec 14846 14099 14847
subst 14531 14668 14534 14843 14848
subst 14531 14534 14454 14665 14849
* 14525 573
* 14529 14028
= 14852 14844
refl 14851
law 14854
subst 14853 573 14099 14432 14855
* 1 14028
= 14029 14857
= 781 1
+ 14524 51
+ 14528 51
= 14861 1
+ 51 14523
+ 1 14863
+ 5 216
= 14865 2617
spec 34 1 2105
spec 33 51 14867
spec 14866 14523 14868
+ 14523 51
+ 1 14870
+ 14527 51
+ 5 14872
= 14873 8
+ 14527 1
+ 1 14527
= 14875 14876
spec 15 14523 2105
spec 14877 51 14878
refl 14871
law 14880
subst 14874 14870 14863 14879 14881
+ 14528 1
+ 5 14875
= 14883 14884
spec 22 14523 13365
spec 14885 51 14886
subst 14862 14871 14864 14882 14887
subst 14862 14864 14525 14869 14888
s 14524
= 1 14861
+ 14524 0
s 14892
+ 14528 0
s 14894
= 14895 193
add0 14524
law 14897
refl 14893
law 14899
subst 14896 14892 14524 14898 14900
addS 14524 0
law 14902
subst 14862 14893 14890 14901 14903
refl 14860
law 14905
subst 14891 14860 14890 14904 14906
= 781 193
= 683 1
* 2538 1
* 2603 5
= 14911 1
+ 55 423
+ 217 14250
= 14914 1
+ 1 423
+ 5 14250
= 14917 8
spec 14426 1 14427
refl 14916
law 14920
subst 14918 423 14523 14919 14921
+ 1 14250
= 14914 14923
refl 14913
law 14925
subst 14924 55 1 13962 14926
subst 14915 14916 14524 14922 14927
* 2603 1
+ 55 13903
= 14929 14930
spec 13580 112 13581
spec 14931 1 14932
subst 14912 14913 14524 14928 14933
= 683 64
refl 358
law 14936
subst 14935 249 2538 2562 14937
subst 14909 14910 14524 14934 14938
refl 572
law 14940
subst 14908 358 14524 14939 14941
subst 14859 14890 14860 14907 14942
subst 14859 14860 14525 14889 14943
refl 574
law 14945
subst 14858 572 14525 14944 14946
subst 14522 14851 14526 14856 14947
subst 14522 14526 14454 14850 14948
refl 575
law 14950
subst 14521 574 14454 14949 14951
subst 14031 14455 14044 14520 14952
subst 14031 14044 579 14450 14953
gen 14954
gen 14955
gen 14956
gen 14957
mp 584 14026 14958
intro 14959
imp 553 12810
all 14961
imp 14962 89
all 14963
imp 14964 89
imp 204 14965
all 14966
spec 14966 1 2105
spec 92 1 2105
mp 92 14968 14969
intro 14970
imp 357 12810
all 14972
imp 14973 89
all 14974
imp 14975 89
imp 509 14976
imp 14966 14977
all 14978
= 7 0
imp 14980 89
all 14981
imp 14982 89
imp 14983 562
all 14984
imp 14985 89
all 14986
imp 14987 89
imp 97 14988
ind 14966
* 6 112
s 14991
* 14992 1
* 373 0
s 14994
= 14993 14995
imp 14996 89
all 14997
imp 14998 89
imp 14983 14999
all 15000
spec 14986 0 2105
spec 181 1 2105
imp 97 186
imp 11403 15004
imp 108 1576
imp 1730 15006
all 15007
spec 125 193 2105
spec 15008 0 15009
spec 15005 1 15010
mp 14983 15011 2105
mp 97 15012 2907
mp 180 15003 15013
intro 15014
dne 15015
intro 15016
gen 15017
mp 15001 15002 15018
intro 15019
intro 15020
mp 14989 14990 15021
spec 12027 5 12028
mp 102 15023 12030
mp 509 15024 2105
mp 204 2105 15025
= 7 676
imp 15027 89
all 15028
imp 15029 89
* 11527 17
s 15031
= 12820 15032
imp 15033 89
all 15034
imp 15035 89
imp 15030 15036
all 15037
imp 15038 89
all 15039
imp 15040 89
* 514 5
= 15042 13000
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
all 15047
= 113 112
imp 15049 89
all 15050
imp 15051 89
* 629 5
= 15053 13011
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
all 15058
imp 15059 89
imp 6148 15060
imp 6306 15061
imp 11525 15062
imp 11518 15063
imp 1706 11571
imp 414 15065
all 15066
* 800 5
s 13036
= 15068 15069
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
all 15074
imp 15075 89
imp 509 15076
imp 1710 15077
imp 15067 15078
imp 4496 15079
all 15080
= 216 634
imp 15082 89
all 15083
imp 15084 89
= 59 805
imp 15086 89
all 15087
imp 15088 89
imp 494 15089
imp 414 15090
all 15091
* 833 5
* 9243 1
s 15094
= 15093 15095
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
all 15100
imp 15101 89
imp 509 15102
imp 505 15103
imp 15092 15104
imp 15085 15105
all 15106
all 15107
spec 530 112 2105
spec 15108 17 15109
spec 15081 17 15110
spec 15064 5 15111
mp 490 15112 2105
mp 501 15113 2105
spec 92 17 2105
mp 15052 15114 15115
mp 855 15116 2105
= 7 678
imp 15118 89
all 15119
imp 15120 89
* 13129 17
s 15122
= 13161 15123
imp 15124 89
all 15125
imp 15126 89
imp 15121 15127
all 15128
imp 15129 89
all 15130
imp 15131 89
= 7 1193
imp 15133 89
all 15134
imp 15135 89
* 11777 1
* 11808 17
s 15138
= 15137 15139
imp 15140 89
all 15141
imp 15142 89
imp 15136 15143
all 15144
imp 15145 89
all 15146
imp 15147 89
* 127 15123
+ 15149 17
* 13129 15150
s 15151
= 13161 15152
imp 15153 89
all 15154
imp 15155 89
imp 15121 15156
all 15157
* 17 13000
+ 15159 1
spec 15146 15160 2105
* 833 1
= 15162 5
imp 15163 89
all 15164
imp 15165 89
s 13236
* 12869 15167
* 112 15167
+ 15169 5
* 11527 15170
s 15171
= 1 15152
* 13129 1
s 15174
* 127 15175
+ 15176 1
* 13129 15177
s 15178
* 13131 15175
= 15179 15180
* 11808 1
s 15182
* 5 15183
+ 15184 1
* 11808 15185
s 15186
* 11808 5
s 15188
* 15189 15183
= 15187 15190
all 15191
spec 541 11527 2105
spec 15192 112 15193
spec 15181 5 15194
refl 15172
law 15196
subst 15173 15172 15168 15195 15197
imp 7175 89
* 13131 15123
= 13161 15200
imp 15201 89
all 15202
imp 15203 89
* 11808 262
s 15205
= 15162 15206
imp 15207 89
all 15208
imp 15209 89
* 15206 5
= 15162 15211
imp 15212 89
all 15213
imp 15214 89
imp 15210 15215
= 13081 17
imp 15217 89
all 15218
imp 15219 89
= 13081 69
imp 15221 89
all 15222
imp 15223 89
imp 15220 15224
all 15225
* 193 627
s 15227
spec 434 15228 2105
spec 15226 12869 15229
spec 15216 15167 15230
= 7 262
imp 15232 89
all 15233
imp 15234 89
= 15137 15206
imp 15236 89
all 15237
imp 15238 89
imp 13158 15239
spec 15240 1 2105
spec 209 127 12762
spec 437 1 2105
spec 436 127 15243
mp 15121 15244 2105
mp 1049 15242 15245
mp 15199 15246 2105
mp 15235 15241 15247
mp 13165 15231 15248
mp 15204 2105 15249
intro 15250
* 11808 112
s 15252
* 15206 15253
= 15137 15254
imp 15255 89
all 15256
imp 15257 89
subst 2825 1 127 2105 2827
* 1193 805
s 15260
* 15261 1
= 15262 5
imp 15263 89
all 15264
imp 15265 89
* 15167 12869
= 1 15200
* 13131 1
* 1 13131
= 15269 15270
spec 66 12869 2105
spec 15271 15167 15272
refl 15168
law 15274
subst 15268 15168 15267 15273 15275
* 9194 1
= 15277 15123
imp 15278 89
all 15279
imp 15280 89
= 15262 15253
imp 15282 89
all 15283
imp 15284 89
* 15253 5
= 15262 15286
imp 15287 89
all 15288
imp 15289 89
imp 15285 15290
* 873 838
s 15292
* 15293 1
= 15294 17
imp 15295 89
all 15296
imp 15297 89
= 15294 69
imp 15299 89
all 15300
imp 15301 89
imp 15298 15302
all 15303
spec 434 9142 2105
spec 15304 15167 15305
spec 15291 12869 15306
* 9142 17
= 15308 15167
spec 15279 17 2105
mp 15309 15310 2105
intro 15311
mp 15281 15307 15312
subst 15266 15267 15168 15276 15313
subst 15258 127 1 15259 15314
mp 15204 2105 15315
intro 15316
mp 15199 15251 15317
intro 15318
dne 15319
subst 15166 15168 15172 15198 15320
intro 15321
gen 15322
mp 15158 15161 15323
intro 15324
mp 15148 2105 15325
intro 15326
gen 15327
mp 15045 2105 15328
intro 15329
dne 15330
mp 15132 2105 15331
intro 15332
gen 15333
mp 15048 15117 15334
intro 15335
dne 15336
mp 15041 2105 15337
intro 15338
gen 15339
mp 14964 15026 15340
intro 15341
dne 15342
intro 15343
intro 15344
gen 15345
mp 14979 15022 15346
mp 14967 14971 15347
intro 15348
intro 15349
gen 15350
gen 15351
mp 571 14960 15352
intro 15353
s 148
* 17 15355
+ 15356 5
* 112 15357
s 15358
= 15359 1
* 17 17
* 5 15361
* 1 15362
* 1 17
+ 15364 14056
+ 15363 15365
+ 51 15366
s 479
* 15368 15355
= 1 15369
= 15369 1
+ 51 14056
+ 51 15364
* 15372 15373
+ 51 14034
+ 51 14032
* 15375 15376
= 15377 1
+ 15363 14056
+ 15373 15379
* 5 14037
+ 15381 14034
+ 15376 15382
= 15383 1
+ 15364 15379
+ 51 15385
+ 14032 15382
+ 51 15387
= 15388 216
+ 15381 1
+ 14032 15390
+ 14032 1
+ 15381 15392
= 15391 15393
+ 14057 8
+ 14057 1
+ 5 15396
= 15395 15397
all 15398
spec 34 15364 2105
spec 15399 15363 15400
spec 15394 14056 15401
refl 15386
law 15403
subst 15389 15385 15366 15402 15404
+ 15376 1
+ 51 15392
= 15406 15407
spec 2619 15364 2620
spec 15408 15379 15409
subst 15384 15386 15367 15405 15410
* 51 15373
* 14056 15373
+ 15412 15413
* 51 15376
* 14034 15376
+ 15415 15416
= 15417 1
+ 15373 15413
+ 15376 15416
= 15420 15406
= 15416 1
+ 14056 15363
+ 14034 1
+ 1 14034
= 15424 15425
spec 15 14056 2105
spec 15426 15363 15427
* 14056 15364
+ 14347 15429
* 14034 51
* 14034 14032
+ 15431 15432
= 15433 1
+ 14056 15429
+ 14034 15432
= 15436 15424
= 15432 1
* 1 15361
* 5 15439
* 5 14036
* 17 15441
= 15442 1
* 64 15361
spec 14356 15361 14357
* 59 15361
* 69 14036
* 1 14036
= 15447 15448
= 70 15364
spec 66 5 2105
spec 15450 1 15451
refl 15446
law 15453
subst 15449 59 64 15452 15454
= 1 15447
* 148 1
* 112 59
= 15457 15458
all 15459
spec 86 5 2105
spec 15460 1 15461
spec 84 15361 15462
subst 15456 15446 15440 15463 15454
subst 15443 15446 15444 15455 15464
subst 15443 15444 15363 15445 15465
* 17 15364
* 5 15467
* 112 14032
* 17 15469
= 15470 70
= 15469 1
* 15364 17
* 14032 1
* 5 423
= 15474 15475
spec 85 17 13900
spec 15476 17 15477
* 70 17
* 148 112
= 15480 14523
= 423 14523
spec 66 17 2105
spec 15482 1 15483
refl 15479
law 15485
subst 15481 70 15364 15484 15486
= 1 15480
spec 14286 1 14287
spec 15459 17 15489
subst 15488 15479 15467 15490 15486
subst 15472 15479 15473 15487 15491
subst 15472 15473 15439 15478 15492
refl 15468
law 15494
subst 15471 15467 15439 15493 15495
* 17 423
= 14374 15497
spec 15460 17 15461
spec 15498 15364 15499
subst 15438 15468 15440 15496 15500
subst 15438 15440 15363 15466 15501
refl 15435
law 15503
subst 15437 15429 15363 15502 15504
+ 1 15432
= 15433 15506
spec 53 14056 2105
refl 15430
law 15509
subst 15507 14347 14056 15508 15510
subst 15434 15435 15423 15505 15511
* 14034 216
+ 15431 14374
= 15513 15514
* 14059 8
* 14059 5
+ 15517 14280
= 15516 15518
all 15519
spec 74 14056 2105
spec 15520 51 15521
spec 15515 15364 15522
subst 15422 15430 15423 15512 15523
subst 15422 15423 15379 15428 15524
refl 15419
law 15526
subst 15421 15413 15379 15525 15527
+ 1 15416
= 15417 15529
= 15415 1
* 51 51
* 51 15364
+ 15532 15533
* 51 14032
+ 15532 15535
= 15536 1
+ 51 15533
+ 51 15535
= 15539 216
spec 56 15364 2105
refl 15538
law 15542
subst 15540 15533 15364 15541 15543
+ 1 15535
= 15536 15545
spec 56 51 2105
refl 15534
law 15548
subst 15546 15532 51 15547 15549
subst 15537 15538 15373 15544 15550
* 51 216
+ 15532 55
= 15552 15553
spec 14835 51 14836
spec 15554 15364 15555
subst 15531 15534 15373 15551 15556
refl 15414
law 15558
subst 15530 15412 15373 15557 15559
subst 15418 15419 15380 15528 15560
* 15375 1
+ 55 14374
= 15562 15563
spec 13580 14056 13581
spec 15564 15373 15565
subst 15378 15414 15380 15561 15566
subst 15378 15380 15367 15411 15567
* 15372 532
* 15375 15355
= 15570 15562
= 15355 1
+ 15364 51
+ 1 14032
= 15392 15574
spec 15 15364 2105
spec 15575 51 15576
s 15364
+ 14032 51
= 1 15579
= 15579 1
+ 15364 0
s 15582
+ 14032 0
s 15584
= 15585 193
add0 15364
law 15587
refl 15583
law 15589
subst 15586 15582 15364 15588 15590
addS 15364 0
law 15592
subst 15581 15583 15578 15591 15593
refl 15573
law 15595
subst 15580 15573 15578 15594 15596
= 15355 193
refl 532
law 15599
subst 15598 70 15364 15484 15600
subst 15572 15578 15573 15597 15601
subst 15572 15573 15373 15577 15602
refl 15569
law 15604
subst 15571 532 15373 15603 15605
* 1 15355
= 15369 15607
= 15368 1
+ 14056 51
spec 15426 51 15427
s 14056
+ 14034 51
= 1 15613
= 15613 1
+ 14056 0
s 15616
+ 14034 0
s 15618
= 15619 193
add0 14056
law 15621
refl 15617
law 15623
subst 15620 15616 14056 15622 15624
addS 14056 0
law 15626
subst 15615 15617 15612 15625 15627
refl 15610
law 15629
subst 15614 15610 15612 15628 15630
= 15368 193
spec 15482 5 15483
refl 537
law 15634
subst 15632 69 14056 15633 15635
subst 15609 15612 15610 15631 15636
subst 15609 15610 15372 15611 15637
refl 538
law 15639
subst 15608 537 15372 15638 15640
subst 15371 15569 15374 15606 15641
subst 15371 15374 15367 15568 15642
subst 15370 538 15367 15643 15640
+ 15366 51
+ 14032 14034
+ 15381 15646
+ 15647 51
= 15648 1
+ 51 15365
+ 15363 15650
+ 15381 216
+ 51 15390
= 15652 15653
* 17 14062
+ 15655 8
+ 15655 1
+ 5 15657
= 15656 15658
all 15659
spec 34 15363 2105
spec 15660 51 15661
spec 15654 15365 15662
+ 15365 51
+ 15363 15664
+ 15646 51
+ 15381 15666
= 15667 15390
= 15666 1
+ 15364 15372
+ 14032 216
= 15671 15407
spec 15399 51 15400
spec 15672 14056 15673
+ 15364 15610
+ 14032 15613
= 15676 15392
refl 15675
law 15678
subst 15677 15610 15372 15611 15679
+ 15646 1
+ 14032 15424
= 15681 15682
+ 14057 5
+ 15684 1
= 15685 15395
all 15686
spec 23 15364 2105
spec 15687 14056 15688
spec 15683 51 15689
subst 15669 15675 15670 15680 15690
subst 15669 15670 15650 15674 15691
refl 15665
law 15693
subst 15668 15664 15650 15692 15694
+ 15647 1
+ 15381 15681
= 15696 15697
+ 15655 5
+ 15699 1
= 15700 15656
all 15701
spec 23 15363 2105
spec 15702 15365 15703
spec 15698 51 15704
subst 15649 15665 15651 15695 15705
subst 15649 15651 15367 15663 15706
s 15366
= 1 15648
+ 15366 0
s 15710
+ 15647 0
s 15712
= 15713 193
add0 15366
law 15715
refl 15711
law 15717
subst 15714 15710 15366 15716 15718
addS 15366 0
law 15720
subst 15649 15711 15708 15719 15721
refl 15645
law 15723
subst 15709 15645 15708 15722 15724
= 15359 193
= 15358 1
* 1 14056
+ 15728 5
+ 1 15729
* 17 15730
* 5 14034
+ 15732 17
+ 5 15733
* 112 15734
= 15735 1
* 17 15729
+ 70 15737
* 112 15733
+ 148 15739
= 15740 1
+ 15364 15737
+ 14032 15739
= 15743 15392
= 15739 1
* 17 15728
+ 15746 69
* 112 15732
+ 15748 479
= 15749 1
+ 15363 69
+ 15381 479
= 15752 15390
refl 15751
law 15754
subst 15753 69 14056 15633 15755
+ 1 479
= 15749 15757
= 15748 1
* 17 14056
* 1 15760
* 5 14723
= 15762 59
= 14723 1
* 14056 17
spec 15498 17 15499
* 69 17
= 14729 14523
refl 15767
law 15769
subst 15768 69 14056 15633 15770
= 1 14729
* 479 1
* 112 70
= 15773 15774
spec 14286 5 14287
spec 15775 17 15776
subst 15772 15767 15760 15777 15770
subst 15764 15767 15765 15771 15778
subst 15764 15765 15362 15766 15779
refl 15761
law 15781
subst 15763 15760 15362 15780 15782
* 15364 14056
spec 15476 14056 15477
* 70 14056
* 148 14034
= 15787 14035
refl 15786
law 15789
subst 15788 70 15364 15484 15790
= 1 15787
spec 15459 14056 15489
subst 15792 15786 15746 15793 15790
subst 15759 15786 15784 15791 15794
subst 15759 15784 15761 15785 15795
subst 15759 15761 15363 15783 15796
refl 15747
law 15798
subst 15758 15746 15363 15797 15799
subst 15750 15751 15379 15756 15800
+ 15732 1
* 112 15802
+ 15748 423
= 15803 15804
spec 14253 15728 14254
spec 15805 5 15806
subst 15745 15747 15379 15801 15807
refl 15742
law 15809
subst 15744 15737 15379 15808 15810
+ 1 15739
= 15740 15812
refl 15738
law 15814
subst 15813 70 15364 15484 15815
subst 15741 15742 15385 15811 15816
spec 14253 1 14254
spec 13431 15729 15818
subst 15736 15738 15385 15817 15819
subst 15736 15385 15366 15402 15820
= 15358 423
= 15357 1
+ 15729 1
+ 15733 5
= 15825 1
+ 15728 13
+ 15732 8
+ 5 15802
= 15828 15829
* 17 14059
+ 15831 8
+ 15831 1
+ 5 15833
= 15832 15834
all 15835
spec 34 15728 2105
spec 15836 1 15837
spec 15830 5 15838
+ 15728 8
+ 15732 18
= 15841 15802
refl 15840
law 15843
subst 15842 8 13 13617 15844
+ 15733 1
+ 15732 25
= 15846 15847
+ 15831 5
+ 15849 1
= 15850 15832
all 15851
spec 23 15728 2105
spec 15852 5 15853
spec 15848 1 15854
subst 15826 15840 15827 15845 15855
subst 15826 15827 15730 15839 15856
= 15357 13
= 15356 1
* 5 15373
* 17 15376
= 15861 1
+ 5 15728
spec 12785 15728 12786
* 5 15364
+ 13415 15865
* 17 14032
+ 13418 15867
= 15868 1
+ 5 15865
+ 17 15867
= 15871 25
= 15867 1
* 64 17
spec 14356 17 14357
* 59 17
* 69 112
= 15877 14523
refl 15876
law 15879
subst 15878 59 64 15452 15880
= 1 15877
spec 84 17 15462
subst 15882 15876 15865 15883 15880
subst 15873 15876 15874 15881 15884
subst 15873 15874 15728 15875 15885
refl 15870
law 15887
subst 15872 15865 15728 15886 15888
+ 1 15867
= 15868 15890
refl 15866
law 15892
subst 15891 13415 5 13441 15893
subst 15869 15870 15863 15889 15894
spec 13448 15364 13449
subst 15862 15866 15863 15895 15896
subst 15862 15863 15729 15864 15897
= 15356 70
refl 533
law 15900
subst 15899 532 15373 15603 15901
subst 15859 15860 15729 15898 15902
refl 534
law 15904
subst 15858 533 15729 15903 15905
subst 15823 15824 15730 15857 15906
refl 535
law 15908
subst 15822 534 15730 15907 15909
subst 15727 15731 15366 15821 15910
refl 536
law 15912
subst 15726 535 15366 15911 15913
subst 15360 15708 15645 15725 15914
subst 15360 15645 15367 15707 15915
subst 15360 15367 538 15644 15916
gen 15917
gen 15918
gen 15919
mp 542 15354 15920
intro 15921
* 7695 5
* 9142 1
s 15924
= 15923 15925
imp 15926 89
all 15927
imp 15928 89
imp 15929 89
all 15930
imp 15931 89
= 58 262
imp 15933 89
all 15934
spec 11524 193 2105
spec 329 1 2105
mp 329 15936 15937
imp 750 186
imp 11369 15939
spec 15008 17 15009
spec 15940 112 15941
+ 193 5
= 15943 17
spec 551 5 2105
+ 6 17
= 15946 1
+ 51 13
+ 168 5
= 1 15949
= 15949 1
+ 5850 5
= 15952 1
+ 51 18
= 15954 216
refl 2617
law 15956
subst 15955 8 13 13617 15957
+ 5850 1
+ 51 25
= 15959 15960
spec 2619 5 2620
spec 15961 1 15962
subst 15953 2617 15948 15958 15963
= 15949 13
spec 12785 51 12786
= 1 5873
= 5873 1
= 5880 193
add0 5
law 15970
refl 4456
law 15972
subst 15969 4455 5 15971 15973
addS 5 0
law 15975
subst 15968 4456 6 15974 15976
refl 1545
law 15978
subst 15967 1545 6 15977 15979
subst 6002 1545 2615 15966 15980
refl 7
law 15982
subst 15965 6 2615 15981 15983
subst 15951 2616 15948 15964 15984
subst 15950 7 15948 15985 15983
+ 216 5
spec 2618 5 4428
= 15946 42
refl 15943
law 15990
subst 15989 193 216 4469 15991
subst 15947 15987 15948 15988 15992
subst 15947 15948 7 15986 15993
subst 15947 7 17 2105 15994
mp 15944 15945 15995
intro 15996
mp 553 15942 15997
mp 4834 15998 2105
mp 6148 15938 15999
* 7778 5
s 15277
= 16001 16002
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
all 16007
imp 16008 89
* 7695 1
* 7694 7694
* 7694 16011
s 16012
= 16010 16013
imp 16014 89
all 16015
= 216 7694
imp 16017 89
all 16018
imp 16019 89
spec 477 510 2105
= 216 683
imp 16022 89
all 16023
imp 16024 89
imp 414 16025
imp 12948 16026
spec 421 168 2105
spec 16027 262 16028
mp 6178 16029 12979
mp 4496 16030 2105
mp 16020 16021 16031
* 7833 5
s 15262
= 16033 16034
imp 16035 89
all 16036
imp 16037 89
imp 16038 89
all 16039
imp 16040 89
* 676 17
* 676 7777
* 16042 16043
+ 16044 5
* 7778 16045
= 16046 16002
imp 16047 89
all 16048
imp 16049 89
* 249 7694
* 2505 16051
+ 16052 1
spec 16039 16053 2105
* 7695 16053
* 9142 16052
s 16056
= 16055 16057
spec 16048 16052 2105
= 16046 1
* 7695 16052
+ 16061 16010
* 7778 16044
+ 16063 16001
= 16064 1
+ 16061 16013
* 7777 7777
* 7777 16067
s 16068
+ 16063 16069
= 16070 1
* 628 16052
s 16072
+ 16061 16073
* 9729 16044
s 16075
+ 16063 16076
= 16077 1
+ 7695 628
* 16079 16052
s 16080
+ 7778 9729
* 16082 16044
s 16083
* 1 16044
s 16085
= 16084 16086
= 1 9194
= 9194 1
+ 249 168
* 16090 627
s 16091
+ 676 249
* 16093 634
s 16094
= 16095 1
+ 7694 628
s 16097
= 1 16082
+ 7778 1
+ 7777 1
s 16101
= 16100 16102
spec 11 7694 2105
spec 16103 628 16104
refl 16079
law 16106
subst 16099 16079 16098 16105 16107
= 16095 193
* 16093 1
+ 686 358
= 16110 16111
+ 678 5
* 16113 1
+ 12238 59
= 16114 16115
all 16116
spec 80 249 2105
spec 16117 168 16118
spec 16112 627 16119
refl 16092
law 16121
subst 16109 16091 16097 16120 16122
subst 16096 16098 16079 16108 16123
* 1 634
s 16125
= 9194 16126
+ 249 17
s 16128
= 1 16093
addS 249 17
law 16131
refl 16090
law 16133
subst 16130 16090 16129 16132 16134
+ 676 112
= 1 16136
refl 16128
law 16138
subst 16137 16128 127 2105 16139
subst 6501 127 16128 16140 6503
subst 13588 16129 16090 16135 16141
refl 9142
law 16143
subst 16127 676 16090 16142 16144
subst 16089 16092 16079 16124 16145
subst 16088 9142 16079 16146 16144
refl 16081
law 16148
subst 16087 16079 9142 16147 16149
+ 16061 16072
s 16151
+ 16063 16075
s 16153
= 16154 193
= 1 16083
* 16082 1
* 7778 1
* 9729 1
+ 16158 16159
= 16157 16160
+ 7833 5
* 16162 1
* 7833 1
+ 16164 59
= 16163 16165
all 16166
spec 80 7695 2105
spec 16167 628 16168
spec 16161 16052 16169
refl 16080
law 16171
subst 16156 16080 16151 16170 16172
refl 16152
law 16174
subst 16155 16151 16080 16173 16175
addS 16061 16072
law 16177
subst 16078 16152 16081 16176 16178
subst 16078 16081 16057 16150 16179
+ 16063 193
= 16070 16181
= 1 16075
= 16075 1
* 168 2505
* 627 16051
* 16185 16186
* 634 16043
* 1 16188
= 16189 16068
* 249 16042
= 1 16191
= 16191 1
* 168 5
* 249 16194
* 249 17
* 676 16196
= 16197 686
refl 16195
law 16199
subst 16198 16194 627 2105 16200
+ 15732 14032
+ 14056 16202
+ 5 16203
= 1 16197
= 16197 1
+ 5 14056
* 2538 16207
* 2603 14039
= 16209 1
+ 16207 16202
+ 14039 1
+ 17 15424
= 16212 16213
spec 13322 14056 13323
spec 16214 16202 16215
* 51 16207
* 112 16207
+ 16217 16218
* 51 14039
* 127 14039
+ 16220 16221
= 16222 1
+ 16207 16218
+ 14039 16221
= 16225 16212
= 16221 1
+ 14032 15732
+ 1 14057
= 15396 16229
spec 15 14032 2105
spec 16230 15732 16231
* 112 14056
+ 148 16233
* 127 14034
+ 146 16235
= 16236 1
+ 14032 16233
+ 14057 16235
= 16239 15396
= 16235 1
* 5 479
* 17 14027
= 16243 70
refl 16242
law 16245
subst 16244 479 14034 14428 16246
* 14032 17
* 14057 1
* 17 13903
= 16249 16250
spec 15460 112 15461
spec 16251 17 16252
* 148 17
* 146 112
= 16255 14523
refl 16254
law 16257
subst 16256 148 14032 14764 16258
= 1 16255
* 146 1
* 127 70
= 16261 16262
spec 14739 5 14740
spec 16263 17 16264
subst 16260 16254 16233 16265 16258
subst 16241 16254 16248 16259 16266
subst 16241 16248 16242 16253 16267
subst 16241 16242 15732 16247 16268
refl 16238
law 16270
subst 16240 16233 15732 16269 16271
+ 1 16235
= 16236 16273
refl 16234
law 16275
subst 16274 148 14032 14764 16276
subst 16237 16238 16228 16272 16277
* 127 25
+ 146 13903
= 16279 16280
* 262 8
+ 13905 13574
= 16282 16283
all 16284
spec 74 112 2105
spec 16285 5 16286
spec 16281 14056 16287
subst 16227 16234 16228 16278 16288
subst 16227 16228 16202 16232 16289
refl 16224
law 16291
subst 16226 16218 16202 16290 16292
+ 1 16221
= 16222 16294
= 16220 1
* 51 14056
+ 217 16297
+ 8441 14810
= 16299 1
+ 5 16297
+ 17 14810
= 16302 25
spec 56 14056 2105
refl 16301
law 16305
subst 16303 16297 14056 16304 16306
+ 1 14810
= 16299 16308
refl 16298
law 16310
subst 16309 217 5 14824 16311
subst 16300 16301 16207 16307 16312
spec 14831 14056 14837
subst 16296 16298 16207 16313 16314
refl 16219
law 16316
subst 16295 16217 16207 16315 16317
subst 16223 16224 16211 16293 16318
spec 14931 16207 14932
subst 16210 16219 16211 16319 16320
subst 16210 16211 16204 16216 16321
* 2538 16194
* 2603 16196
= 16324 14929
= 16196 1
* 5850 5
* 2538 17
= 16328 1
+ 217 69
+ 8441 479
= 16331 1
+ 5 69
+ 17 479
= 16334 25
refl 16333
law 16336
subst 16335 69 14056 15633 16337
= 16331 15757
refl 16330
law 16340
subst 16339 217 5 14824 16341
subst 16332 16333 16207 16338 16342
= 14910 14913
spec 13580 17 13581
spec 16344 5 16345
subst 16329 16330 16207 16343 16346
= 16196 15364
refl 16194
law 16349
subst 16348 168 5850 5891 16350
subst 16326 16327 16207 16347 16351
refl 16323
law 16353
subst 16325 16194 16207 16352 16354
* 1 16196
= 16197 16356
subst 16357 249 2538 2562 16200
subst 16206 16323 16208 16355 16358
subst 16206 16208 16204 16322 16359
subst 16205 16195 16204 16360 16200
+ 5 14032
* 5850 16362
+ 17 14057
* 2538 16364
= 16365 1
+ 14056 15732
+ 16362 16367
+ 14034 15831
+ 16364 16369
= 16370 1
+ 14032 16367
+ 5 16372
+ 14057 16369
+ 17 16374
= 16375 25
= 16374 1
+ 14056 16228
+ 14057 15831
+ 14034 16379
= 16380 15424
refl 16378
law 16382
subst 16381 16228 16202 16232 16383
+ 14057 15424
+ 14034 15396
= 16385 16386
+ 14166 8
+ 14166 1
+ 5 16389
= 16388 16390
all 16391
spec 34 14032 2105
spec 16392 14056 16393
spec 16387 15732 16394
subst 16377 16378 16203 16384 16395
refl 16373
law 16397
subst 16376 16372 16203 16396 16398
+ 16364 1
+ 17 15396
= 16400 16401
spec 13322 14032 13323
spec 16402 16367 16403
subst 16371 16373 16204 16399 16404
* 51 16362
* 17 16362
+ 16406 16407
* 51 16364
* 112 16364
+ 16409 16410
= 16411 1
+ 16362 16407
+ 16364 16410
= 16414 16400
= 16410 1
+ 69 15867
* 112 14057
+ 479 16418
= 16419 1
+ 14056 15867
+ 14034 16418
= 16422 15424
= 16418 1
* 14056 112
spec 15498 112 15499
* 479 127
= 16427 13895
refl 15877
law 16429
subst 16428 69 14056 15633 16430
= 1 16427
spec 15775 112 15776
subst 16432 15877 15867 16433 16430
subst 16424 15877 16425 16431 16434
subst 16424 16425 15732 16426 16435
refl 16421
law 16437
subst 16423 15867 15732 16436 16438
+ 1 16418
= 16419 16440
refl 16417
law 16442
subst 16441 69 14056 15633 16443
subst 16420 16421 16367 16439 16444
* 112 25
+ 479 423
= 16446 16447
spec 14253 5 14254
spec 16448 14032 16449
subst 16416 16417 16367 16445 16450
refl 16413
law 16452
subst 16415 16407 16367 16451 16453
+ 1 16410
= 16411 16455
= 16409 1
+ 217 15535
* 51 14057
+ 8441 16459
= 16460 1
+ 5 15535
+ 17 16459
= 16463 25
spec 56 14032 2105
refl 16462
law 16466
subst 16464 15535 14032 16465 16467
+ 1 16459
= 16460 16469
refl 16458
law 16471
subst 16470 217 5 14824 16472
subst 16461 16462 16362 16468 16473
spec 14831 14032 14837
subst 16457 16458 16362 16474 16475
refl 16408
law 16477
subst 16456 16406 16362 16476 16478
subst 16412 16413 16368 16454 16479
spec 16344 16362 16345
subst 16366 16408 16368 16480 16481
subst 16366 16368 16204 16405 16482
* 5850 2505
* 2538 16042
= 16485 14910
= 16042 1
* 2538 5
* 2603 17
= 16489 1
+ 217 148
+ 8441 146
= 16492 1
+ 5 148
+ 17 146
= 16495 25
refl 16494
law 16497
subst 16496 148 14032 14764 16498
+ 1 146
= 16492 16500
refl 16491
law 16502
subst 16501 217 5 14824 16503
subst 16493 16494 16362 16499 16504
spec 14931 5 14932
subst 16490 16491 16362 16505 16506
= 16042 15364
refl 2505
law 16509
subst 16508 249 2538 2562 16510
subst 16487 16488 16362 16507 16511
refl 16484
law 16513
subst 16486 2505 16362 16512 16514
* 1 16042
= 16191 16516
refl 16185
law 16518
subst 16517 168 5850 5891 16519
subst 16193 16484 16363 16515 16520
subst 16193 16363 16204 16483 16521
subst 16193 16204 16195 16361 16522
subst 16193 16195 7694 16201 16523
subst 16192 16185 7694 16524 16519
* 7777 1
= 16526 16068
= 1 16188
= 16188 1
* 627 249
* 16530 7694
* 634 676
* 16532 7777
* 1 7777
= 16533 16534
* 634 1
= 16536 16125
spec 66 627 2105
spec 16537 249 16538
refl 16531
law 16540
subst 16535 16530 7694 16539 16541
= 1 16533
* 16532 1
* 634 686
= 16544 16545
* 805 5
* 16547 1
* 805 59
= 16548 16549
all 16550
spec 86 627 2105
spec 16551 249 16552
spec 16546 7694 16553
subst 16543 16531 16186 16554 16541
subst 16529 16531 16011 16542 16555
refl 16186
law 16557
subst 16528 16186 16011 16556 16558
refl 16012
law 16560
subst 16527 16011 16186 16559 16561
subst 16190 7694 16185 16525 16562
* 16042 1
* 9729 16564
* 16191 16536
= 16565 16566
* 9748 59
* 805 1
* 683 16569
= 16568 16570
all 16571
* 7500 59
* 921 70
= 16573 16574
all 16575
all 16576
spec 485 168 2105
spec 16577 627 16578
spec 16572 2505 16579
spec 16567 16051 16580
subst 16184 16187 16012 16563 16581
refl 16072
law 16583
subst 16183 16072 16012 16582 16584
refl 16066
law 16586
subst 16182 16012 16072 16585 16587
subst 16071 16074 16057 16180 16588
+ 16063 1
= 16064 16590
refl 16062
law 16592
subst 16591 16010 16013 2105 16593
subst 16065 16066 16057 16589 16594
+ 16044 1
* 7778 16596
+ 16063 16158
= 16597 16598
* 7833 8
+ 16033 16164
= 16600 16601
all 16602
spec 74 7695 2105
spec 16603 16052 16604
spec 16599 1 16605
subst 16060 16062 16057 16595 16606
mp 16058 16059 16607
intro 16608
mp 16050 16054 16609
intro 16610
mp 16041 2105 16611
intro 16612
gen 16613
mp 16016 16032 16614
intro 16615
dne 16616
mp 16009 2105 16617
intro 16618
gen 16619
mp 15935 16000 16620
intro 16621
dne 16622
mp 15932 2105 16623
intro 16624
gen 16625
mp 508 2105 16626
intro 16627
dne 16628
intro 16629
intro 16630
intro 16631
intro 16632
gen 16633
gen 16634
gen 16635
gen 16636
mp 531 15922 16637
intro 16638
* 14027 69
= 16640 1
* 112 83
* 112 69
* 127 16643
= 16644 1
* 112 14355
* 146 148
= 1 16647
spec 16263 70 16264
refl 481
law 16650
subst 16648 481 16646 16649 16651
= 16644 13903
= 16643 1
* 17 148
= 1 16655
= 16655 1
= 16655 70
refl 14355
law 16659
subst 16658 70 15364 15484 16660
subst 16657 15865 15728 15886 16661
subst 16656 14355 15728 16662 16660
* 17 64
= 16233 1
* 1 69
= 16242 59
refl 16666
law 16668
subst 16667 69 14056 15633 16669
* 15364 5
spec 15476 5 15477
* 70 5
= 16254 15364
refl 16673
law 16675
subst 16674 70 15364 15484 16676
= 1 16254
spec 15459 5 15489
subst 16678 16673 16664 16679 16676
subst 16665 16673 16671 16677 16680
subst 16665 16671 16666 16672 16681
subst 16665 16666 15728 16670 16682
= 16643 423
refl 83
law 16685
subst 16684 59 64 15452 16686
subst 16654 16664 15728 16683 16687
subst 16654 15728 14355 16663 16688
refl 16642
law 16690
subst 16653 83 14355 16689 16691
subst 16645 16646 481 16652 16692
spec 14738 59 14741
subst 16641 16642 481 16693 16694
gen 16695
gen 16696
gen 16697
gen 16698
mp 486 16639 16699
intro 16700
spec 468 1 2105
mp 414 16702 2105
* 168 1
* 17 15361
s 16705
= 16704 16706
imp 16707 89
all 16708
imp 16709 89
s 59
* 6 16711
= 16712 472
spec 16708 16711 2105
s 64
* 193 16715
* 1 1
* 1 16717
s 16718
= 16716 16719
subst 6678 5 193 2105 6683
* 6 5
s 16722
* 4413 16723
= 16724 1
+ 16717 16718
+ 16717 16726
+ 16717 16727
+ 1 16728
+ 1 16729
+ 1 16730
+ 51 16731
+ 51 16732
* 193 193
* 193 16734
s 16735
* 6 6
* 6 16737
s 16738
= 1 16739
= 16739 1
+ 16732 51
+ 470 471
+ 470 16743
+ 470 16744
+ 5 16745
+ 5 16746
+ 5 16747
+ 51 16748
+ 16749 51
= 16750 1
+ 16731 51
+ 51 16752
+ 16748 51
+ 51 16754
= 16755 216
= 16754 1
+ 51 16730
+ 1 16758
spec 14866 16730 14868
+ 16730 51
+ 1 16761
+ 16747 51
+ 5 16763
= 16764 8
= 16763 1
+ 51 16729
+ 1 16767
spec 14866 16729 14868
+ 16729 51
+ 1 16770
+ 16746 51
+ 5 16772
= 16773 8
= 16772 1
+ 51 16728
+ 1 16776
spec 14866 16728 14868
+ 16728 51
+ 1 16779
+ 16745 51
+ 5 16781
= 16782 8
= 16781 1
+ 51 16727
+ 16717 16785
+ 470 216
+ 470 1
+ 51 16788
= 16787 16789
+ 15361 8
+ 15361 1
+ 5 16792
= 16791 16793
all 16794
spec 34 16717 2105
spec 16795 51 16796
spec 16790 16727 16797
+ 16727 51
+ 16717 16799
+ 16744 51
+ 470 16801
= 16802 16788
= 16801 1
+ 51 16726
+ 16717 16805
spec 16790 16726 16797
+ 16726 51
+ 16717 16808
+ 16743 51
+ 470 16810
= 16811 16788
= 16810 1
+ 51 16718
+ 16717 16814
spec 16790 16718 16797
+ 16718 51
+ 16717 16817
+ 471 51
+ 470 16819
= 16820 16788
+ 471 1
+ 1 471
= 16822 16823
spec 15 16718 2105
spec 16824 51 16825
refl 16818
law 16827
subst 16821 16817 16814 16826 16828
+ 16743 1
+ 470 16822
= 16830 16831
+ 15361 5
+ 16833 1
= 16834 16791
all 16835
spec 23 16717 2105
spec 16836 16718 16837
spec 16832 51 16838
subst 16813 16818 16815 16829 16839
subst 16813 16815 16805 16816 16840
refl 16809
law 16842
subst 16812 16808 16805 16841 16843
+ 16744 1
+ 470 16830
= 16845 16846
spec 16836 16726 16837
spec 16847 51 16848
subst 16804 16809 16806 16844 16849
subst 16804 16806 16785 16807 16850
refl 16800
law 16852
subst 16803 16799 16785 16851 16853
+ 16745 1
+ 470 16845
= 16855 16856
spec 16836 16727 16837
spec 16857 51 16858
subst 16784 16800 16786 16854 16859
subst 16784 16786 16776 16798 16860
refl 16780
law 16862
subst 16783 16779 16776 16861 16863
+ 16746 1
+ 5 16855
= 16865 16866
spec 22 16728 13365
spec 16867 51 16868
subst 16775 16780 16777 16864 16869
subst 16775 16777 16767 16778 16870
refl 16771
law 16872
subst 16774 16770 16767 16871 16873
+ 16747 1
+ 5 16865
= 16875 16876
spec 22 16729 13365
spec 16877 51 16878
subst 16766 16771 16768 16874 16879
subst 16766 16768 16758 16769 16880
refl 16762
law 16882
subst 16765 16761 16758 16881 16883
+ 16748 1
+ 5 16875
= 16885 16886
spec 22 16730 13365
spec 16887 51 16888
subst 16757 16762 16759 16884 16889
subst 16757 16759 16732 16760 16890
refl 16753
law 16892
subst 16756 16752 16732 16891 16893
+ 16749 1
+ 51 16885
= 16895 16896
spec 2619 16731 2620
spec 16897 51 16898
subst 16751 16753 16733 16894 16899
s 16732
= 1 16750
+ 16732 0
s 16903
+ 16749 0
s 16905
= 16906 193
add0 16732
law 16908
refl 16904
law 16910
subst 16907 16903 16732 16909 16911
addS 16732 0
law 16913
subst 16751 16904 16901 16912 16914
refl 16742
law 16916
subst 16902 16742 16901 16915 16917
= 16739 193
= 16738 1
+ 1 16717
+ 1 16921
+ 51 16922
* 216 16923
+ 5 470
+ 5 16925
+ 51 16926
* 2615 16927
= 16928 1
+ 1 16727
+ 16923 16930
+ 5 16744
+ 16927 16932
= 16933 1
+ 16922 16930
+ 51 16935
+ 16926 16932
+ 51 16937
= 16938 216
= 16937 1
+ 16921 16930
+ 1 16941
+ 16925 16932
+ 5 16943
= 16944 8
= 16943 1
+ 16717 16930
+ 1 16947
+ 470 16932
+ 5 16949
= 16950 8
+ 470 8
+ 5 16788
= 16952 16953
spec 16795 1 16796
spec 16954 16727 16955
refl 16948
law 16957
subst 16951 16947 16729 16956 16958
+ 16925 1
= 16960 16953
spec 22 16717 13365
spec 16961 16930 16962
subst 16946 16948 16730 16959 16963
refl 16942
law 16965
subst 16945 16941 16730 16964 16966
+ 16926 1
+ 5 16960
= 16968 16969
spec 22 16921 13365
spec 16970 16930 16971
subst 16940 16942 16731 16967 16972
refl 16936
law 16974
subst 16939 16935 16731 16973 16975
+ 16927 1
+ 51 16968
= 16977 16978
spec 2619 16922 2620
spec 16979 16930 16980
subst 16934 16936 16732 16976 16981
* 51 16923
* 1 16923
+ 16983 16984
* 51 16927
* 5 16927
+ 16986 16987
= 16988 1
+ 16923 16984
+ 16927 16987
= 16991 16977
= 16987 1
* 1 16922
+ 52 16994
* 5 16926
+ 13415 16996
= 16997 1
+ 1 16994
+ 5 16996
= 17000 8
= 16996 1
* 1 16921
+ 16717 17003
* 5 16925
+ 470 17005
= 17006 16788
* 5 8
+ 470 59
= 17008 17009
spec 73 1 13469
spec 17010 16717 17011
refl 17004
law 17013
subst 17007 17003 16726 17012 17014
spec 17010 16921 17011
subst 17002 17004 16727 17015 17016
refl 16999
law 17018
subst 17001 16994 16727 17017 17019
+ 1 16996
= 16997 17021
refl 16995
law 17023
subst 17022 52 1 13477 17024
subst 16998 16999 16930 17020 17025
spec 13484 16922 13485
subst 16993 16995 16930 17026 17027
refl 16990
law 17029
subst 16992 16984 16930 17028 17030
+ 1 16987
= 16988 17032
= 16986 1
* 51 16922
+ 15532 17035
* 51 16926
+ 15532 17037
= 17038 1
+ 51 17035
+ 51 17037
= 17041 216
= 17037 1
* 51 16921
+ 55 17044
* 51 16925
+ 217 17046
= 17047 1
+ 1 17044
+ 5 17046
= 17050 8
= 17046 1
* 51 16717
+ 55 17053
* 51 470
+ 217 17055
= 17056 1
+ 1 17053
+ 5 17055
= 17059 8
spec 56 16717 2105
refl 17058
law 17062
subst 17060 17053 16717 17061 17063
+ 1 17055
= 17056 17065
refl 17054
law 17067
subst 17066 55 1 13962 17068
subst 17057 17058 16921 17064 17069
spec 14835 1 14836
spec 14834 16717 17071
subst 17052 17054 16921 17070 17072
refl 17049
law 17074
subst 17051 17044 16921 17073 17075
+ 1 17046
= 17047 17077
refl 17045
law 17079
subst 17078 55 1 13962 17080
subst 17048 17049 16922 17076 17081
spec 14834 16921 17071
subst 17043 17045 16922 17082 17083
refl 17040
law 17085
subst 17042 17035 16922 17084 17086
+ 1 17037
= 17038 17088
refl 17036
law 17090
subst 17089 15532 51 15547 17091
subst 17039 17040 16923 17087 17092
spec 15554 16922 15555
subst 17034 17036 16923 17093 17094
refl 16985
law 17096
subst 17033 16983 16923 17095 17097
subst 16989 16990 16931 17031 17098
spec 13580 1 13581
spec 13579 16923 17100
subst 16929 16985 16931 17099 17101
subst 16929 16931 16732 16982 17102
* 216 16734
* 2615 16737
= 17105 13577
= 16737 1
* 216 216
* 2615 2615
= 17109 1
+ 216 16921
spec 2618 16921 4428
* 1 216
+ 15552 17113
* 51 2615
* 5 2615
+ 17115 17116
= 17117 1
+ 216 17113
+ 2615 17116
= 17120 2616
= 17116 1
+ 52 16717
+ 13415 470
+ 1 470
= 17124 17125
refl 17123
law 17127
subst 17126 52 1 13477 17128
spec 13484 1 13485
subst 17122 17123 16921 17129 17130
refl 17119
law 17132
subst 17121 17113 16921 17131 17133
+ 1 17116
= 17117 17135
= 17115 1
+ 15532 217
= 17138 1
+ 51 55
+ 51 217
= 17141 216
refl 17140
law 17143
subst 17142 55 1 13962 17144
+ 1 217
= 17138 17146
refl 15553
law 17148
subst 17147 15532 51 15547 17149
subst 17139 17140 216 17145 17150
spec 15554 1 15555
subst 17137 15553 216 17151 17152
refl 17114
law 17154
subst 17136 15552 216 17153 17155
subst 17118 17119 17111 17134 17156
spec 13579 216 17100
subst 17110 17114 17111 17157 17158
subst 17110 17111 16923 17112 17159
* 216 193
* 2615 6
= 17162 13577
refl 17161
law 17164
subst 17163 193 216 4469 17165
* 1 6
= 16737 17167
refl 16734
law 17169
subst 17168 193 216 4469 17170
subst 17107 17161 17108 17166 17171
subst 17107 17108 16923 17160 17172
refl 17104
law 17174
subst 17106 16734 16923 17173 17175
* 1 16737
= 16738 17177
refl 16735
law 17179
subst 17178 193 216 4469 17180
subst 16920 17104 16924 17176 17181
subst 16920 16924 16732 17103 17182
refl 16736
law 17184
subst 16919 16735 16732 17183 17185
subst 16741 16901 16742 16918 17186
subst 16741 16742 16733 16900 17187
subst 16740 16736 16733 17188 17185
+ 51 16921
* 4412 17190
+ 51 2615
+ 51 16925
* 17192 17193
= 17194 1
+ 1 16930
+ 51 17196
+ 17190 17197
+ 5 16932
+ 51 17199
+ 17193 17200
= 17201 1
+ 16921 17197
+ 51 17203
+ 16925 17200
+ 51 17205
= 17206 216
= 17205 1
+ 16717 17197
+ 1 17209
+ 470 17200
+ 5 17211
= 17212 8
= 17211 1
+ 16717 17196
+ 51 17215
+ 470 17199
+ 51 17217
= 17218 216
= 17217 1
spec 16954 16930 16955
subst 17220 16948 16730 16959 17221
refl 17216
law 17223
subst 17219 17215 16730 17222 17224
spec 16790 17196 16797
subst 17214 17216 16758 17225 17226
refl 17210
law 17228
subst 17213 17209 16758 17227 17229
spec 16961 17197 16962
subst 17208 17210 16759 17230 17231
subst 17208 16759 16732 16760 17232
refl 17204
law 17234
subst 17207 17203 16732 17233 17235
+ 17193 1
+ 51 16960
= 17237 17238
spec 2619 16921 2620
spec 17239 17197 17240
subst 17202 17204 16733 17236 17241
* 51 17190
* 216 17190
+ 17243 17244
* 51 17193
* 2615 17193
+ 17246 17247
= 17248 1
+ 17190 17244
+ 17193 17247
= 17251 17237
= 17247 1
+ 1 16726
+ 17190 17254
+ 5 16743
+ 17193 17256
= 17257 1
+ 16921 17254
+ 51 17259
+ 16925 17256
+ 51 17261
= 17262 216
= 17261 1
+ 16717 17254
+ 1 17265
+ 470 17256
+ 5 17267
= 17268 8
spec 16954 16726 16955
refl 17266
law 17271
subst 17269 17265 16930 17270 17272
spec 16961 17254 16962
subst 17264 17266 17196 17273 17274
refl 17260
law 17276
subst 17263 17259 17196 17275 17277
spec 17239 17254 17240
subst 17258 17260 17197 17278 17279
* 1 17190
+ 17243 17281
* 5 17193
+ 17246 17283
= 17284 1
+ 17190 17281
+ 17193 17283
= 17287 17237
= 17283 1
+ 52 17003
+ 13415 17005
= 17291 1
+ 1 17003
+ 5 17005
= 17294 8
refl 17293
law 17296
subst 17295 17003 16726 17012 17297
+ 1 17005
= 17291 17299
refl 17290
law 17301
subst 17300 52 1 13477 17302
subst 17292 17293 17254 17298 17303
spec 13484 16921 13485
subst 17289 17290 17254 17304 17305
refl 17286
law 17307
subst 17288 17281 17254 17306 17308
+ 1 17283
= 17284 17310
= 17246 1
+ 15532 17044
+ 15532 17046
= 17314 1
+ 51 17044
+ 51 17046
= 17317 216
refl 17316
law 17319
subst 17318 17044 16921 17073 17320
= 17314 17077
refl 17313
law 17323
subst 17322 15532 51 15547 17324
subst 17315 17316 17190 17321 17325
spec 15554 16921 15555
subst 17312 17313 17190 17326 17327
refl 17282
law 17329
subst 17311 17243 17190 17328 17330
subst 17285 17286 17255 17309 17331
spec 13579 17190 17100
subst 17253 17282 17255 17332 17333
subst 17253 17255 17197 17280 17334
refl 17250
law 17336
subst 17252 17244 17197 17335 17337
+ 1 17247
= 17248 17339
refl 17245
law 17341
subst 17340 17243 17190 17328 17342
subst 17249 17250 17198 17338 17343
* 17192 1
+ 55 13577
= 17345 17346
spec 13580 216 13581
spec 17347 17190 17348
subst 17195 17245 17198 17344 17349
subst 17195 17198 16733 17242 17350
* 193 1
s 17352
* 4412 17353
* 17192 16723
= 17355 17345
= 16723 1
+ 16921 51
+ 16925 51
= 17359 1
+ 51 16717
+ 1 17361
spec 14866 16717 14868
+ 16717 51
+ 1 17364
+ 470 51
+ 5 17366
= 17367 8
= 16788 17125
spec 15 16717 2105
spec 17369 51 17370
refl 17365
law 17372
subst 17368 17364 17361 17371 17373
spec 16961 51 16962
subst 17360 17365 17362 17374 17375
subst 17360 17362 17190 17363 17376
s 16921
= 1 17359
+ 16921 0
s 17380
+ 16925 0
s 17382
= 17383 193
add0 16921
law 17385
refl 17381
law 17387
subst 17384 17380 16921 17386 17388
addS 16921 0
law 17390
subst 17360 17381 17378 17389 17391
refl 17358
law 17393
subst 17379 17358 17378 17392 17394
= 16723 193
= 16722 1
* 216 1
* 2615 5
= 17399 1
+ 55 16717
+ 217 470
= 17402 17125
refl 17401
law 17404
subst 17403 55 1 13962 17405
spec 13579 1 17100
subst 17400 17401 16921 17406 17407
= 16722 64
refl 17352
law 17410
subst 17409 193 216 4469 17411
subst 17397 17398 16921 17408 17412
refl 17353
law 17414
subst 17396 17352 16921 17413 17415
subst 17357 17378 17358 17395 17416
subst 17357 17358 17190 17377 17417
refl 17354
law 17419
subst 17356 17353 17190 17418 17420
* 1 16723
= 16724 17422
* 3657 17353
refl 17424
law 17425
subst 17423 3657 4412 4474 17426
subst 16725 17354 17191 17421 17427
subst 16725 17191 16733 17351 17428
subst 16725 16733 16736 17189 17429
subst 16720 193 5 16721 17430
mp 16713 16714 17431
intro 17432
mp 16710 2105 17433
intro 17434
gen 17435
mp 196 16703 17436
intro 17437
dne 17438
intro 17439
gen 17440
mp 478 16701 17441
intro 17442
spec 198 1 2105
imp 414 2861
spec 189 0 2105
spec 17445 1 17446
mp 414 17447 2105
mp 2860 17448 2828
intro 17449
mp 192 17444 17450
intro 17451
gen 17452
mp 469 17443 17453
intro 17454
imp 2714 453
imp 414 17456
all 17457
imp 17458 457
imp 17459 89
imp 17460 89
imp 414 17461
imp 17462 89
imp 17463 89
all 17464
imp 17465 89
imp 465 17466
all 17467
imp 1977 453
imp 414 17469
all 17470
imp 17471 200
imp 17472 89
imp 17473 89
imp 414 17474
imp 17475 89
imp 17476 89
all 17477
imp 17478 89
ind 465
= 59 168
imp 17481 89
all 17482
imp 17483 89
imp 1977 17484
imp 414 17485
all 17486
imp 102 89
imp 17487 17488
imp 17489 89
imp 17490 89
imp 329 17491
imp 17492 89
spec 17477 193 2105
mp 329 2105 15937
mp 414 2849 2105
mp 1977 17496 2105
mp 2842 2843 17497
intro 17498
dne 17499
intro 17500
intro 17501
gen 17502
mp 17487 2105 17503
mp 102 17504 12030
intro 17505
mp 17490 17495 17506
intro 17507
mp 17493 17494 17508
intro 17509
mp 17479 17480 17510
imp 3618 453
imp 414 17512
all 17513
imp 17514 6144
imp 17515 89
imp 17516 89
imp 414 17517
imp 17518 89
imp 17519 89
all 17520
imp 17521 89
* 5 168
= 216 17523
imp 17524 89
all 17525
imp 17526 89
* 17 249
= 59 17528
imp 17529 89
all 17530
imp 17531 89
imp 2714 17532
imp 414 17533
all 17534
= 113 17523
imp 17536 89
all 17537
imp 17538 89
imp 17539 89
imp 17535 17540
imp 17541 89
imp 17542 89
imp 17527 17543
imp 17544 89
spec 17520 17167 2105
spec 421 1 2105
spec 420 6 17547
mp 414 17548 2105
mp 6174 17549 6183
mp 17527 2105 17550
= 1 168
imp 17552 89
= 70 112
imp 17554 89
all 17555
imp 17556 89
= 70 148
imp 17558 89
all 17559
imp 17560 89
imp 17557 17561
spec 434 1 2105
spec 433 5 17563
spec 17562 168 17564
imp 494 546
imp 414 17566
spec 17567 1 2105
mp 414 17568 2105
spec 436 17 15243
spec 209 168 12762
mp 2714 17571 2105
mp 17553 17572 2105
mp 357 17570 17573
mp 449 17569 17574
mp 453 17565 17575
mp 17532 2105 17576
intro 17577
= 64 17523
spec 17530 5 2105
= 15364 17528
subst 2825 1 168 2105 2827
* 1 249
= 358 17583
spec 66 168 2105
spec 17584 5 17585
subst 17581 168 1 17582 17586
mp 17579 17580 17587
intro 17588
mp 17532 2105 17589
intro 17590
mp 17553 17578 17591
intro 17592
dne 17593
intro 17594
intro 17595
gen 17596
mp 17535 2105 17597
= 8 17523
imp 17599 89
all 17600
imp 17601 89
spec 6114 1 6115
spec 4930 17167 17603
mp 121 17604 2105
spec 444 1 2105
spec 443 6 17606
mp 6174 17607 6183
mp 17602 17605 17608
mp 17539 17598 17609
intro 17610
mp 17542 17551 17611
intro 17612
mp 17545 17546 17613
intro 17614
intro 17615
mp 121 2105 2105
intro 17617
intro 17618
mp 458 2105 17619
intro 17620
dne 17621
mp 121 17616 17622
intro 17623
mp 456 2105 2105
intro 17625
intro 17626
mp 458 2105 17627
intro 17628
dne 17629
mp 456 17624 17630
intro 17631
mp 459 2105 2105
intro 17633
intro 17634
mp 461 2105 17635
intro 17636
dne 17637
mp 459 17632 17638
intro 17639
mp 461 2105 11347
intro 17641
dne 17642
mp 414 17640 17643
intro 17644
mp 462 17645 2105
mp 17522 2105 17646
intro 17647
gen 17648
mp 464 2105 17649
intro 17650
dne 17651
intro 17652
gen 17653
mp 17468 17511 17654
gen 17655
mp 467 17455 17656
intro 17657
+ 13418 1
= 17659 69
imp 17660 89
all 17661
imp 17662 89
= 25 13418
imp 17664 89
all 17665
imp 17666 89
= 113 14239
imp 17668 89
all 17669
imp 17670 89
+ 14239 1
= 17672 5
imp 17673 89
all 17674
imp 17675 89
imp 17676 121
imp 17671 17677
spec 4931 13415 4932
spec 17678 59 17679
= 5 13415
spec 5451 13415 5452
= 1 13418
refl 13415
law 17684
subst 17683 13415 5 13441 17685
mp 17681 17682 17686
mp 17667 17680 17687
= 17672 148
imp 17689 89
all 17690
imp 17691 89
imp 414 17692
imp 15052 17693
= 147 14250
imp 17695 89
all 17696
imp 17697 89
imp 108 17698
imp 6306 17699
all 17700
* 262 17
+ 17702 1
= 17703 148
imp 17704 89
all 17705
imp 17706 89
imp 108 17707
imp 4338 17708
all 17709
all 17710
spec 157 5 2105
spec 17711 5 17712
spec 17701 51 17713
spec 17694 1 17714
mp 11382 17715 11384
mp 414 17716 2105
mp 17663 17688 17717
intro 17718
gen 17719
gen 17720
mp 445 17658 17721
intro 17722
= 6023 1545
imp 17724 89
all 17725
imp 17726 89
= 5816 18
imp 17728 89
all 17729
imp 17730 89
imp 17731 4928
all 17732
spec 166 5 2105
spec 17733 1 17734
spec 164 51 17735
= 6023 168
imp 17737 89
all 17738
imp 17739 89
+ 2535 1
= 17741 249
imp 17742 89
all 17743
imp 17744 89
= 17741 5
imp 17746 89
all 17747
imp 17748 89
imp 1576 17749
imp 17745 17750
+ 2536 1
= 17752 17
imp 17753 89
all 17754
imp 17755 89
= 17752 5
imp 17757 89
all 17758
imp 17759 89
imp 108 17760
imp 17756 17761
all 17762
spec 125 1545 2105
spec 17763 6 17764
spec 17751 4419 17765
= 1545 6
imp 15968 17749
spec 110 1545 2105
spec 17768 6 17769
subst 17552 6 2615 15981 6007
subst 15968 2615 6 17771 15966
mp 17767 17770 17772
mp 17740 17766 17773
= 7 1545
imp 17775 89
all 17776
imp 17777 89
spec 5978 4419 5987
mp 173 17779 2105
= 193 4419
imp 4450 186
spec 110 193 2105
spec 17782 4419 17783
mp 17781 17784 6088
mp 17778 17780 17785
mp 6018 17774 17786
mp 17727 17736 17787
intro 17788
gen 17789
gen 17790
mp 438 17723 17791
intro 17792
= 13903 479
imp 17794 89
all 17795
imp 17796 89
* 112 64
= 17798 69
spec 17795 64 2105
* 127 14056
= 17801 1
* 423 5
* 14250 17
= 17804 15364
refl 17803
law 17806
subst 17805 423 17 2105 17807
= 1 17804
spec 14739 1 14740
spec 14285 5 17810
subst 17809 17803 17798 17811 17807
subst 17802 17803 69 17808 17812
mp 17799 17800 17813
intro 17814
mp 17797 2105 17815
intro 17816
gen 17817
mp 426 2105 17818
intro 17819
dne 17820
intro 17821
gen 17822
gen 17823
gen 17824
mp 435 17793 17825
intro 17826
+ 15532 1
= 17828 69
imp 17829 89
all 17830
imp 17831 89
= 216 15532
imp 17833 89
all 17834
imp 17835 89
= 17828 5
imp 17837 89
all 17838
imp 17839 89
imp 17840 414
imp 17836 17841
spec 2846 15532 2847
spec 17842 59 17843
= 51 15532
= 51 1
imp 17846 414
spec 110 51 2105
spec 17847 15532 17848
= 1 15532
refl 15532
law 17851
subst 17850 15532 51 15547 17852
mp 17845 17849 17853
mp 17836 17844 17854
= 17828 148
imp 17856 89
all 17857
imp 17858 89
imp 414 17859
imp 608 17860
= 12959 14250
imp 17862 89
all 17863
imp 17864 89
imp 108 17865
imp 490 17866
all 17867
spec 12974 5 12975
spec 17868 51 17869
spec 17861 1 17870
mp 410 17871 2105
mp 414 17872 2105
mp 17832 17855 17873
intro 17874
intro 17875
gen 17876
gen 17877
mp 422 17827 17878
intro 17879
imp 386 89
all 17881
= 12048 17
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
imp 731 17887
imp 17888 89
imp 17889 89
all 17890
imp 17891 89
* 193 5
spec 370 17893 2105
spec 17892 17 17894
imp 739 89
all 17896
imp 17897 89
spec 17896 1 2105
imp 12055 739
* 511 1
+ 17901 5
= 17902 627
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
imp 11058 17907
imp 17908 89
imp 17909 11418
all 17910
= 379 634
imp 17912 89
all 17913
imp 17914 89
imp 17915 89
imp 377 17916
imp 17917 89
= 634 388
imp 17919 89
all 17920
imp 17921 89
imp 17922 89
imp 377 17923
imp 17924 89
imp 17918 17925
all 17926
all 17927
spec 399 112 2105
spec 17928 17 17929
spec 17911 5 17930
spec 17900 1 17931
mp 386 17932 2105
mp 395 17899 17933
intro 17934
mp 17898 2105 17935
intro 17936
gen 17937
mp 17882 17895 17938
intro 17939
dne 17940
gen 17941
gen 17942
gen 17943
mp 406 17880 17944
intro 17945
mp 385 2105 12182
intro 17947
dne 17948
mp 377 2105 17949
mp 383 2105 2105
intro 17951
intro 17952
mp 385 2105 17953
intro 17954
dne 17955
spec 266 1 2105
= 1 12195
subst 17958 379 127 2105 12203
subst 4409 379 388 12204 17959
mp 389 17957 17960
intro 17961
mp 268 2105 17962
intro 17963
gen 17964
mp 382 17956 17965
intro 17966
dne 17967
mp 392 17950 17968
intro 17969
intro 17970
gen 17971
gen 17972
gen 17973
gen 17974
mp 400 17946 17975
intro 17976
= 359 168
imp 17978 89
all 17979
imp 17980 89
imp 17981 89
imp 357 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 369 17987
all 17988
= 7 168
imp 17990 89
all 17991
imp 17992 89
+ 16704 5
= 17994 0
imp 17995 89
all 17996
imp 17997 89
imp 17998 89
imp 17993 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
ind 369
+ 58 0
= 18006 0
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
imp 329 18011
imp 18012 89
spec 18002 0 2105
* 193 0
+ 18015 0
= 18016 0
spec 18008 0 2105
* 6 0
+ 18019 0
= 18020 1
mul0 193
law 18022
add0 18015
law 18024
subst 18021 18015 0 18023 18025
mp 18017 18018 18026
intro 18027
mp 18010 17495 18028
intro 18029
mp 18013 18014 18030
intro 18031
mp 18004 18005 18032
+ 686 5
= 18034 249
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
imp 15030 18039
imp 18040 89
imp 18041 89
all 18042
imp 18043 89
mp 363 2105 2105
intro 18045
intro 18046
mp 365 2105 18047
intro 18048
dne 18049
+ 12238 5
= 18051 676
imp 18052 89
all 18053
imp 18054 89
imp 18055 89
imp 15121 18056
imp 18057 89
imp 18058 89
all 18059
imp 18060 89
= 6 249
imp 18062 89
+ 4253 1
= 18064 676
imp 18065 89
all 18066
imp 18067 89
+ 686 168
= 18069 249
imp 18070 89
all 18071
imp 18072 89
imp 18073 89
imp 18068 18074
imp 18075 89
spec 18059 6 2105
imp 6002 89
= 251 5
imp 18079 89
all 18080
imp 18081 89
imp 18078 18082
imp 1576 18083
spec 210 6 2105
spec 18084 249 18085
mp 11390 18086 2105
mp 18063 18087 2105
mp 18068 2105 18088
+ 358 6
= 18090 168
spec 18071 1 2105
+ 683 168
= 18093 1
s 359
s 12225
= 18096 193
refl 18095
law 18098
subst 18097 359 17 2105 18099
addS 358 5
law 18101
subst 18094 18095 168 18100 18102
mp 18091 18092 18103
intro 18104
mp 18073 18089 18105
intro 18106
mp 18076 18077 18107
intro 18108
mp 18061 2105 18109
intro 18110
+ 686 0
= 18112 249
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
imp 12948 18117
imp 18118 89
spec 18059 0 2105
spec 329 112 2105
mp 12948 2105 18121
* 249 193
+ 18123 0
= 18124 168
spec 18114 193 2105
+ 12660 0
= 18127 1
+ 358 249
= 12505 1
+ 64 1
+ 64 168
= 18131 18132
subst 17552 6 249 2105 6007
subst 2539 249 6 18134 2564
+ 58 6
refl 18136
law 18137
subst 18133 6 249 18135 18138
subst 18130 18090 168 18103 18139
mulS 249 1
law 18141
add0 18123
law 18143
subst 18128 18123 18129 18142 18144
subst 18128 18129 168 18140 18145
mp 18125 18126 18146
intro 18147
mp 18116 18122 18148
intro 18149
mp 18119 18120 18150
intro 18151
mp 18061 2105 18152
intro 18153
mp 18063 18111 18154
intro 18155
dne 18156
mp 18061 2105 18157
intro 18158
gen 18159
mp 362 18050 18160
intro 18161
dne 18162
intro 18163
mp 365 2105 12396
intro 18165
dne 18166
mp 357 18164 18167
mp 18044 2105 18168
intro 18169
gen 18170
mp 368 2105 18171
intro 18172
dne 18173
intro 18174
gen 18175
mp 17989 18033 18176
gen 18177
mp 371 17977 18178
intro 18179
s 4509
= 18181 224
imp 18182 89
all 18183
imp 18184 89
imp 18185 89
imp 222 18186
imp 18187 89
= 18181 241
imp 18189 89
all 18190
imp 18191 89
imp 18192 89
imp 239 18193
imp 18194 89
= 18181 264
imp 18196 89
all 18197
imp 18198 89
imp 18199 89
imp 261 18200
imp 18201 89
= 18181 279
imp 18203 89
all 18204
imp 18205 89
imp 18206 89
imp 277 18207
imp 18208 89
= 18181 297
imp 18210 89
all 18211
imp 18212 89
imp 18213 89
imp 295 18214
imp 18215 89
imp 18209 18216
imp 18202 18217
imp 334 18218
all 18219
all 18220
all 18221
imp 18195 89
imp 18222 18223
imp 18224 89
imp 18225 89
imp 18195 18226
imp 18227 89
imp 18228 89
imp 18188 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
spec 351 18181 2105
s 15532
= 216 18236
imp 18237 89
all 18238
imp 18239 89
* 1 18236
+ 18241 0
= 18181 18242
imp 18243 89
all 18244
imp 18245 89
imp 18246 89
imp 18240 18247
imp 18248 89
* 232 51
s 18250
= 233 18251
imp 18252 89
all 18253
imp 18254 89
* 1 18251
+ 18256 51
= 18181 18257
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
imp 18255 18262
imp 18263 89
* 249 51
s 18265
= 169 18266
imp 18267 89
all 18268
imp 18269 89
* 1 18266
+ 18271 17
= 18181 18272
imp 18273 89
all 18274
imp 18275 89
imp 18276 89
imp 18270 18277
imp 18278 89
* 250 51
s 18280
= 7 18281
imp 18282 89
all 18283
imp 18284 89
* 1 18281
+ 18286 5
= 18181 18287
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
imp 18285 18292
imp 18293 89
* 289 51
s 18295
= 288 18296
imp 18297 89
all 18298
imp 18299 89
* 1 18296
+ 18301 18
= 18181 18302
imp 18303 89
all 18304
imp 18305 89
imp 18306 89
imp 18300 18307
imp 18308 89
imp 18294 18309
imp 18279 18310
imp 334 18311
all 18312
all 18313
all 18314
imp 18264 89
imp 18315 18316
imp 18317 89
imp 18318 89
imp 18264 18319
imp 18320 89
imp 18321 89
imp 18249 18322
imp 18323 89
spec 18232 51 2105
= 2649 18236
spec 18238 51 2105
= 1 18236
= 18236 1
= 18236 193
refl 18236
law 18331
subst 18330 15532 51 15547 18332
subst 18329 232 2649 2679 18333
subst 18328 18236 2649 18334 18332
mp 18326 18327 18335
intro 18336
mp 18240 2105 18337
* 232 18236
+ 18339 0
= 18181 18340
spec 18244 232 2105
= 18181 1
+ 51 2649
+ 51 18344
= 1 18340
= 18340 1
+ 18345 0
add0 18345
law 18349
= 18340 4453
= 18339 1
* 2649 2649
= 18353 1
+ 2649 2649
spec 4477 2649 4478
* 51 2649
+ 18357 18357
= 18358 1
+ 2649 18357
= 18360 4476
= 18357 1
+ 15532 15532
= 18363 1
+ 51 15532
= 18365 216
refl 18365
law 18367
subst 18366 15532 51 15547 18368
+ 1 15532
= 18363 18370
refl 18363
law 18372
subst 18371 15532 51 15547 18373
subst 18364 18365 2649 18369 18374
spec 15554 51 15555
subst 18362 18363 2649 18375 18376
refl 18360
law 18378
subst 18361 18357 2649 18377 18379
+ 1 18357
= 18358 18381
refl 18358
law 18383
subst 18382 18357 2649 18377 18384
subst 18359 18360 18355 18380 18385
* 2649 1
+ 55 55
= 18387 18388
spec 13580 51 13581
spec 18389 2649 18390
subst 18354 18358 18355 18386 18391
subst 18354 18355 18345 18356 18392
* 2649 18236
= 18394 18387
refl 18394
law 18396
subst 18395 18236 2649 18334 18397
= 18339 18241
refl 18339
law 18400
subst 18399 232 2649 2679 18401
subst 18352 18394 18353 18398 18402
subst 18352 18353 18345 18393 18403
refl 18340
law 18405
subst 18351 18339 18345 18404 18406
subst 18347 18348 18345 18350 18407
subst 18346 18340 18345 18408 18406
+ 18344 51
= 18410 1
+ 2649 51
+ 51 18412
= 18413 216
spec 4477 51 4478
refl 18413
law 18416
subst 18414 18412 18344 18415 18417
+ 18344 1
+ 51 4476
= 18419 18420
spec 2619 2649 2620
spec 18421 51 18422
subst 18411 18413 18345 18418 18423
s 18344
= 1 18410
+ 18344 0
s 18427
= 18428 193
add0 18344
law 18430
refl 18428
law 18432
subst 18429 18427 18344 18431 18433
addS 18344 0
law 18435
subst 18411 18428 18425 18434 18436
refl 18410
law 18438
subst 18426 18410 18425 18437 18439
= 18181 193
= 4509 1
s 2649
= 1 18412
= 18412 1
+ 2649 0
s 18446
= 18447 193
add0 2649
law 18449
refl 18447
law 18451
subst 18448 18446 2649 18450 18452
addS 2649 0
law 18454
subst 18445 18447 18443 18453 18455
refl 18412
law 18457
subst 18444 18412 18443 18456 18458
= 4509 193
refl 4509
law 18461
subst 18460 232 2649 2679 18462
subst 18442 18443 18412 18459 18463
subst 18442 18412 18344 18415 18464
refl 18181
law 18466
subst 18441 4509 18344 18465 18467
subst 18343 18425 18410 18440 18468
subst 18343 18410 18345 18424 18469
subst 18343 18345 18340 18409 18470
mp 18341 18342 18471
intro 18472
mp 18246 18338 18473
intro 18474
mp 18249 2105 18475
+ 232 51
= 18477 18251
spec 18253 51 2105
= 18477 1
= 1 18251
= 18251 1
= 18251 193
= 18250 1
* 2649 51
= 18485 1
spec 18389 51 18390
subst 18486 18363 2649 18375 18487
= 18250 52
refl 18250
law 18490
subst 18489 232 2649 2679 18491
subst 18484 18485 2649 18488 18492
refl 18251
law 18494
subst 18483 18250 2649 18493 18495
subst 18482 18443 18412 18459 18496
subst 18482 18412 18344 18415 18497
subst 18481 18251 18344 18498 18495
= 18477 4419
refl 18477
law 18501
subst 18500 232 2649 2679 18502
subst 18480 18412 18344 18415 18503
subst 18480 18344 18251 18499 18504
mp 18478 18479 18505
intro 18506
mp 18255 2105 18507
* 51 18251
+ 18509 51
= 18181 18510
spec 18259 51 2105
= 1 18510
= 18510 1
= 18510 4419
= 18509 1
* 51 18344
= 18517 1
+ 15532 18357
= 18519 1
+ 51 18357
= 18521 216
refl 18521
law 18523
subst 18522 18357 2649 18377 18524
= 18519 18381
refl 18519
law 18527
subst 18526 15532 51 15547 18528
subst 18520 18521 18344 18525 18529
spec 15554 2649 15555
subst 18518 18519 18344 18530 18531
= 18509 55
refl 18509
law 18534
subst 18533 18251 18344 18498 18535
subst 18516 18517 18344 18532 18536
refl 18510
law 18538
subst 18515 18509 18344 18537 18539
subst 18514 18410 18345 18424 18540
subst 18513 18510 18345 18541 18539
subst 18343 18345 18510 18542 18470
mp 18511 18512 18543
intro 18544
mp 18261 18508 18545
intro 18546
mp 18264 2105 18547
= 251 249
imp 18549 89
all 18550
imp 18551 89
spec 181 168 2105
= 7772 51
imp 18554 89
all 18555
imp 18556 89
imp 414 7949
imp 18557 18558
spec 7962 51 7963
spec 18559 168 18560
mp 334 18561 2105
mp 6178 18562 12979
mp 18552 18553 18563
intro 18564
dne 18565
intro 18566
intro 18567
intro 18568
gen 18569
gen 18570
gen 18571
mp 18315 2105 18572
mp 18264 18573 18547
intro 18574
mp 18318 18548 18575
intro 18576
mp 18321 18476 18577
intro 18578
mp 18324 18325 18579
intro 18580
mp 18234 18235 18581
intro 18582
mp 353 18180 18583
intro 18584
imp 97 329
spec 175 0 2105
spec 18586 1 18587
mp 97 18588 2907
gen 18589
mp 330 18585 18590
intro 18591
imp 255 18218
all 18593
all 18594
all 18595
imp 18188 89
imp 18596 18597
imp 18598 89
imp 18599 89
imp 18195 18600
imp 18601 89
imp 18602 89
imp 18188 18603
imp 18604 89
imp 18605 89
all 18606
imp 18607 89
spec 323 18181 2105
imp 255 18311
all 18610
all 18611
all 18612
imp 18249 89
imp 18613 18614
imp 18615 89
imp 18616 89
imp 18264 18617
imp 18618 89
imp 18619 89
imp 18249 18620
imp 18621 89
spec 18606 51 2105
= 2 249
imp 18624 89
all 18625
imp 18626 89
= 7772 0
imp 18628 89
all 18629
imp 18630 89
imp 97 7949
imp 18631 18632
spec 7962 0 7963
spec 18633 168 18634
mp 255 18635 2105
spec 97 168 2105
mp 18627 18636 18637
mp 18552 18553 18638
intro 18639
dne 18640
intro 18641
intro 18642
intro 18643
gen 18644
gen 18645
gen 18646
mp 18613 2105 18647
mp 18249 18648 18475
intro 18649
mp 18616 18548 18650
intro 18651
mp 18619 18476 18652
intro 18653
mp 18622 18623 18654
intro 18655
mp 18608 18609 18656
intro 18657
mp 325 18592 18658
intro 18659
spec 5985 1 5986
spec 15007 5 18661
spec 11766 1 11767
mp 108 18663 2105
mp 187 18664 2105
mp 186 18662 18665
mp 204 18666 2105
mp 5949 5950 18667
intro 18668
dne 18669
intro 18670
intro 18671
gen 18672
gen 18673
mp 215 18660 18674
intro 18675
mp 192 17444 2105
spec 1071 1 2105
+ 676 5
= 18679 1
= 1 133
refl 135
law 18682
subst 18681 135 17 2105 18683
subst 6352 17 135 18684 6508
= 18679 128
+ 51 5874
+ 112 193
+ 127 6
= 1 18689
= 18689 1
+ 127 2615
= 18692 1
+ 51 5815
= 18694 216
refl 5792
law 18696
subst 18695 113 5874 6660 18697
spec 2654 1 2660
subst 18693 5792 18687 18698 18699
= 18689 128
refl 18688
law 18702
subst 18701 193 216 4469 18703
subst 18691 5791 18687 18700 18704
subst 18690 18688 18687 18705 18703
+ 2538 1
+ 2603 5
= 18708 1
spec 2614 1 2621
subst 18709 5792 18687 18698 18710
= 18679 13
refl 780
law 18713
subst 18712 249 2538 2562 18714
subst 18680 18707 18687 18711 18715
subst 18680 18687 18688 18706 18716
subst 18686 193 5 16721 18717
subst 18680 135 17 18685 18718
mp 1727 18678 18719
intro 18720
mp 1073 2105 18721
intro 18722
gen 18723
mp 196 18677 18724
intro 18725
dne 18726
mp 1730 2105 18727
intro 18728
= 112 113
= 1 2546
refl 5463
law 18732
subst 18731 5463 17 5465 18733
subst 18730 0 1 2828 18734
subst 7365 25 5 2105 18735
mp 37 2105 18736
intro 18737
dne 18738
mp 1730 2105 18739
intro 18740
mp 192 18729 18741
intro 18742
dne 18743
mp 1730 2105 18744
intro 18745
gen 18746
mp 107 2105 18747
intro 18748
dne 18749
intro 18750
intro 18751
gen 18752
gen 18753
mp 211 18676 18754
intro 18755
imp 1643 1556
all 18757
imp 206 18758
all 18759
imp 97 89
imp 18761 1977
all 18762
ind 206
mp 97 2105 2907
intro 18765
dne 18766
intro 18767
gen 18768
mp 18763 18764 18769
imp 6144 494
spec 18771 1 2105
imp 750 10190
spec 175 17 2105
spec 18773 1 18774
mp 121 18775 2105
subst 1734 193 5 16721 18776
mp 1730 2105 18777
intro 18778
mp 457 18772 18779
mp 449 6055 18780
subst 3618 193 5 16721 18781
mp 1039 2105 18782
intro 18783
gen 18784
mp 196 18677 18785
intro 18786
dne 18787
mp 1556 2105 18788
intro 18789
spec 97 6 2105
subst 2714 0 1 2828 18791
mp 1556 2105 18792
intro 18793
mp 192 18790 18794
intro 18795
dne 18796
intro 18797
gen 18798
intro 18799
gen 18800
mp 18760 18770 18801
mp 207 18756 18802
intro 18803
= 193 0
imp 18805 89
= 6 193
imp 18807 89
all 18808
imp 18809 89
imp 18806 18810
imp 198 18811
all 18812
= 0 0
imp 18814 89
= 0 193
imp 18816 89
all 18817
imp 18818 89
imp 18815 18819
ind 198
mp 18814 2105 2869
intro 18822
dne 18823
intro 18824
mp 18820 18821 18825
= 193 193
spec 18808 1 2105
mp 18827 18828 6047
intro 18829
intro 18830
intro 18831
gen 18832
mp 18813 18826 18833
mp 199 18804 18834
intro 18835
mp 186 18662 2105
spec 109 5 3859
subst 6678 5 1 2105 6683
mp 2825 18838 18839
mp 204 18837 18840
mp 5949 5950 18841
intro 18842
intro 18843
gen 18844
gen 18845
mp 190 18836 18846
intro 18847
nz 1
law 18849
+ 5 193
= 18851 4455
+ 1 6
= 18853 4453
= 6 0
imp 18854 18855
+ 1 168
= 18857 13
= 168 5
imp 18858 18859
all 18860
spec 46 193 2105
spec 18861 0 18862
spec 18856 5 18863
+ 17 6
= 18865 1
= 1 5463
refl 4455
law 18868
subst 18867 4455 5 15971 18869
subst 15951 5 4455 18870 2105
+ 17 2615
= 18872 1
+ 17 216
= 18874 15960
spec 13659 51 13660
spec 18875 1 18876
subst 18873 2617 15948 15958 18877
= 18865 25
refl 18851
law 18880
subst 18879 193 216 4469 18881
subst 18866 14865 15948 18878 18882
subst 18866 15948 7 15986 18883
subst 18866 7 4455 18871 18884
mp 18852 18864 18885
mp 18805 18850 18886
mp 89 2105 18887
intro 18888
gen 18889
mp 179 2105 18890
intro 18891
dne 18892
intro 18893
gen 18894
mp 182 18848 18895
intro 18896
spec 5974 1 2105
= 8745 193
refl 25
law 18900
subst 2364 25 5 2105 18901
subst 6678 5 25 18902 6683
= 8745 1
+ 51 42
s 25
= 1 7807
= 7807 1
+ 42 51
+ 5 112
+ 18910 51
= 18911 1
+ 1 5850
spec 14866 17 14868
+ 1 5873
+ 5 2535
= 18916 8
refl 18915
law 18918
subst 18917 5873 5850 5877 18919
+ 18910 1
= 18921 13657
spec 22 17 13365
spec 18922 51 18923
subst 18912 18915 18913 18920 18924
subst 18912 18913 18905 18914 18925
s 42
= 1 18911
+ 42 0
s 18929
+ 18910 0
s 18931
= 18932 193
add0 42
law 18934
refl 18930
law 18936
subst 18933 18929 42 18935 18937
addS 42 0
law 18939
subst 18912 18930 18927 18938 18940
refl 18909
law 18942
subst 18928 18909 18927 18941 18943
= 7807 193
spec 5875 1 5876
refl 18906
law 18947
subst 18945 25 42 18946 18948
subst 18908 18927 18909 18944 18949
subst 18908 18909 18905 18926 18950
subst 18907 18906 18905 18951 18948
+ 2538 5
= 18953 1
+ 51 135
= 18955 216
refl 15960
law 18957
subst 18956 25 42 18946 18958
= 18707 5792
spec 2619 17 2620
spec 18960 1 18961
subst 18954 15960 18905 18959 18962
= 8745 13
refl 169
law 18965
subst 18964 168 5850 5891 18966
subst 18904 15959 18905 18963 18967
subst 18904 18905 18906 18952 18968
subst 18899 25 5 18903 18969
mp 170 18898 18970
intro 18971
mp 5976 2105 18972
intro 18973
gen 18974
mp 107 2105 18975
intro 18976
dne 18977
intro 18978
gen 18979
gen 18980
mp 176 18897 18981
intro 18982
+ 113 5
= 18984 18
= 5816 113
= 5815 112
imp 18986 18987
= 4340 8
= 4339 5
imp 18989 18990
all 18991
spec 40 113 2105
spec 18992 17 18993
spec 18988 5 18994
+ 5815 17
= 18996 1
+ 1 18910
+ 133 5
= 1 18999
= 18999 1
+ 5780 5
= 19002 1
+ 5 5874
spec 32 112 13675
+ 17 5815
= 19006 25
refl 13657
law 19008
subst 19007 113 5874 6660 19009
+ 5780 1
+ 17 128
= 19011 19012
spec 13322 112 13323
spec 19013 1 19014
subst 19003 13657 19004 19010 19015
subst 19003 19004 18998 19005 19016
= 18999 13
spec 2542 5 2543
refl 159
law 19020
subst 19018 135 18910 19019 19021
subst 19001 18921 18998 19017 19022
subst 19000 159 18998 19023 19021
+ 5874 5
+ 6264 17
= 19026 1
+ 1 135
+ 5 133
= 19029 8
refl 19028
law 19031
subst 19030 135 18910 19019 19032
= 6265 5795
spec 22 112 13365
spec 19034 5 19035
subst 19027 19028 18998 19033 19036
= 18996 42
refl 18984
law 19039
subst 19038 113 5874 6660 19040
subst 18997 19025 18998 19037 19041
subst 18997 18998 159 19024 19042
subst 18997 159 18 2105 19043
mp 18985 18995 19044
mp 114 6658 19045
intro 19046
mp 132 2105 19047
intro 19048
gen 19049
mp 162 2105 19050
intro 19051
dne 19052
intro 19053
gen 19054
gen 19055
gen 19056
mp 167 18983 19057
intro 19058
* 262 112
+ 19060 1
= 19061 146
imp 19062 89
all 19063
imp 19064 89
* 627 127
+ 19066 1
= 19067 19060
imp 19068 89
all 19069
imp 19070 89
+ 14032 13903
+ 19060 19072
= 19073 146
spec 19069 19072 2105
+ 14057 64
+ 19066 19076
= 19077 14523
= 1 3341
refl 590
law 19080
subst 19079 590 127 2105 19081
subst 7170 127 590 19082 7172
* 3341 5
+ 14057 19084
+ 19066 19085
* 3341 1
= 19086 19087
= 1 5815
refl 113
law 19090
subst 19089 113 17 2105 19091
subst 6352 17 113 19092 6508
= 19086 1
+ 14032 14166
+ 13246 19095
+ 64 19096
* 590 113
* 3341 5815
= 1 19099
= 19099 1
* 3854 5874
* 3832 6264
= 19103 1
+ 64 14032
+ 13246 14166
+ 19105 19106
+ 14056 14057
* 127 627
+ 13265 19109
+ 19108 19110
= 19111 1
+ 14032 19106
+ 64 19113
+ 14057 19110
+ 14056 19115
= 19116 14075
+ 14057 13292
+ 13265 15396
= 19118 19119
spec 16392 13246 16393
spec 19120 14166 19121
refl 19114
law 19123
subst 19117 19113 19096 19122 19124
+ 19108 1
+ 14056 15396
= 19126 19127
spec 14186 14032 14187
spec 19128 19106 19129
subst 19112 19114 19097 19125 19130
* 5 5874
* 262 5874
+ 19132 19133
* 17 6264
* 627 6264
+ 19135 19136
= 19137 1
+ 19105 19133
+ 19108 19136
= 19140 19126
= 19136 1
+ 13574 19060
+ 13876 19066
= 19144 1
+ 13246 19060
+ 13265 19066
= 19147 13292
spec 13883 112 13884
refl 19146
law 19150
subst 19148 19060 14166 19149 19151
+ 1 19066
= 19144 19153
refl 19143
law 19155
subst 19154 13574 13246 13885 19156
subst 19145 19146 19106 19152 19157
* 627 8
+ 13876 13882
= 19159 19160
* 634 8
* 634 5
+ 19163 16536
= 19162 19164
all 19165
spec 74 262 2105
spec 19166 1 19167
spec 19161 112 19168
subst 19142 19143 19106 19158 19169
refl 19139
law 19171
subst 19141 19133 19106 19170 19172
+ 1 19136
= 19137 19174
= 19135 1
+ 59 14032
+ 69 14057
= 19178 16229
refl 19177
law 19180
subst 19179 59 64 15452 19181
spec 13432 1 13433
spec 72 112 19183
subst 19176 19177 19105 19182 19184
refl 19134
law 19186
subst 19175 19132 19105 19185 19187
subst 19138 19139 19107 19173 19188
* 3832 1
+ 70 13882
= 19190 19191
* 135 1
+ 423 59
= 19193 19194
all 19195
spec 80 5 2105
spec 19196 262 19197
spec 19192 5874 19198
subst 19104 19134 19107 19189 19199
subst 19104 19107 19097 19131 19200
* 3854 113
* 3832 5815
= 19203 19190
refl 19202
law 19205
subst 19204 113 5874 6660 19206
* 1 5815
= 19099 19208
spec 4380 5 4381
refl 19098
law 19211
subst 19209 590 3854 19210 19212
subst 19101 19202 19102 19207 19213
subst 19101 19102 19097 19201 19214
subst 19100 19098 19097 19215 19212
+ 13246 14032
+ 64 19217
+ 14166 19218
+ 13265 14057
+ 14056 19220
+ 19109 19221
= 19222 1
+ 14166 19217
+ 64 19224
+ 19109 19220
+ 14056 19226
= 19227 14075
= 19226 1
+ 14166 14032
+ 13246 19230
+ 19109 14057
+ 13265 19232
= 19233 13292
+ 19109 1
+ 1 19109
= 19235 19236
spec 15 14166 2105
spec 19237 14032 19238
refl 19231
law 19240
subst 19234 19230 19095 19239 19241
+ 19109 13292
+ 13265 19235
= 19243 19244
* 262 634
+ 19246 8
+ 19246 1
+ 5 19248
= 19247 19249
all 19250
spec 34 14166 2105
spec 19251 13246 19252
spec 19245 14032 19253
subst 19229 19231 19096 19242 19254
refl 19225
law 19256
subst 19228 19224 19096 19255 19257
+ 19109 14075
+ 14056 19235
= 19259 19260
spec 19251 64 19252
spec 19261 19217 19262
subst 19223 19225 19097 19258 19263
* 590 1
+ 14032 19265
+ 14166 19266
+ 19109 19085
= 19268 19235
= 19085 1
+ 64 13246
+ 14032 19271
+ 14056 13265
+ 14057 19273
= 19274 1
+ 14032 13246
+ 64 19276
+ 14057 13265
+ 14056 19278
= 19279 14075
spec 16230 13246 16231
refl 19277
law 19282
subst 19280 19276 19217 19281 19283
+ 14057 14075
= 19285 19127
spec 16392 64 16393
spec 19286 13246 19287
subst 19275 19277 19218 19284 19288
= 19085 15396
= 19084 1
* 3854 1
* 3832 5
= 19293 1
+ 59 13574
+ 69 13876
= 19296 1
+ 64 13574
+ 14056 13876
= 19299 14075
refl 19298
law 19301
subst 19300 13574 13246 13885 19302
= 19296 13889
refl 19295
law 19305
subst 19304 59 64 15452 19306
subst 19297 19298 19271 19303 19307
spec 19192 1 19198
subst 19294 19295 19271 19308 19309
= 19084 64
refl 19265
law 19312
subst 19311 590 3854 19210 19313
subst 19291 19292 19271 19310 19314
refl 19266
law 19316
subst 19290 19265 19271 19315 19317
subst 19270 19272 19218 19289 19318
refl 19267
law 19320
subst 19269 19266 19218 19319 19321
+ 1 19085
= 19086 19323
+ 19060 19266
refl 19325
law 19326
subst 19324 19060 14166 19149 19327
subst 19094 19267 19219 19322 19328
subst 19094 19219 19097 19264 19329
subst 19094 19097 19098 19216 19330
subst 19088 113 17 19093 19331
subst 19078 590 127 19083 19332
mp 19074 19075 19333
intro 19334
mp 19071 2105 19335
intro 19336
gen 19337
mp 116 2105 19338
intro 19339
dne 19340
mp 19065 2105 19341
intro 19342
gen 19343
mp 131 2105 19344
intro 19345
dne 19346
intro 19347
intro 19348
gen 19349
gen 19350
gen 19351
gen 19352
mp 158 19059 19353
intro 19354
+ 5782 1
= 19356 133
imp 19357 89
all 19358
imp 19359 89
+ 1598 1
= 19361 5782
imp 19362 89
all 19363
imp 19364 89
+ 5782 8
= 19366 133
spec 19363 8 2105
+ 1598 18
= 19369 5874
+ 3341 1
= 19369 19371
= 19369 1
+ 5 5787
+ 1 19374
+ 590 113
+ 3341 5815
= 1 19377
= 19377 1
+ 3854 5874
+ 3832 6264
= 19381 1
+ 1 5787
+ 5 19383
spec 32 5787 13675
+ 262 5874
+ 5 19386
+ 627 6264
+ 17 19388
= 19389 25
= 19388 1
+ 1 5782
+ 5 1598
= 19393 8
spec 4380 112 4381
refl 19392
law 19396
subst 19394 5782 5787 19395 19397
+ 634 8
+ 5 3014
= 19399 19400
all 19401
spec 34 262 2105
spec 19402 1 19403
spec 5865 112 19404
subst 19391 19392 19383 19398 19405
refl 19387
law 19407
subst 19390 19386 19383 19406 19408
+ 17 1894
= 3833 19410
spec 13322 262 13323
spec 19411 5874 19412
subst 19382 19387 19384 19409 19413
subst 19382 19384 19375 19385 19414
+ 3854 113
+ 3832 5815
= 19417 3833
refl 19416
law 19419
subst 19418 113 5874 6660 19420
+ 1 5815
= 19377 19422
refl 19376
law 19424
subst 19423 590 3854 19210 19425
subst 19379 19416 19380 19421 19426
subst 19379 19380 19375 19415 19427
subst 19378 19376 19375 19428 19425
+ 5787 13
+ 127 627
+ 19431 10224
= 19432 1
+ 1 3854
+ 112 19434
+ 5 3832
+ 127 19436
= 19437 1
+ 112 3854
+ 1 19439
+ 127 3832
+ 5 19441
= 19442 8
+ 127 25
= 19444 19012
spec 2658 5 2659
spec 19445 262 19446
refl 19440
law 19448
subst 19443 19439 19374 19447 19449
spec 5796 3854 13819
subst 19438 19440 19375 19450 19451
+ 262 13
+ 112 19453
+ 627 10224
+ 127 19455
= 19456 128
= 19455 1
+ 1 590
+ 5 3341
= 19460 8
refl 19459
law 19462
subst 19461 590 3854 19210 19463
spec 5865 5 19404
subst 19458 19459 19434 19464 19465
refl 19454
law 19467
subst 19457 19453 19434 19466 19468
+ 19431 1
+ 127 1894
= 19470 19471
+ 590 1
= 19473 2655
all 19474
spec 23 112 2105
spec 19475 262 19476
spec 19472 13 19477
subst 19433 19454 19435 19469 19478
subst 19433 19435 19375 19452 19479
+ 5787 8
+ 19431 18
= 19482 19470
refl 19481
law 19484
subst 19483 8 13 13617 19485
+ 1 18
= 19369 19487
refl 19366
law 19489
subst 19488 5782 5787 19395 19490
subst 19373 19481 19430 19486 19491
subst 19373 19430 19375 19480 19492
subst 19373 19375 19376 19429 19493
subst 19372 113 17 19093 19494
subst 19370 590 127 19083 19495
mp 19367 19368 19496
intro 19497
mp 19365 2105 19498
intro 19499
gen 19500
mp 116 2105 19501
intro 19502
dne 19503
mp 19360 2105 19504
intro 19505
gen 19506
mp 131 2105 19507
intro 19508
dne 19509
intro 19510
intro 19511
gen 19512
gen 19513
gen 19514
gen 19515
mp 145 19355 19516
intro 19517
= 5794 17
spec 4336 8 2105
+ 262 18
= 19521 1
= 19521 13
= 1 4339
subst 19524 5815 112 2105 11017
subst 7175 112 5815 19525 7308
+ 1 6264
+ 4339 5
= 1 19528
= 19528 1
+ 6274 5
= 19531 1
+ 5 2541
spec 32 127 13675
+ 17 590
= 19535 25
spec 5806 1 5807
refl 5795
law 19538
subst 19536 128 2541 19537 19539
+ 17 1915
= 6279 19541
spec 13322 127 13323
spec 19542 1 19543
subst 19532 5795 19533 19540 19544
subst 19532 19533 19527 19534 19545
= 19528 13
spec 5806 5 5807
refl 5816
law 19549
subst 19547 5815 6264 19548 19550
subst 19530 6265 19527 19546 19551
subst 19529 5816 19527 19552 19550
+ 127 13
+ 262 10224
= 19555 1
+ 5 4339
= 19557 8
refl 19422
law 19559
subst 19558 5815 6264 19548 19560
spec 5866 1 5867
spec 2657 5 19562
subst 19556 19422 19527 19561 19563
= 19521 1915
refl 5794
law 19566
subst 19565 8 13 13617 19567
subst 19522 19554 19527 19564 19568
subst 19522 19527 5816 19553 19569
subst 19523 5815 112 19526 19570
subst 19522 113 17 19093 19571
mp 19519 19520 19572
intro 19573
mp 4338 2105 19574
intro 19575
gen 19576
mp 116 2105 19577
intro 19578
dne 19579
mp 4928 2105 19580
intro 19581
gen 19582
mp 116 2105 19583
intro 19584
dne 19585
intro 19586
intro 19587
gen 19588
gen 19589
gen 19590
mp 126 19518 19591
intro 19592
= 4455 1
spec 106 0 2105
= 5463 1
subst 19596 5 1 2105 15971
mp 19594 19595 19597
intro 19598
intro 19599
gen 19600
gen 19601
mp 111 19593 19602
intro 19603
spec 100 51 2105
mp 6041 19605 6049
intro 19606
gen 19607
mp 103 19604 19608
intro 19609
spec 95 1 2105
spec 3 1 2105
mp 3 19611 19612
intro 19613
gen 19614
mp 98 19610 19615
intro 19616
= 4453 1
spec 90 0 2105
mp 19618 19619 4459
intro 19620
gen 19621
mp 93 19617 19622
intro 19623
* 69 193
* 5 193
* 17 19626
= 19625 19627
imp 84 19628
all 19629
* 59 0
* 1 0
* 5 19632
= 19631 19633
ind 84
* 69 0
= 19636 1
* 5 0
* 17 0
= 19639 70
= 1 19638
mul0 1
law 19642
refl 19632
law 19644
subst 19641 19632 0 19643 19645
refl 19638
law 19647
subst 19640 0 19632 19646 19648
= 1 19639
mul0 5
law 19651
subst 19650 19638 0 19652 19648
subst 2860 19638 19633 19649 19653
mul0 59
law 19655
subst 19637 0 19633 19654 19656
mp 19634 19635 19657
* 479 6
= 19659 1
+ 82 69
* 479 5
+ 19662 479
= 19663 1
+ 83 69
+ 16643 479
= 19666 1
+ 59 5
* 17 19668
+ 69 17
* 112 19670
= 19671 423
* 17 6
= 1 19673
mulS 5 1
law 19675
refl 19626
law 19677
subst 19674 19626 19668 19676 19678
refl 19669
law 19680
subst 19672 19668 19626 19679 19681
= 1 19671
+ 69 1
* 112 19684
+ 16643 423
= 19685 19686
spec 14253 59 14254
spec 19687 5 19688
subst 19683 19669 19665 19689 19681
subst 19667 19669 19627 19682 19690
= 19663 15757
refl 19661
law 19693
subst 19692 82 83 2105 19694
subst 19664 19665 19627 19691 19695
mulS 69 1
law 19697
subst 19660 19661 19627 19696 19698
intro 19699
gen 19700
mp 19630 19658 19701
gen 19702
gen 19703
mp 87 19624 19704
intro 19705
* 1891 5
= 19707 1
* 1 18
* 5 1891
= 19710 1
+ 15364 64
+ 14032 14056
= 19713 1
+ 70 64
+ 148 14056
+ 148 1
= 19716 19717
spec 66 1 2105
spec 65 5 19719
refl 19715
law 19721
subst 19718 64 59 19720 19722
+ 1 14056
= 19713 19724
spec 65 17 19719
refl 19712
law 19727
subst 19725 15364 70 19726 19728
subst 19714 19715 77 19723 19729
* 5 113
+ 14032 59
= 19731 19732
spec 73 17 13469
spec 19733 5 19734
subst 19711 19712 77 19730 19735
* 1891 1
* 1 1891
= 19737 19738
spec 66 18 2105
spec 19739 1 19740
subst 19708 19709 77 19736 19741
gen 19742
gen 19743
gen 19744
mp 81 19706 19745
intro 19746
* 17 18851
* 17 193
+ 69 19749
= 19748 19750
imp 72 19751
all 19752
* 5 4453
+ 59 19638
= 19754 19755
ind 72
* 17 4455
= 19758 1
= 69 1
+ 59 0
+ 69 0
= 19762 19684
refl 19761
law 19764
subst 19763 0 19638 19653 19765
= 1 19762
add0 59
law 19768
subst 19767 19761 59 19769 19765
subst 19760 19761 19755 19766 19770
= 19758 70
refl 19754
law 19773
subst 19772 4453 1 4459 19774
subst 19759 59 19755 19771 19775
mp 19756 19757 19776
* 112 18865
= 19778 1
* 17 9
* 112 287
= 19781 1
+ 68 17
* 112 18
+ 19784 112
= 19785 1
+ 71 17
+ 479 148
+ 19788 112
= 19789 1
+ 70 17
+ 69 19791
+ 148 112
+ 479 19793
+ 479 1
= 19794 19795
* 112 6
= 1 19797
mulS 17 1
law 19799
refl 19749
law 19801
subst 19798 19749 19791 19800 19802
refl 19792
law 19804
subst 19796 19791 19749 19803 19805
+ 19788 1
+ 479 19717
= 19807 19808
+ 14027 5
+ 19810 1
+ 14027 8
= 19811 19812
all 19813
spec 23 69 2105
spec 19814 70 19815
spec 19809 17 19816
subst 19790 19792 19750 19806 19817
= 19785 5874
refl 19783
law 19820
subst 19819 68 71 2105 19821
subst 19786 19787 19750 19818 19822
mulS 17 8
law 19824
subst 19782 19783 19750 19823 19825
= 19778 423
addS 5 1
law 19828
refl 19748
law 19830
subst 19827 18851 9 19829 19831
subst 19779 19780 19750 19826 19832
intro 19833
gen 19834
mp 19753 19777 19835
gen 19836
gen 19837
mp 75 19747 19838
intro 19839
= 19626 17893
imp 65 19841
all 19842
= 19632 48
ind 65
= 19638 1
* 0 5
= 1 19847
spec 49 1 2105
refl 48
law 19850
subst 19848 48 0 19849 19851
subst 19846 0 48 19852 19643
mp 19844 19845 19853
= 19673 1
= 19670 1
+ 64 5
* 6 17
= 1 19858
spec 62 1 2105
spec 61 5 19860
refl 17893
law 19862
subst 19859 17893 19857 19861 19863
= 19670 42
refl 19668
law 19866
subst 19865 59 64 2105 19867
subst 19856 19857 17893 19864 19868
subst 19855 19668 17893 19869 19676
intro 19870
gen 19871
mp 19843 19854 19872
gen 19873
mp 67 19840 19874
intro 19875
* 6 193
+ 19626 193
= 19877 19878
imp 61 19879
all 19880
+ 19632 0
= 18015 19882
ind 61
= 18019 1
+ 19638 0
= 1 19886
add0 19632
law 19888
refl 19882
law 19890
subst 19887 19882 19632 19889 19891
subst 2860 19632 19882 19892 19646
subst 19885 0 19882 19893 18023
mp 19883 19884 19894
* 168 6
= 19896 1
+ 16194 168
= 19898 1
+ 60 6
+ 69 5
+ 19901 168
= 19902 1
+ 60 5
s 19904
+ 19901 17
s 19906
= 19907 1
+ 19668 1
s 19909
+ 19670 5
s 19911
= 19912 1
+ 19668 193
+ 19670 6
= 19915 18853
refl 19914
law 19917
subst 19916 19668 19626 19679 19918
= 1 19915
addS 19668 1
law 19921
subst 19920 19914 19910 19922 19918
subst 19913 19914 19878 19919 19923
= 19907 193
+ 19901 1
+ 19684 5
= 19926 19927
+ 573 1
+ 19795 5
= 19929 19930
all 19931
spec 29 59 2105
spec 19932 1 19933
spec 19928 5 19934
refl 19905
law 19936
subst 19925 19904 19909 19935 19937
subst 19908 19910 19878 19924 19938
addS 60 5
law 19940
subst 19903 19905 19878 19939 19941
= 19898 18857
subst 19943 58 60 2105 18138
subst 19899 19900 19878 19942 19944
mulS 6 1
law 19946
subst 19897 18136 19878 19945 19947
intro 19948
gen 19949
mp 19881 19895 19950
gen 19951
mp 63 19876 19952
intro 19953
* 51 193
= 19955 193
imp 56 19956
all 19957
* 51 0
= 19959 0
ind 56
mul0 51
law 19962
mp 19960 19961 19963
* 51 6
= 19965 1
+ 55 51
+ 217 51
= 19968 1
+ 55 0
s 19970
+ 217 0
s 19972
= 19973 1
s 55
= 218 193
refl 19975
law 19977
subst 19976 55 1 2105 19978
= 19973 193
add0 55
law 19981
refl 19971
law 19983
subst 19980 19970 55 19982 19984
subst 19974 19975 193 19979 19985
addS 55 0
law 19987
subst 19969 19971 193 19986 19988
mulS 51 1
law 19990
subst 19966 19967 193 19989 19991
intro 19992
gen 19993
mp 19958 19964 19994
mp 57 19954 19995
intro 19996
= 13415 1
+ 19632 1
+ 19638 5
= 20000 1
= 20000 13
refl 19999
law 20003
subst 20002 19632 0 19643 20004
subst 20001 2 1 19612 20005
mulS 1 0
law 20007
subst 19998 19999 1 20006 20008
gen 20009
mp 54 19997 20010
intro 20011
* 0 193
= 20013 0
imp 49 20014
all 20015
* 0 0
= 20017 0
ind 49
mul0 0
law 20020
mp 20018 20019 20021
* 0 6
= 20023 1
+ 48 0
+ 19847 0
= 20026 1
add0 48
law 20028
subst 20027 48 0 2105 20029
mulS 0 1
law 20031
subst 20024 20025 0 20030 20032
intro 20033
gen 20034
mp 20016 20022 20035
mp 50 20012 20036
intro 20037
= 113 25
imp 20039 7057
= 128 8
= 127 5
imp 20041 20042
all 20043
spec 40 17 2105
spec 20044 5 20045
spec 20040 1 20046
= 135 1
= 18910 1
spec 14 5 4423
subst 20049 13 8 20050 2105
subst 20048 42 8 20051 18946
mp 36 20047 20052
intro 20053
gen 20054
gen 20055
gen 20056
mp 47 20038 20057
intro 20058
+ 17 193
= 20060 18851
imp 20061 37
imp 38 20062
all 20063
= 4455 4453
imp 20065 104
ind 38
subst 19596 4453 1 4459 2105
subst 5450 4455 1 20068 18870
intro 20069
mp 20066 20067 20070
= 18906 9
inj 25 8
law 20073
+ 112 6
= 20075 1
subst 20076 18851 9 19829 2105
= 1 20075
addS 17 1
law 20079
refl 20060
law 20081
subst 20078 20060 18906 20080 20082
subst 18908 20060 9 20077 20083
mp 20072 20074 20084
mp 36 2105 20085
intro 20086
intro 20087
gen 20088
mp 20064 20071 20089
gen 20090
gen 20091
mp 41 20059 20092
intro 20093
+ 112 18
= 20095 1
+ 1891 5
= 20097 1
+ 10224 1
+ 17 112
+ 20100 1
= 20101 14102
spec 13322 17 13323
spec 20102 1 20103
= 20097 13
spec 5875 5 5876
refl 19
law 20107
subst 20105 18 10224 20106 20108
subst 20098 20099 31 20104 20109
= 1 20097
+ 1891 1
= 20112 14101
spec 5818 5 5819
spec 20113 1 20114
subst 20111 19 20 20115 20108
subst 20096 19 31 20110 20116
gen 20117
gen 20118
gen 20119
mp 35 20094 20120
intro 20121
+ 17 13
+ 135 17
= 1 20124
spec 5818 1 5819
spec 13321 5 20126
refl 26
law 20128
subst 20125 26 20123 20127 20129
= 20095 113
refl 20
law 20132
subst 20131 8 13 13617 20133
subst 20096 20123 26 20130 20134
subst 20098 20 26 20135 20115
gen 20136
gen 20137
gen 20138
mp 30 20122 20139
intro 20140
+ 18 193
+ 17 18851
= 20142 20143
imp 21 20144
all 20145
+ 8 0
+ 5 4453
= 20147 20148
ind 21
+ 18 0
= 20151 1
= 18 25
= 1 4455
refl 4453
law 20155
subst 20154 4453 1 4459 20156
subst 20153 1 4453 20157 7380
add0 8
law 20159
subst 20152 8 20148 20158 20160
mp 20149 20150 20161
+ 1891 6
= 20163 1
s 19
s 20097
= 20166 1
s 20
s 20095
= 20169 1
+ 17 9
+ 112 287
= 20172 113
= 1 18865
subst 20174 18851 9 19829 18881
refl 20171
law 20176
subst 20173 9 18851 20175 20177
= 1 20172
addS 17 8
law 20180
subst 20179 20171 20168 20181 20177
subst 20170 20171 20143 20178 20182
= 20166 193
refl 20165
law 20185
subst 20184 19 20 2105 20186
subst 20167 20168 20143 20183 20187
addS 18 1
law 20189
subst 20164 20165 20143 20188 20190
intro 20191
gen 20192
mp 20146 20162 20193
gen 20194
gen 20195
mp 24 20141 20196
intro 20197
= 18851 15943
imp 14 20199
all 20200
= 4453 2
ind 14
+ 0 5
= 1 20204
refl 2
law 20206
subst 20205 2 1 19612 20207
subst 19594 1 2 20208 4459
mp 20202 20203 20209
= 287 1
s 13
= 1 15946
spec 11 1 2105
spec 10 5 20214
subst 20213 15943 20212 20215 15991
= 287 193
refl 9
law 20218
subst 20217 8 13 2105 20219
subst 20211 20212 15943 20216 20220
subst 18866 9 15943 20221 19829
intro 20222
gen 20223
mp 20201 20210 20224
gen 20225
mp 16 20198 20226
intro 20227
+ 6 193
s 18851
= 20229 20230
imp 10 20231
all 20232
+ 193 0
= 20234 4454
ind 10
+ 6 0
= 20237 1
subst 18807 1 4453 20157 6047
add0 193
law 20240
subst 20238 193 4454 20239 20241
mp 20235 20236 20242
+ 168 6
= 20244 1
s 7
s 15949
= 20247 1
s 9
s 287
= 20250 193
refl 20249
law 20252
subst 20251 9 18851 20175 20253
= 20247 193
refl 20246
law 20256
subst 20255 7 9 2105 20257
subst 20248 20249 20230 20254 20258
addS 6 1
law 20260
subst 20245 20246 20230 20259 20261
intro 20262
gen 20263
mp 20233 20243 20264
gen 20265
mp 12 20228 20266
intro 20267
+ 0 193
= 20269 193
imp 3 20270
all 20271
+ 0 0
= 20273 0
ind 3
add0 0
law 20276
mp 20274 20275 20277
+ 0 6
= 20279 1
s 2
s 20204
= 20282 193
refl 20281
law 20284
subst 20283 2 1 2105 20285
addS 0 1
law 20287
subst 20280 20281 193 20286 20288
intro 20289
gen 20290
mp 20272 20278 20291
mp 4 20268 20292"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 6 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n1 + n3) = (Nat.succ n0)) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False))) → ((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = (Nat.succ n0)) → False)) → False) → (((∀ n5 : Nat, (((n4 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n1) → False)) → False)))))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n1 + n3) = (Nat.succ n0)) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False))) → ((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = (Nat.succ n0)) → False)) → False) → (((∀ n5 : Nat, (((n4 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n1) → False)) → False)))))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ n0)) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n0) → False)) → False))) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = (Nat.succ n0)) → False)) → False) → (((∀ n6 : Nat, (((n5 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n1) → False)) → False)))))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False)) → ((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ n0)) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n0) → False)) → False))) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((n4 + n6) = (Nat.succ n0)) → False)) → False) → (((∀ n6 : Nat, (((n5 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n1) → False)) → False)))))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n3) → False)) → False)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n2) → False)) → False)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = 0) → False) → (((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ n0)) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n0) → False)) → False))) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ (Nat.succ n10)) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((n6 + n8) = (Nat.succ n0)) → False)) → False) → (((∀ n8 : Nat, (((n7 + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((n6 + n8) = n1) → False)) → False)))))) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ n8)) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))) → False)) → False) → False)) → False))))))) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n2 + n6) = n0) → False)) → False) → ((n2 + n3) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = n2) → False)) → False) → (n3 = 0)) → False)) → False) → (((((∀ n6 : Nat, (((n4 + n6) = (Nat.succ n3)) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((n6 + n7) = n3) → False)) → False))) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ (Nat.succ n10)) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))) → False)) → False) → False)) → False))))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((n6 + n8) = (Nat.succ n3)) → False)) → False) → (((∀ n8 : Nat, (((n7 + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((n6 + n8) = n4) → False)) → False)))))) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n5 = 0)) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n1 + n2) = (Nat.succ n0)) → False)) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n0) → False)) → False))) → ((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = (Nat.succ n0)) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n1) → False)) → False)))))) → False)) → False) → False)) → False) → ((((n1 = 0) → (n0 = 0)) → (((n0 = 0) → (n1 = 0)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (n0 + (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + (Nat.succ (Nat.succ 0)))) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (n2 + n3))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n1 + n3) = (Nat.succ n0))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3))))))))) → (∃ n4 : Nat, ((n3 + n4) = n0)))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4))))))))) → ((∃ n5 : Nat, ((n3 + n5) = (Nat.succ n0))) → ((∃ n5 : Nat, ((n4 + n5) = n0)) → (∃ n5 : Nat, ((n3 + n5) = n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))) → (∃ n3 : Nat, ((n2 + n3) = n0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n1 + n3) = (Nat.succ n0))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3))))))))) → (∃ n4 : Nat, ((n3 + n4) = n0)))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4))))))))) → ((∃ n5 : Nat, ((n3 + n5) = (Nat.succ n0))) → ((∃ n5 : Nat, ((n4 + n5) = n0)) → (∃ n5 : Nat, ((n3 + n5) = n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2))))))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ n0))) ∧ ((∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4))))))))) → (∃ n5 : Nat, ((n4 + n5) = n0)))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5))))))))) → ((∃ n6 : Nat, ((n4 + n6) = (Nat.succ n0))) → ((∃ n6 : Nat, ((n5 + n6) = n0)) → (∃ n6 : Nat, ((n4 + n6) = n1))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3))))))))) → (((∃ n4 : Nat, ((n2 + n4) = n1)) → (∃ n4 : Nat, ((n3 + n4) = n0))) ∧ ((∃ n4 : Nat, ((n3 + n4) = n0)) → (∃ n4 : Nat, ((n2 + n4) = n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ n0))) ∧ ((∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4))))))))) → (∃ n5 : Nat, ((n4 + n5) = n0)))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5))))))))) → ((∃ n6 : Nat, ((n4 + n6) = (Nat.succ n0))) → ((∃ n6 : Nat, ((n5 + n6) = n0)) → (∃ n6 : Nat, ((n4 + n6) = n1))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3))))))))) → (((∃ n4 : Nat, (((Nat.succ n1) + n4) = n2)) → (∃ n4 : Nat, (((Nat.succ n0) + n4) = n3))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ n1) + n4) = n2)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 = 0) → False) → (((∃ n6 : Nat, ((n1 + n6) = (Nat.succ n0))) ∧ ((∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n6))))))))) → (∃ n7 : Nat, ((n6 + n7) = n0)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ (Nat.succ n10)) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7))))))))) → ((∃ n8 : Nat, ((n6 + n8) = (Nat.succ n0))) → ((∃ n8 : Nat, ((n7 + n8) = n0)) → (∃ n8 : Nat, ((n6 + n8) = n1))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ n8)) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n8))) * n7))) + (n9 + n10))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n2))))))))) → ((((∃ n6 : Nat, ((n2 + n6) = n0)) → ((n2 + n3) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = n2)) → (n3 = 0))) → (((∃ n6 : Nat, ((n4 + n6) = (Nat.succ n3))) ∧ ((∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6))))))))) → (∃ n7 : Nat, ((n6 + n7) = n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ (Nat.succ n10)) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n10))) * n9))) + (n11 + n12))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7))))))))) → ((∃ n8 : Nat, ((n6 + n8) = (Nat.succ n3))) → ((∃ n8 : Nat, ((n7 + n8) = n3)) → (∃ n8 : Nat, ((n6 + n8) = n4))))))))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ (Nat.succ 0)))) → (n5 = 0))) → (∃ n6 : Nat, ((n4 + n6) = n5)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n1 + n2) = (Nat.succ n0))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))) → (∃ n3 : Nat, ((n2 + n3) = n0)))) ∧ (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3))))))))) → ((∃ n4 : Nat, ((n2 + n4) = (Nat.succ n0))) → ((∃ n4 : Nat, ((n3 + n4) = n0)) → (∃ n4 : Nat, ((n2 + n4) = n1))))))))) → (((n1 = 0) → (n0 = 0)) ∧ ((n0 = 0) → (n1 = 0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3))))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = (n0 + (Nat.succ (Nat.succ 0))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (n0 + (Nat.succ (Nat.succ 0)))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + (Nat.succ (Nat.succ 0)))) * n5))) + n1))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = (n0 + (Nat.succ 0)))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n5))) + n3))))))))) → (n1 = (n2 + n3)))))))))))))))))) :=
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
