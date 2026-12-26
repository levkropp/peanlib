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
v n5
= 25 82
imp 83 10
all 84
imp 85 10
= 32 26
imp 87 10
all 88
imp 89 10
imp 64 90
imp 86 91
all 92
all 93
= 3 26
imp 95 10
all 96
imp 97 10
* 1 4
s 99
= 32 100
imp 101 10
all 102
imp 103 10
* 2 100
+ 105 6
= 82 106
imp 107 10
all 108
imp 109 10
imp 110 10
imp 104 111
imp 112 10
* 24 4
s 114
= 32 115
imp 116 10
all 117
imp 118 10
* 2 115
+ 120 6
= 82 121
imp 122 10
all 123
imp 124 10
imp 125 10
imp 119 126
imp 127 10
= 14 6
imp 128 129
imp 113 130
imp 30 131
imp 98 132
all 133
all 134
all 135
+ 0 2
= 137 4
imp 138 10
all 139
imp 140 10
imp 136 141
imp 94 142
all 143
all 144
all 145
all 146
* 24 26
s 148
= 32 149
imp 150 10
all 151
imp 152 10
* 2 149
+ 154 6
= 33 155
imp 156 10
all 157
imp 158 10
imp 159 10
imp 153 160
imp 161 10
= 32 4
imp 163 10
all 164
imp 165 10
imp 162 166
imp 86 167
all 168
all 169
* 1 33
s 171
= 32 172
imp 173 10
all 174
imp 175 10
* 2 172
+ 177 6
= 40 178
imp 179 10
all 180
imp 181 10
imp 182 10
imp 176 183
imp 184 10
imp 49 129
imp 185 186
imp 30 187
imp 98 188
all 189
all 190
all 191
= 32 14
imp 193 10
all 194
imp 195 10
* 31 82
s 197
= 25 198
imp 199 10
all 200
imp 201 10
* 2 198
+ 203 14
= 26 204
imp 205 10
all 206
imp 207 10
imp 208 10
imp 202 209
imp 210 10
imp 211 10
imp 166 212
imp 213 10
imp 214 10
all 215
imp 216 10
imp 217 10
= 3 14
imp 219 10
all 220
imp 221 10
imp 218 222
imp 196 223
imp 192 224
imp 170 225
all 226
all 227
all 228
all 229
all 230
imp 196 217
all 232
+ 6 2
= 234 14
imp 235 10
all 236
imp 237 10
imp 233 238
all 239
all 240
all 241
all 242
imp 243 10
imp 231 244
imp 245 10
imp 246 10
imp 147 247
imp 248 10
imp 249 10
imp 81 250
imp 251 10
= 32 82
imp 253 10
all 254
imp 255 10
* 31 0
s 257
= 25 258
imp 259 10
all 260
imp 261 10
* 2 258
+ 263 14
= 4 264
imp 265 10
all 266
imp 267 10
imp 268 10
imp 262 269
imp 270 10
imp 271 10
imp 256 272
imp 273 10
imp 274 10
all 275
imp 276 10
imp 256 277
all 278
= 14 0
imp 279 280
imp 136 281
imp 94 282
all 283
all 284
all 285
all 286
imp 287 10
imp 252 288
imp 289 10"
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
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 168 690
s 717
= 7 718
imp 719 89
all 720
imp 721 89
v n9
* 1 718
+ 724 5
= 723 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 722 730
imp 731 89
imp 732 528
imp 511 733
all 734
all 735
= 169 112
imp 737 89
all 738
imp 739 89
= 364 643
imp 741 89
all 742
imp 743 89
imp 744 89
imp 641 745
imp 746 89
imp 747 528
imp 740 748
imp 736 749
all 750
all 751
all 752
all 753
all 754
all 755
all 756
* 283 519
s 758
= 7 759
imp 760 89
all 761
imp 762 89
* 1 759
+ 764 5
= 690 765
imp 766 89
all 767
imp 768 89
imp 769 89
imp 763 770
imp 771 89
= 1 364
= 5 127
imp 773 774
imp 773 89
imp 776 104
imp 777 89
imp 775 778
imp 779 89
imp 780 89
imp 772 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 379 789
all 790
* 283 723
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n10
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
= 1 519
= 5 512
imp 808 809
imp 808 89
imp 811 104
imp 812 89
imp 810 813
imp 814 89
imp 815 89
imp 807 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 325 821
imp 511 822
all 823
all 824
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 791 831
all 832
all 833
all 834
all 835
all 836
= 127 112
= 1 17
imp 838 839
imp 838 89
= 1 5
imp 841 842
imp 843 89
imp 840 844
imp 845 89
imp 846 89
all 847
imp 848 89
all 849
all 850
all 851
all 852
all 831
all 854
all 855
all 856
all 857
= 113 127
imp 859 89
all 860
imp 861 89
= 25 127
imp 863 89
all 864
imp 865 89
= 5 17
imp 867 89
= 5 112
imp 869 839
imp 869 89
imp 871 842
imp 872 89
imp 870 873
imp 874 89
= 7 127
imp 876 89
all 877
imp 878 89
imp 875 879
imp 868 880
imp 866 881
imp 862 882
all 883
all 884
all 885
all 886
= 17 112
imp 888 89
= 17 127
= 1 112
imp 890 891
imp 890 89
imp 893 839
imp 894 89
imp 892 895
imp 896 89
imp 774 891
imp 774 89
imp 899 842
imp 900 89
imp 898 901
imp 902 89
imp 903 37
imp 897 904
imp 871 905
imp 889 906
all 907
all 908
all 909
all 910
all 911
= 169 563
imp 913 89
all 914
imp 915 89
= 7 561
imp 917 89
all 918
imp 919 89
imp 732 920
imp 916 921
all 922
all 923
s 512
= 665 925
imp 926 89
all 927
imp 928 89
= 169 925
imp 930 89
all 931
imp 932 89
* 168 723
s 934
= 7 935
imp 936 89
all 937
imp 938 89
* 1 935
+ 940 5
= 798 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 939 946
imp 947 89
imp 948 37
imp 807 949
imp 933 950
imp 929 951
all 952
all 953
all 954
* 283 512
s 956
= 7 957
imp 958 89
all 959
imp 960 89
* 1 957
+ 962 5
= 519 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 961 968
imp 969 89
= 1 127
imp 971 869
imp 971 89
imp 973 104
imp 974 89
imp 972 975
imp 976 89
imp 977 89
imp 807 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 528 983
imp 511 984
all 985
all 986
imp 528 879
imp 511 988
all 989
all 990
= 665 512
imp 992 89
all 993
imp 994 89
imp 699 37
imp 772 996
imp 683 997
imp 995 998
all 999
all 1000
all 1001
imp 1002 89
imp 991 1003
imp 1004 89
imp 987 1005
imp 970 1006
imp 955 1007
imp 924 1008
all 1009
all 1010
all 1011
all 1012
all 1013
all 1014
all 1015
= 7 723
imp 1017 89
all 1018
imp 1019 89
imp 325 1020
imp 511 1021
all 1022
all 1023
imp 747 37
imp 624 1025
imp 683 1026
imp 995 1027
all 1028
all 1029
all 1030
= 113 519
imp 1032 89
all 1033
imp 1034 89
imp 1031 1035
imp 1024 1036
all 1037
all 1038
all 1039
= 7 925
imp 1041 89
all 1042
imp 1043 89
imp 325 1044
imp 916 1045
all 1046
all 1047
imp 933 1026
imp 929 1049
all 1050
all 1051
all 1052
= 665 561
imp 1054 89
all 1055
imp 1056 89
imp 1053 1057
imp 1048 1058
imp 1040 1059
all 1060
all 1061
all 1062
all 1063
= 7 512
imp 1065 89
all 1066
imp 1067 89
imp 325 1068
imp 511 1069
all 1070
all 1071
imp 1031 862
imp 1072 1073
all 1074
all 1075
all 1076
all 1077
* 6 364
s 1079
= 169 1080
imp 1081 89
all 1082
imp 1083 89
* 1 1080
+ 1085 17
= 512 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1084 1091
imp 1092 89
imp 1093 89
imp 879 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
= 665 17
imp 1101 89
all 1102
imp 1103 89
imp 1100 1104
imp 379 1105
imp 1002 1106
imp 991 1107
all 1108
all 1109
all 1110
all 1111
all 1112
imp 379 1099
all 1114
* 6 519
s 1116
= 169 1117
imp 1118 89
all 1119
imp 1120 89
* 1 1117
+ 1122 17
= 690 1123
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
imp 1121 1128
imp 1129 89
imp 1130 89
imp 1068 1131
imp 1132 89
imp 325 1133
imp 511 1134
all 1135
all 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1115 1143
all 1144
all 1145
all 1146
all 1147
imp 1115 204
all 1149
all 1150
all 1151
all 1152
= 7 364
imp 1154 89
all 1155
imp 1156 89
* 6 112
s 1158
= 169 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 17
= 127 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1157 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1157 1178
all 1179
imp 1180 888
imp 1031 1181
imp 1072 1182
all 1183
all 1184
all 1185
all 1186
imp 1153 89
imp 1113 1188
imp 1189 89
imp 1190 89
imp 1078 1191
imp 1192 89
imp 1193 89
imp 716 1194
imp 1195 89
hyp
mp 716 1197 1197
mp 1078 1197 1197
mp 1113 1197 1197
* 6 512
s 1201
= 169 1202
imp 1203 89
all 1204
imp 1205 89
* 1 1202
+ 1207 17
= 519 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1206 1213
imp 1214 89
imp 1215 89
imp 1157 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 379 1221
all 1222
= 7 519
imp 1224 89
all 1225
imp 1226 89
* 6 690
s 1228
= 169 1229
imp 1230 89
all 1231
imp 1232 89
* 1 1229
+ 1234 17
= 723 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
imp 1233 1240
imp 1241 89
imp 1242 89
imp 1227 1243
imp 1244 89
imp 325 1245
imp 511 1246
all 1247
all 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1223 1255
imp 879 1131
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 379 1261
all 1262
* 6 723
s 1264
= 169 1265
imp 1266 89
all 1267
imp 1268 89
* 1 1265
+ 1270 17
= 798 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1269 1276
imp 1277 89
imp 1278 89
imp 1068 1279
imp 1280 89
imp 325 1281
imp 511 1282
all 1283
all 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1263 1291
all 1292
= 723 1086
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1084 1298
imp 1299 89
imp 1300 89
imp 879 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 379 1306
all 1307
v n11
= 1309 1123
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1121 1314
imp 1315 89
imp 1316 89
imp 1068 1317
imp 1318 89
imp 325 1319
imp 511 1320
all 1321
all 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1308 1329
all 1330
all 1331
spec 1147 112 1197
spec 1332 17 1333
spec 1293 5 1334
spec 1256 1 1335
mp 1115 1336 1197
= 364 318
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 307 1342
imp 1343 89
imp 1344 1227
imp 683 1345
all 1346
all 1347
= 665 519
imp 1349 89
all 1350
imp 1351 89
= 169 519
imp 1353 89
all 1354
imp 1355 89
= 512 617
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 616 1361
imp 1362 89
= 512 643
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 641 1368
imp 1369 89
imp 1370 37
imp 1363 1371
imp 1356 1372
imp 1352 1373
all 1374
all 1375
all 1376
= 128 364
imp 1378 89
all 1379
imp 1380 89
imp 1377 1381
imp 1348 1382
= 7 690
imp 1384 89
all 1385
imp 1386 89
imp 325 1387
imp 1356 1388
all 1389
all 1390
= 665 690
imp 1392 89
all 1393
imp 1394 89
= 169 690
imp 1396 89
all 1397
imp 1398 89
imp 1399 1026
imp 1395 1400
all 1401
all 1402
all 1403
+ 364 1
= 1405 512
imp 1406 89
all 1407
imp 1408 89
imp 1404 1409
imp 1391 1410
all 1411
spec 1077 112 1197
spec 1039 17 1413
spec 1412 5 1414
spec 1383 1 1415
= 665 1229
imp 1417 89
all 1418
imp 1419 89
+ 1234 112
= 723 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1420 1426
imp 1427 89
imp 1428 89
imp 1227 1429
imp 1430 89
imp 624 1431
imp 995 1432
= 7 381
imp 1434 89
all 1435
imp 1436 89
* 1 381
+ 1438 5
= 512 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1437 1444
imp 1445 89
imp 1387 1279
imp 1447 89
imp 1446 1448
imp 1356 1449
all 1450
spec 1451 5 1197
spec 1433 1 1452
mp 511 1453 1197
mp 325 1454 1197
mp 1068 1197 1197
intro 1456
intro 1457
mp 1132 1455 1458
intro 1459
dne 1460
intro 1461
intro 1462
gen 1463
gen 1464
mp 1072 1416 1465
= 562 935
imp 1467 89
all 1468
imp 1469 89
+ 940 127
= 798 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1470 1476
imp 1477 89
= 112 1
imp 948 1479
imp 1478 1480
* 283 798
s 1482
= 169 1483
imp 1484 89
all 1485
imp 1486 89
* 1 1483
+ 1488 17
= 1309 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1487 1494
imp 1495 89
= 7 1483
imp 1497 89
all 1498
imp 1499 89
+ 1488 5
= 1309 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1500 1506
imp 1507 89
imp 1508 104
imp 1496 1509
all 1510
* 283 1309
s 1512
= 169 1513
imp 1514 89
all 1515
imp 1516 89
v n12
* 1 1513
+ 1519 17
= 1518 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1517 1525
imp 1526 89
= 7 1513
imp 1528 89
all 1529
imp 1530 89
+ 1519 5
= 1518 1532
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1531 1537
imp 1538 89
imp 1539 104
imp 1527 1540
all 1541
all 1542
v n13
= 1544 462
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 460 1549
imp 1550 89
= 1544 617
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 616 1556
imp 1557 89
imp 1558 104
imp 1551 1559
all 1560
all 1561
all 1562
spec 630 690 1197
spec 1563 519 1564
spec 1543 1 1565
spec 1511 17 1566
spec 1481 5 1567
= 562 519
imp 1569 89
all 1570
imp 1571 89
* 561 364
s 1573
= 7 1574
imp 1575 89
all 1576
imp 1577 89
* 1 1574
+ 1579 5
= 512 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 1578 1585
imp 1586 89
= 562 1265
imp 1588 89
all 1589
imp 1590 89
+ 1270 127
= 798 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 1591 1597
imp 1598 89
imp 1599 89
imp 1387 1600
imp 1601 89
imp 1587 1602
imp 1572 1603
* 6 798
s 1605
= 169 1606
imp 1607 89
all 1608
imp 1609 89
* 1 1606
+ 1611 17
= 1309 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1610 1617
imp 1618 89
imp 1619 89
imp 1020 1620
imp 1621 89
imp 528 1622
imp 1399 1623
all 1624
spec 1625 17 1197
spec 1604 1 1626
mp 995 1627 1197
mp 624 1628 1197
mp 1428 1197 1197
intro 1630
intro 1631
mp 1430 1629 1632
intro 1633
dne 1634
mp 1428 1568 1635
= 7 384
imp 1637 89
all 1638
imp 1639 89
* 1 384
+ 1641 5
= 512 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1640 1647
imp 1648 89
= 665 1265
imp 1650 89
all 1651
imp 1652 89
+ 1270 112
= 798 1654
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1653 1659
imp 1660 89
imp 1661 89
imp 1387 1662
imp 1663 89
imp 1649 1664
imp 1352 1665
spec 1625 5 1197
spec 1666 1 1667
mp 683 1668 1197
mp 747 1669 1197
mp 1242 1197 1197
intro 1671
intro 1672
mp 1244 1670 1673
intro 1674
dne 1675
mp 1242 1636 1676
intro 1677
intro 1678
intro 1679
intro 1680
gen 1681
gen 1682
gen 1683
mp 1031 1466 1684
mp 862 1197 1685
intro 1686
gen 1687
mp 1139 1197 1688
intro 1689
dne 1690
mp 375 1197 1691
intro 1692
gen 1693
mp 1142 1337 1694
intro 1695
dne 1696
intro 1697
gen 1698
gen 1699
gen 1700
gen 1701
mp 1153 1200 1702
intro 1703
mp 1190 1199 1704
intro 1705
mp 1193 1198 1706
intro 1707
mp 1196 1197 1708
imp 363 1479
imp 635 1710
spec 214 17 1197
spec 1711 112 1712
mp 1072 1416 1197
mp 1031 1714 1197
mp 862 1713 1715
= 169 425
imp 1717 89
all 1718
imp 1719 89
* 1 425
+ 1721 17
= 364 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1720 1727
imp 1728 89
imp 1729 89
imp 1068 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 379 1735
all 1736
imp 1737 363
= 519 1086
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1084 1743
imp 1744 89
imp 1745 89
imp 879 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 379 1751
all 1752
imp 1753 204
all 1754
all 1755
spec 1152 5 1197
spec 1756 1 1757
spec 1150 17 1758
spec 1738 112 1759
mp 1180 1760 1197
mp 132 1716 1761
intro 1762
intro 1763
intro 1764
gen 1765
gen 1766
gen 1767
gen 1768
mp 1187 1709 1769
intro 1770
intro 1771
mp 1153 1772 1702
intro 1773
= 7 168
imp 1775 89
all 1776
imp 1777 89
imp 1778 1099
all 1779
imp 916 1134
all 1781
all 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1780 1789
imp 1144 1790
all 1791
= 7 0
imp 1793 89
all 1794
imp 1795 89
imp 423 1730
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1796 1801
all 1802
= 169 0
imp 1804 89
all 1805
imp 1806 89
imp 325 1218
imp 1807 1808
all 1809
all 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1803 1817
ind 1144
= 0 318
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
imp 307 1824
imp 1825 89
imp 1826 1096
imp 1807 1827
all 1828
all 1829
imp 1830 89
all 1831
imp 1832 89
spec 1815 0 1197
* 168 0
s 1835
= 7 1836
imp 1837 89
all 1838
imp 1839 89
* 1 1836
+ 1841 5
= 0 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1840 1847
imp 1848 89
imp 1849 1798
imp 1807 1850
all 1851
all 1852
spec 1831 0 1197
= 169 17
imp 1855 89
all 1856
imp 1857 89
spec 181 5 1197
= 2 17
imp 1860 89
all 1861
imp 1862 89
= 665 0
imp 1864 89
all 1865
imp 1866 89
= 665 5
imp 1868 89
all 1869
imp 1870 89
imp 97 1871
imp 1867 1872
= 562 17
imp 1874 89
all 1875
imp 1876 89
= 562 5
imp 1878 89
all 1879
imp 1880 89
imp 108 1881
imp 1877 1882
all 1883
spec 125 6 1197
spec 1884 0 1885
spec 1873 5 1886
mp 1807 1887 1197
spec 97 5 1197
mp 1863 1888 1889
mp 1858 1859 1890
intro 1891
dne 1892
intro 1893
intro 1894
gen 1895
gen 1896
mp 1853 1854 1897
intro 1898
mp 1833 1834 1899
intro 1900
intro 1901
mp 1818 1819 1902
imp 287 1221
spec 1904 1 1197
= 25 168
imp 1906 89
all 1907
imp 1908 89
imp 121 186
imp 740 1910
imp 108 1871
imp 1104 1912
all 1913
spec 125 193 1197
spec 1914 5 1915
spec 1911 6 1916
mp 379 1917 1197
spec 102 5 1197
mp 1909 1918 1919
mp 1778 1905 1920
intro 1921
gen 1922
mp 1115 1197 1923
imp 933 1246
all 1925
all 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
s 519
= 169 1934
imp 1935 89
all 1936
imp 1937 89
imp 325 1448
imp 1938 1939
all 1940
all 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
= 562 1202
imp 1949 89
all 1950
imp 1951 89
+ 1207 127
= 519 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1952 1958
imp 1959 89
imp 1960 89
imp 1157 1961
imp 1962 89
imp 1963 89
all 1964
= 665 283
imp 1966 89
all 1967
imp 1968 89
imp 1133 89
all 1970
imp 1971 89
imp 920 1972
spec 1973 17 1197
spec 92 168 1197
mp 1969 1974 1975
s 690
= 169 1977
imp 1978 89
all 1979
imp 1980 89
imp 325 1622
imp 1981 1982
all 1983
all 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
* 925 5
s 1992
= 665 1993
imp 1994 89
all 1995
imp 1996 89
* 1 1993
+ 1998 112
= 17 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 1997 2004
imp 2005 89
imp 528 325
imp 1399 2007
all 2008
all 2009
imp 2010 89
imp 2006 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
* 1934 5
s 2019
= 665 2020
imp 2021 89
all 2022
imp 2023 89
* 1 2020
+ 2025 112
= 17 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2024 2031
imp 2032 89
= 169 723
imp 2034 89
all 2035
imp 2036 89
imp 2037 700
all 2038
all 2039
imp 2040 89
imp 2033 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 732 325
imp 683 2050
all 2051
all 2052
imp 2053 89
imp 679 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
all 2062
= 798 692
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
imp 689 2068
imp 2069 89
imp 2070 325
imp 683 2071
all 2072
all 2073
imp 2074 89
imp 679 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
all 2083
all 2084
spec 715 17 1197
spec 2085 5 2086
spec 2063 112 2087
spec 2049 1 2088
s 723
= 169 2090
imp 2091 89
all 2092
imp 2093 89
= 7 798
imp 2095 89
all 2096
imp 2097 89
* 6 1309
s 2099
= 169 2100
imp 2101 89
all 2102
imp 2103 89
* 1 2100
+ 2105 17
= 1518 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2104 2111
imp 2112 89
imp 2113 89
imp 2098 2114
imp 2115 89
imp 325 2116
imp 2094 2117
all 2118
all 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
s 798
= 169 2127
imp 2128 89
all 2129
imp 2130 89
= 7 1309
imp 2132 89
all 2133
imp 2134 89
* 6 1518
s 2136
= 169 2137
imp 2138 89
all 2139
imp 2140 89
* 1 2137
+ 2142 17
= 1544 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2141 2148
imp 2149 89
imp 2150 89
imp 2135 2151
imp 2152 89
imp 325 2153
imp 2131 2154
all 2155
all 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 1344 2116
imp 2094 2164
all 2165
all 2166
imp 2167 89
all 2168
imp 2169 89
spec 2161 5 1197
spec 2168 1 1197
= 5 519
imp 2173 89
= 665 723
imp 2175 89
all 2176
imp 2177 89
= 665 2100
imp 2179 89
all 2180
imp 2181 89
+ 2105 112
= 1518 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 2182 2188
imp 2189 89
imp 2190 89
imp 2098 2191
imp 2192 89
imp 772 2193
imp 2178 2194
= 169 798
imp 2196 89
all 2197
imp 2198 89
imp 732 2153
imp 2199 2200
all 2201
spec 2202 5 1197
spec 2195 1 2203
mp 1399 2204 1197
imp 732 1446
imp 2199 2206
all 2207
all 2208
= 169 1309
imp 2210 89
all 2211
imp 2212 89
imp 948 528
imp 2213 2214
all 2215
all 2216
imp 624 772
imp 2178 2218
imp 2217 2219
= 169 1518
imp 2221 89
all 2222
imp 2223 89
* 168 798
s 2225
= 7 2226
imp 2227 89
all 2228
imp 2229 89
* 1 2226
+ 2231 5
= 1309 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2230 2237
imp 2238 89
imp 2239 699
imp 2224 2240
all 2241
all 2242
imp 1446 732
imp 2199 2244
imp 2243 2245
all 2246
* 168 1309
s 2248
= 7 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 5
= 1518 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2253 2260
imp 2261 89
imp 2262 732
imp 511 2263
all 2264
all 2265
imp 528 948
imp 740 2267
imp 2266 2268
all 2269
all 2270
* 168 1518
s 2272
= 7 2273
imp 2274 89
all 2275
imp 2276 89
* 1 2273
+ 2278 5
= 1544 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2277 2284
imp 2285 89
= 798 521
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 518 2291
imp 2292 89
imp 2286 2293
imp 511 2294
all 2295
all 2296
= 690 643
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 641 2302
imp 2303 89
imp 2304 2239
imp 740 2305
imp 2297 2306
all 2307
all 2308
all 2309
* 168 1544
s 2311
= 7 2312
imp 2313 89
all 2314
imp 2315 89
v n14
* 1 2312
+ 2318 5
= 2317 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 2316 2324
imp 2325 89
imp 2326 528
imp 511 2327
all 2328
all 2329
imp 747 2262
imp 740 2331
imp 2330 2332
all 2333
all 2334
all 2335
all 2336
v n15
= 2338 725
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 722 2343
imp 2344 89
imp 2345 528
imp 511 2346
all 2347
all 2348
= 1544 521
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 518 2354
imp 2355 89
imp 747 2356
imp 740 2357
imp 2349 2358
all 2359
all 2360
all 2361
all 2362
all 2363
spec 756 512 1197
spec 2364 364 2365
spec 2337 112 2366
spec 2310 17 2367
spec 2271 519 2368
spec 2247 5 2369
spec 2220 1 2370
mp 2209 2371 1197
mp 1399 2372 1197
mp 325 2373 1197
mp 528 2205 2374
intro 2375
= 25 690
imp 2377 89
all 2378
imp 2379 89
= 17 1
imp 2381 89
imp 2382 1871
imp 121 2383
spec 210 5 1197
spec 2384 519 2385
= 665 6
imp 2387 89
all 2388
imp 2389 89
imp 2390 121
spec 252 5 1197
spec 2391 519 2392
mp 1981 2393 1197
mp 2380 2386 2394
mp 2174 2395 1197
mp 1399 2376 2396
mp 1622 1197 2397
intro 2398
imp 2262 89
imp 2199 2400
imp 2401 89
refl 5
law 2403
subst 839 5 519 1197 2404
+ 2090 1
= 2406 2100
imp 2407 89
all 2408
imp 2409 89
+ 2105 723
= 1518 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2410 2416
imp 2417 89
imp 2418 89
imp 2098 2419
imp 2420 89
* 1977 112
s 2422
= 7 2423
imp 2424 89
all 2425
imp 2426 89
* 1 2423
+ 2428 5
= 127 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2427 2434
imp 2435 89
+ 563 1
= 2437 2423
imp 2438 89
all 2439
imp 2440 89
+ 2428 364
= 127 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2441 2447
imp 2448 89
+ 925 1
* 2090 127
s 2451
= 2450 2452
imp 2453 89
all 2454
imp 2455 89
* 1 2452
+ 2457 512
= 364 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2456 2463
imp 2464 89
= 7 2452
imp 2466 89
all 2467
imp 2468 89
+ 2457 5
= 364 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2469 2475
imp 2476 89
= 364 1
imp 2477 2478
imp 2465 2479
* 2127 364
s 2481
= 169 2482
imp 2483 89
all 2484
imp 2485 89
* 1 2482
+ 2487 17
= 512 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2486 2493
imp 2494 89
= 7 2482
imp 2496 89
all 2497
imp 2498 89
+ 2487 5
= 512 2500
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
imp 2499 2505
imp 2506 89
imp 2507 104
imp 2495 2508
all 2509
= 169 957
imp 2511 89
all 2512
imp 2513 89
+ 962 17
= 519 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2514 2520
imp 2521 89
imp 970 104
imp 2522 2523
all 2524
all 2525
= 690 462
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
imp 460 2531
imp 2532 89
= 690 617
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 616 2538
imp 2539 89
imp 2540 104
imp 2533 2541
all 2542
all 2543
all 2544
spec 630 112 1197
spec 2545 17 2546
spec 2526 519 2547
spec 2510 127 2548
spec 2480 1 2549
mp 2449 2550 1197
subst 1729 5 519 1197 1197
mp 2436 2551 2552
subst 2421 127 1 2553 1197
subst 2402 519 5 2405 2554
mp 1622 1197 2555
intro 2556
mp 2174 2399 2557
intro 2558
dne 2559
intro 2560
intro 2561
gen 2562
gen 2563
mp 1985 2172 2564
intro 2565
mp 2170 2171 2566
intro 2567
intro 2568
mp 2010 1197 1197
intro 2570
intro 2571
mp 2012 1197 2572
intro 2573
dne 2574
mp 2010 2569 2575
intro 2576
mp 2006 1197 1197
intro 2578
intro 2579
mp 2012 1197 2580
intro 2581
dne 2582
mp 2006 2577 2583
intro 2584
mp 2013 2585 1197
mp 2163 1197 2586
intro 2587
gen 2588
mp 2015 1197 2589
intro 2590
dne 2591
mp 2126 1197 2592
intro 2593
gen 2594
mp 2018 2089 2595
intro 2596
dne 2597
mp 1991 1197 2598
intro 2599
gen 2600
mp 1965 1976 2601
intro 2602
dne 2603
mp 1948 1197 2604
intro 2605
gen 2606
mp 1139 1197 2607
intro 2608
dne 2609
mp 1933 1197 2610
intro 2611
gen 2612
mp 1142 1924 2613
intro 2614
dne 2615
intro 2616
intro 2617
gen 2618
mp 1792 1903 2619
gen 2620
gen 2621
gen 2622
mp 1148 1774 2623
intro 2624
* 563 5
s 2626
= 665 2627
imp 2628 89
all 2629
imp 2630 89
* 1 2627
+ 2632 112
= 17 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 2631 2638
imp 2639 89
imp 1356 2050
all 2641
all 2642
imp 2643 89
imp 2640 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 948 325
imp 1399 2652
all 2653
all 2654
imp 2655 89
imp 2006 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2239 325
imp 683 2665
all 2666
all 2667
imp 2668 89
imp 679 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
all 2677
= 1518 692
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 689 2683
imp 2684 89
imp 2685 325
imp 683 2686
all 2687
all 2688
imp 2689 89
imp 679 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
all 2698
all 2699
spec 715 127 1197
spec 2700 112 2701
spec 2678 17 2702
spec 2664 1 2703
= 562 112
imp 2705 89
all 2706
imp 2707 89
= 2437 127
imp 2709 89
all 2710
imp 2711 89
= 665 1977
imp 2713 89
all 2714
imp 2715 89
imp 1981 1026
imp 2716 2717
all 2718
all 2719
all 2720
imp 1938 1069
all 2722
all 2723
imp 1981 1345
all 2725
all 2726
= 665 2090
imp 2728 89
all 2729
imp 2730 89
imp 2094 1372
imp 2731 2732
all 2733
all 2734
all 2735
= 2450 364
imp 2737 89
all 2738
imp 2739 89
imp 2736 2740
imp 2727 2741
imp 2094 1388
all 2743
all 2744
= 665 2127
imp 2746 89
all 2747
imp 2748 89
imp 2131 1026
imp 2749 2750
all 2751
all 2752
all 2753
+ 1934 1
= 2755 512
imp 2756 89
all 2757
imp 2758 89
imp 2754 2759
imp 2745 2760
all 2761
spec 1039 561 1413
spec 2762 5 2763
spec 2742 1 2764
imp 809 89
imp 807 1227
imp 1395 2767
imp 2239 1387
imp 2037 2769
all 2770
spec 2771 5 1197
spec 2768 1 2772
mp 1356 2773 1197
imp 2239 1446
imp 2037 2775
all 2776
all 2777
imp 2262 528
imp 2199 2779
all 2780
all 2781
imp 624 807
imp 1395 2783
imp 2782 2784
imp 2286 699
imp 2213 2786
all 2787
all 2788
imp 1446 2239
imp 2037 2790
imp 2789 2791
all 2792
imp 2326 732
imp 511 2794
all 2795
all 2796
imp 528 2262
imp 740 2798
imp 2797 2799
all 2800
all 2801
* 168 2317
s 2803
= 7 2804
imp 2805 89
all 2806
imp 2807 89
* 1 2804
+ 2809 5
= 2338 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2808 2815
imp 2816 89
imp 2817 2293
imp 511 2818
all 2819
all 2820
imp 2304 2286
imp 740 2822
imp 2821 2823
all 2824
all 2825
all 2826
* 168 2338
s 2828
= 7 2829
imp 2830 89
all 2831
imp 2832 89
v n16
* 1 2829
+ 2835 5
= 2834 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
imp 2833 2841
imp 2842 89
imp 2843 528
imp 511 2844
all 2845
all 2846
imp 747 2326
imp 740 2848
imp 2847 2849
all 2850
all 2851
all 2852
all 2853
v n17
= 2855 725
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 722 2860
imp 2861 89
imp 2862 528
imp 511 2863
all 2864
all 2865
= 2338 521
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 518 2871
imp 2872 89
imp 747 2873
imp 740 2874
imp 2866 2875
all 2876
all 2877
all 2878
all 2879
all 2880
spec 756 690 1197
spec 2881 519 2882
spec 2854 112 2883
spec 2827 17 2884
spec 2802 512 2885
spec 2793 5 2886
spec 2785 1 2887
mp 2778 2888 1197
mp 1356 2889 1197
mp 325 2890 1197
mp 732 2774 2891
intro 2892
= 25 519
imp 2894 89
all 2895
imp 2896 89
spec 2384 512 2385
spec 2391 512 2392
mp 1938 2899 1197
mp 2897 2898 2900
mp 2766 2901 1197
mp 1356 2893 2902
mp 1068 1197 2903
intro 2904
* 1934 112
s 2906
= 2437 2907
imp 2908 89
all 2909
imp 2910 89
* 1 2907
+ 2912 364
= 127 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2911 2918
imp 2919 89
= 7 2907
imp 2921 89
all 2922
imp 2923 89
+ 2912 5
= 127 2925
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
imp 2924 2930
imp 2931 89
* 1977 127
s 2933
= 169 2934
imp 2935 89
all 2936
imp 2937 89
* 1 2934
+ 2939 17
= 364 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2938 2945
imp 2946 89
= 7 2934
imp 2948 89
all 2949
imp 2950 89
+ 2939 5
= 364 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2951 2957
imp 2958 89
imp 2959 104
imp 2947 2960
* 2090 364
s 2962
= 169 2963
imp 2964 89
all 2965
imp 2966 89
* 1 2963
+ 2968 17
= 512 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2967 2974
imp 2975 89
= 7 2963
imp 2977 89
all 2978
imp 2979 89
+ 2968 5
= 512 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2980 2986
imp 2987 89
imp 2988 104
imp 2976 2989
all 2990
spec 2526 512 2547
spec 2991 1 2992
spec 2961 127 2993
subst 1729 5 512 1197 1197
mp 2932 2994 2995
mp 2920 2996 1197
refl 1
law 2998
subst 842 1 127 2997 2999
subst 1227 127 1 3000 1197
mp 1068 1197 3001
intro 3002
mp 2766 2905 3003
intro 3004
dne 3005
intro 3006
intro 3007
gen 3008
gen 3009
mp 2724 2765 3010
= 17 519
imp 3012 89
= 562 723
imp 3014 89
all 3015
imp 3016 89
* 561 798
s 3018
= 7 3019
imp 3020 89
all 3021
imp 3022 89
* 1 3019
+ 3024 5
= 1309 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3023 3030
imp 3031 89
= 112 17
imp 1508 3033
imp 3032 3034
imp 2178 3035
imp 3017 3036
= 2437 798
imp 3038 89
all 3039
imp 3040 89
* 563 1309
s 3042
= 7 3043
imp 3044 89
all 3045
imp 3046 89
* 1 3043
+ 3048 5
= 1518 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 3047 3054
imp 3055 89
= 127 5
imp 2262 3057
imp 3056 3058
imp 2199 3059
imp 3041 3060
all 3061
= 665 1309
imp 3063 89
all 3064
imp 3065 89
* 283 1518
s 3067
= 7 3068
imp 3069 89
all 3070
imp 3071 89
* 1 3068
+ 3073 5
= 1544 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3072 3079
imp 3080 89
imp 2286 37
imp 3081 3082
imp 2213 3083
imp 3066 3084
all 3085
all 3086
spec 3087 17 1197
spec 3062 5 3088
spec 3037 1 3089
mp 1395 3090 1197
mp 1399 3091 1197
imp 1587 3032
imp 3017 3093
imp 2789 3094
imp 2224 2794
all 3096
all 3097
imp 2199 2798
imp 3098 3099
all 3100
imp 2817 948
imp 511 3102
all 3103
all 3104
imp 699 2286
imp 740 3106
imp 3105 3107
all 3108
all 3109
= 1309 521
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 518 3115
imp 3116 89
imp 2843 3117
imp 511 3118
all 3119
all 3120
= 723 643
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 641 3126
imp 3127 89
imp 3128 2326
imp 740 3129
imp 3121 3130
all 3131
all 3132
all 3133
* 168 2834
s 3135
= 7 3136
imp 3137 89
all 3138
imp 3139 89
* 1 3136
+ 3141 5
= 2855 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3140 3147
imp 3148 89
imp 3149 528
imp 511 3150
all 3151
all 3152
imp 747 2817
imp 740 3154
imp 3153 3155
all 3156
all 3157
all 3158
all 3159
v n18
= 3161 725
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 722 3166
imp 3167 89
imp 3168 528
imp 511 3169
all 3170
all 3171
= 2834 521
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 518 3177
imp 3178 89
imp 747 3179
imp 740 3180
imp 3172 3181
all 3182
all 3183
all 3184
all 3185
all 3186
spec 756 723 1197
spec 3187 690 3188
spec 3160 127 3189
spec 3134 112 3190
spec 3110 519 3191
spec 3101 17 3192
spec 3095 1 3193
mp 2782 3194 1197
mp 1395 3195 1197
mp 624 3196 1197
mp 807 3092 3197
imp 1649 1508
imp 2178 3199
imp 2789 3200
spec 3101 5 3192
spec 3201 1 3202
mp 2782 3203 1197
mp 1399 3204 1197
mp 747 3205 1197
mp 948 3198 3206
intro 3207
mp 1399 3208 2396
mp 37 1197 3209
intro 3210
= 2755 1606
imp 3212 89
all 3213
imp 3214 89
+ 1611 519
= 1309 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 3215 3221
imp 3222 89
imp 3223 89
imp 1020 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
= 2450 793
imp 3230 89
all 3231
imp 3232 89
+ 799 512
= 798 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 3233 3239
imp 3240 89
imp 3241 89
imp 1395 3242
imp 3243 89
spec 3227 17 1197
mp 1395 1197 1197
= 2450 2934
imp 3247 89
all 3248
imp 3249 89
+ 2939 512
= 364 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3250 3256
imp 3257 89
* 2127 512
s 3259
= 169 3260
imp 3261 89
all 3262
imp 3263 89
* 1 3260
+ 3265 17
= 519 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3264 3271
imp 3272 89
= 7 3260
imp 3274 89
all 3275
imp 3276 89
+ 3265 5
= 519 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3277 3283
imp 3284 89
imp 3285 104
imp 3273 3286
all 3287
= 169 759
imp 3289 89
all 3290
imp 3291 89
+ 764 17
= 690 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 3292 3298
imp 3299 89
imp 772 104
imp 3300 3301
all 3302
all 3303
= 723 462
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 460 3309
imp 3310 89
= 723 617
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
imp 616 3316
imp 3317 89
imp 3318 104
imp 3311 3319
all 3320
all 3321
all 3322
spec 630 127 1197
spec 3323 112 3324
spec 3304 519 3325
spec 3288 1 3326
spec 2990 364 3327
subst 1093 5 519 1197 1197
mp 2959 3328 3329
mp 3258 3330 1197
subst 3032 1 364 3331 3197
mp 3241 3246 3332
intro 3333
mp 3244 3245 3334
intro 3335
mp 3229 1197 3336
intro 3337
dne 3338
mp 37 1197 3339
intro 3340
mp 2174 3211 3341
intro 3342
dne 3343
intro 3344
= 113 690
imp 3346 89
all 3347
imp 3348 89
imp 1479 89
imp 3350 1881
imp 635 3351
spec 210 17 1197
spec 3352 519 3353
= 562 6
imp 3355 89
all 3356
imp 3357 89
imp 3358 635
spec 252 17 1197
spec 3359 519 3360
mp 2716 3361 1197
mp 3349 3354 3362
mp 3013 3363 1197
mp 1395 3345 3364
mp 37 1197 3365
intro 3366
= 2450 935
imp 3368 89
all 3369
imp 3370 89
+ 940 512
= 798 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3371 3377
imp 3378 89
imp 3379 89
imp 1399 3380
imp 3381 89
spec 3227 5 1197
mp 1399 1197 1197
subst 1093 17 519 1197 1197
mp 2959 3328 3385
mp 3258 3386 1197
subst 1508 1 364 3387 3206
mp 3379 3384 3388
intro 3389
mp 3382 3383 3390
intro 3391
mp 3229 1197 3392
intro 3393
dne 3394
intro 3395
mp 1399 3396 2396
mp 37 1197 3397
intro 3398
subst 1479 519 5 2405 1197
mp 37 1197 3400
intro 3401
mp 2174 3399 3402
intro 3403
dne 3404
mp 37 1197 3405
intro 3406
mp 3013 3367 3407
intro 3408
dne 3409
intro 3410
intro 3411
intro 3412
intro 3413
gen 3414
gen 3415
gen 3416
mp 2721 3011 3417
intro 3418
mp 2643 1197 1197
intro 3420
intro 3421
mp 2645 1197 3422
intro 3423
dne 3424
mp 2643 3419 3425
intro 3426
mp 2640 1197 1197
intro 3428
intro 3429
mp 2645 1197 3430
intro 3431
dne 3432
mp 2640 3427 3433
intro 3434
mp 2646 3435 1197
mp 2712 1197 3436
intro 3437
gen 3438
mp 2648 1197 3439
intro 3440
dne 3441
mp 2708 1197 3442
intro 3443
gen 3444
mp 2651 2704 3445
intro 3446
dne 3447
intro 3448
intro 3449
intro 3450
intro 3451
gen 3452
gen 3453
gen 3454
gen 3455
gen 3456
mp 1113 2625 3457
intro 3458
imp 511 1045
all 3460
all 3461
= 113 561
imp 3463 89
all 3464
imp 3465 89
imp 1031 3466
imp 3462 3467
all 3468
all 3469
all 3470
imp 1077 3471
all 3472
imp 325 1796
imp 511 3474
all 3475
all 3476
= 113 0
imp 3478 89
all 3479
imp 3480 89
imp 1031 3481
imp 3477 3482
all 3483
all 3484
all 3485
ind 1077
= 17 0
imp 3488 89
* 51 17
s 3490
= 7 3491
imp 3492 89
all 3493
imp 3494 89
* 1 3491
+ 3496 5
= 112 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
imp 3504 89
all 3505
imp 1344 89
all 3507
imp 3508 89
all 3509
spec 335 5 1197
spec 3510 1 3511
spec 333 0 3512
= 128 0
imp 3514 89
all 3515
imp 3516 89
spec 181 1 1197
imp 97 186
imp 1807 3519
spec 1914 0 1915
spec 3520 1 3521
= 216 364
imp 3523 89
all 3524
imp 3525 89
* 51 112
s 3527
= 7 3528
imp 3529 89
all 3530
imp 3531 89
* 1 3528
+ 3533 5
= 127 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3532 3539
imp 3540 89
imp 3541 1796
imp 3526 3542
imp 747 1796
imp 683 3544
all 3545
spec 3546 0 1197
spec 3543 1 3547
= 0 112
imp 3549 89
= 2 127
imp 3551 89
all 3552
imp 3553 89
= 0 1
imp 3555 89
imp 3556 229
imp 97 3557
spec 210 0 1197
spec 3558 112 3559
spec 97 112 1197
mp 3554 3560 3561
= 112 0
refl 0
law 3564
subst 191 0 112 1197 3565
mp 3563 1197 3566
intro 3567
mp 3550 3562 3568
mp 359 3548 3569
mp 3504 3570 1197
mp 1796 3522 3571
spec 97 1 1197
mp 97 3572 3573
mp 180 3518 3574
intro 3575
dne 3576
mp 3517 1197 3577
intro 3578
gen 3579
mp 3506 3513 3580
intro 3581
dne 3582
mp 3481 1197 3583
intro 3584
= 8 0
imp 3586 89
all 3587
imp 3588 89
refl 17
law 3590
subst 891 17 0 1197 3591
spec 97 0 1197
subst 3589 0 17 3592 3593
mp 3481 1197 3594
intro 3595
mp 3489 3585 3596
intro 3597
dne 3598
intro 3599
intro 3600
gen 3601
gen 3602
gen 3603
mp 3486 3487 3604
= 112 193
imp 3606 89
all 3607
spec 198 17 1197
mp 3489 3609 1197
= 128 563
imp 3611 89
all 3612
imp 3613 89
= 8 925
imp 3615 89
all 3616
imp 3617 89
refl 112
law 3619
subst 971 112 193 1197 3620
= 169 561
imp 3622 89
all 3623
imp 3624 89
imp 1446 37
imp 1649 3626
imp 3625 3627
imp 1057 3628
all 3629
all 3630
all 3631
= 7 1934
imp 3633 89
all 3634
imp 3635 89
imp 747 3636
imp 586 3637
all 3638
all 3639
imp 325 2098
imp 511 3641
all 3642
all 3643
imp 1031 3349
imp 3644 3645
all 3646
all 3647
all 3648
imp 325 2135
imp 511 3650
all 3651
all 3652
= 113 723
imp 3654 89
all 3655
imp 3656 89
imp 1031 3657
imp 3653 3658
all 3659
all 3660
all 3661
= 512 318
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 307 3667
imp 3668 89
= 7 1977
imp 3670 89
all 3671
imp 3672 89
imp 3669 3673
imp 3625 3674
all 3675
all 3676
= 665 563
imp 3678 89
all 3679
imp 3680 89
= 519 617
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 616 3686
imp 3687 89
= 519 643
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 641 3693
imp 3694 89
imp 3695 37
imp 3688 3696
imp 916 3697
imp 3681 3698
all 3699
all 3700
all 3701
imp 3702 933
imp 3677 3703
imp 3662 3704
= 7 1518
imp 3706 89
all 3707
imp 3708 89
imp 325 3709
imp 511 3710
all 3711
all 3712
= 113 798
imp 3714 89
all 3715
imp 3716 89
imp 1031 3717
imp 3713 3718
all 3719
all 3720
all 3721
= 7 2090
imp 3723 89
all 3724
imp 3725 89
imp 325 3726
imp 916 3727
all 3728
all 3729
= 665 1934
imp 3731 89
all 3732
imp 3733 89
imp 1053 3734
imp 3730 3735
imp 3722 3736
all 3737
= 7 1544
imp 3739 89
all 3740
imp 3741 89
imp 325 3742
imp 511 3743
all 3744
all 3745
= 113 1309
imp 3747 89
all 3748
imp 3749 89
imp 1031 3750
imp 3746 3751
all 3752
all 3753
all 3754
= 7 2127
imp 3756 89
all 3757
imp 3758 89
imp 325 3759
imp 916 3760
all 3761
all 3762
imp 1053 2716
imp 3763 3764
imp 3755 3765
all 3766
all 3767
spec 1063 127 1197
spec 3768 1 3769
spec 3738 17 3770
spec 3705 5 3771
mp 3649 3772 1197
imp 1446 3673
imp 740 3774
all 3775
all 3776
subst 3777 112 193 1197 1197
mp 3640 3773 3778
= 665 127
imp 3780 89
all 3781
imp 3782 89
= 169 127
imp 3784 89
all 3785
imp 3786 89
imp 528 37
imp 970 3788
imp 3787 3789
imp 3783 3790
all 3791
all 3792
all 3793
subst 3794 112 193 1197 1197
mp 3632 3779 3795
subst 3618 193 112 3621 3796
mp 3614 1197 3797
intro 3798
gen 3799
mp 3608 3610 3800
intro 3801
dne 3802
mp 3466 1197 3803
intro 3804
= 8 563
imp 3806 89
all 3807
imp 3808 89
spec 97 283 1197
subst 3809 0 17 3592 3810
mp 3466 1197 3811
intro 3812
mp 3489 3805 3813
intro 3814
dne 3815
intro 3816
intro 3817
gen 3818
gen 3819
gen 3820
intro 3821
gen 3822
mp 3473 3605 3823
mp 1078 3459 3824
intro 3825
* 561 17
s 3827
= 7 3828
imp 3829 89
all 3830
imp 3831 89
* 1 3828
+ 3833 5
= 112 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 3832 3839
imp 3840 89
imp 3841 89
all 3842
spec 333 17 3512
= 1 723
= 5 364
imp 3845 3846
imp 3845 89
imp 3848 104
imp 3849 89
imp 3847 3850
imp 3851 89
imp 3852 89
imp 772 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 325 3858
imp 1399 3859
all 3860
all 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
* 283 690
s 3868
= 7 3869
imp 3870 89
all 3871
imp 3872 89
* 1 3869
+ 3874 5
= 723 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 3873 3880
imp 3881 89
= 1 798
imp 3883 809
imp 3883 89
imp 3885 104
imp 3886 89
imp 3884 3887
imp 3888 89
imp 3889 89
imp 3882 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 325 3895
imp 511 3896
all 3897
all 3898
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
= 1 1309
imp 3906 809
imp 3906 89
imp 3908 104
imp 3909 89
imp 3907 3910
imp 3911 89
imp 3912 89
imp 807 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 325 3918
imp 511 3919
all 3920
all 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
all 3928
imp 1508 816
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 325 3934
imp 511 3935
all 3936
all 3937
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
all 3944
all 3945
= 1518 800
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 797 3951
imp 3952 89
imp 3953 816
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 325 3958
imp 511 3959
all 3960
all 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
all 3968
all 3969
all 3970
spec 857 17 1197
spec 3971 5 3972
spec 3946 127 3973
spec 3929 1 3974
spec 3905 112 3975
= 2437 925
imp 3977 89
all 3978
imp 3979 89
= 2450 1934
imp 3981 89
all 3982
imp 3983 89
imp 1399 1021
all 3985
all 3986
imp 2037 1026
imp 2178 3988
all 3989
all 3990
all 3991
imp 3992 89
imp 3987 3993
imp 3994 89
+ 512 1
= 3996 519
imp 3997 89
all 3998
imp 3999 89
+ 519 1
= 4001 5
imp 4002 89
all 4003
imp 4004 89
= 2755 6
imp 4006 89
all 4007
imp 4008 89
imp 4005 4009
spec 175 364 1197
spec 4010 512 4011
imp 1344 2098
imp 2037 4013
all 4014
all 4015
= 665 798
imp 4017 89
all 4018
imp 4019 89
imp 2199 1372
imp 4020 4021
all 4022
all 4023
all 4024
= 4001 690
imp 4026 89
all 4027
imp 4028 89
imp 4025 4029
imp 4016 4030
imp 2199 3650
all 4032
all 4033
imp 2213 1026
imp 3066 4035
all 4036
all 4037
all 4038
+ 690 1
= 4040 723
imp 4041 89
all 4042
imp 4043 89
imp 4039 4044
imp 4034 4045
all 4046
spec 3721 364 1197
spec 4047 5 4048
spec 4031 1 4049
mp 3987 4050 1197
mp 3992 4051 1197
mp 4000 4012 4052
intro 4053
mp 3992 1197 1197
intro 4055
intro 4056
mp 3994 1197 4057
intro 4058
dne 4059
mp 3992 4054 4060
intro 4061
mp 3987 1197 1197
intro 4063
intro 4064
mp 3994 1197 4065
intro 4066
dne 4067
mp 3987 4062 4068
intro 4069
* 925 127
s 4071
= 665 4072
imp 4073 89
all 4074
imp 4075 89
* 1 4072
+ 4077 112
= 364 4078
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
imp 4076 4083
imp 4084 89
imp 2094 997
imp 2731 4086
all 4087
all 4088
all 4089
imp 528 3726
imp 1981 4091
all 4092
all 4093
imp 699 3759
imp 2094 4095
all 4096
all 4097
imp 732 37
imp 3882 4099
imp 2131 4100
imp 2749 4101
all 4102
all 4103
all 4104
* 1934 364
s 4106
= 7 4107
imp 4108 89
all 4109
imp 4110 89
* 1 4107
+ 4112 5
= 512 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 4111 4118
imp 4119 89
imp 3883 869
imp 4121 3887
imp 4122 89
imp 4123 89
imp 3882 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 747 4129
imp 2037 4130
all 4131
all 4132
imp 747 2098
imp 2037 4134
all 4135
all 4136
imp 2199 3627
imp 4020 4138
all 4139
all 4140
all 4141
imp 4142 89
imp 4137 4143
imp 4144 89
imp 4133 4145
imp 4120 4146
imp 4105 4147
imp 4098 4148
imp 2131 921
all 4150
all 4151
s 1309
= 665 4153
imp 4154 89
all 4155
imp 4156 89
= 169 4153
imp 4158 89
all 4159
imp 4160 89
imp 4161 950
imp 4157 4162
all 4163
all 4164
all 4165
* 1977 512
s 4167
= 7 4168
imp 4169 89
all 4170
imp 4171 89
* 1 4168
+ 4173 5
= 519 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4172 4179
imp 4180 89
imp 1446 983
imp 2199 4182
all 4183
all 4184
imp 1446 879
imp 2199 4186
all 4187
all 4188
imp 2213 3789
imp 3066 4190
all 4191
all 4192
all 4193
imp 4194 89
imp 4189 4195
imp 4196 89
imp 4185 4197
imp 4181 4198
imp 4166 4199
imp 4152 4200
all 4201
imp 948 920
imp 916 4203
all 4204
all 4205
imp 2239 37
imp 1508 4207
imp 933 4208
imp 929 4209
all 4210
all 4211
all 4212
imp 1508 978
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 528 4218
imp 511 4219
all 4220
all 4221
imp 4222 1005
imp 772 4223
imp 4213 4224
imp 4206 4225
all 4226
all 4227
imp 2239 920
imp 916 4229
all 4230
all 4231
imp 2262 37
imp 1539 4233
imp 933 4234
imp 929 4235
all 4236
all 4237
all 4238
= 690 521
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 518 4244
imp 4245 89
imp 1539 978
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4246 4251
imp 511 4252
all 4253
all 4254
imp 4246 879
imp 511 4256
all 4257
all 4258
= 723 765
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 763 4264
imp 4265 89
= 723 692
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 689 4271
imp 4272 89
imp 4273 37
imp 4266 4274
imp 683 4275
imp 995 4276
all 4277
all 4278
all 4279
imp 4280 89
imp 4259 4281
imp 4282 89
imp 4255 4283
imp 3882 4284
imp 4239 4285
imp 4232 4286
all 4287
all 4288
all 4289
imp 2262 920
imp 916 4291
all 4292
all 4293
imp 933 3083
imp 929 4295
all 4296
all 4297
all 4298
imp 3081 978
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 528 4304
imp 511 4305
all 4306
all 4307
imp 4308 1005
imp 807 4309
imp 4299 4310
imp 4294 4311
all 4312
all 4313
all 4314
all 4315
= 1544 725
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
imp 722 4321
imp 4322 89
imp 4323 920
imp 916 4324
all 4325
all 4326
= 2317 800
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 797 4332
imp 4333 89
= 2317 941
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 939 4339
imp 4340 89
imp 4341 37
imp 4334 4342
imp 933 4343
imp 929 4344
all 4345
all 4346
all 4347
= 1309 963
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 961 4353
imp 4354 89
imp 4334 978
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 528 4360
imp 511 4361
all 4362
all 4363
imp 4364 1005
imp 4355 4365
imp 4348 4366
imp 4327 4367
all 4368
all 4369
all 4370
all 4371
all 4372
spec 1015 127 1197
spec 4373 112 4374
spec 4316 5 4375
spec 4290 1 4376
spec 4228 364 4377
spec 4202 512 4378
spec 4149 17 4379
mp 4094 4380 1197
mp 4090 4381 1197
mp 4085 4382 1197
mp 3862 4383 1197
mp 3995 4070 4384
mp 3984 1197 4385
intro 4386
gen 4387
mp 3864 1197 4388
intro 4389
dne 4390
mp 3980 1197 4391
intro 4392
gen 4393
mp 3867 3976 4394
intro 4395
dne 4396
mp 567 1197 4397
intro 4398
gen 4399
mp 3843 3844 4400
intro 4401
dne 4402
intro 4403
intro 4404
intro 4405
gen 4406
gen 4407
gen 4408
gen 4409
mp 1064 3826 4410
intro 4411
imp 3032 781
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 772 4417
imp 995 4418
= 1 512
imp 4420 3846
imp 4420 89
imp 4422 104
imp 4423 89
imp 4421 4424
imp 4425 89
imp 4426 89
imp 1539 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 732 4432
imp 1356 4433
all 4434
spec 4435 5 1197
spec 4419 1 4436
mp 511 4437 1197
mp 528 4438 1197
imp 891 89
= 8 364
imp 4441 89
all 4442
imp 4443 89
= 25 512
imp 4445 89
all 4446
imp 4447 89
imp 3846 971
imp 3846 89
imp 4450 842
imp 4451 89
imp 4449 4452
imp 4453 89
imp 4454 1068
imp 899 4455
imp 4448 4456
imp 1409 4457
imp 809 773
imp 2766 842
imp 4460 89
imp 4459 4461
imp 4462 89
imp 4463 1227
imp 4450 4464
imp 2897 4465
imp 4000 4466
all 4467
imp 2173 839
imp 2174 842
imp 4470 89
imp 4469 4471
imp 4472 89
imp 4473 1387
imp 868 4474
imp 2380 4475
imp 3349 4476
all 4477
all 4478
spec 886 127 1197
spec 4479 112 4480
spec 4468 1 4481
spec 4458 5 4482
= 2437 6
imp 4484 89
all 4485
imp 4486 89
= 1405 5
imp 4488 89
all 4489
imp 4490 89
imp 4487 4491
spec 252 112 1197
spec 4492 127 4493
* 925 723
s 4495
= 562 4496
imp 4497 89
all 4498
imp 4499 89
* 1 4496
+ 4501 127
= 798 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 4500 4507
imp 4508 89
= 2450 925
imp 4510 89
all 4511
imp 4512 89
= 2755 1934
imp 4514 89
all 4515
imp 4516 89
* 1934 798
s 4518
= 7 4519
imp 4520 89
all 4521
imp 4522 89
* 1 4519
+ 4524 5
= 1309 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4523 4530
imp 4531 89
imp 4532 1044
imp 4517 4533
imp 2262 3636
imp 1981 4535
all 4536
spec 4537 364 1197
spec 4534 112 4538
spec 92 563 1197
mp 4513 4539 4540
mp 4509 4541 1197
mp 567 4494 4542
mp 1381 4483 4543
= 7 563
imp 4545 89
all 4546
imp 4547 89
spec 252 1 1197
spec 251 127 4549
= 562 1934
imp 4551 89
all 4552
imp 4553 89
imp 3032 1044
imp 4554 4555
spec 4537 17 1197
spec 4556 1 4557
= 3996 925
imp 4559 89
all 4560
imp 4561 89
imp 4005 1881
imp 1572 4563
= 2437 17
imp 4565 89
all 4566
imp 4567 89
= 2437 5
imp 4569 89
all 4570
imp 4571 89
imp 108 4572
imp 4568 4573
all 4574
spec 125 168 1197
spec 4575 364 4576
spec 4564 563 4577
mp 995 4578 1197
spec 102 364 1197
mp 4562 4579 4580
mp 929 4558 4581
mp 807 4582 1197
mp 4548 4550 4583
mp 4444 4544 4584
= 17 364
imp 1881 3350
spec 189 17 1197
spec 4587 364 4588
mp 995 4589 1197
= 562 793
imp 4591 89
all 4592
imp 4593 89
+ 799 127
= 798 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4594 4600
imp 4601 89
= 112 512
imp 4532 4603
imp 3032 4604
imp 4517 4605
imp 4554 4606
= 2437 1977
imp 4608 89
all 4609
imp 4610 89
imp 1981 3059
imp 4611 4612
all 4613
imp 2094 3083
imp 2731 4615
all 4616
all 4617
spec 4618 17 1197
spec 4614 364 4619
spec 4607 112 4620
mp 929 4621 4581
mp 4513 4622 4540
subst 3032 1 112 1197 1197
mp 4602 4623 4624
mp 4509 4625 1197
mp 4586 4590 4626
intro 4627
mp 4440 4585 4628
mp 977 4629 1197
intro 4630
mp 977 1197 1197
intro 4632
intro 4633
mp 979 1197 4634
intro 4635
dne 4636
mp 977 4631 4637
intro 4638
mp 807 1197 1197
intro 4640
intro 4641
mp 979 1197 4642
intro 4643
dne 4644
mp 807 4639 4645
intro 4646
mp 980 4647 1197
mp 511 1197 4648
intro 4649
gen 4650
mp 982 4439 4651
intro 4652
dne 4653
intro 4654
intro 4655
gen 4656
gen 4657
mp 991 1197 4658
* 561 690
s 4660
= 7 4661
imp 4662 89
all 4663
imp 4664 89
* 1 4661
+ 4666 5
= 723 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4665 4672
imp 4673 89
imp 3056 4427
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4674 4679
imp 1572 4680
imp 3081 816
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 948 4686
imp 1399 4687
all 4688
spec 4689 17 1197
spec 4681 1 4690
mp 995 4691 1197
mp 772 4692 1197
* 561 1309
s 4694
= 7 4695
imp 4696 89
all 4697
imp 4698 89
* 1 4695
+ 4700 5
= 1518 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4699 4706
imp 4707 89
imp 4420 4586
imp 4422 2381
imp 4710 89
imp 4709 4711
imp 4712 89
imp 4713 89
imp 4708 4714
imp 4715 89
imp 4716 89
all 4717
= 169 3869
imp 4719 89
all 4720
imp 4721 89
+ 3874 17
= 723 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4722 4728
imp 4729 89
= 562 690
imp 4731 89
all 4732
imp 4733 89
* 561 723
s 4735
= 7 4736
imp 4737 89
all 4738
imp 4739 89
* 1 4736
+ 4741 5
= 798 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4740 4747
imp 4748 89
* 563 1518
s 4750
= 7 4751
imp 4752 89
all 4753
imp 4754 89
* 1 4751
+ 4756 5
= 1544 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4755 4762
imp 4763 89
imp 4764 816
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4749 4769
imp 4734 4770
* 283 1544
s 4772
= 7 4773
imp 4774 89
all 4775
imp 4776 89
* 1 4773
+ 4778 5
= 2317 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4777 4784
imp 4785 89
= 1 690
imp 4787 2173
imp 4787 89
imp 4789 104
imp 4790 89
imp 4788 4791
imp 4792 89
imp 4793 89
imp 4786 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 2239 4799
imp 2037 4800
all 4801
spec 4802 17 1197
spec 4771 5 4803
mp 1352 4804 1197
mp 4730 4805 1197
= 562 1977
imp 4807 89
all 4808
imp 4809 89
= 2450 2090
imp 4811 89
all 4812
imp 4813 89
= 2437 2090
imp 4815 89
all 4816
imp 4817 89
* 925 1518
s 4819
= 7 4820
imp 4821 89
all 4822
imp 4823 89
* 1 4820
+ 4825 5
= 1544 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4824 4831
imp 4832 89
= 364 127
imp 4764 4834
imp 4833 4835
imp 4818 4836
imp 4814 4837
= 2755 2127
imp 4839 89
all 4840
imp 4841 89
* 1934 1544
s 4843
= 7 4844
imp 4845 89
all 4846
imp 4847 89
* 1 4844
+ 4849 5
= 2317 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 4848 4855
imp 4856 89
= 512 5
imp 2326 4858
imp 4857 4859
imp 2131 4860
imp 4842 4861
all 4862
* 283 2317
s 4864
= 7 4865
imp 4866 89
all 4867
imp 4868 89
* 1 4865
+ 4870 5
= 2338 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 4869 4876
imp 4877 89
imp 2817 37
imp 4878 4879
imp 4161 4880
imp 4157 4881
all 4882
all 4883
spec 4884 127 1197
spec 4863 112 4885
spec 4838 1 4886
= 4040 1977
imp 4888 89
all 4889
imp 4890 89
= 2437 690
imp 4892 89
all 4893
imp 4894 89
= 2450 723
imp 4896 89
all 4897
imp 4898 89
+ 723 1
= 4900 5
imp 4901 89
all 4902
imp 4903 89
= 2450 5
imp 4905 89
all 4906
imp 4907 89
imp 4904 4908
imp 4899 4909
= 2755 17
imp 4911 89
all 4912
imp 4913 89
= 2755 5
imp 4915 89
all 4916
imp 4917 89
imp 108 4918
imp 4914 4919
all 4920
spec 125 561 1197
spec 4921 519 4922
spec 4910 1934 4923
mp 4895 4924 1197
spec 102 519 1197
mp 4891 4925 4926
mp 4611 4887 4927
= 2437 723
imp 4929 89
all 4930
imp 4931 89
imp 4904 4572
imp 4932 4933
= 2450 17
imp 4935 89
all 4936
imp 4937 89
imp 108 4908
imp 4938 4939
all 4940
spec 125 283 1197
spec 4941 519 4942
spec 4934 1934 4943
mp 4734 4944 1197
mp 4891 4945 4926
mp 4810 4928 4946
imp 809 4586
imp 2766 37
imp 4949 89
imp 4948 4950
imp 4951 89
= 17 512
imp 4953 89
imp 3012 4420
imp 3013 839
imp 4956 89
imp 4955 4957
imp 4958 89
imp 2173 4420
imp 4960 4471
imp 4961 89
imp 4962 37
imp 4959 4963
imp 2766 4964
imp 4954 4965
= 112 519
imp 4967 89
= 112 690
imp 4969 808
imp 4969 89
imp 4971 891
imp 4972 89
imp 4970 4973
imp 4974 89
= 5 690
imp 4976 808
imp 4976 89
imp 4978 842
imp 4979 89
imp 4977 4980
imp 4981 89
= 112 5
imp 4982 4983
imp 4975 4984
imp 2174 4985
imp 4968 4986
all 4987
= 17 690
imp 4989 89
= 17 723
imp 4991 4787
imp 4991 89
imp 4993 839
imp 4994 89
imp 4992 4995
imp 4996 89
= 5 723
imp 4998 4787
imp 4998 89
imp 5000 842
imp 5001 89
imp 4999 5002
imp 5003 89
imp 5004 37
imp 4997 5005
imp 4978 5006
imp 4990 5007
all 5008
all 5009
= 17 798
imp 5011 891
imp 5011 89
imp 5013 839
imp 5014 89
imp 5012 5015
imp 5016 89
= 5 798
imp 5018 891
imp 5018 89
imp 5020 842
imp 5021 89
imp 5019 5022
imp 5023 89
imp 5024 37
imp 5017 5025
imp 871 5026
imp 889 5027
all 5028
all 5029
all 5030
spec 911 512 1197
spec 5031 364 5032
spec 5010 5 5033
spec 4988 1 5034
spec 4966 17 5035
= 127 519
imp 2478 89
imp 4908 5038
spec 189 127 1197
spec 5039 519 5040
mp 4895 5041 1197
* 1977 1309
s 5043
= 2450 5044
imp 5045 89
all 5046
imp 5047 89
* 1 5044
+ 5049 512
= 1518 5050
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
imp 5048 5055
imp 5056 89
= 2450 3043
imp 5058 89
all 5059
imp 5060 89
+ 3048 512
= 1518 5062
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
imp 5061 5067
imp 5068 89
+ 1977 1
= 5070 1977
imp 5071 89
all 5072
imp 5073 89
= 2406 2090
imp 5075 89
all 5076
imp 5077 89
* 2090 1518
s 5079
= 7 5080
imp 5081 89
all 5082
imp 5083 89
* 1 5080
+ 5085 5
= 1544 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 5084 5091
imp 5092 89
= 364 690
imp 5093 5094
imp 4833 5095
imp 5078 5096
imp 4814 5097
spec 4863 519 4885
spec 5098 364 5099
mp 4611 5100 4927
spec 92 1934 1197
mp 5074 5101 5102
subst 4833 5 364 1197 1197
mp 5069 5103 5104
mp 5057 5105 1197
mp 5037 5042 5106
intro 5107
mp 4450 5036 5108
= 127 1
imp 5110 89
imp 4572 5111
spec 189 112 1197
spec 5112 519 5113
mp 4734 5114 1197
= 2450 4695
imp 5116 89
all 5117
imp 5118 89
+ 4700 512
= 1518 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5119 5125
imp 5126 89
= 127 690
imp 5093 5128
imp 4764 5129
imp 5078 5130
imp 4818 5131
= 2450 2127
imp 5133 89
all 5134
imp 5135 89
* 925 1544
s 5137
= 7 5138
imp 5139 89
all 5140
imp 5141 89
* 1 5138
+ 5143 5
= 2317 5144
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 5142 5149
imp 5150 89
= 364 5
imp 2326 5152
imp 5151 5153
imp 2131 5154
imp 5136 5155
all 5156
spec 4884 112 1197
spec 5157 519 5158
spec 5132 364 5159
mp 4810 5160 4946
mp 5074 5161 5102
subst 4764 1 364 1197 1197
mp 5127 5162 5163
mp 5057 5164 1197
mp 4967 5115 5165
intro 5166
mp 776 5109 5167
mp 4952 5168 1197
mp 4713 5169 1197
subst 4833 5 1 5170 1197
mp 3056 4947 5171
mp 4708 5172 1197
intro 5173
mp 4713 1197 1197
intro 5175
intro 5176
mp 4715 1197 5177
intro 5178
dne 5179
mp 4713 5174 5180
intro 5181
mp 4708 1197 1197
intro 5183
intro 5184
mp 4715 1197 5185
intro 5186
dne 5187
mp 4708 5182 5188
intro 5189
mp 4716 5190 1197
mp 838 1197 5191
intro 5192
gen 5193
mp 4718 4806 5194
intro 5195
dne 5196
intro 5197
mp 780 1197 1197
intro 5199
intro 5200
mp 4413 1197 5201
intro 5202
dne 5203
mp 780 5198 5204
intro 5205
mp 3032 1197 1197
intro 5207
intro 5208
mp 4413 1197 5209
intro 5210
dne 5211
mp 3032 5206 5212
intro 5213
mp 4414 5214 1197
mp 3033 1197 5215
intro 5216
gen 5217
mp 4416 4693 5218
intro 5219
dne 5220
intro 5221
intro 5222
intro 5223
intro 5224
gen 5225
gen 5226
gen 5227
mp 1002 4659 5228
intro 5229
intro 5230
intro 5231
intro 5232
intro 5233
gen 5234
gen 5235
gen 5236
gen 5237
gen 5238
gen 5239
gen 5240
mp 1016 4412 5241
intro 5242
mp 900 1197 1197
intro 5244
intro 5245
mp 902 1197 5246
intro 5247
dne 5248
mp 899 5249 1197
mp 894 1197 1197
intro 5251
intro 5252
mp 896 1197 5253
intro 5254
dne 5255
mp 893 5256 1197
subst 842 1 17 5257 2999
subst 1479 1 5 5250 5258
mp 37 1197 5259
intro 5260
mp 898 1197 1197
intro 5262
intro 5263
mp 902 1197 5264
intro 5265
dne 5266
mp 774 5267 1197
subst 1479 1 112 5268 5258
mp 888 1197 5269
intro 5270
dne 5271
mp 37 1197 5272
intro 5273
mp 899 5261 5274
intro 5275
dne 5276
mp 37 1197 5277
intro 5278
mp 892 1197 1197
intro 5280
intro 5281
mp 896 1197 5282
intro 5283
dne 5284
mp 890 5285 1197
subst 842 1 5 5250 2999
subst 2381 1 112 5286 5287
mp 869 1197 5288
intro 5289
dne 5290
mp 37 1197 5291
intro 5292
subst 839 5 127 1197 2404
subst 1479 127 5 5294 1197
mp 37 1197 5295
intro 5296
mp 899 5293 5297
intro 5298
dne 5299
mp 37 1197 5300
intro 5301
mp 893 5279 5302
intro 5303
dne 5304
intro 5305
intro 5306
intro 5307
intro 5308
gen 5309
gen 5310
gen 5311
gen 5312
gen 5313
mp 912 5243 5314
intro 5315
mp 872 1197 1197
intro 5317
intro 5318
mp 874 1197 5319
intro 5320
dne 5321
mp 871 5322 1197
subst 842 1 5 5323 2999
spec 2384 112 2385
mp 866 5325 1197
mp 871 5326 1197
subst 1157 5 1 5324 5327
mp 879 1197 5328
intro 5329
mp 870 1197 1197
intro 5331
intro 5332
mp 874 1197 5333
intro 5334
dne 5335
mp 869 5336 1197
subst 842 1 17 5337 2999
spec 3352 112 3353
mp 862 5339 1197
subst 891 17 112 1197 3591
subst 2381 112 17 5341 1197
mp 867 1197 5342
intro 5343
mp 889 5340 5344
subst 1157 17 1 5338 5345
mp 879 1197 5346
intro 5347
mp 871 5330 5348
intro 5349
dne 5350
intro 5351
intro 5352
intro 5353
intro 5354
gen 5355
gen 5356
gen 5357
gen 5358
mp 887 5316 5359
intro 5360
imp 3882 4427
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 379 5369
all 5370
imp 1508 4794
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 325 5376
imp 511 5377
all 5378
all 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5371 5386
imp 808 774
imp 5388 813
imp 5389 89
imp 5390 89
imp 807 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 379 5399
all 5400
imp 3845 809
imp 5402 3850
imp 5403 89
imp 5404 89
imp 1539 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 325 5410
imp 511 5411
all 5412
all 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5401 5420
all 5421
imp 1508 781
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 379 5430
all 5431
imp 325 4686
imp 511 5433
all 5434
all 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5432 5442
all 5443
all 5444
= 1518 765
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 763 5450
imp 5451 89
imp 5452 781
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 379 5460
all 5461
imp 4334 816
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 325 5467
imp 511 5468
all 5469
all 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5462 5477
all 5478
all 5479
all 5480
spec 836 127 1197
spec 5481 112 5482
spec 5445 17 5483
spec 5422 5 5484
spec 5387 1 5485
imp 528 89
all 5487
imp 699 89
all 5489
imp 5490 89
= 723 318
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 307 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
all 5501
spec 335 364 1197
spec 5502 127 5503
spec 5491 1 5504
imp 4674 4427
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 4454 89
all 5514
imp 4953 773
imp 4954 842
imp 5517 89
imp 5516 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 4967 839
imp 4968 842
imp 5525 89
imp 5524 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
all 5531
spec 852 1 1197
spec 851 127 5533
spec 5532 112 5534
spec 5523 1 5535
* 563 723
s 5537
= 7 5538
imp 5539 89
all 5540
imp 5541 89
* 1 5538
+ 5543 5
= 798 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 5542 5549
imp 5550 89
imp 5551 816
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
spec 5557 1 1197
imp 3300 5514
imp 5561 89
spec 5508 5 1197
mp 3300 1197 1197
mp 4454 5564 1197
intro 5565
mp 5562 5563 5566
intro 5567
mp 5510 5560 5568
intro 5569
mp 5559 1197 5570
intro 5571
gen 5572
mp 5515 5536 5573
intro 5574
dne 5575
mp 5513 1197 5576
intro 5577
gen 5578
mp 5488 5505 5579
intro 5580
dne 5581
intro 5582
gen 5583
mp 791 5486 5584
gen 5585
gen 5586
gen 5587
gen 5588
gen 5589
mp 858 5361 5590
intro 5591
imp 3033 89
imp 3033 842
= 1 1
imp 5593 5595
imp 5596 89
imp 5594 5597
imp 5598 89
spec 847 1 1197
mp 3033 1197 1197
intro 5601
dne 5602
intro 5603
mp 5594 1197 5604
intro 2999
mp 5596 5605 5606
intro 5607
mp 5599 5600 5608
intro 5609
mp 849 1197 5610
intro 5611
= 5 5
imp 3033 5613
imp 5593 104
imp 5615 89
imp 5614 5616
imp 5617 89
spec 847 5 1197
intro 2404
mp 5614 1197 5620
mp 5615 5621 5604
intro 5622
mp 5618 5619 5623
intro 5624
mp 849 1197 5625
intro 5626
mp 5593 5612 5627
intro 5628
dne 5629
gen 5630
gen 5631
gen 5632
gen 5633
mp 853 5592 5634
intro 5635
imp 1778 789
all 5637
imp 916 822
all 5639
all 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5638 5647
imp 832 5648
all 5649
imp 970 978
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 1796 5658
all 5659
imp 325 5366
imp 1807 5661
all 5662
all 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5660 5670
ind 832
imp 1826 786
imp 1807 5673
all 5674
all 5675
imp 5676 89
all 5677
imp 5678 89
spec 5668 0 1197
imp 1849 5655
imp 1807 5681
all 5682
all 5683
spec 5677 0 1197
mp 5684 5685 1897
intro 5686
mp 5679 5680 5687
intro 5688
intro 5689
mp 5671 5672 5690
imp 287 5369
spec 5692 1 1197
mp 1778 5693 1920
intro 5694
gen 5695
mp 791 1197 5696
imp 933 5377
all 5698
all 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 3845 4976
imp 5707 3850
imp 5708 89
imp 5709 89
imp 1539 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 325 5715
imp 1938 5716
all 5717
all 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
* 563 690
s 5726
= 7 5727
imp 5728 89
all 5729
imp 5730 89
* 1 5727
+ 5732 5
= 723 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5731 5738
imp 5739 89
imp 5740 4427
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 821 89
all 5748
imp 5749 89
imp 920 5750
spec 5751 17 1197
mp 1969 5752 1975
imp 3883 4998
imp 5754 3887
imp 5755 89
imp 5756 89
imp 3081 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 325 5762
imp 1981 5763
all 5764
all 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 3906 5018
imp 5773 3910
imp 5774 89
imp 5775 89
imp 4786 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 325 5781
imp 2094 5782
all 5783
all 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
= 1 1518
= 5 1309
imp 5792 5793
imp 5792 89
imp 5795 104
imp 5796 89
imp 5794 5797
imp 5798 89
imp 5799 89
imp 4878 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 325 5805
imp 2131 5806
all 5807
all 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 1344 5781
imp 2094 5816
all 5817
all 5818
imp 5819 89
all 5820
imp 5821 89
spec 5813 5 1197
spec 5820 1 1197
* 561 1544
s 5825
= 7 5826
imp 5827 89
all 5828
imp 5829 89
* 1 5826
+ 5831 5
= 2317 5832
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5830 5837
imp 5838 89
imp 5839 5776
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 772 5844
imp 2178 5845
imp 732 5805
imp 2199 5847
all 5848
spec 5849 5 1197
spec 5846 1 5850
mp 1399 5851 1197
mp 528 5852 2374
intro 5853
mp 1399 5854 2396
mp 5762 1197 5855
intro 5856
imp 3906 5011
imp 3908 2381
imp 5859 89
imp 5858 5860
imp 5861 89
imp 5862 89
imp 2326 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
* 2127 1544
s 5869
= 7 5870
imp 5871 89
all 5872
imp 5873 89
* 1 5870
+ 5875 5
= 2317 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5874 5881
imp 5882 89
imp 5883 5776
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
subst 5888 127 1 2553 1197
subst 5868 519 5 2405 5889
mp 5762 1197 5890
intro 5891
mp 2174 5857 5892
intro 5893
dne 5894
intro 5895
intro 5896
gen 5897
gen 5898
mp 5766 5824 5899
intro 5900
mp 5822 5823 5901
intro 5902
intro 5903
mp 2010 5904 2575
intro 5905
mp 2006 5906 2583
intro 5907
mp 2013 5908 1197
mp 5815 1197 5909
intro 5910
gen 5911
mp 2015 1197 5912
intro 5913
dne 5914
mp 5791 1197 5915
intro 5916
gen 5917
mp 2018 2089 5918
intro 5919
dne 5920
mp 5772 1197 5921
intro 5922
gen 5923
mp 5747 5753 5924
intro 5925
dne 5926
mp 5725 1197 5927
intro 5928
gen 5929
mp 827 1197 5930
intro 5931
dne 5932
mp 5706 1197 5933
intro 5934
gen 5935
mp 830 5697 5936
intro 5937
dne 5938
intro 5939
intro 5940
gen 5941
mp 5650 5691 5942
gen 5943
gen 5944
gen 5945
gen 5946
mp 837 5636 5947
intro 5948
imp 772 89
all 5950
imp 732 89
all 5952
imp 5953 89
= 798 318
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 307 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
all 5964
spec 335 512 1197
spec 5965 364 5966
spec 5954 5 5967
= 169 384
imp 5969 89
all 5970
imp 5971 89
+ 1641 17
= 512 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 5972 5978
imp 5979 89
* 561 512
s 5981
= 169 5982
imp 5983 89
all 5984
imp 5985 89
* 1 5982
+ 5987 17
= 519 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 5986 5993
imp 5994 89
= 7 5982
imp 5996 89
all 5997
imp 5998 89
+ 5987 5
= 519 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5999 6005
imp 6006 89
imp 6007 104
imp 5995 6008
* 563 519
s 6010
= 169 6011
imp 6012 89
all 6013
imp 6014 89
* 1 6011
+ 6016 17
= 690 6017
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
imp 6015 6022
imp 6023 89
= 7 6011
imp 6025 89
all 6026
imp 6027 89
+ 6016 5
= 690 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6028 6034
imp 6035 89
imp 6036 104
imp 6024 6037
all 6038
imp 3882 104
imp 4730 6040
all 6041
all 6042
= 798 462
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 460 6048
imp 6049 89
= 798 617
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 616 6055
imp 6056 89
imp 6057 104
imp 6050 6058
all 6059
all 6060
all 6061
spec 630 364 1197
spec 6062 127 6063
spec 6043 17 6064
spec 6039 1 6065
spec 6009 5 6066
= 562 364
imp 6068 89
all 6069
imp 6070 89
imp 4674 6007
imp 6071 6072
imp 948 699
imp 683 6074
all 6075
spec 6076 17 1197
spec 6073 1 6077
mp 3783 6078 1197
mp 772 6079 1197
mp 1649 6067 6080
mp 5980 6081 1197
subst 4674 1 5 6082 1197
mp 3300 1197 6083
intro 6084
gen 6085
mp 5951 5968 6086
intro 6087
dne 6088
intro 6089
intro 6090
intro 6091
gen 6092
gen 6093
gen 6094
gen 6095
gen 6096
gen 6097
gen 6098
mp 757 5949 6099
intro 6100
imp 363 268
imp 229 6102
all 6103
+ 364 17
+ 6105 1
= 6106 5
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 6104 6111
imp 6112 89
imp 6113 89
imp 229 6114
imp 6115 89
imp 6116 89
all 6117
+ 512 112
+ 6119 1
= 6120 5
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 271 6125
imp 6126 89
imp 6127 89
imp 229 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
spec 281 113 1197
spec 6133 5 6134
= 562 2627
imp 6136 89
all 6137
imp 6138 89
+ 2632 127
= 17 6140
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 6139 6145
imp 6146 89
imp 6147 2644
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 699 650
imp 683 6156
all 6157
all 6158
imp 6159 89
all 6160
imp 4444 268
imp 229 6162
all 6163
= 3996 5
imp 6165 89
all 6166
imp 6167 89
imp 732 650
imp 1356 6169
all 6170
all 6171
imp 6172 89
all 6173
imp 6174 89
imp 6168 6175
imp 6164 6176
imp 229 6177
imp 948 650
imp 511 6179
all 6180
all 6181
imp 6182 89
all 6183
imp 6184 89
imp 4005 6185
imp 271 6186
imp 229 6187
all 6188
= 4040 5
imp 6190 89
all 6191
imp 6192 89
imp 3117 650
imp 511 6194
all 6195
all 6196
imp 6197 89
all 6198
imp 6199 89
imp 6193 6200
imp 271 6201
imp 229 6202
all 6203
all 6204
spec 663 127 1197
spec 6205 112 6206
spec 6189 17 6207
spec 6178 1 6208
mp 229 6209 1197
mp 6104 6210 1197
= 1405 6105
imp 6212 89
all 6213
imp 6214 89
= 3996 6119
imp 6216 89
all 6217
imp 6218 89
imp 6124 6168
imp 6219 6220
= 4001 17
imp 6222 89
all 6223
imp 6224 89
imp 108 4005
imp 6225 6226
all 6227
+ 127 5
spec 125 127 1197
spec 6228 6229 6230
spec 6221 1 6231
= 6229 6229
spec 6213 5 1197
refl 6229
law 6235
mp 6233 6234 6236
intro 6237
mp 6215 6232 6238
mp 6110 6239 1197
mp 4491 6211 6240
= 2437 1993
imp 6242 89
all 6243
imp 6244 89
+ 1998 364
= 17 6246
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 6245 6251
imp 6252 89
imp 6253 2656
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
* 563 112
s 6262
= 562 6263
imp 6264 89
all 6265
imp 6266 89
* 1 6263
+ 6268 127
= 5 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6267 6274
imp 6275 89
= 127 1439
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 1437 6281
imp 6282 89
= 112 1439
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 1437 6288
imp 6289 89
imp 6283 6290
imp 1356 6291
all 6292
all 6293
imp 6294 89
imp 6276 6295
imp 6296 89
imp 6297 89
all 6298
imp 4444 416
imp 229 6300
all 6301
= 8 512
imp 6303 89
all 6304
imp 6305 89
imp 6306 497
imp 229 6307
all 6308
= 169 4072
imp 6310 89
all 6311
imp 6312 89
+ 4077 17
= 5 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6313 6319
imp 6320 89
= 364 521
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
imp 518 6326
imp 6327 89
imp 6328 535
imp 1399 6329
all 6330
all 6331
imp 6332 89
imp 6321 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 264 6338
imp 6309 6339
imp 493 6340
imp 264 368
imp 229 6342
all 6343
= 5 5973
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 5972 6349
imp 6350 89
= 512 692
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 689 6356
imp 6357 89
= 112 692
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 689 6363
imp 6364 89
imp 6358 6365
imp 511 6366
all 6367
all 6368
imp 6369 89
imp 6351 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
imp 363 6375
imp 6344 6376
imp 359 6377
all 6378
spec 551 1 1197
spec 550 5 6380
spec 6379 112 6381
spec 6341 17 6382
mp 225 6383 1197
mp 6302 6384 1197
= 6120 17
imp 6386 89
all 6387
imp 6388 89
= 113 6119
imp 6390 89
all 6391
imp 6392 89
+ 519 127
= 128 6394
imp 6395 89
all 6396
imp 6397 89
+ 6394 1
= 6399 5
imp 6400 89
all 6401
imp 6402 89
imp 6403 635
imp 6398 6404
= 1405 17
imp 6406 89
all 6407
imp 6408 89
imp 108 4491
imp 6409 6410
all 6411
spec 125 17 1197
spec 6412 6105 6413
spec 6405 5 6414
+ 17 364
= 6416 6105
spec 6391 364 1197
+ 1 112
= 113 6419
spec 15 17 1197
spec 6420 364 6421
mp 6417 6418 6422
intro 6423
mp 6393 6415 6424
mp 6389 6425 1197
mp 117 6385 6426
= 2450 2020
imp 6428 89
all 6429
imp 6430 89
+ 2025 512
= 17 6432
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
imp 6431 6437
imp 6438 89
imp 2037 2665
all 6440
all 6441
imp 6442 89
imp 6439 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
spec 6449 1 1197
imp 732 6290
imp 1356 6453
all 6454
all 6455
imp 6456 89
imp 6276 6457
imp 6458 89
spec 6256 17 1197
mp 6276 1197 1197
= 364 963
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 961 6466
imp 6467 89
= 127 963
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
imp 961 6473
imp 6474 89
imp 6468 6475
imp 1395 6476
= 364 692
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 689 6482
imp 6483 89
imp 6358 6484
imp 2037 6485
all 6486
spec 6487 5 1197
spec 6477 1 6488
mp 1356 6489 1197
imp 807 6468
imp 1395 6491
imp 2239 6358
imp 2037 6493
all 6494
spec 6495 5 1197
spec 6492 1 6496
mp 1356 6497 1197
mp 732 6498 1197
mp 6283 6490 6499
intro 6500
intro 6501
gen 6502
gen 6503
mp 6456 6461 6504
intro 6505
mp 6459 6460 6506
intro 6507
mp 6258 6452 6508
intro 6509
intro 6510
mp 6294 1197 1197
intro 6512
intro 6513
mp 6296 1197 6514
intro 6515
dne 6516
mp 6294 6511 6517
intro 6518
intro 6461
intro 6520
mp 6296 1197 6521
intro 6522
dne 6523
mp 6276 6519 6524
intro 6525
mp 6297 6526 1197
mp 6451 1197 6527
intro 6528
gen 6529
mp 6299 6427 6530
intro 6531
dne 6532
mp 6261 1197 6533
intro 6534
gen 6535
mp 6161 6241 6536
intro 6537
dne 6538
intro 6539
mp 6110 1197 1197
intro 6541
intro 6542
mp 6112 1197 6543
intro 6544
dne 6545
mp 6110 6540 6546
intro 6547
mp 6104 1197 1197
intro 6549
intro 6550
mp 6112 1197 6551
intro 6552
dne 6553
mp 6104 6548 6554
intro 6555
mp 6113 1197 1197
intro 6557
intro 6558
mp 6115 1197 6559
intro 6560
dne 6561
mp 6113 6556 6562
intro 6563
mp 229 1197 1197
intro 6565
intro 6566
mp 6115 1197 6567
intro 6568
dne 6569
mp 229 6564 6570
intro 6571
mp 6116 6572 1197
mp 6155 1197 6573
intro 6574
gen 6575
mp 6118 6135 6576
intro 6577
dne 6578
gen 6579
gen 6580
gen 6581
gen 6582
mp 716 6101 6583
intro 6584
imp 699 6290
imp 3787 6586
all 6587
all 6588
imp 6589 89
all 6590
imp 6591 89
imp 264 6592
all 6593
= 25 17
imp 6595 89
all 6596
imp 6597 89
spec 6593 5 1197
spec 92 5 1197
mp 6598 6599 6600
intro 6601
imp 3625 6586
all 6603
all 6604
imp 6605 89
all 6606
imp 6607 89
imp 423 6608
imp 6593 6609
all 6610
imp 1807 651
all 6612
all 6613
imp 6614 89
all 6615
imp 6616 89
imp 1863 6617
ind 6593
imp 1446 1826
imp 1807 6620
all 6621
all 6622
spec 6615 0 1197
mp 6623 6624 1897
intro 6625
intro 6626
mp 6618 6619 6627
mp 264 1197 1197
imp 732 535
imp 916 6630
all 6631
all 6632
imp 6633 89
all 6634
imp 6635 89
imp 970 89
all 6637
spec 5491 5 5504
imp 948 6365
imp 933 6640
all 6641
all 6642
imp 6643 89
all 6644
imp 6645 89
= 169 1574
imp 6647 89
all 6648
imp 6649 89
+ 1579 17
= 5 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 6650 6656
imp 6657 89
imp 6484 6365
imp 683 6659
all 6660
all 6661
imp 6662 89
imp 6658 6663
imp 6664 89
imp 6665 89
all 6666
= 59 512
imp 6668 89
all 6669
imp 6670 89
imp 4444 6671
imp 229 6672
all 6673
* 563 512
s 6675
= 169 6676
imp 6677 89
all 6678
imp 6679 89
* 1 6676
+ 6681 17
= 5 6682
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
imp 6680 6687
imp 6688 89
= 512 725
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 722 6694
imp 6695 89
= 112 725
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 722 6701
imp 6702 89
imp 6696 6703
imp 1356 6704
all 6705
all 6706
imp 6707 89
imp 6689 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 4444 6713
imp 6674 6714
imp 3526 6715
= 216 512
imp 6717 89
all 6718
imp 6719 89
= 59 519
imp 6721 89
all 6722
imp 6723 89
imp 264 6724
imp 229 6725
all 6726
= 5 3293
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 3292 6732
imp 6733 89
= 519 941
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 939 6739
imp 6740 89
= 112 941
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 939 6746
imp 6747 89
imp 6741 6748
imp 511 6749
all 6750
all 6751
imp 6752 89
imp 6734 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6306 6758
imp 6727 6759
imp 6720 6760
all 6761
imp 4246 535
imp 511 6763
all 6764
all 6765
imp 6766 89
imp 507 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 264 6772
imp 500 6773
imp 493 6774
all 6775
all 6776
spec 551 5 1197
spec 6777 112 6778
spec 6762 17 6779
spec 6716 1 6780
mp 359 6781 1197
= 8 519
imp 6783 89
all 6784
imp 6785 89
imp 6786 6671
imp 229 6787
spec 6788 1 1197
mp 229 6789 1197
= 128 512
imp 6791 89
all 6792
imp 6793 89
= 25 364
imp 6795 89
all 6796
imp 6797 89
imp 4491 108
imp 6798 6799
spec 125 1 1197
spec 124 112 6801
spec 6800 364 6802
mp 363 6803 1197
mp 6794 6804 1197
mp 6306 6790 6805
intro 6806
intro 6807
gen 6808
mp 371 6782 6809
= 4001 127
imp 6811 89
all 6812
imp 6813 89
imp 6193 108
imp 2380 6815
spec 124 512 6801
spec 6816 112 6817
* 561 519
s 6819
= 7 6820
imp 6821 89
all 6822
imp 6823 89
* 1 6820
+ 6825 5
= 690 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 6824 6831
imp 6832 89
= 8 690
imp 6834 89
all 6835
imp 6836 89
imp 6833 6837
= 8 723
imp 6839 89
all 6840
imp 6841 89
imp 732 6842
all 6843
= 8 798
imp 6845 89
all 6846
imp 6847 89
imp 5961 6848
all 6849
all 6850
spec 556 512 1197
spec 6851 364 6852
spec 6844 17 6853
spec 6838 1 6854
mp 970 6855 1197
mp 6786 6818 6856
mp 6814 6857 1197
mp 363 6810 6858
imp 2239 6703
imp 1938 6860
all 6861
all 6862
imp 6863 89
all 6864
imp 6865 89
spec 6864 1 1197
= 512 3875
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 3873 6872
imp 6873 89
= 127 3875
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 3873 6879
imp 6880 89
imp 6874 6881
imp 1352 6882
= 364 941
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 939 6888
imp 6889 89
imp 6741 6890
imp 1399 6891
all 6892
spec 6893 5 1197
spec 6883 1 6894
mp 683 6895 1197
imp 1508 6874
imp 1352 6897
imp 2262 6741
imp 1399 6899
all 6900
spec 6901 5 1197
spec 6898 1 6902
mp 683 6903 1197
mp 948 6904 1197
mp 6484 6896 6905
intro 6906
spec 2384 364 2385
spec 2391 364 2392
mp 933 6909 1197
mp 4448 6908 6910
mp 4450 6911 1197
mp 683 6907 6912
mp 6365 1197 6913
intro 6914
= 127 1235
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 1233 6920
imp 6921 89
subst 839 5 364 1197 2404
= 7 4496
imp 6924 89
all 6925
imp 6926 89
+ 4501 5
= 798 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6927 6933
imp 6934 89
* 1934 690
s 6936
= 7 6937
imp 6938 89
all 6939
imp 6940 89
* 1 6937
+ 6942 5
= 127 6943
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 6941 6948
imp 6949 89
= 2437 4519
imp 6951 89
all 6952
imp 6953 89
+ 4524 364
= 1309 6955
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 6954 6960
imp 6961 89
imp 4532 5110
imp 6962 6963
= 169 5044
imp 6965 89
all 6966
imp 6967 89
+ 5049 17
= 1518 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 6968 6974
imp 6975 89
= 7 5044
imp 6977 89
all 6978
imp 6979 89
+ 5049 5
= 1518 6981
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 6980 6986
imp 6987 89
imp 6988 104
imp 6976 6989
all 6990
= 169 3068
imp 6992 89
all 6993
imp 6994 89
+ 3073 17
= 1544 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6995 7001
imp 7002 89
imp 3081 104
imp 7003 7004
all 7005
all 7006
= 2317 462
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 460 7012
imp 7013 89
= 2317 617
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
imp 616 7019
imp 7020 89
imp 7021 104
imp 7014 7022
all 7023
all 7024
all 7025
spec 630 723 1197
spec 7026 690 7027
spec 7007 364 7028
spec 6991 112 7029
spec 6964 1 7030
mp 4509 7031 1197
mp 6935 7032 1197
subst 6950 112 1 7033 1197
intro 7034
refl 364
law 7036
subst 4420 364 5 6923 7037
subst 1619 5 364 7038 1197
mp 6935 7035 7039
subst 6922 364 5 6923 7040
mp 6365 1197 7041
intro 7042
mp 4450 6915 7043
intro 7044
dne 7045
intro 7046
intro 7047
gen 7048
gen 7049
mp 6643 6867 7050
intro 7051
intro 7052
mp 6662 1197 1197
intro 7054
intro 7055
mp 6664 1197 7056
intro 7057
dne 7058
mp 6662 7053 7059
intro 7060
mp 6658 1197 1197
intro 7062
intro 7063
mp 6664 1197 7064
intro 7065
dne 7066
mp 6658 7061 7067
intro 7068
mp 6665 7069 1197
mp 6866 1197 7070
intro 7071
gen 7072
mp 6667 6859 7073
intro 7074
dne 7075
mp 6646 1197 7076
intro 7077
gen 7078
mp 6638 6639 7079
intro 7080
dne 7081
mp 6636 1197 7082
intro 7083
gen 7084
mp 6591 6629 7085
intro 7086
dne 7087
intro 7088
imp 186 108
imp 1909 7090
spec 124 193 6801
spec 7091 17 7092
spec 102 1 1197
mp 102 7093 7094
mp 423 7095 1197
mp 264 7089 7096
intro 7097
intro 7098
gen 7099
mp 6611 6628 7100
mp 6594 6602 7101
intro 7102
intro 7103
intro 7104
gen 7105
gen 7106
gen 7107
gen 7108
mp 664 6585 7109
intro 7110
+ 470 5
= 7112 364
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 616 7117
imp 7118 89
+ 470 17
= 7120 364
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 460 7125
imp 7126 89
= 665 1574
imp 7128 89
all 7129
imp 7130 89
* 1574 1
+ 7132 112
= 7133 512
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 7131 7138
imp 7139 89
+ 7132 5
= 7141 512
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 1578 7146
imp 7147 89
imp 7148 2381
imp 7140 7149
* 6676 1
+ 7151 17
= 7152 519
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 6680 7157
imp 7158 89
= 7 6676
imp 7160 89
all 7161
imp 7162 89
+ 7151 5
= 7164 519
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 7163 7169
imp 7170 89
imp 7171 104
imp 7159 7172
all 7173
= 587 690
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
imp 586 7179
imp 7180 89
= 289 690
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 287 7186
imp 7187 89
imp 7188 104
imp 7181 7189
all 7190
all 7191
spec 606 127 1197
spec 7192 302 7193
spec 7174 5 7194
spec 7150 1 7195
imp 1587 7148
* 514 1
+ 7198 5
= 7199 519
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 518 7204
imp 7205 89
imp 528 7206
all 7207
= 690 318
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
imp 307 7213
imp 7214 89
= 309 690
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 307 7220
imp 7221 89
imp 7215 7222
all 7223
all 7224
spec 611 127 1197
spec 7225 112 7226
spec 7208 17 7227
spec 7197 5 7228
mp 469 7229 1197
mp 7127 7196 7230
spec 7197 1 7228
mp 624 7232 1197
mp 7119 7231 7233
intro 7234
intro 7235
gen 7236
gen 7237
gen 7238
gen 7239
gen 7240
mp 631 7111 7241
intro 7242
mp 307 1197 1197
intro 7244
intro 7245
mp 324 1197 7246
intro 7247
dne 7248
mp 307 1197 7249
mp 322 1197 1197
intro 7251
intro 7252
mp 324 1197 7253
intro 7254
dne 7255
spec 7122 1 1197
* 428 5
+ 7258 17
= 7259 1
refl 127
law 7261
subst 773 127 318 1197 7262
= 7259 42
= 470 461
spec 66 303 1197
spec 7265 1 7266
refl 309
law 7268
subst 7264 308 317 7267 7269
subst 7260 318 127 7263 7270
mp 310 7257 7271
intro 7272
mp 7124 1197 7273
intro 7274
gen 7275
mp 321 7256 7276
intro 7277
dne 7278
mp 313 7250 7279
intro 7280
intro 7281
gen 7282
gen 7283
gen 7284
gen 7285
mp 612 7243 7286
intro 7287
imp 573 89
all 7289
+ 568 17
= 569 7291
+ 1 127
= 7293 6419
imp 7294 838
+ 1 364
= 7296 13
imp 7297 5152
all 7298
spec 46 112 1197
spec 7299 17 7300
spec 7295 568 7301
* 563 17
+ 7303 127
= 7304 1
= 512 1
* 563 1
+ 7307 112
+ 7303 112
= 7308 7309
imp 264 2381
imp 121 7311
spec 214 5 1197
spec 7312 1 7313
= 562 925
imp 7315 89
all 7316
imp 7317 89
+ 2626 112
= 7319 512
+ 7307 127
= 7321 512
imp 7322 204
imp 7320 7323
imp 7318 7324
= 2437 1934
imp 7326 89
all 7327
imp 7328 89
+ 1992 127
= 7330 519
* 925 1
+ 7332 364
= 7333 519
imp 7334 204
imp 7331 7335
imp 7329 7336
all 7337
= 2450 1977
imp 7339 89
all 7340
imp 7341 89
+ 2019 364
= 7343 690
* 1934 1
+ 7345 17
= 7346 690
imp 7347 204
imp 7344 7348
imp 7342 7349
all 7350
all 7351
= 562 2090
imp 7353 89
all 7354
imp 7355 89
* 1977 5
+ 7357 112
= 7358 723
* 1977 1
+ 7360 17
= 7361 723
imp 7362 204
imp 7359 7363
imp 7356 7364
all 7365
all 7366
all 7367
= 569 798
= 572 798
imp 7370 204
imp 7369 7371
imp 567 7372
all 7373
all 7374
all 7375
all 7376
spec 581 364 1197
spec 7377 127 7378
spec 7368 17 7379
spec 7352 112 7380
spec 7338 1 7381
spec 7325 5 7382
mp 3681 7383 1197
mp 573 7384 1197
mp 570 7385 1197
mp 108 7314 7386
= 7304 512
= 7308 512
imp 7389 264
imp 7388 7390
imp 3980 7391
+ 1992 364
= 7393 519
+ 7332 127
= 7395 519
imp 7396 204
imp 7394 7397
imp 3984 7398
all 7399
= 2755 1977
imp 7401 89
all 7402
imp 7403 89
+ 2019 512
= 7405 690
imp 7406 7348
imp 7404 7407
all 7408
all 7409
spec 7368 112 7379
spec 7410 17 7411
spec 7400 5 7412
spec 7392 1 7413
mp 567 7414 1197
mp 570 7415 1197
mp 573 7416 1197
mp 204 7387 7417
subst 839 5 1 7418 2404
subst 842 1 5 7419 2999
refl 7291
law 7421
subst 7310 5 1 7420 7422
= 1 7319
refl 572
law 7425
subst 7424 572 364 1197 7426
subst 7306 572 7291 7423 7427
subst 7305 364 7291 7428 1197
mp 7292 7302 7429
mp 3033 1197 7430
intro 7431
gen 7432
mp 7290 1197 7433
intro 7434
dne 7435
mp 37 1197 7436
intro 7437
gen 7438
mp 590 1197 7439
intro 7440
dne 7441
intro 7442
mp 598 1197 1197
intro 7444
intro 7445
mp 600 1197 7446
intro 7447
dne 7448
mp 598 7443 7449
intro 7450
mp 287 1197 1197
intro 7452
intro 7453
mp 600 1197 7454
intro 7455
dne 7456
mp 287 7451 7457
intro 7458
mp 601 7459 1197
intro 7460
mp 591 1197 1197
intro 7462
intro 7463
mp 593 1197 7464
intro 7465
dne 7466
mp 591 7461 7467
intro 7468
mp 586 1197 1197
intro 7470
intro 7471
mp 593 1197 7472
intro 7473
dne 7474
mp 586 7469 7475
intro 7476
mp 594 7477 1197
intro 7478
intro 7479
gen 7480
gen 7481
gen 7482
gen 7483
mp 607 7288 7484
intro 7485
s 7304
+ 7487 1
= 7488 7304
imp 7489 89
all 7490
imp 7491 89
spec 181 569 1197
+ 7319 1
= 7494 7304
imp 7495 89
all 7496
imp 7497 89
= 7488 7319
imp 7499 89
all 7500
imp 7501 89
* 925 112
+ 7503 364
s 7504
+ 7505 1
* 925 17
+ 7507 127
= 7506 7508
imp 7509 89
all 7510
imp 7511 89
+ 7508 1
= 7513 5
imp 7514 89
all 7515
imp 7516 89
= 7506 5
imp 7518 89
all 7519
imp 7520 89
imp 7517 7521
imp 7512 7522
* 1934 127
+ 7524 512
s 7525
+ 7526 1
= 7527 17
imp 7528 89
all 7529
imp 7530 89
= 7527 5
imp 7532 89
all 7533
imp 7534 89
imp 108 7535
imp 7531 7536
all 7537
s 569
spec 125 7539 1197
spec 7538 572 7540
spec 7523 569 7541
+ 7303 563
+ 7543 1
= 7544 7319
imp 7545 89
all 7546
imp 7547 89
= 7488 7543
imp 7549 89
all 7550
imp 7551 89
+ 7503 925
= 7506 7553
imp 7554 89
all 7555
imp 7556 89
+ 7553 1
= 7558 5
imp 7559 89
all 7560
imp 7561 89
imp 7562 7521
imp 7557 7563
+ 568 561
spec 7538 7565 7540
spec 7564 572 7566
+ 7303 561
+ 7568 1
= 7569 7543
imp 7570 89
all 7571
imp 7572 89
= 7488 7568
imp 7574 89
all 7575
imp 7576 89
+ 7503 563
= 7506 7578
imp 7579 89
all 7580
imp 7581 89
+ 7578 1
= 7583 5
imp 7584 89
all 7585
imp 7586 89
imp 7587 7521
imp 7582 7588
+ 568 283
spec 7538 7590 7540
spec 7589 7565 7591
= 7539 7590
= 7487 1
imp 7594 7521
spec 110 7539 1197
spec 7595 7590 7596
= 1 7568
addS 568 112
law 7599
refl 7590
law 7601
subst 7598 7590 7539 7600 7602
mp 7593 7597 7603
mp 7577 7592 7604
+ 7303 1
= 7606 7303
imp 7607 89
all 7608
imp 7609 89
+ 7503 1
= 7611 7503
imp 7612 89
all 7613
imp 7614 89
+ 7503 5
= 7583 7616
imp 7617 89
all 7618
imp 7619 89
imp 4572 7620
imp 7615 7621
+ 7524 1
= 7623 7524
imp 7624 89
all 7625
imp 7626 89
+ 7524 17
+ 7628 1
+ 7524 5
= 7629 7630
imp 7631 89
all 7632
imp 7633 89
imp 108 7634
imp 7627 7635
all 7636
* 1977 364
+ 7638 1
= 7639 112
imp 7640 89
all 7641
imp 7642 89
+ 7638 17
+ 7644 1
= 7645 135
imp 7646 89
all 7647
imp 7648 89
imp 108 7649
imp 7643 7650
all 7651
all 7652
spec 144 568 1197
spec 7653 568 7654
spec 7637 283 7655
spec 7622 561 7656
spec 92 568 1197
mp 7610 7657 7658
mp 567 7659 1197
mp 7573 7605 7660
mp 7552 7567 7661
+ 2626 1
= 7663 7319
imp 7664 89
all 7665
imp 7666 89
= 7544 2626
imp 7668 89
all 7669
imp 7670 89
= 7558 7507
imp 7672 89
all 7673
imp 7674 89
+ 7507 1
= 7676 5
imp 7677 89
all 7678
imp 7679 89
imp 7680 7562
imp 7675 7681
+ 7524 1934
+ 7683 1
= 7684 17
imp 7685 89
all 7686
imp 7687 89
= 7684 5
imp 7689 89
all 7690
imp 7691 89
imp 108 7692
imp 7688 7693
all 7694
spec 125 7565 1197
spec 7695 571 7696
spec 7682 572 7697
* 563 168
+ 7699 1
= 7700 2626
imp 7701 89
all 7702
imp 7703 89
= 7544 7699
imp 7705 89
all 7706
imp 7707 89
* 925 283
= 7558 7709
imp 7710 89
all 7711
imp 7712 89
+ 7709 1
= 7714 5
imp 7715 89
all 7716
imp 7717 89
imp 7718 7562
imp 7713 7719
* 561 6
spec 7695 7721 7696
spec 7720 571 7722
= 7565 7721
= 7543 1
imp 7725 7562
spec 110 7565 1197
spec 7726 7721 7727
= 1 7699
mulS 561 5
law 7730
refl 7721
law 7732
subst 7729 7721 7565 7731 7733
mp 7724 7728 7734
mp 7708 7723 7735
= 2437 563
imp 7737 89
all 7738
imp 7739 89
= 7714 1992
imp 7741 89
all 7742
imp 7743 89
imp 1871 7744
imp 4513 7745
* 1934 17
+ 7747 1
= 7748 2019
imp 7749 89
all 7750
imp 7751 89
imp 108 7752
imp 4517 7753
all 7754
= 5070 112
imp 7756 89
all 7757
imp 7758 89
* 1977 17
+ 7760 1
= 7761 148
imp 7762 89
all 7763
imp 7764 89
imp 108 7765
imp 7759 7766
all 7767
all 7768
spec 157 561 1197
spec 7769 561 7770
spec 7755 6 7771
spec 7746 1 7772
spec 92 561 1197
mp 7740 7773 7774
mp 186 7775 1197
mp 7704 7736 7776
mp 7671 7698 7777
= 572 572
spec 7665 17 1197
mp 7779 7780 7426
intro 7781
mp 7667 7778 7782
mp 7548 7662 7783
mp 7502 7542 7784
= 572 569
= 7319 1
imp 7787 7517
spec 110 572 1197
spec 7788 569 7789
= 1 7304
refl 569
law 7792
subst 7791 569 364 1197 7793
subst 7787 364 569 7794 1197
mp 7786 7790 7795
mp 7498 7785 7796
mp 7492 7493 7797
intro 7798
imp 204 89
spec 559 1 1197
spec 558 5 7801
mp 7800 7802 1197
mp 186 7799 7803
intro 7804
dne 7805
intro 7806
intro 7807
intro 7808
gen 7809
gen 7810
gen 7811
gen 7812
gen 7813
gen 7814
mp 582 7486 7815
intro 7816
imp 842 89
spec 210 1 1197
spec 209 5 7819
imp 272 264
spec 206 5 1197
spec 7821 1 7822
mp 200 7823 1197
mp 204 7820 7824
imp 2381 121
spec 110 5 1197
spec 7826 1 7827
subst 842 1 5 1197 2999
mp 104 7828 7829
mp 108 1197 7830
intro 7831
mp 7818 7825 7832
intro 7833
gen 7834
gen 7835
mp 560 7817 7836
intro 7837
+ 5 317
= 7839 127
spec 6796 317 1197
* 5 428
+ 17 7842
= 7843 1
= 25 42
spec 15 5 1197
spec 7845 317 7846
subst 7844 318 127 7263 7847
mp 7840 7841 7848
intro 7849
mp 6798 1197 7850
intro 7851
gen 7852
mp 321 7256 7853
intro 7854
dne 7855
intro 7856
gen 7857
gen 7858
gen 7859
gen 7860
mp 557 7838 7861
intro 7862
* 1080 1
* 1574 17
s 7865
= 7864 7866
imp 7867 89
all 7868
imp 7869 89
imp 879 7870
all 7871
imp 7872 89
all 7873
imp 204 368
imp 229 7875
all 7876
* 1202 1
* 957 17
s 7879
= 7878 7880
imp 7881 89
all 7882
imp 7883 89
imp 423 7884
all 7885
imp 7886 89
all 7887
imp 7888 89
imp 7877 7889
imp 359 7890
spec 442 17 1197
spec 7891 5 7892
mp 493 7893 1197
mp 500 7894 1197
+ 1579 112
= 5 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 7131 7901
imp 7902 89
imp 699 6365
imp 683 7904
all 7905
all 7906
imp 7907 89
imp 7903 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
s 7258
* 427 364
+ 7915 17
* 7914 7916
+ 364 7917
= 7918 462
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
imp 460 7923
imp 7924 89
* 6676 112
s 7926
* 6675 519
+ 7928 127
* 7927 7929
+ 519 7930
= 7931 521
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 518 7936
imp 7937 89
imp 528 7938
imp 511 7939
all 7940
all 7941
imp 7942 89
imp 7925 7943
imp 7944 89
s 308
* 302 127
+ 7947 5
* 7946 7948
+ 127 7949
spec 7911 7950 1197
= 25 427
imp 7952 89
all 7953
imp 7954 89
imp 121 2390
spec 175 5 1197
spec 7956 302 7957
= 128 427
imp 7959 89
all 7960
imp 7961 89
= 113 364
imp 7963 89
all 7964
imp 7965 89
imp 4491 121
imp 7966 7967
= 128 17
imp 7969 89
all 7970
imp 7971 89
imp 108 635
imp 7972 7973
all 7974
spec 125 5 1197
spec 7975 112 7976
spec 7968 302 7977
mp 866 7978 1197
* 51 127
+ 7980 1
= 7981 427
imp 7982 89
all 7983
imp 7984 89
= 128 7980
imp 7986 89
all 7987
imp 7988 89
* 51 364
= 1405 7990
imp 7991 89
all 7992
imp 7993 89
+ 7990 1
= 7995 5
imp 7996 89
all 7997
imp 7998 89
imp 7999 4491
imp 7994 8000
= 3996 17
imp 8002 89
all 8003
imp 8004 89
imp 108 6168
imp 8005 8006
all 8007
spec 125 112 1197
spec 8008 3527 8009
spec 8001 302 8010
= 112 3527
imp 5110 4491
spec 110 112 1197
spec 8013 3527 8014
= 1 7980
spec 56 112 1197
refl 3527
law 8018
subst 8016 3527 112 8017 8019
mp 8012 8015 8020
mp 7989 8011 8021
= 128 127
imp 8023 89
all 8024
imp 8025 89
= 216 283
imp 8027 89
all 8028
imp 8029 89
= 216 561
imp 8031 89
all 8032
imp 8033 89
= 7995 568
imp 8035 89
all 8036
imp 8037 89
imp 4491 8038
imp 8034 8039
= 216 563
imp 8041 89
all 8042
imp 8043 89
+ 3490 1
= 8045 2626
imp 8046 89
all 8047
imp 8048 89
imp 108 8049
imp 8044 8050
all 8051
= 8045 148
imp 8053 89
all 8054
imp 8055 89
imp 108 8056
imp 493 8057
all 8058
all 8059
spec 157 51 1197
spec 8060 168 8061
spec 8052 112 8062
spec 8040 112 8063
spec 220 17 1197
mp 8030 8064 8065
spec 92 112 1197
mp 8026 8066 8067
mp 7985 8022 8068
mp 7962 7979 8069
mp 7955 7958 8070
mp 460 1197 8071
* 1 7948
+ 8073 127
* 8074 303
+ 8075 5
= 7950 8076
spec 7920 8074 1197
s 470
* 8079 7916
+ 364 8080
* 1 7916
+ 8082 364
* 8083 428
+ 8084 17
= 8081 8085
s 7132
* 1573 512
+ 8088 5
* 8087 8089
+ 512 8090
* 1 8089
+ 8092 512
* 8093 1574
+ 8094 5
= 8091 8095
all 8096
s 7151
* 6675 17
+ 8099 5
* 8098 8100
+ 17 8101
* 1 8100
+ 8103 17
* 8104 6676
+ 8105 5
= 8102 8106
all 8107
all 8108
spec 455 302 1197
spec 8109 127 8110
spec 8097 5 8111
spec 8086 1 8112
mp 8077 8078 8113
intro 8114
mp 7922 8072 8115
intro 8116
mp 7925 1197 8117
= 7198 7930
imp 8119 89
all 8120
imp 8121 89
* 759 1
= 8123 5
imp 8124 89
all 8125
imp 8126 89
+ 690 5
= 8128 3293
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 3292 8133
imp 8134 89
imp 8127 8135
imp 3300 8136
+ 8088 112
* 7866 8138
= 169 4661
imp 8140 89
all 8141
imp 8142 89
+ 4666 17
= 723 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8143 8149
imp 8150 89
* 4661 1
= 8152 5
imp 8153 89
all 8154
imp 8155 89
+ 723 5
= 8157 8144
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 8143 8162
imp 8163 89
imp 8156 8164
imp 8151 8165
all 8166
= 169 793
imp 8168 89
all 8169
imp 8170 89
+ 799 17
= 798 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 8171 8177
imp 8178 89
* 793 1
= 8180 5
imp 8181 89
all 8182
imp 8183 89
+ 798 5
= 8185 8172
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 8171 8190
imp 8191 89
imp 8184 8192
imp 8179 8193
all 8194
all 8195
= 1309 462
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 460 8201
imp 8202 89
+ 1309 5
= 8204 462
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
imp 460 8209
imp 8210 89
imp 474 8211
imp 8203 8212
all 8213
all 8214
all 8215
spec 488 512 1197
spec 8216 364 8217
spec 8196 5 8218
spec 8167 1 8219
spec 8137 8139 8220
mp 528 8221 1197
= 7198 7927
imp 8223 89
all 8224
imp 8225 89
* 925 519
s 8227
* 8228 127
s 8229
= 8123 8230
imp 8231 89
all 8232
imp 8233 89
* 8230 5
= 8123 8235
imp 8236 89
all 8237
imp 8238 89
imp 8234 8239
= 8152 17
imp 8241 89
all 8242
imp 8243 89
= 8152 69
imp 8245 89
all 8246
imp 8247 89
imp 8244 8248
all 8249
spec 249 1080 1197
spec 8250 7866 8251
spec 8240 8138 8252
* 1117 1
= 8254 8230
imp 8255 89
all 8256
imp 8257 89
imp 1068 8258
spec 8259 5 1197
mp 511 8260 1197
mp 8226 8253 8261
mp 8122 8222 8262
intro 8263
intro 8264
gen 8265
gen 8266
mp 7942 8118 8267
intro 8268
mp 7945 7951 8269
intro 8270
mp 7913 1197 8271
intro 8272
gen 8273
mp 7874 7895 8274
intro 8275
dne 8276
intro 8277
intro 8278
intro 8279
gen 8280
gen 8281
gen 8282
gen 8283
mp 552 7863 8284
intro 8285
mp 460 1197 1197
intro 8287
intro 8288
mp 468 1197 8289
intro 8290
dne 8291
mp 460 1197 8292
mp 466 1197 1197
intro 8294
intro 8295
mp 468 1197 8296
intro 8297
dne 8298
+ 512 17
= 8300 7896
imp 8301 89
all 8302
imp 8303 89
= 7132 17
imp 8305 89
all 8306
+ 519 112
+ 6681 127
= 8308 8309
imp 8310 89
all 8311
imp 8312 89
* 8 1574
+ 8314 112
= 8300 8315
spec 8311 8 1197
* 18 6676
+ 8318 127
= 6419 8319
* 5 1574
+ 8321 112
refl 512
law 8323
subst 808 512 8322 1197 8324
* 17 6676
+ 8326 127
+ 8327 1
= 8328 8319
* 6676 5
= 1 8330
refl 7132
law 8332
subst 8331 7132 17 1197 8333
subst 891 17 7132 8334 3591
+ 8327 8330
= 8336 1
* 127 364
* 1 8338
* 1 364
* 5 8338
* 5 364
+ 8342 112
+ 8341 8343
+ 5 8344
+ 8340 8345
+ 8339 8346
+ 1 8347
= 1 8319
= 8319 1
+ 8341 8342
+ 5 8351
+ 8340 8352
+ 8339 8353
+ 1 8354
+ 8355 112
* 364 512
* 5 8357
* 5 512
* 17 8357
* 17 512
+ 8360 8361
+ 17 8362
+ 8359 8363
+ 8358 8364
+ 5 8365
+ 8366 127
= 8367 1
+ 8354 112
+ 1 8369
+ 8365 127
+ 5 8371
= 8372 8
= 8371 1
+ 8353 112
+ 8339 8375
+ 8364 127
+ 8358 8377
+ 8358 1
= 8378 8379
= 8377 1
+ 8352 112
+ 8340 8382
+ 8363 127
+ 8359 8384
+ 8359 1
= 8385 8386
= 8384 1
+ 8351 112
+ 5 8389
+ 8362 127
+ 17 8391
= 8392 25
+ 8362 1
+ 8361 1
+ 8360 8395
= 8394 8396
* 512 519
* 112 8398
+ 8399 5
+ 8400 1
+ 8399 8
= 8401 8402
all 8403
spec 23 8341 1197
spec 8404 8342 8405
spec 8397 112 8406
refl 8390
law 8408
subst 8393 8389 8344 8407 8409
+ 8363 1
+ 17 8394
= 8411 8412
+ 112 8
= 159 8414
all 8415
spec 23 5 1197
spec 8416 8351 8417
spec 8413 112 8418
subst 8388 8390 8345 8410 8419
refl 8383
law 8421
subst 8387 8382 8345 8420 8422
+ 8364 1
+ 8359 8411
= 8424 8425
* 17 519
+ 8427 5
+ 8428 1
+ 8427 8
= 8429 8430
all 8431
spec 23 8340 1197
spec 8432 8352 8433
spec 8426 112 8434
subst 8381 8383 8346 8423 8435
refl 8376
law 8437
subst 8380 8375 8346 8436 8438
+ 8365 1
+ 8358 8424
= 8440 8441
* 17 8398
+ 8443 5
+ 8444 1
+ 8443 8
= 8445 8446
all 8447
spec 23 8339 1197
spec 8448 8353 8449
spec 8442 112 8450
subst 8374 8376 8347 8439 8451
refl 8370
law 8453
subst 8373 8369 8347 8452 8454
+ 8366 1
+ 5 8440
= 8456 8457
spec 23 1 1197
spec 22 8354 8459
spec 8458 112 8460
subst 8368 8370 8348 8455 8461
= 8319 7293
= 8318 1
+ 8338 364
+ 51 8465
* 13 8466
+ 5 17
+ 8357 512
+ 51 8469
* 8468 8470
= 8471 1
+ 8339 8340
+ 1 8473
+ 8474 8352
+ 8358 8359
+ 5 8476
+ 8477 8363
= 8478 1
+ 8473 8352
+ 1 8480
+ 8476 8363
+ 5 8482
= 8483 8
+ 8476 1
+ 8358 8386
= 8485 8486
spec 8448 8340 8449
spec 8487 8352 8488
refl 8481
law 8490
subst 8484 8480 8354 8489 8491
+ 8477 1
+ 5 8485
= 8493 8494
spec 22 8473 8459
spec 8495 8352 8496
subst 8479 8481 8355 8492 8497
* 1 8466
* 5 8466
+ 8499 8500
* 5 8470
* 17 8470
+ 8502 8503
= 8504 1
+ 8474 8500
+ 8477 8503
= 8507 8493
= 8503 1
* 5 51
* 5 8465
+ 8510 8511
* 17 51
* 17 8469
+ 8513 8514
= 8515 1
+ 5 8511
+ 17 8514
= 8518 25
+ 8357 1
* 17 8520
+ 8360 70
= 8521 8522
* 112 8
+ 148 238
= 8524 8525
all 8526
spec 74 5 1197
spec 8527 8338 8528
spec 8523 364 8529
refl 8517
law 8531
subst 8519 8511 8351 8530 8532
+ 1 8514
= 8515 8534
spec 53 5 1197
refl 8512
law 8537
subst 8535 8510 5 8536 8538
subst 8516 8517 8352 8533 8539
* 17 216
+ 8513 70
= 8541 8542
spec 8527 51 8528
spec 8543 8465 8544
subst 8509 8512 8352 8540 8545
refl 8506
law 8547
subst 8508 8500 8352 8546 8548
+ 1 8503
= 8504 8550
= 8502 1
* 1 8465
+ 52 8553
* 5 8469
+ 8510 8555
= 8556 1
+ 1 8553
+ 5 8555
= 8559 8
* 5 8520
+ 8358 59
= 8561 8562
spec 74 1 1197
spec 73 8338 8564
spec 8563 364 8565
refl 8558
law 8567
subst 8560 8553 8473 8566 8568
+ 1 8555
= 8556 8570
spec 53 1 1197
refl 8554
law 8573
subst 8571 52 1 8572 8574
subst 8557 8558 8474 8569 8575
* 5 216
+ 8510 59
= 8577 8578
spec 73 51 8564
spec 8579 8465 8580
subst 8552 8554 8474 8576 8581
refl 8501
law 8583
subst 8551 8499 8474 8582 8584
subst 8505 8506 8475 8549 8585
* 8468 1
+ 59 70
= 8587 8588
spec 80 1 1197
spec 79 5 8590
spec 8589 8466 8591
subst 8472 8501 8475 8586 8592
subst 8472 8475 8355 8498 8593
* 13 1574
* 8468 6676
= 8596 8587
= 6676 1
+ 8465 51
+ 8469 51
= 8600 1
+ 51 364
+ 8338 8602
+ 8357 216
+ 51 8520
= 8604 8605
+ 8398 8
+ 8398 1
+ 5 8608
= 8607 8609
all 8610
spec 34 8338 1197
spec 8611 51 8612
spec 8606 364 8613
+ 364 51
+ 8338 8615
+ 512 51
+ 8357 8617
= 8618 8520
+ 1 512
= 3996 8620
spec 15 364 1197
spec 8621 51 8622
refl 8616
law 8624
subst 8619 8615 8602 8623 8625
+ 8469 1
+ 8357 3996
= 8627 8628
+ 8398 5
+ 8630 1
= 8631 8607
all 8632
spec 23 8338 1197
spec 8633 364 8634
spec 8629 51 8635
subst 8601 8616 8603 8626 8636
subst 8601 8603 8466 8614 8637
s 8465
= 1 8600
+ 8465 0
s 8641
+ 8469 0
s 8643
= 8644 193
add0 8465
law 8646
refl 8642
law 8648
subst 8645 8641 8465 8647 8649
addS 8465 0
law 8651
subst 8601 8642 8639 8650 8652
refl 8599
law 8654
subst 8640 8599 8639 8653 8655
= 6676 193
= 6675 1
+ 51 127
* 8659 364
* 8602 512
= 8661 1
+ 364 8338
spec 8621 8338 8622
+ 7990 8338
* 51 512
+ 8666 8357
+ 1 8357
= 8667 8668
spec 56 364 1197
refl 8665
law 8671
subst 8669 7990 364 8670 8672
* 8602 1
* 364 1
+ 55 8675
= 8674 8676
+ 51 5
* 8678 1
+ 55 59
= 8679 8680
all 8681
spec 80 51 1197
spec 8682 127 8683
spec 8677 364 8684
subst 8662 8665 8663 8673 8685
subst 8662 8663 8465 8664 8686
* 1 512
= 6675 8688
= 563 1
+ 127 51
= 1405 7296
spec 15 127 1197
spec 8692 51 8693
= 1 8615
= 8615 1
+ 127 0
s 8697
+ 364 0
s 8699
= 8700 193
add0 127
law 8702
refl 8698
law 8704
subst 8701 8697 127 8703 8705
addS 127 0
law 8707
subst 8696 8698 561 8706 8708
refl 8691
law 8710
subst 8695 8691 561 8709 8711
subst 8690 8691 8659 8694 8712
refl 1573
law 8714
subst 8689 561 8659 8713 8715
subst 8658 8660 8465 8687 8716
refl 1574
law 8718
subst 8657 1573 8465 8717 8719
subst 8598 8639 8599 8656 8720
subst 8598 8599 8466 8638 8721
refl 8595
law 8723
subst 8597 1574 8466 8722 8724
= 8318 6681
spec 7845 1 7846
refl 8314
law 8728
subst 8726 8 13 8727 8729
subst 8464 8595 8467 8725 8730
subst 8464 8467 8355 8594 8731
refl 8315
law 8733
subst 8463 8314 8355 8732 8734
subst 8350 8356 8348 8462 8735
subst 8349 8315 8348 8736 8734
+ 8345 8474
+ 8361 127
+ 8360 8739
+ 17 8740
+ 8741 8477
= 8742 1
+ 8340 8344
+ 8339 8744
+ 1 8745
+ 5 8746
+ 8359 8740
+ 8358 8748
+ 5 8749
+ 17 8750
= 8751 1
+ 5 8745
+ 1 8753
+ 17 8749
+ 5 8755
= 8756 8
= 8755 1
+ 5 8744
+ 8339 8759
+ 17 8748
+ 8358 8761
= 8762 8379
+ 17 8386
+ 8359 25
= 8764 8765
+ 5 113
= 8414 8767
all 8768
spec 34 5 1197
spec 8769 8340 8770
spec 8766 8344 8771
refl 8760
law 8773
subst 8763 8759 8346 8772 8774
+ 17 8379
+ 8358 25
= 8776 8777
spec 8769 8339 8770
spec 8778 8744 8779
subst 8758 8760 8347 8775 8780
refl 8754
law 8782
subst 8757 8753 8347 8781 8783
spec 8769 1 8770
spec 32 8745 8785
subst 8752 8754 8348 8784 8786
+ 8344 8474
+ 5 8788
+ 8740 8477
+ 17 8790
= 8791 25
= 8790 1
+ 8340 8343
+ 8339 8794
+ 1 8795
+ 8341 8796
+ 8359 8739
+ 8358 8798
+ 5 8799
+ 8360 8800
= 8801 1
+ 8341 8795
+ 1 8803
+ 8360 8799
+ 5 8805
= 8806 8
= 8805 1
+ 8341 8794
+ 8339 8809
+ 8360 8798
+ 8358 8811
= 8812 8379
+ 8360 8386
+ 8360 1
+ 8359 8815
= 8814 8816
+ 8399 1
+ 5 8818
= 8402 8819
all 8820
spec 34 8341 1197
spec 8821 8340 8822
spec 8817 8343 8823
refl 8810
law 8825
subst 8813 8809 8744 8824 8826
+ 8360 8379
+ 8358 8815
= 8828 8829
spec 8821 8339 8822
spec 8830 8794 8831
subst 8808 8810 8745 8827 8832
refl 8804
law 8834
subst 8807 8803 8745 8833 8835
+ 8360 8
+ 5 8815
= 8837 8838
spec 8821 1 8822
spec 8839 8795 8840
subst 8802 8804 8746 8836 8841
+ 8343 8474
+ 8341 8843
+ 8739 8477
+ 8360 8845
= 8846 8815
= 8845 1
+ 8340 112
+ 8339 8849
+ 1 8850
+ 8342 8851
+ 8359 127
+ 8358 8853
+ 5 8854
+ 8361 8855
= 8856 1
+ 8342 8850
+ 1 8858
+ 8361 8854
+ 5 8860
= 8861 8
= 8860 1
+ 8342 8849
+ 8339 8864
+ 8361 8853
+ 8358 8866
= 8867 8379
+ 8361 8386
+ 8359 8395
= 8869 8870
* 112 519
+ 8872 8
+ 8872 1
+ 5 8874
= 8873 8875
all 8876
spec 34 8342 1197
spec 8877 8340 8878
spec 8871 112 8879
refl 8865
law 8881
subst 8868 8864 8794 8880 8882
+ 8361 8379
+ 8358 8395
= 8884 8885
spec 8877 8339 8878
spec 8886 8849 8887
subst 8863 8865 8795 8883 8888
refl 8859
law 8890
subst 8862 8858 8795 8889 8891
+ 8361 8
+ 5 8395
= 8893 8894
spec 8877 1 8878
spec 8895 8850 8896
subst 8857 8859 8796 8892 8897
+ 112 8474
+ 8342 8899
+ 127 8477
+ 8361 8901
= 8902 8395
= 8901 1
+ 112 8473
+ 1 8905
+ 127 8476
+ 5 8907
= 8908 8
= 8907 1
+ 112 8340
+ 8339 8911
+ 127 8359
+ 8358 8913
= 8914 8379
= 128 7293
spec 15 112 1197
spec 8916 8340 8917
refl 8912
law 8919
subst 8915 8911 8849 8918 8920
+ 127 8379
+ 8358 128
= 8922 8923
+ 364 8
+ 5 1405
= 8925 8926
all 8927
spec 34 112 1197
spec 8928 8339 8929
spec 8924 8340 8930
subst 8910 8912 8850 8921 8931
refl 8906
law 8933
subst 8909 8905 8850 8932 8934
+ 127 8
+ 5 128
= 8936 8937
spec 8928 1 8929
spec 8938 8473 8939
subst 8904 8906 8851 8935 8940
refl 8900
law 8942
subst 8903 8899 8851 8941 8943
+ 8739 1
+ 8361 128
= 8945 8946
+ 8872 5
+ 8948 1
= 8949 8873
all 8950
spec 23 8342 1197
spec 8951 112 8952
spec 8947 8474 8953
subst 8848 8900 8852 8944 8954
subst 8848 8852 8796 8898 8955
refl 8844
law 8957
subst 8847 8843 8796 8956 8958
+ 8740 1
+ 8360 8945
= 8960 8961
spec 8404 8343 8405
spec 8962 8474 8963
subst 8793 8844 8797 8959 8964
subst 8793 8797 8746 8842 8965
refl 8789
law 8967
subst 8792 8788 8746 8966 8968
+ 8741 1
+ 17 8960
= 8970 8971
spec 8416 8344 8417
spec 8972 8474 8973
subst 8743 8789 8747 8969 8974
subst 8743 8747 8348 8787 8975
+ 8345 7132
+ 8741 8330
= 8978 8970
= 8330 1
* 8466 1
* 8470 5
= 8982 1
* 8465 1
+ 55 8984
* 51 5
* 8469 5
+ 8986 8987
= 8988 1
+ 1 8984
+ 5 8987
= 8991 8
= 8987 1
* 8338 1
+ 8994 8675
* 8357 5
* 512 5
+ 8996 8997
= 8998 1
+ 8339 8675
+ 8358 8997
= 9001 8379
* 512 1
= 9003 8688
spec 66 364 1197
spec 9004 1 9005
refl 9000
law 9007
subst 9002 8675 8340 9006 9008
+ 1 8997
= 8998 9010
= 8996 1
* 127 8340
* 364 8359
= 9014 1
* 1 127
* 9016 364
* 8342 1
* 5 8675
= 9018 9019
spec 86 1 1197
spec 85 127 9021
spec 9020 364 9022
* 127 1
* 9024 364
* 364 5
* 9026 512
= 9027 8688
= 8675 8340
spec 66 127 1197
spec 9029 1 9030
refl 9025
law 9032
subst 9028 9024 9016 9031 9033
= 1 9027
* 9026 1
* 364 59
= 9036 9037
* 8997 1
* 512 59
= 9039 9040
all 9041
spec 86 127 1197
spec 9042 1 9043
spec 9038 364 9044
subst 9035 9025 9013 9045 9033
subst 9015 9025 9017 9034 9046
subst 9015 9017 8339 9023 9047
* 127 8675
* 364 8997
= 9050 8675
refl 9049
law 9052
subst 9051 8675 8340 9006 9053
* 8357 1
* 364 9003
= 9055 9056
spec 9042 364 9043
spec 9057 1 9058
subst 9012 9049 9013 9054 9059
subst 9012 9013 8339 9048 9060
refl 8995
law 9062
subst 9011 8994 8339 9061 9063
subst 8999 9000 8473 9009 9064
* 8469 1
+ 9055 9003
= 9066 9067
* 8630 1
* 8398 1
+ 9070 59
= 9069 9071
all 9072
spec 80 8338 1197
spec 9073 364 9074
spec 9068 1 9075
subst 8993 8995 8473 9065 9076
refl 8990
law 9078
subst 8992 8984 8473 9077 9079
+ 1 8987
= 8988 9081
spec 56 1 1197
refl 8985
law 9084
subst 9082 55 1 9083 9085
subst 8989 8990 8474 9080 9086
* 8470 1
+ 55 9066
= 9088 9089
spec 8682 8465 8683
spec 9090 1 9091
subst 8983 8985 8474 9087 9092
= 8330 64
subst 9094 1574 8466 8722 8333
subst 8980 8981 8474 9093 9095
refl 8977
law 9097
subst 8979 7132 8474 9096 9098
+ 1 8330
= 8336 9100
= 8327 1
= 8327 7293
= 8326 1
= 8326 70
refl 8321
law 9106
subst 9105 1574 8466 8722 9107
subst 9104 8500 8352 8546 9108
refl 8322
law 9110
subst 9103 8321 8352 9109 9111
subst 9102 8382 8345 8420 9112
+ 8322 7132
refl 9114
law 9115
subst 9101 8322 8345 9113 9116
subst 8337 8977 8738 9099 9117
subst 8337 8738 8348 8976 9118
subst 8337 8348 8315 8737 9119
subst 8329 7132 17 8335 9120
subst 8320 8322 512 8325 9121
mp 8316 8317 9122
intro 9123
mp 8313 1197 9124
intro 9125
gen 9126
mp 8307 1197 9127
intro 9128
dne 9129
mp 8304 1197 9130
intro 9131
gen 9132
mp 465 8299 9133
intro 9134
dne 9135
mp 479 8293 9136
intro 9137
intro 9138
intro 9139
gen 9140
gen 9141
gen 9142
gen 9143
gen 9144
mp 489 8286 9145
intro 9146
* 127 112
+ 9148 17
* 666 9149
+ 112 9150
= 9151 1
* 5 112
* 1 9153
* 17 112
* 1 9155
* 112 112
* 17 9157
* 1 9158
+ 17 9155
+ 5 9160
+ 9159 9161
+ 9156 9162
+ 9154 9163
+ 64 9164
* 5 9149
+ 9166 112
* 9167 561
+ 9168 17
= 1 9169
= 9169 1
+ 9159 9160
+ 9156 9172
+ 9154 9173
+ 64 9174
+ 9175 5
* 5 17
* 17 127
* 5 9178
* 112 127
* 5 9180
* 127 127
* 112 9182
* 5 9183
+ 112 9180
+ 9184 9185
+ 9181 9186
+ 9179 9187
+ 9177 9188
+ 9189 17
= 9190 1
+ 9174 5
+ 64 9192
+ 9188 17
+ 9177 9194
+ 9177 1
= 9195 9196
= 9194 1
+ 9173 5
+ 9154 9199
+ 9187 17
+ 9179 9201
+ 9179 1
= 9202 9203
= 9201 1
+ 9172 5
+ 9156 9206
+ 9186 17
+ 9181 9208
+ 9181 1
= 9209 9210
= 9208 1
+ 9160 5
+ 9159 9213
+ 9185 17
+ 9184 9215
+ 9184 1
= 9216 9217
= 9215 1
+ 5 9155
+ 17 9220
+ 112 25
+ 17 113
= 9222 9223
all 8938
spec 34 17 1197
spec 9225 5 9226
spec 9224 9155 9227
+ 9155 5
+ 17 9229
+ 9180 17
+ 112 9231
= 9232 113
+ 9180 1
+ 1 9180
= 9234 9235
spec 15 9155 1197
spec 9236 5 9237
refl 9230
law 9239
subst 9233 9229 9220 9238 9240
+ 9185 1
+ 112 9234
= 9242 9243
+ 6229 1
= 9245 8936
all 9246
spec 23 17 1197
spec 9247 9155 9248
spec 9244 5 9249
subst 9219 9230 9221 9241 9250
subst 9219 9221 9161 9228 9251
refl 9214
law 9253
subst 9218 9213 9161 9252 9254
+ 9186 1
+ 9184 9242
= 9256 9257
* 364 364
* 127 9259
* 17 9260
+ 9261 5
+ 9262 1
+ 9261 8
= 9263 9264
all 9265
spec 23 9159 1197
spec 9266 9160 9267
spec 9258 5 9268
subst 9212 9214 9162 9255 9269
refl 9207
law 9271
subst 9211 9206 9162 9270 9272
+ 9187 1
+ 9181 9256
= 9274 9275
* 17 8338
+ 9277 5
+ 9278 1
+ 9277 8
= 9279 9280
all 9281
spec 23 9156 1197
spec 9282 9172 9283
spec 9276 5 9284
subst 9205 9207 9163 9273 9285
refl 9200
law 9287
subst 9204 9199 9163 9286 9288
+ 9188 1
+ 9179 9274
= 9290 9291
* 112 364
* 17 9293
+ 9294 5
+ 9295 1
+ 9294 8
= 9296 9297
all 9298
spec 23 9154 1197
spec 9299 9173 9300
spec 9292 5 9301
subst 9198 9200 9164 9289 9302
refl 9193
law 9304
subst 9197 9192 9164 9303 9305
+ 9189 1
+ 9177 9290
= 9307 9308
+ 9229 1
+ 9155 8
= 9310 9311
all 9312
spec 23 64 1197
spec 9313 9174 9314
spec 9309 5 9315
subst 9191 9193 9165 9306 9316
= 9169 42
= 9168 1
+ 9156 17
+ 64 9320
+ 51 112
* 9321 9322
+ 9181 112
+ 9177 9324
* 9325 8659
= 9326 1
+ 64 9154
+ 9328 9173
+ 9177 9179
+ 9330 1
+ 9177 9203
= 9331 9332
spec 9313 9154 9314
spec 9333 9173 9334
* 64 9322
* 9320 9322
+ 9336 9337
* 9177 8659
* 9324 8659
+ 9339 9340
= 9341 1
+ 9328 9337
+ 9330 9340
= 9344 9331
= 9340 1
+ 9156 9159
+ 9347 9160
+ 9181 9184
+ 9349 1
+ 9181 9217
= 9350 9351
spec 9282 9159 9283
spec 9352 9160 9353
* 9156 9322
* 17 9322
+ 9355 9356
* 9181 8659
* 112 8659
+ 9358 9359
= 9360 1
+ 9347 9356
+ 9349 9359
= 9363 9350
= 9359 1
+ 8513 9155
* 112 51
+ 9367 9180
= 9368 9235
spec 53 17 1197
refl 9366
law 9371
subst 9369 8513 17 9370 9372
* 112 216
+ 9367 238
= 9374 9375
* 127 8
* 127 5
+ 9378 9024
= 9377 9379
all 9380
spec 74 17 1197
spec 9381 51 9382
spec 9376 112 9383
subst 9365 9366 9160 9373 9384
refl 9362
law 9386
subst 9364 9356 9160 9385 9387
+ 1 9359
= 9360 9389
= 9358 1
* 9156 51
* 9156 112
+ 9392 9393
* 9181 51
* 9181 127
+ 9395 9396
= 9397 1
+ 9156 9393
+ 9181 9396
= 9400 9210
= 9396 1
* 9155 112
* 1 9403
* 9180 127
* 5 9405
= 9406 59
* 9180 1
* 112 9024
= 9408 9409
* 9378 1
* 127 59
= 9411 9412
all 9413
spec 86 17 1197
spec 9414 112 9415
spec 9410 112 9416
refl 9404
law 9418
subst 9407 9403 9158 9417 9419
* 9181 1
* 5 9408
= 9421 9422
spec 85 9155 9021
spec 9423 112 9424
subst 9402 9404 9159 9420 9425
refl 9399
law 9427
subst 9401 9393 9159 9426 9428
+ 1 9396
= 9397 9430
spec 53 9156 1197
refl 9394
law 9433
subst 9431 9392 9156 9432 9434
subst 9398 9399 9347 9429 9435
* 9181 216
+ 9395 9421
= 9437 9438
* 9277 8
* 9277 5
* 9277 1
+ 9441 9442
= 9440 9443
all 9444
spec 74 9156 1197
spec 9445 51 9446
spec 9439 112 9447
subst 9391 9394 9347 9436 9448
refl 9357
law 9450
subst 9390 9355 9347 9449 9451
subst 9361 9362 9348 9388 9452
* 9324 1
+ 9421 238
= 9454 9455
* 9278 1
+ 9442 59
= 9457 9458
all 9459
spec 80 9156 1197
spec 9460 17 9461
spec 9456 9322 9462
subst 9346 9357 9348 9453 9463
subst 9346 9348 9173 9354 9464
refl 9343
law 9466
subst 9345 9337 9173 9465 9467
+ 1 9340
= 9341 9469
= 9339 1
* 64 51
* 64 112
+ 9472 9473
* 9177 51
* 9177 127
+ 9475 9476
= 9477 1
+ 64 9473
+ 9177 9476
= 9480 9196
* 9177 1
* 5 70
= 9482 9483
spec 85 5 9021
spec 9484 112 9485
refl 9479
law 9487
subst 9481 9473 9154 9486 9488
+ 1 9476
= 9477 9490
spec 53 64 1197
refl 9474
law 9493
subst 9491 9472 64 9492 9494
subst 9478 9479 9328 9489 9495
* 9177 216
+ 9475 9482
= 9497 9498
* 9155 8
* 9155 5
* 9155 1
+ 9501 9502
= 9500 9503
all 9504
spec 74 64 1197
spec 9505 51 9506
spec 9499 112 9507
subst 9471 9474 9328 9496 9508
refl 9338
law 9510
subst 9470 9336 9328 9509 9511
subst 9342 9343 9329 9468 9512
* 9325 1
+ 9482 9454
= 9514 9515
* 9229 1
+ 9502 59
= 9517 9518
all 9519
spec 80 64 1197
spec 9520 9320 9521
spec 9516 9322 9522
subst 9327 9338 9329 9513 9523
subst 9327 9329 9175 9335 9524
* 9321 283
* 9325 561
= 9527 9514
= 561 1
+ 112 51
spec 8916 51 8917
= 1 8691
= 8691 1
+ 112 0
s 9534
= 8698 193
add0 112
law 9537
refl 9535
law 9539
subst 9536 9534 112 9538 9540
addS 112 0
law 9542
subst 9533 9535 283 9541 9543
refl 9530
law 9545
subst 9532 9530 283 9544 9546
subst 9529 9530 9322 9531 9547
refl 9526
law 9549
subst 9528 283 9322 9548 9550
* 1 561
= 9168 9552
= 9167 1
+ 64 9156
+ 9555 17
+ 9177 9181
+ 9557 1
+ 9177 9210
= 9558 9559
spec 9313 9156 9314
spec 9560 17 9561
= 9167 6419
= 9166 1
* 1 9220
* 5 25
+ 9177 59
= 9566 9567
spec 73 5 8564
spec 9568 9155 9569
= 9166 59
= 9149 1
= 9149 42
= 9024 9016
spec 66 112 1197
spec 9574 17 9575
refl 445
law 9577
subst 9573 348 9155 9576 9578
subst 9572 9229 9220 9238 9579
refl 448
law 9581
subst 9571 445 9220 9580 9582
subst 9564 9565 9555 9570 9583
refl 449
law 9585
subst 9563 448 9555 9584 9586
subst 9554 9556 9321 9562 9587
refl 450
law 9589
subst 9553 449 9321 9588 9590
subst 9319 9526 9323 9551 9591
subst 9319 9323 9175 9525 9592
refl 451
law 9594
subst 9318 450 9175 9593 9595
subst 9171 9176 9165 9317 9596
subst 9170 451 9165 9597 9595
+ 9159 9220
+ 9156 9599
+ 9154 9600
+ 64 9601
+ 17 9602
+ 17 9180
+ 9184 9604
+ 9181 9605
+ 9179 9606
+ 9177 9607
+ 112 9608
= 9609 1
+ 17 9601
+ 64 9611
+ 112 9607
+ 9177 9613
= 9614 9196
= 9613 1
+ 17 9600
+ 9154 9617
+ 112 9606
+ 9179 9619
= 9620 9203
= 9619 1
+ 17 9599
+ 9156 9623
+ 112 9605
+ 9181 9625
= 9626 9210
= 9625 1
+ 9159 9221
+ 112 9604
+ 9184 9630
= 9631 9217
refl 9629
law 9633
subst 9632 9221 9161 9228 9634
+ 112 9217
+ 9184 113
= 9636 9637
spec 9225 9159 9226
spec 9638 9220 9639
subst 9628 9629 9162 9635 9640
refl 9624
law 9642
subst 9627 9623 9162 9641 9643
+ 112 9210
+ 9181 113
= 9645 9646
spec 9225 9156 9226
spec 9647 9599 9648
subst 9622 9624 9163 9644 9649
refl 9618
law 9651
subst 9621 9617 9163 9650 9652
+ 112 9203
+ 9179 113
= 9654 9655
spec 9225 9154 9226
spec 9656 9600 9657
subst 9616 9618 9164 9653 9658
refl 9612
law 9660
subst 9615 9611 9164 9659 9661
+ 112 9196
+ 9177 113
= 9663 9664
spec 9225 64 9226
spec 9665 9601 9666
subst 9610 9612 9165 9662 9667
= 9151 113
= 9150 1
* 1 112
+ 1 9671
+ 51 9672
* 9673 9220
* 5 127
+ 5 9675
+ 51 9676
* 9677 9604
= 9678 1
+ 9154 9347
+ 64 9680
+ 9220 9681
+ 9179 9349
+ 9177 9683
+ 9604 9684
= 9685 1
+ 9159 9155
+ 9156 9687
+ 9154 9688
+ 64 9689
+ 5 9690
+ 9184 9180
+ 9181 9692
+ 9179 9693
+ 9177 9694
+ 17 9695
= 9696 1
+ 5 9689
+ 64 9698
+ 17 9694
+ 9177 9700
= 9701 9196
= 9700 1
+ 5 9688
+ 9154 9704
+ 17 9693
+ 9179 9706
= 9707 9203
= 9706 1
+ 5 9687
+ 9156 9710
+ 17 9692
+ 9181 9712
= 9713 9210
+ 17 9217
+ 9184 25
= 9715 9716
spec 8769 9159 8770
spec 9717 9155 9718
refl 9711
law 9720
subst 9714 9710 9599 9719 9721
+ 17 9210
+ 9181 25
= 9723 9724
spec 8769 9156 8770
spec 9725 9687 9726
subst 9709 9711 9600 9722 9727
refl 9705
law 9729
subst 9708 9704 9600 9728 9730
+ 17 9203
+ 9179 25
= 9732 9733
spec 8769 9154 8770
spec 9734 9688 9735
subst 9703 9705 9601 9731 9736
refl 9699
law 9738
subst 9702 9698 9601 9737 9739
+ 17 9196
+ 9177 25
= 9741 9742
spec 8769 64 8770
spec 9743 9689 9744
subst 9697 9699 9602 9740 9745
+ 9155 9681
+ 5 9747
+ 9180 9684
+ 17 9749
= 9750 25
= 9749 1
+ 9155 9680
+ 64 9753
+ 9180 9683
+ 9177 9755
= 9756 9196
= 9755 1
+ 9155 9347
+ 9154 9759
+ 9180 9349
+ 9179 9761
= 9762 9203
= 9761 1
+ 9155 9159
+ 9156 9765
+ 9180 9184
+ 9181 9767
= 9768 9210
spec 9236 9159 9237
refl 9766
law 9771
subst 9769 9765 9687 9770 9772
+ 9180 9210
+ 9181 9234
= 9774 9775
+ 8338 8
+ 8338 1
+ 5 9778
= 9777 9779
all 9780
spec 34 9155 1197
spec 9781 9156 9782
spec 9776 9159 9783
subst 9764 9766 9688 9773 9784
refl 9760
law 9786
subst 9763 9759 9688 9785 9787
+ 9180 9203
+ 9179 9234
= 9789 9790
spec 9781 9154 9782
spec 9791 9347 9792
subst 9758 9760 9689 9788 9793
refl 9754
law 9795
subst 9757 9753 9689 9794 9796
+ 9180 9196
+ 9177 9234
= 9798 9799
spec 9781 64 9782
spec 9800 9680 9801
subst 9752 9754 9690 9797 9802
refl 9748
law 9804
subst 9751 9747 9690 9803 9805
+ 9604 1
+ 17 9234
= 9807 9808
spec 8416 9155 8417
spec 9809 9681 9810
subst 9686 9748 9691 9806 9811
subst 9686 9691 9602 9746 9812
* 51 9220
* 9672 9220
+ 9814 9815
* 51 9604
* 9676 9604
+ 9817 9818
= 9819 1
+ 9220 9815
+ 9604 9818
= 9822 9807
= 9818 1
+ 9154 9159
+ 9555 9825
+ 9179 9184
+ 9557 9827
= 9828 1
+ 9156 9825
+ 64 9830
+ 9181 9827
+ 9177 9832
= 9833 9196
+ 9181 9203
+ 9179 9210
= 9835 9836
+ 9277 1
+ 5 9838
= 9280 9839
all 9840
spec 34 9156 1197
spec 9841 9154 9842
spec 9837 9159 9843
refl 9831
law 9845
subst 9834 9830 9680 9844 9846
spec 9560 9825 9561
subst 9829 9831 9681 9847 9848
* 9671 9220
+ 9565 9850
* 5 9604
* 9675 9604
+ 9852 9853
= 9854 1
+ 9555 9850
+ 9557 9853
= 9857 9558
= 9853 1
* 9671 5
* 9671 9155
+ 9860 9861
* 9675 17
* 9675 9180
+ 9863 9864
= 9865 1
+ 9154 9861
+ 9179 9864
= 9868 9203
= 9864 1
* 112 9155
* 1 9871
* 127 9180
* 5 9873
= 9874 59
= 9873 1
* 348 112
* 9148 127
= 9878 9016
refl 9877
law 9880
subst 9879 348 9155 9576 9881
= 1 9878
* 9148 1
* 127 238
= 9884 9885
all 9038
spec 86 112 1197
spec 9887 17 9888
spec 9886 112 9889
subst 9883 9877 9871 9890 9881
subst 9876 9877 9403 9882 9891
subst 9876 9403 9158 9417 9892
refl 9872
law 9894
subst 9875 9871 9158 9893 9895
* 9675 1
* 5 9024
= 9897 9898
spec 85 112 9021
spec 9899 9155 9900
subst 9870 9872 9159 9896 9901
refl 9867
law 9903
subst 9869 9861 9159 9902 9904
+ 1 9864
= 9865 9906
= 9863 1
* 1 148
* 5 146
= 9910 59
spec 9574 5 9575
refl 9909
law 9913
subst 9911 148 9153 9912 9914
spec 9899 5 9900
subst 9908 9909 9154 9915 9916
refl 9862
law 9918
subst 9907 9860 9154 9917 9919
subst 9866 9867 9825 9905 9920
* 9675 25
+ 9863 9897
= 9922 9923
* 17 364
* 9925 8
* 9925 5
* 9925 1
+ 9927 9928
= 9926 9929
all 9930
spec 74 9671 1197
spec 9931 5 9932
spec 9924 9155 9933
subst 9859 9862 9825 9921 9934
refl 9856
law 9936
subst 9858 9850 9825 9935 9937
+ 1 9853
= 9854 9939
refl 9851
law 9941
subst 9940 9565 9555 9570 9942
subst 9855 9856 9826 9938 9943
* 9676 1
+ 59 9897
= 9945 9946
spec 79 9671 8590
spec 9947 9220 9948
subst 9824 9851 9826 9944 9949
subst 9824 9826 9681 9849 9950
refl 9821
law 9952
subst 9823 9815 9681 9951 9953
+ 1 9818
= 9819 9955
= 9817 1
* 51 9155
+ 8986 9958
* 51 9180
+ 3490 9960
= 9961 1
+ 5 9958
+ 17 9960
= 9964 25
spec 56 9155 1197
refl 9963
law 9967
subst 9965 9958 9155 9966 9968
+ 1 9960
= 9961 9970
spec 56 5 1197
refl 9959
law 9973
subst 9971 8986 5 9972 9974
subst 9962 9963 9220 9969 9975
* 51 25
+ 3490 55
= 9977 9978
* 51 8
+ 8986 55
= 9980 9981
all 9982
spec 74 51 1197
spec 9983 5 9984
spec 9979 9155 9985
subst 9957 9959 9220 9976 9986
refl 9816
law 9988
subst 9956 9814 9220 9987 9989
subst 9820 9821 9682 9954 9990
* 9677 1
+ 55 9945
= 9992 9993
spec 8682 9672 8683
spec 9994 9220 9995
subst 9679 9816 9682 9991 9996
subst 9679 9682 9602 9813 9997
* 9673 445
* 9677 9149
= 10000 9992
refl 9999
law 10002
subst 10001 445 9220 9580 10003
* 1 9149
= 9150 10005
= 666 1
+ 9672 51
+ 9676 51
= 10009 1
+ 51 9671
+ 1 10011
+ 5 216
+ 51 8
= 10013 10014
spec 34 1 1197
spec 33 51 10016
spec 10015 9671 10017
+ 9671 51
+ 1 10019
+ 9675 51
+ 5 10021
= 10022 8
+ 9675 1
+ 1 9675
= 10024 10025
spec 15 9671 1197
spec 10026 51 10027
refl 10020
law 10029
subst 10023 10019 10011 10028 10030
+ 9676 1
+ 5 10024
= 10032 10033
spec 22 9671 8459
spec 10034 51 10035
subst 10010 10020 10012 10031 10036
subst 10010 10012 9673 10018 10037
s 9672
= 1 10009
+ 9672 0
s 10041
+ 9676 0
s 10043
= 10044 193
add0 9672
law 10046
refl 10042
law 10048
subst 10045 10041 9672 10047 10049
addS 9672 0
law 10051
subst 10010 10042 10039 10050 10052
refl 10008
law 10054
subst 10040 10008 10039 10053 10055
= 666 193
= 568 1
* 9322 1
* 8659 5
= 10060 1
+ 55 238
+ 8986 9378
= 10063 1
+ 1 238
+ 5 9378
= 10066 8
spec 9574 1 9575
refl 10065
law 10069
subst 10067 238 9671 10068 10070
+ 1 9378
= 10063 10072
refl 10062
law 10074
subst 10073 55 1 9083 10075
subst 10064 10065 9672 10071 10076
* 8659 1
+ 55 9024
= 10078 10079
spec 8682 112 8683
spec 10080 1 10081
subst 10061 10062 9672 10077 10082
= 568 64
refl 288
law 10085
subst 10084 283 9322 9548 10086
subst 10058 10059 9672 10083 10087
refl 444
law 10089
subst 10057 288 9672 10088 10090
subst 10007 10039 10008 10056 10091
subst 10007 10008 9673 10038 10092
refl 446
law 10094
subst 10006 444 9673 10093 10095
subst 9670 9999 9674 10004 10096
subst 9670 9674 9602 9998 10097
refl 447
law 10099
subst 9669 446 9602 10098 10100
subst 9152 9603 9165 9668 10101
subst 9152 9165 451 9598 10102
gen 10103
gen 10104
gen 10105
gen 10106
mp 456 9147 10107
intro 10108
imp 423 7870
all 10110
imp 10111 89
all 10112
imp 10113 89
imp 204 10114
all 10115
spec 10115 1 1197
spec 92 1 1197
mp 92 10117 10118
intro 10119
imp 287 7870
all 10121
imp 10122 89
all 10123
imp 10124 89
imp 379 10125
imp 10115 10126
all 10127
imp 1796 434
all 10129
imp 10130 89
all 10131
imp 10132 89
imp 97 10133
ind 10115
* 1159 1
* 303 0
s 10137
= 10136 10138
imp 10139 89
all 10140
imp 10141 89
imp 1796 10142
all 10143
spec 10131 0 1197
mp 1796 3522 1197
mp 97 10146 3573
mp 180 3518 10147
intro 10148
dne 10149
intro 10150
gen 10151
mp 10144 10145 10152
intro 10153
intro 10154
mp 10134 10135 10155
spec 7091 5 7092
mp 102 10157 7094
mp 379 10158 1197
mp 204 1197 10159
* 6676 17
s 10161
= 7878 10162
imp 10163 89
all 10164
imp 10165 89
imp 920 10166
all 10167
imp 10168 89
all 10169
imp 10170 89
* 384 5
= 10172 8087
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
all 10177
= 113 112
imp 10179 89
all 10180
imp 10181 89
* 514 5
= 10183 8098
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 879 10190
imp 8026 10191
imp 6674 10192
imp 3526 10193
imp 6306 6724
imp 229 10195
all 10196
* 685 5
s 8123
= 10198 10199
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 379 10206
imp 6798 10207
imp 10197 10208
imp 6720 10209
all 10210
= 216 519
imp 10212 89
all 10213
imp 10214 89
= 59 690
imp 10216 89
all 10217
imp 10218 89
imp 363 10219
imp 229 10220
all 10221
* 718 5
* 3869 1
s 10224
= 10223 10225
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 379 10232
imp 375 10233
imp 10222 10234
imp 10215 10235
all 10236
all 10237
spec 400 112 1197
spec 10238 17 10239
spec 10211 17 10240
spec 10194 5 10241
mp 359 10242 1197
mp 371 10243 1197
spec 92 17 1197
mp 10182 10244 10245
mp 740 10246 1197
* 8228 17
s 10248
= 8254 10249
imp 10250 89
all 10251
imp 10252 89
imp 4548 10253
all 10254
imp 10255 89
all 10256
imp 10257 89
* 1229 1
* 6937 17
s 10260
= 10259 10261
imp 10262 89
all 10263
imp 10264 89
imp 1044 10265
all 10266
imp 10267 89
all 10268
imp 10269 89
* 127 10249
+ 10271 17
* 8228 10272
s 10273
= 8254 10274
imp 10275 89
all 10276
imp 10277 89
imp 4548 10278
all 10279
* 17 8087
+ 10281 1
spec 10268 10282 1197
* 718 1
= 10284 5
imp 10285 89
all 10286
imp 10287 89
s 8330
* 7927 10289
* 112 10289
+ 10291 5
* 6676 10292
s 10293
= 1 10274
* 8228 1
s 10296
* 127 10297
+ 10298 1
* 8228 10299
s 10300
* 8230 10297
= 10301 10302
* 6937 1
s 10304
* 5 10305
+ 10306 1
* 6937 10307
s 10308
* 6937 5
s 10310
* 10311 10305
= 10309 10312
all 10313
spec 411 6676 1197
spec 10314 112 10315
spec 10303 5 10316
refl 10294
law 10318
subst 10295 10294 10290 10317 10319
* 8230 10249
= 8254 10321
imp 10322 89
all 10323
imp 10324 89
* 6937 364
s 10326
= 10284 10327
imp 10328 89
all 10329
imp 10330 89
* 10327 5
= 10284 10332
imp 10333 89
all 10334
imp 10335 89
imp 10331 10336
= 8180 17
imp 10338 89
all 10339
imp 10340 89
= 8180 69
imp 10342 89
all 10343
imp 10344 89
imp 10341 10345
all 10346
* 193 512
s 10348
spec 249 10349 1197
spec 10347 7927 10350
spec 10337 10289 10351
= 10259 10327
imp 10353 89
all 10354
imp 10355 89
imp 1068 10356
spec 10357 1 1197
spec 209 127 7819
mp 4548 4550 1197
mp 4444 10359 10360
mp 973 10361 1197
mp 1157 10358 10362
mp 8258 10352 10363
mp 10325 1197 10364
intro 10365
* 6937 112
s 10367
* 10327 10368
= 10259 10369
imp 10370 89
all 10371
imp 10372 89
subst 842 1 127 1197 2999
* 925 690
s 10375
* 10376 1
= 10377 5
imp 10378 89
all 10379
imp 10380 89
* 10289 7927
= 1 10321
* 8230 1
* 1 8230
= 10384 10385
spec 66 7927 1197
spec 10386 10289 10387
refl 10290
law 10389
subst 10383 10290 10382 10388 10390
* 6011 1
= 10392 10249
imp 10393 89
all 10394
imp 10395 89
= 10377 10368
imp 10397 89
all 10398
imp 10399 89
* 10368 5
= 10377 10401
imp 10402 89
all 10403
imp 10404 89
imp 10400 10405
* 1934 723
s 10407
* 10408 1
= 10409 17
imp 10410 89
all 10411
imp 10412 89
= 10409 69
imp 10414 89
all 10415
imp 10416 89
imp 10413 10417
all 10418
spec 249 5982 1197
spec 10419 10289 10420
spec 10406 7927 10421
* 5982 17
= 10423 10289
spec 10394 17 1197
mp 10424 10425 1197
intro 10426
mp 10396 10422 10427
subst 10381 10382 10290 10391 10428
subst 10373 127 1 10374 10429
mp 10325 1197 10430
intro 10431
mp 973 10366 10432
intro 10433
dne 10434
subst 10288 10290 10294 10320 10435
intro 10436
gen 10437
mp 10280 10283 10438
intro 10439
mp 10270 1197 10440
intro 10441
gen 10442
mp 10175 1197 10443
intro 10444
dne 10445
mp 10258 1197 10446
intro 10447
gen 10448
mp 10178 10247 10449
intro 10450
dne 10451
mp 10171 1197 10452
intro 10453
gen 10454
mp 10113 10160 10455
intro 10456
dne 10457
intro 10458
intro 10459
gen 10460
mp 10128 10156 10461
mp 10116 10120 10462
intro 10463
intro 10464
gen 10465
gen 10466
mp 443 10109 10467
intro 10468
s 148
* 17 10470
+ 10471 5
* 112 10472
s 10473
= 10474 1
* 17 17
* 5 10476
* 1 10477
* 1 17
+ 10479 9177
+ 10478 10480
+ 51 10481
s 348
* 10483 10470
= 1 10484
= 10484 1
+ 51 9177
+ 51 10479
* 10487 10488
+ 51 9155
+ 51 9153
* 10490 10491
= 10492 1
+ 10478 9177
+ 10488 10494
* 5 9158
+ 10496 9155
+ 10491 10497
= 10498 1
+ 10479 10494
+ 51 10500
+ 9153 10497
+ 51 10502
= 10503 216
+ 10496 1
+ 9153 10505
+ 9153 1
+ 10496 10507
= 10506 10508
+ 9178 8
+ 9178 1
+ 5 10511
= 10510 10512
all 10513
spec 34 10479 1197
spec 10514 10478 10515
spec 10509 9177 10516
refl 10501
law 10518
subst 10504 10500 10481 10517 10519
+ 10491 1
+ 51 10507
= 10521 10522
+ 8678 1
= 10524 10014
all 10525
spec 23 51 1197
spec 10526 10479 10527
spec 10523 10494 10528
subst 10499 10501 10482 10520 10529
* 51 10488
* 9177 10488
+ 10531 10532
* 51 10491
* 9155 10491
+ 10534 10535
= 10536 1
+ 10488 10532
+ 10491 10535
= 10539 10521
= 10535 1
+ 9177 10478
+ 9155 1
+ 1 9155
= 10543 10544
spec 15 9177 1197
spec 10545 10478 10546
* 9177 10479
+ 9475 10548
* 9155 51
* 9155 9153
+ 10550 10551
= 10552 1
+ 9177 10548
+ 9155 10551
= 10555 10543
= 10551 1
* 1 10476
* 5 10558
* 5 9157
* 17 10560
= 10561 1
* 64 10476
spec 9484 10476 9485
* 59 10476
* 69 9157
* 1 9157
= 10566 10567
= 70 10479
spec 66 5 1197
spec 10569 1 10570
refl 10565
law 10572
subst 10568 59 64 10571 10573
= 1 10566
* 148 1
* 112 59
= 10576 10577
all 10578
spec 86 5 1197
spec 10579 1 10580
spec 84 10476 10581
subst 10575 10565 10559 10582 10573
subst 10562 10565 10563 10574 10583
subst 10562 10563 10478 10564 10584
* 17 10479
* 5 10586
* 112 9153
* 17 10588
= 10589 70
= 10588 1
* 10479 17
* 9153 1
* 5 238
= 10593 10594
spec 85 17 9021
spec 10595 17 10596
* 70 17
* 148 112
= 10599 9671
= 238 9671
spec 66 17 1197
spec 10601 1 10602
refl 10598
law 10604
subst 10600 70 10479 10603 10605
= 1 10599
spec 9414 1 9415
spec 10578 17 10608
subst 10607 10598 10586 10609 10605
subst 10591 10598 10592 10606 10610
subst 10591 10592 10558 10597 10611
refl 10587
law 10613
subst 10590 10586 10558 10612 10614
* 17 238
= 9502 10616
spec 10579 17 10580
spec 10617 10479 10618
subst 10557 10587 10559 10615 10619
subst 10557 10559 10478 10585 10620
refl 10554
law 10622
subst 10556 10548 10478 10621 10623
+ 1 10551
= 10552 10625
spec 53 9177 1197
refl 10549
law 10628
subst 10626 9475 9177 10627 10629
subst 10553 10554 10542 10624 10630
* 9155 216
+ 10550 9502
= 10632 10633
* 9180 8
* 9180 5
+ 10636 9408
= 10635 10637
all 10638
spec 74 9177 1197
spec 10639 51 10640
spec 10634 10479 10641
subst 10541 10549 10542 10631 10642
subst 10541 10542 10494 10547 10643
refl 10538
law 10645
subst 10540 10532 10494 10644 10646
+ 1 10535
= 10536 10648
= 10534 1
* 51 51
* 51 10479
+ 10651 10652
* 51 9153
+ 10651 10654
= 10655 1
+ 51 10652
+ 51 10654
= 10658 216
spec 56 10479 1197
refl 10657
law 10661
subst 10659 10652 10479 10660 10662
+ 1 10654
= 10655 10664
spec 56 51 1197
refl 10653
law 10667
subst 10665 10651 51 10666 10668
subst 10656 10657 10488 10663 10669
* 51 216
+ 10651 55
= 10671 10672
spec 9983 51 9984
spec 10673 10479 10674
subst 10650 10653 10488 10670 10675
refl 10533
law 10677
subst 10649 10531 10488 10676 10678
subst 10537 10538 10495 10647 10679
* 10490 1
+ 55 9502
= 10681 10682
spec 8682 9177 8683
spec 10683 10488 10684
subst 10493 10533 10495 10680 10685
subst 10493 10495 10482 10530 10686
* 10487 402
* 10490 10470
= 10689 10681
= 10470 1
+ 10479 51
+ 1 9153
= 10507 10693
spec 15 10479 1197
spec 10694 51 10695
s 10479
+ 9153 51
= 1 10698
= 10698 1
+ 10479 0
s 10701
+ 9153 0
s 10703
= 10704 193
add0 10479
law 10706
refl 10702
law 10708
subst 10705 10701 10479 10707 10709
addS 10479 0
law 10711
subst 10700 10702 10697 10710 10712
refl 10692
law 10714
subst 10699 10692 10697 10713 10715
= 10470 193
refl 402
law 10718
subst 10717 70 10479 10603 10719
subst 10691 10697 10692 10716 10720
subst 10691 10692 10488 10696 10721
refl 10688
law 10723
subst 10690 402 10488 10722 10724
* 1 10470
= 10484 10726
= 10483 1
+ 9177 51
spec 10545 51 10546
s 9177
+ 9155 51
= 1 10732
= 10732 1
+ 9177 0
s 10735
+ 9155 0
s 10737
= 10738 193
add0 9177
law 10740
refl 10736
law 10742
subst 10739 10735 9177 10741 10743
addS 9177 0
law 10745
subst 10734 10736 10731 10744 10746
refl 10729
law 10748
subst 10733 10729 10731 10747 10749
= 10483 193
spec 10601 5 10602
refl 407
law 10753
subst 10751 69 9177 10752 10754
subst 10728 10731 10729 10750 10755
subst 10728 10729 10487 10730 10756
refl 408
law 10758
subst 10727 407 10487 10757 10759
subst 10486 10688 10489 10725 10760
subst 10486 10489 10482 10687 10761
subst 10485 408 10482 10762 10759
+ 10481 51
+ 9153 9155
+ 10496 10765
+ 10766 51
= 10767 1
+ 51 10480
+ 10478 10769
+ 10496 216
+ 51 10505
= 10771 10772
* 17 9183
+ 10774 8
+ 10774 1
+ 5 10776
= 10775 10777
all 10778
spec 34 10478 1197
spec 10779 51 10780
spec 10773 10480 10781
+ 10480 51
+ 10478 10783
+ 10765 51
+ 10496 10785
= 10786 10505
= 10785 1
+ 10479 10487
+ 9153 216
= 10790 10522
spec 10514 51 10515
spec 10791 9177 10792
+ 10479 10729
+ 9153 10732
= 10795 10507
refl 10794
law 10797
subst 10796 10729 10487 10730 10798
+ 10765 1
+ 9153 10543
= 10800 10801
+ 9178 5
+ 10803 1
= 10804 10510
all 10805
spec 23 10479 1197
spec 10806 9177 10807
spec 10802 51 10808
subst 10788 10794 10789 10799 10809
subst 10788 10789 10769 10793 10810
refl 10784
law 10812
subst 10787 10783 10769 10811 10813
+ 10766 1
+ 10496 10800
= 10815 10816
+ 10774 5
+ 10818 1
= 10819 10775
all 10820
spec 23 10478 1197
spec 10821 10480 10822
spec 10817 51 10823
subst 10768 10784 10770 10814 10824
subst 10768 10770 10482 10782 10825
s 10481
= 1 10767
+ 10481 0
s 10829
+ 10766 0
s 10831
= 10832 193
add0 10481
law 10834
refl 10830
law 10836
subst 10833 10829 10481 10835 10837
addS 10481 0
law 10839
subst 10768 10830 10827 10838 10840
refl 10764
law 10842
subst 10828 10764 10827 10841 10843
= 10474 193
= 10473 1
* 1 9177
+ 10847 5
+ 1 10848
* 17 10849
* 5 9155
+ 10851 17
+ 5 10852
* 112 10853
= 10854 1
* 17 10848
+ 70 10856
* 112 10852
+ 148 10858
= 10859 1
+ 10479 10856
+ 9153 10858
= 10862 10507
= 10858 1
* 17 10847
+ 10865 69
* 112 10851
+ 10867 348
= 10868 1
+ 10478 69
+ 10496 348
= 10871 10505
refl 10870
law 10873
subst 10872 69 9177 10752 10874
+ 1 348
= 10868 10876
= 10867 1
* 17 9177
* 1 10879
* 5 9871
= 10881 59
= 9871 1
* 9177 17
spec 10617 17 10618
* 69 17
= 9877 9671
refl 10886
law 10888
subst 10887 69 9177 10752 10889
= 1 9877
* 348 1
* 112 70
= 10892 10893
spec 9414 5 9415
spec 10894 17 10895
subst 10891 10886 10879 10896 10889
subst 10883 10886 10884 10890 10897
subst 10883 10884 10477 10885 10898
refl 10880
law 10900
subst 10882 10879 10477 10899 10901
* 10479 9177
spec 10595 9177 10596
* 70 9177
* 148 9155
= 10906 9156
refl 10905
law 10908
subst 10907 70 10479 10603 10909
= 1 10906
spec 10578 9177 10608
subst 10911 10905 10865 10912 10909
subst 10878 10905 10903 10910 10913
subst 10878 10903 10880 10904 10914
subst 10878 10880 10478 10902 10915
refl 10866
law 10917
subst 10877 10865 10478 10916 10918
subst 10869 10870 10494 10875 10919
+ 10851 1
* 112 10921
+ 10867 238
= 10922 10923
spec 9381 10847 9382
spec 10924 5 10925
subst 10864 10866 10494 10920 10926
refl 10861
law 10928
subst 10863 10856 10494 10927 10929
+ 1 10858
= 10859 10931
refl 10857
law 10933
subst 10932 70 10479 10603 10934
subst 10860 10861 10500 10930 10935
spec 9381 1 9382
spec 8526 10848 10937
subst 10855 10857 10500 10936 10938
subst 10855 10500 10481 10517 10939
= 10473 238
= 10472 1
+ 10848 1
+ 10852 5
= 10944 1
+ 10847 13
+ 10851 8
+ 5 10921
= 10947 10948
* 17 9180
+ 10950 8
+ 10950 1
+ 5 10952
= 10951 10953
all 10954
spec 34 10847 1197
spec 10955 1 10956
spec 10949 5 10957
+ 10847 8
+ 10851 18
= 10960 10921
refl 10959
law 10962
subst 10961 8 13 8727 10963
+ 10852 1
+ 10851 25
= 10965 10966
+ 10950 5
+ 10968 1
= 10969 10951
all 10970
spec 23 10847 1197
spec 10971 5 10972
spec 10967 1 10973
subst 10945 10959 10946 10964 10974
subst 10945 10946 10849 10958 10975
= 10472 13
= 10471 1
* 5 10488
* 17 10491
= 10980 1
+ 5 10847
spec 7845 10847 7846
* 5 10479
+ 8510 10984
* 17 9153
+ 8513 10986
= 10987 1
+ 5 10984
+ 17 10986
= 10990 25
= 10986 1
* 64 17
spec 9484 17 9485
* 59 17
* 69 112
= 10996 9671
refl 10995
law 10998
subst 10997 59 64 10571 10999
= 1 10996
spec 84 17 10581
subst 11001 10995 10984 11002 10999
subst 10992 10995 10993 11000 11003
subst 10992 10993 10847 10994 11004
refl 10989
law 11006
subst 10991 10984 10847 11005 11007
+ 1 10986
= 10987 11009
refl 10985
law 11011
subst 11010 8510 5 8536 11012
subst 10988 10989 10982 11008 11013
spec 8543 10479 8544
subst 10981 10985 10982 11014 11015
subst 10981 10982 10848 10983 11016
= 10471 70
refl 403
law 11019
subst 11018 402 10488 10722 11020
subst 10978 10979 10848 11017 11021
refl 404
law 11023
subst 10977 403 10848 11022 11024
subst 10942 10943 10849 10976 11025
refl 405
law 11027
subst 10941 404 10849 11026 11028
subst 10846 10850 10481 10940 11029
refl 406
law 11031
subst 10845 405 10481 11030 11032
subst 10475 10827 10764 10844 11033
subst 10475 10764 10482 10826 11034
subst 10475 10482 408 10763 11035
gen 11036
gen 11037
gen 11038
mp 412 10469 11039
intro 11040
* 957 5
* 5982 1
s 11043
= 11042 11044
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
= 58 364
imp 11052 89
all 11053
spec 6673 193 1197
spec 220 1 1197
mp 220 11055 11056
imp 635 186
imp 3787 11058
spec 1914 17 1915
spec 11059 112 11060
+ 193 5
= 11062 17
spec 421 5 1197
+ 6 17
= 11065 1
+ 51 13
+ 168 5
= 1 11068
= 11068 1
+ 51 17
+ 11071 5
= 11072 1
+ 51 18
= 11074 216
refl 10014
law 11076
subst 11075 8 13 8727 11077
+ 11071 1
+ 51 25
= 11079 11080
spec 10526 5 10527
spec 11081 1 11082
subst 11073 10014 11067 11078 11083
= 11068 13
= 168 1
+ 5 51
spec 7845 51 7846
+ 17 51
= 1 11089
= 11089 1
+ 5 0
s 11092
+ 17 0
s 11094
= 11095 193
add0 5
law 11097
refl 11093
law 11099
subst 11096 11092 5 11098 11100
addS 5 0
law 11102
subst 11091 11093 6 11101 11103
refl 11087
law 11105
subst 11090 11087 6 11104 11106
subst 11086 11087 8678 11088 11107
refl 7
law 11109
subst 11085 6 8678 11108 11110
subst 11070 10524 11067 11084 11111
subst 11069 7 11067 11112 11110
+ 216 5
spec 10526 1 10527
spec 10525 5 11115
= 11065 42
= 6 1
+ 1 51
spec 15 1 1197
spec 14 51 11120
= 1 11087
= 11087 1
+ 1 0
s 11124
= 11093 193
add0 1
law 11127
refl 11125
law 11129
subst 11126 11124 1 11128 11130
addS 1 0
law 11132
subst 11123 11125 193 11131 11133
refl 11119
law 11135
subst 11122 11119 193 11134 11136
subst 11118 11119 216 11121 11137
refl 11062
law 11139
subst 11117 193 216 11138 11140
subst 11066 11114 11067 11116 11141
subst 11066 11067 7 11113 11142
subst 11066 7 17 1197 11143
mp 11063 11064 11144
intro 11145
mp 423 11061 11146
mp 862 11147 1197
mp 879 11057 11148
* 6820 5
s 10392
= 11150 11151
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
* 957 1
* 956 956
* 956 11160
s 11161
= 11159 11162
imp 11163 89
all 11164
= 216 956
imp 11166 89
all 11167
imp 11168 89
spec 346 380 1197
= 216 568
imp 11171 89
all 11172
imp 11173 89
imp 229 11174
imp 8034 11175
spec 236 168 1197
spec 11176 364 11177
mp 8030 11178 8065
mp 6720 11179 1197
mp 11169 11170 11180
* 5727 5
s 10377
= 11182 11183
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
* 561 6819
* 3827 11191
+ 11192 5
* 6820 11193
= 11194 11151
imp 11195 89
all 11196
imp 11197 89
* 283 5
* 283 956
* 11199 11200
+ 11201 1
spec 11188 11202 1197
* 957 11202
* 5982 11201
s 11205
= 11204 11206
spec 11196 11201 1197
= 11194 1
* 957 11201
+ 11210 11159
* 6820 11192
+ 11212 11150
= 11213 1
+ 11210 11162
* 6819 6819
* 6819 11216
s 11217
+ 11212 11218
= 11219 1
* 513 11201
s 11221
+ 11210 11222
* 758 11192
s 11224
+ 11212 11225
= 11226 1
+ 957 513
* 11228 11201
s 11229
+ 6820 758
* 11231 11192
s 11232
* 1 11192
s 11234
= 11233 11235
= 1 6011
= 6011 1
+ 283 168
* 11239 512
s 11240
+ 561 283
* 11242 519
s 11243
= 11244 1
+ 956 513
s 11246
= 1 11231
+ 6820 1
+ 6819 1
s 11250
= 11249 11251
spec 11 956 1197
spec 11252 513 11253
refl 11228
law 11255
subst 11248 11228 11247 11254 11256
= 11244 193
* 11242 1
+ 571 288
= 11259 11260
+ 563 5
* 11262 1
+ 7307 59
= 11263 11264
all 11265
spec 80 283 1197
spec 11266 168 11267
spec 11261 512 11268
refl 11241
law 11270
subst 11258 11240 11246 11269 11271
subst 11245 11247 11228 11257 11272
* 1 519
s 11274
= 6011 11275
+ 283 17
s 11277
= 1 11242
addS 283 17
law 11280
refl 11239
law 11282
subst 11279 11239 11278 11281 11283
= 563 193
+ 561 112
= 1 11286
refl 11277
law 11288
subst 11287 11277 127 1197 11289
refl 561
law 11291
subst 11285 127 11277 11290 11292
subst 8690 11278 11239 11284 11293
refl 5982
law 11295
subst 11276 561 11239 11294 11296
subst 11238 11241 11228 11273 11297
subst 11237 5982 11228 11298 11296
refl 11230
law 11300
subst 11236 11228 5982 11299 11301
+ 11210 11221
s 11303
+ 11212 11224
s 11305
= 11306 193
= 1 11232
* 11231 1
* 6820 1
* 758 1
+ 11310 11311
= 11309 11312
+ 5727 5
* 11314 1
* 5727 1
+ 11316 59
= 11315 11317
all 11318
spec 80 957 1197
spec 11319 513 11320
spec 11313 11201 11321
refl 11229
law 11323
subst 11308 11229 11303 11322 11324
refl 11304
law 11326
subst 11307 11303 11229 11325 11327
addS 11210 11221
law 11329
subst 11227 11304 11230 11328 11330
subst 11227 11230 11206 11302 11331
+ 11212 193
= 11219 11333
= 1 11224
= 11224 1
* 168 11199
* 512 11200
* 11337 11338
* 519 11191
* 1 11340
= 11341 11217
* 283 3827
= 1 11343
= 11343 1
* 168 5
* 283 11346
* 283 17
* 561 11348
= 11349 571
refl 11347
law 11351
subst 11350 11346 512 1197 11352
+ 10851 9153
+ 9177 11354
+ 5 11355
= 1 11349
= 11349 1
+ 5 9177
* 9322 11359
* 8659 9160
= 11361 1
+ 11359 11354
+ 9160 1
+ 17 10543
= 11364 11365
spec 8416 9177 8417
spec 11366 11354 11367
* 51 11359
* 112 11359
+ 11369 11370
* 51 9160
* 127 9160
+ 11372 11373
= 11374 1
+ 11359 11370
+ 9160 11373
= 11377 11364
= 11373 1
+ 9153 10851
+ 1 9178
= 10511 11381
spec 15 9153 1197
spec 11382 10851 11383
* 112 9177
+ 148 11385
* 127 9155
+ 146 11387
= 11388 1
+ 9153 11385
+ 9178 11387
= 11391 10511
= 11387 1
* 5 348
* 17 9148
= 11395 70
refl 11394
law 11397
subst 11396 348 9155 9576 11398
* 9153 17
* 9178 1
* 17 9024
= 11401 11402
spec 10579 112 10580
spec 11403 17 11404
* 148 17
* 146 112
= 11407 9671
refl 11406
law 11409
subst 11408 148 9153 9912 11410
= 1 11407
* 146 1
* 127 70
= 11413 11414
spec 9887 5 9888
spec 11415 17 11416
subst 11412 11406 11385 11417 11410
subst 11393 11406 11400 11411 11418
subst 11393 11400 11394 11405 11419
subst 11393 11394 10851 11399 11420
refl 11390
law 11422
subst 11392 11385 10851 11421 11423
+ 1 11387
= 11388 11425
refl 11386
law 11427
subst 11426 148 9153 9912 11428
subst 11389 11390 11380 11424 11429
* 127 25
+ 146 9024
= 11431 11432
* 364 8
+ 9026 8675
= 11434 11435
all 11436
spec 74 112 1197
spec 11437 5 11438
spec 11433 9177 11439
subst 11379 11386 11380 11430 11440
subst 11379 11380 11354 11384 11441
refl 11376
law 11443
subst 11378 11370 11354 11442 11444
+ 1 11373
= 11374 11446
= 11372 1
* 51 9177
+ 8986 11449
+ 3490 9958
= 11451 1
+ 5 11449
+ 17 9958
= 11454 25
spec 56 9177 1197
refl 11453
law 11457
subst 11455 11449 9177 11456 11458
+ 1 9958
= 11451 11460
refl 11450
law 11462
subst 11461 8986 5 9972 11463
subst 11452 11453 11359 11459 11464
spec 9979 9177 9985
subst 11448 11450 11359 11465 11466
refl 11371
law 11468
subst 11447 11369 11359 11467 11469
subst 11375 11376 11363 11445 11470
spec 10080 11359 10081
subst 11362 11371 11363 11471 11472
subst 11362 11363 11356 11368 11473
* 9322 11346
* 8659 11348
= 11476 10078
= 11348 1
* 11071 5
* 9322 17
= 11480 1
+ 8986 69
+ 3490 348
= 11483 1
+ 5 69
+ 17 348
= 11486 25
refl 11485
law 11488
subst 11487 69 9177 10752 11489
= 11483 10876
refl 11482
law 11492
subst 11491 8986 5 9972 11493
subst 11484 11485 11359 11490 11494
= 10059 10062
spec 8682 17 8683
spec 11496 5 11497
subst 11481 11482 11359 11495 11498
= 11348 10479
= 283 1
spec 6420 51 6421
= 1 9530
= 9530 1
= 9535 193
add0 17
law 11506
refl 11095
law 11508
subst 11505 11094 17 11507 11509
addS 17 0
law 11511
subst 11504 11095 168 11510 11512
refl 11089
law 11514
subst 11503 11089 168 11513 11515
subst 11501 11089 11071 11502 11516
refl 11346
law 11518
subst 11500 168 11071 11517 11519
subst 11478 11479 11359 11499 11520
refl 11475
law 11522
subst 11477 11346 11359 11521 11523
* 1 11348
= 11349 11525
subst 11526 283 9322 9548 11352
subst 11358 11475 11360 11524 11527
subst 11358 11360 11356 11474 11528
subst 11357 11347 11356 11529 11352
+ 5 9153
* 11071 11531
+ 17 9178
* 9322 11533
= 11534 1
+ 9177 10851
+ 11531 11536
+ 9155 10950
+ 11533 11538
= 11539 1
+ 9153 11536
+ 5 11541
+ 9178 11538
+ 17 11543
= 11544 25
= 11543 1
+ 9177 11380
+ 9178 10950
+ 9155 11548
= 11549 10543
refl 11547
law 11551
subst 11550 11380 11354 11384 11552
+ 9178 10543
+ 9155 10511
= 11554 11555
+ 9293 8
+ 9293 1
+ 5 11558
= 11557 11559
all 11560
spec 34 9153 1197
spec 11561 9177 11562
spec 11556 10851 11563
subst 11546 11547 11355 11553 11564
refl 11542
law 11566
subst 11545 11541 11355 11565 11567
+ 11533 1
+ 17 10511
= 11569 11570
spec 8416 9153 8417
spec 11571 11536 11572
subst 11540 11542 11356 11568 11573
* 51 11531
* 17 11531
+ 11575 11576
* 51 11533
* 112 11533
+ 11578 11579
= 11580 1
+ 11531 11576
+ 11533 11579
= 11583 11569
= 11579 1
+ 69 10986
* 112 9178
+ 348 11587
= 11588 1
+ 9177 10986
+ 9155 11587
= 11591 10543
= 11587 1
* 9177 112
spec 10617 112 10618
* 348 127
= 11596 9016
refl 10996
law 11598
subst 11597 69 9177 10752 11599
= 1 11596
spec 10894 112 10895
subst 11601 10996 10986 11602 11599
subst 11593 10996 11594 11600 11603
subst 11593 11594 10851 11595 11604
refl 11590
law 11606
subst 11592 10986 10851 11605 11607
+ 1 11587
= 11588 11609
refl 11586
law 11611
subst 11610 69 9177 10752 11612
subst 11589 11590 11536 11608 11613
* 112 25
+ 348 238
= 11615 11616
spec 9381 5 9382
spec 11617 9153 11618
subst 11585 11586 11536 11614 11619
refl 11582
law 11621
subst 11584 11576 11536 11620 11622
+ 1 11579
= 11580 11624
= 11578 1
+ 8986 10654
* 51 9178
+ 3490 11628
= 11629 1
+ 5 10654
+ 17 11628
= 11632 25
spec 56 9153 1197
refl 11631
law 11635
subst 11633 10654 9153 11634 11636
+ 1 11628
= 11629 11638
refl 11627
law 11640
subst 11639 8986 5 9972 11641
subst 11630 11631 11531 11637 11642
spec 9979 9153 9985
subst 11626 11627 11531 11643 11644
refl 11577
law 11646
subst 11625 11575 11531 11645 11647
subst 11581 11582 11537 11623 11648
spec 11496 11531 11497
subst 11535 11577 11537 11649 11650
subst 11535 11537 11356 11574 11651
* 11071 11199
* 9322 3827
= 11654 10059
= 3827 1
* 9322 5
* 8659 17
= 11658 1
+ 8986 148
+ 3490 146
= 11661 1
+ 5 148
+ 17 146
= 11664 25
refl 11663
law 11666
subst 11665 148 9153 9912 11667
+ 1 146
= 11661 11669
refl 11660
law 11671
subst 11670 8986 5 9972 11672
subst 11662 11663 11531 11668 11673
spec 10080 5 10081
subst 11659 11660 11531 11674 11675
= 3827 10479
refl 11199
law 11678
subst 11677 283 9322 9548 11679
subst 11656 11657 11531 11676 11680
refl 11653
law 11682
subst 11655 11199 11531 11681 11683
* 1 3827
= 11343 11685
refl 11337
law 11687
subst 11686 168 11071 11517 11688
subst 11345 11653 11532 11684 11689
subst 11345 11532 11356 11652 11690
subst 11345 11356 11347 11530 11691
subst 11345 11347 956 11353 11692
subst 11344 11337 956 11693 11688
* 6819 1
= 11695 11217
= 1 11340
= 11340 1
* 512 283
* 11699 956
* 519 561
* 11701 6819
* 1 6819
= 11702 11703
* 519 1
= 11705 11274
spec 66 512 1197
spec 11706 283 11707
refl 11700
law 11709
subst 11704 11699 956 11708 11710
= 1 11702
* 11701 1
* 519 571
= 11713 11714
* 690 5
* 11716 1
* 690 59
= 11717 11718
all 11719
spec 86 512 1197
spec 11720 283 11721
spec 11715 956 11722
subst 11712 11700 11338 11723 11710
subst 11698 11700 11160 11711 11724
refl 11338
law 11726
subst 11697 11338 11160 11725 11727
refl 11161
law 11729
subst 11696 11160 11338 11728 11730
subst 11342 956 11337 11694 11731
* 3827 1
* 758 11733
* 11343 11705
= 11734 11735
* 4660 59
* 690 1
* 568 11738
= 11737 11739
all 11740
* 7303 59
* 2626 70
= 11742 11743
all 11744
all 11745
spec 354 168 1197
spec 11746 512 11747
spec 11741 11199 11748
spec 11736 11200 11749
subst 11336 11339 11161 11732 11750
refl 11221
law 11752
subst 11335 11221 11161 11751 11753
refl 11215
law 11755
subst 11334 11161 11221 11754 11756
subst 11220 11223 11206 11332 11757
+ 11212 1
= 11213 11759
refl 11211
law 11761
subst 11760 11159 11162 1197 11762
subst 11214 11215 11206 11758 11763
+ 11192 1
* 6820 11765
+ 11212 11310
= 11766 11767
* 5727 8
+ 11182 11316
= 11769 11770
all 11771
spec 74 957 1197
spec 11772 11201 11773
spec 11768 1 11774
subst 11209 11211 11206 11764 11775
mp 11207 11208 11776
intro 11777
mp 11198 11203 11778
intro 11779
mp 11190 1197 11780
intro 11781
gen 11782
mp 11165 11181 11783
intro 11784
dne 11785
mp 11158 1197 11786
intro 11787
gen 11788
mp 11054 11149 11789
intro 11790
dne 11791
mp 11051 1197 11792
intro 11793
gen 11794
mp 378 1197 11795
intro 11796
dne 11797
intro 11798
intro 11799
intro 11800
intro 11801
gen 11802
gen 11803
gen 11804
gen 11805
mp 401 11041 11806
intro 11807
* 9148 69
= 11809 1
* 112 83
* 112 69
* 127 11812
= 11813 1
* 112 9483
* 146 148
= 1 11816
spec 11415 70 11416
refl 350
law 11819
subst 11817 350 11815 11818 11820
= 11813 9024
= 11812 1
* 17 148
= 1 11824
= 11824 1
= 11824 70
refl 9483
law 11828
subst 11827 70 10479 10603 11829
subst 11826 10984 10847 11005 11830
subst 11825 9483 10847 11831 11829
* 17 64
= 11385 1
* 1 69
= 11394 59
refl 11835
law 11837
subst 11836 69 9177 10752 11838
* 10479 5
spec 10595 5 10596
* 70 5
= 11406 10479
refl 11842
law 11844
subst 11843 70 10479 10603 11845
= 1 11406
spec 10578 5 10608
subst 11847 11842 11833 11848 11845
subst 11834 11842 11840 11846 11849
subst 11834 11840 11835 11841 11850
subst 11834 11835 10847 11839 11851
= 11812 238
refl 83
law 11854
subst 11853 59 64 10571 11855
subst 11823 11833 10847 11852 11856
subst 11823 10847 9483 11832 11857
refl 11811
law 11859
subst 11822 83 9483 11858 11860
subst 11814 11815 350 11821 11861
spec 9886 59 9889
subst 11810 11811 350 11862 11863
gen 11864
gen 11865
gen 11866
gen 11867
mp 355 11808 11868
intro 11869
spec 337 1 1197
mp 229 11871 1197
* 168 1
* 17 10476
s 11874
= 11873 11875
imp 11876 89
all 11877
imp 11878 89
s 59
* 6 11880
= 11881 341
spec 11877 11880 1197
s 64
* 193 11884
* 1 1
* 1 11886
s 11887
= 11885 11888
subst 839 5 193 1197 2404
s 6
* 6 5
s 11892
* 11891 11893
= 11894 1
+ 11886 11887
+ 11886 11896
+ 11886 11897
+ 1 11898
+ 1 11899
+ 1 11900
+ 51 11901
+ 51 11902
* 193 193
* 193 11904
s 11905
* 6 6
* 6 11907
s 11908
= 1 11909
= 11909 1
+ 11902 51
+ 339 340
+ 339 11913
+ 339 11914
+ 5 11915
+ 5 11916
+ 5 11917
+ 51 11918
+ 11919 51
= 11920 1
+ 11901 51
+ 51 11922
+ 11918 51
+ 51 11924
= 11925 216
= 11924 1
+ 51 11900
+ 1 11928
spec 10015 11900 10017
+ 11900 51
+ 1 11931
+ 11917 51
+ 5 11933
= 11934 8
= 11933 1
+ 51 11899
+ 1 11937
spec 10015 11899 10017
+ 11899 51
+ 1 11940
+ 11916 51
+ 5 11942
= 11943 8
= 11942 1
+ 51 11898
+ 1 11946
spec 10015 11898 10017
+ 11898 51
+ 1 11949
+ 11915 51
+ 5 11951
= 11952 8
= 11951 1
+ 51 11897
+ 11886 11955
+ 339 216
+ 339 1
+ 51 11958
= 11957 11959
+ 10476 8
+ 10476 1
+ 5 11962
= 11961 11963
all 11964
spec 34 11886 1197
spec 11965 51 11966
spec 11960 11897 11967
+ 11897 51
+ 11886 11969
+ 11914 51
+ 339 11971
= 11972 11958
= 11971 1
+ 51 11896
+ 11886 11975
spec 11960 11896 11967
+ 11896 51
+ 11886 11978
+ 11913 51
+ 339 11980
= 11981 11958
= 11980 1
+ 51 11887
+ 11886 11984
spec 11960 11887 11967
+ 11887 51
+ 11886 11987
+ 340 51
+ 339 11989
= 11990 11958
+ 340 1
+ 1 340
= 11992 11993
spec 15 11887 1197
spec 11994 51 11995
refl 11988
law 11997
subst 11991 11987 11984 11996 11998
+ 11913 1
+ 339 11992
= 12000 12001
+ 10476 5
+ 12003 1
= 12004 11961
all 12005
spec 23 11886 1197
spec 12006 11887 12007
spec 12002 51 12008
subst 11983 11988 11985 11999 12009
subst 11983 11985 11975 11986 12010
refl 11979
law 12012
subst 11982 11978 11975 12011 12013
+ 11914 1
+ 339 12000
= 12015 12016
spec 12006 11896 12007
spec 12017 51 12018
subst 11974 11979 11976 12014 12019
subst 11974 11976 11955 11977 12020
refl 11970
law 12022
subst 11973 11969 11955 12021 12023
+ 11915 1
+ 339 12015
= 12025 12026
spec 12006 11897 12007
spec 12027 51 12028
subst 11954 11970 11956 12024 12029
subst 11954 11956 11946 11968 12030
refl 11950
law 12032
subst 11953 11949 11946 12031 12033
+ 11916 1
+ 5 12025
= 12035 12036
spec 22 11898 8459
spec 12037 51 12038
subst 11945 11950 11947 12034 12039
subst 11945 11947 11937 11948 12040
refl 11941
law 12042
subst 11944 11940 11937 12041 12043
+ 11917 1
+ 5 12035
= 12045 12046
spec 22 11899 8459
spec 12047 51 12048
subst 11936 11941 11938 12044 12049
subst 11936 11938 11928 11939 12050
refl 11932
law 12052
subst 11935 11931 11928 12051 12053
+ 11918 1
+ 5 12045
= 12055 12056
spec 22 11900 8459
spec 12057 51 12058
subst 11927 11932 11929 12054 12059
subst 11927 11929 11902 11930 12060
refl 11923
law 12062
subst 11926 11922 11902 12061 12063
+ 11919 1
+ 51 12055
= 12065 12066
spec 10526 11901 10527
spec 12067 51 12068
subst 11921 11923 11903 12064 12069
s 11902
= 1 11920
+ 11902 0
s 12073
+ 11919 0
s 12075
= 12076 193
add0 11902
law 12078
refl 12074
law 12080
subst 12077 12073 11902 12079 12081
addS 11902 0
law 12083
subst 11921 12074 12071 12082 12084
refl 11912
law 12086
subst 12072 11912 12071 12085 12087
= 11909 193
= 11908 1
+ 1 11886
+ 1 12091
+ 51 12092
* 216 12093
+ 5 339
+ 5 12095
+ 51 12096
* 8678 12097
= 12098 1
+ 1 11897
+ 12093 12100
+ 5 11914
+ 12097 12102
= 12103 1
+ 12092 12100
+ 51 12105
+ 12096 12102
+ 51 12107
= 12108 216
= 12107 1
+ 12091 12100
+ 1 12111
+ 12095 12102
+ 5 12113
= 12114 8
= 12113 1
+ 11886 12100
+ 1 12117
+ 339 12102
+ 5 12119
= 12120 8
+ 339 8
+ 5 11958
= 12122 12123
spec 11965 1 11966
spec 12124 11897 12125
refl 12118
law 12127
subst 12121 12117 11899 12126 12128
+ 12095 1
= 12130 12123
spec 22 11886 8459
spec 12131 12100 12132
subst 12116 12118 11900 12129 12133
refl 12112
law 12135
subst 12115 12111 11900 12134 12136
+ 12096 1
+ 5 12130
= 12138 12139
spec 22 12091 8459
spec 12140 12100 12141
subst 12110 12112 11901 12137 12142
refl 12106
law 12144
subst 12109 12105 11901 12143 12145
+ 12097 1
+ 51 12138
= 12147 12148
spec 10526 12092 10527
spec 12149 12100 12150
subst 12104 12106 11902 12146 12151
* 51 12093
* 1 12093
+ 12153 12154
* 51 12097
* 5 12097
+ 12156 12157
= 12158 1
+ 12093 12154
+ 12097 12157
= 12161 12147
= 12157 1
* 1 12092
+ 52 12164
* 5 12096
+ 8510 12166
= 12167 1
+ 1 12164
+ 5 12166
= 12170 8
= 12166 1
* 1 12091
+ 11886 12173
* 5 12095
+ 339 12175
= 12176 11958
* 5 8
+ 339 59
= 12178 12179
spec 73 1 8564
spec 12180 11886 12181
refl 12174
law 12183
subst 12177 12173 11896 12182 12184
spec 12180 12091 12181
subst 12172 12174 11897 12185 12186
refl 12169
law 12188
subst 12171 12164 11897 12187 12189
+ 1 12166
= 12167 12191
refl 12165
law 12193
subst 12192 52 1 8572 12194
subst 12168 12169 12100 12190 12195
spec 8579 12092 8580
subst 12163 12165 12100 12196 12197
refl 12160
law 12199
subst 12162 12154 12100 12198 12200
+ 1 12157
= 12158 12202
= 12156 1
* 51 12092
+ 10651 12205
* 51 12096
+ 10651 12207
= 12208 1
+ 51 12205
+ 51 12207
= 12211 216
= 12207 1
* 51 12091
+ 55 12214
* 51 12095
+ 8986 12216
= 12217 1
+ 1 12214
+ 5 12216
= 12220 8
= 12216 1
* 51 11886
+ 55 12223
* 51 339
+ 8986 12225
= 12226 1
+ 1 12223
+ 5 12225
= 12229 8
spec 56 11886 1197
refl 12228
law 12232
subst 12230 12223 11886 12231 12233
+ 1 12225
= 12226 12235
refl 12224
law 12237
subst 12236 55 1 9083 12238
subst 12227 12228 12091 12234 12239
spec 9983 1 9984
spec 9982 11886 12241
subst 12222 12224 12091 12240 12242
refl 12219
law 12244
subst 12221 12214 12091 12243 12245
+ 1 12216
= 12217 12247
refl 12215
law 12249
subst 12248 55 1 9083 12250
subst 12218 12219 12092 12246 12251
spec 9982 12091 12241
subst 12213 12215 12092 12252 12253
refl 12210
law 12255
subst 12212 12205 12092 12254 12256
+ 1 12207
= 12208 12258
refl 12206
law 12260
subst 12259 10651 51 10666 12261
subst 12209 12210 12093 12257 12262
spec 10673 12092 10674
subst 12204 12206 12093 12263 12264
refl 12155
law 12266
subst 12203 12153 12093 12265 12267
subst 12159 12160 12101 12201 12268
spec 8682 1 8683
spec 8681 12093 12270
subst 12099 12155 12101 12269 12271
subst 12099 12101 11902 12152 12272
* 216 11904
* 8678 11907
= 12275 8679
= 11907 1
* 216 216
* 8678 8678
= 12279 1
+ 216 12091
spec 10525 12091 11115
* 1 216
+ 10671 12283
* 51 8678
* 5 8678
+ 12285 12286
= 12287 1
+ 216 12283
+ 8678 12286
= 12290 10524
= 12286 1
+ 52 11886
+ 8510 339
+ 1 339
= 12294 12295
refl 12293
law 12297
subst 12296 52 1 8572 12298
spec 8579 1 8580
subst 12292 12293 12091 12299 12300
refl 12289
law 12302
subst 12291 12283 12091 12301 12303
+ 1 12286
= 12287 12305
= 12285 1
+ 10651 8986
= 12308 1
+ 51 55
+ 51 8986
= 12311 216
refl 12310
law 12313
subst 12312 55 1 9083 12314
+ 1 8986
= 12308 12316
refl 10672
law 12318
subst 12317 10651 51 10666 12319
subst 12309 12310 216 12315 12320
spec 10673 1 10674
subst 12307 10672 216 12321 12322
refl 12284
law 12324
subst 12306 10671 216 12323 12325
subst 12288 12289 12281 12304 12326
spec 8681 216 12270
subst 12280 12284 12281 12327 12328
subst 12280 12281 12093 12282 12329
* 216 193
* 8678 6
= 12332 8679
refl 12331
law 12334
subst 12333 193 216 11138 12335
* 1 6
= 11907 12337
refl 11904
law 12339
subst 12338 193 216 11138 12340
subst 12277 12331 12278 12336 12341
subst 12277 12278 12093 12330 12342
refl 12274
law 12344
subst 12276 11904 12093 12343 12345
* 1 11907
= 11908 12347
refl 11905
law 12349
subst 12348 193 216 11138 12350
subst 12090 12274 12094 12346 12351
subst 12090 12094 11902 12273 12352
refl 11906
law 12354
subst 12089 11905 11902 12353 12355
subst 11911 12071 11912 12088 12356
subst 11911 11912 11903 12070 12357
subst 11910 11906 11903 12358 12355
+ 51 216
+ 51 12091
* 12360 12361
+ 51 8678
+ 51 12095
* 12363 12364
= 12365 1
+ 1 12100
+ 51 12367
+ 12361 12368
+ 5 12102
+ 51 12370
+ 12364 12371
= 12372 1
+ 12091 12368
+ 51 12374
+ 12095 12371
+ 51 12376
= 12377 216
= 12376 1
+ 11886 12368
+ 1 12380
+ 339 12371
+ 5 12382
= 12383 8
= 12382 1
+ 11886 12367
+ 51 12386
+ 339 12370
+ 51 12388
= 12389 216
= 12388 1
spec 12124 12100 12125
subst 12391 12118 11900 12129 12392
refl 12387
law 12394
subst 12390 12386 11900 12393 12395
spec 11960 12367 11967
subst 12385 12387 11928 12396 12397
refl 12381
law 12399
subst 12384 12380 11928 12398 12400
spec 12131 12368 12132
subst 12379 12381 11929 12401 12402
subst 12379 11929 11902 11930 12403
refl 12375
law 12405
subst 12378 12374 11902 12404 12406
+ 12364 1
+ 51 12130
= 12408 12409
spec 10526 12091 10527
spec 12410 12368 12411
subst 12373 12375 11903 12407 12412
* 51 12361
* 216 12361
+ 12414 12415
* 51 12364
* 8678 12364
+ 12417 12418
= 12419 1
+ 12361 12415
+ 12364 12418
= 12422 12408
= 12418 1
+ 1 11896
+ 12361 12425
+ 5 11913
+ 12364 12427
= 12428 1
+ 12091 12425
+ 51 12430
+ 12095 12427
+ 51 12432
= 12433 216
= 12432 1
+ 11886 12425
+ 1 12436
+ 339 12427
+ 5 12438
= 12439 8
spec 12124 11896 12125
refl 12437
law 12442
subst 12440 12436 12100 12441 12443
spec 12131 12425 12132
subst 12435 12437 12367 12444 12445
refl 12431
law 12447
subst 12434 12430 12367 12446 12448
spec 12410 12425 12411
subst 12429 12431 12368 12449 12450
* 1 12361
+ 12414 12452
* 5 12364
+ 12417 12454
= 12455 1
+ 12361 12452
+ 12364 12454
= 12458 12408
= 12454 1
+ 52 12173
+ 8510 12175
= 12462 1
+ 1 12173
+ 5 12175
= 12465 8
refl 12464
law 12467
subst 12466 12173 11896 12182 12468
+ 1 12175
= 12462 12470
refl 12461
law 12472
subst 12471 52 1 8572 12473
subst 12463 12464 12425 12469 12474
spec 8579 12091 8580
subst 12460 12461 12425 12475 12476
refl 12457
law 12478
subst 12459 12452 12425 12477 12479
+ 1 12454
= 12455 12481
= 12417 1
+ 10651 12214
+ 10651 12216
= 12485 1
+ 51 12214
+ 51 12216
= 12488 216
refl 12487
law 12490
subst 12489 12214 12091 12243 12491
= 12485 12247
refl 12484
law 12494
subst 12493 10651 51 10666 12495
subst 12486 12487 12361 12492 12496
spec 10673 12091 10674
subst 12483 12484 12361 12497 12498
refl 12453
law 12500
subst 12482 12414 12361 12499 12501
subst 12456 12457 12426 12480 12502
spec 8681 12361 12270
subst 12424 12453 12426 12503 12504
subst 12424 12426 12368 12451 12505
refl 12421
law 12507
subst 12423 12415 12368 12506 12508
+ 1 12418
= 12419 12510
refl 12416
law 12512
subst 12511 12414 12361 12499 12513
subst 12420 12421 12369 12509 12514
* 12363 1
+ 55 8679
= 12516 12517
spec 8682 216 8683
spec 12518 12361 12519
subst 12366 12416 12369 12515 12520
subst 12366 12369 11903 12413 12521
* 193 1
s 12523
* 12360 12524
* 12363 11893
= 12526 12516
= 11893 1
+ 12091 51
+ 12095 51
= 12530 1
+ 51 11886
+ 1 12532
spec 10015 11886 10017
+ 11886 51
+ 1 12535
+ 339 51
+ 5 12537
= 12538 8
= 11958 12295
spec 15 11886 1197
spec 12540 51 12541
refl 12536
law 12543
subst 12539 12535 12532 12542 12544
spec 12131 51 12132
subst 12531 12536 12533 12545 12546
subst 12531 12533 12361 12534 12547
s 12091
= 1 12530
+ 12091 0
s 12551
+ 12095 0
s 12553
= 12554 193
add0 12091
law 12556
refl 12552
law 12558
subst 12555 12551 12091 12557 12559
addS 12091 0
law 12561
subst 12531 12552 12549 12560 12562
refl 12529
law 12564
subst 12550 12529 12549 12563 12565
= 11893 193
= 11892 1
* 216 1
* 8678 5
= 12570 1
+ 55 11886
+ 8986 339
= 12573 12295
refl 12572
law 12575
subst 12574 55 1 9083 12576
spec 8681 1 12270
subst 12571 12572 12091 12577 12578
= 11892 64
refl 12523
law 12581
subst 12580 193 216 11138 12582
subst 12568 12569 12091 12579 12583
refl 12524
law 12585
subst 12567 12523 12091 12584 12586
subst 12528 12549 12529 12566 12587
subst 12528 12529 12361 12548 12588
refl 12525
law 12590
subst 12527 12524 12361 12589 12591
* 1 11893
= 11894 12593
s 193
= 11891 1
+ 216 51
+ 8678 51
= 12598 1
+ 51 11119
+ 51 11087
= 12601 216
refl 12600
law 12603
subst 12602 11119 216 11121 12604
spec 10525 51 11115
subst 12599 12600 12360 12605 12606
s 216
= 1 12598
+ 216 0
s 12610
+ 8678 0
s 12612
= 12613 193
add0 216
law 12615
refl 12611
law 12617
subst 12614 12610 216 12616 12618
addS 216 0
law 12620
subst 12599 12611 12608 12619 12621
refl 12597
law 12623
subst 12609 12597 12608 12622 12624
= 11891 193
refl 12595
law 12627
subst 12626 193 216 11138 12628
subst 12596 12608 12597 12625 12629
subst 12596 12597 12360 12607 12630
* 12595 12524
refl 12632
law 12633
subst 12594 12595 12360 12631 12634
subst 11895 12525 12362 12592 12635
subst 11895 12362 11903 12522 12636
subst 11895 11903 11906 12359 12637
subst 11889 193 5 11890 12638
mp 11882 11883 12639
intro 12640
mp 11879 1197 12641
intro 12642
gen 12643
mp 196 11872 12644
intro 12645
dne 12646
intro 12647
gen 12648
mp 347 11870 12649
intro 12650
spec 198 1 1197
imp 229 3556
spec 189 0 1197
spec 12653 1 12654
mp 229 12655 1197
subst 842 1 0 1197 2999
mp 3555 12656 12657
intro 12658
mp 192 12652 12659
intro 12660
gen 12661
mp 338 12651 12662
intro 12663
imp 316 89
all 12665
= 7112 17
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
imp 616 12671
imp 12672 89
imp 12673 89
all 12674
imp 12675 89
* 193 5
spec 300 12677 1197
spec 12676 17 12678
imp 624 89
all 12680
imp 12681 89
spec 12680 1 1197
imp 7119 624
* 381 1
+ 12685 5
= 12686 512
imp 12687 89
all 12688
imp 12689 89
imp 12690 89
imp 1437 12691
imp 12692 89
imp 12693 1446
all 12694
= 309 519
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
imp 307 12700
imp 12701 89
= 519 318
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
imp 307 12707
imp 12708 89
imp 12702 12709
all 12710
all 12711
spec 329 112 1197
spec 12712 17 12713
spec 12695 5 12714
spec 12684 1 12715
mp 316 12716 1197
mp 325 12683 12717
intro 12718
mp 12682 1197 12719
intro 12720
gen 12721
mp 12666 12679 12722
intro 12723
dne 12724
gen 12725
gen 12726
gen 12727
mp 336 12664 12728
intro 12729
mp 315 1197 7246
intro 12731
dne 12732
mp 307 1197 12733
mp 313 1197 1197
intro 12735
intro 12736
mp 315 1197 12737
intro 12738
dne 12739
spec 464 1 1197
= 1 7259
subst 12742 309 127 1197 7269
subst 2478 309 318 7270 12743
mp 319 12741 12744
intro 12745
mp 466 1197 12746
intro 12747
gen 12748
mp 312 12740 12749
intro 12750
dne 12751
mp 322 12734 12752
intro 12753
intro 12754
gen 12755
gen 12756
gen 12757
gen 12758
mp 330 12730 12759
intro 12760
= 289 168
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
imp 287 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 299 12771
all 12772
+ 11873 5
= 12774 0
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
imp 1778 12779
imp 12780 89
imp 12781 89
all 12782
imp 12783 89
ind 299
+ 58 0
= 12786 0
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
imp 220 12791
imp 12792 89
spec 12782 0 1197
mp 220 1197 11056
* 193 0
+ 12796 0
= 12797 0
spec 12788 0 1197
* 6 0
+ 12800 0
= 12801 1
mul0 193
law 12803
add0 12796
law 12805
subst 12802 12796 0 12804 12806
mp 12798 12799 12807
intro 12808
mp 12790 12795 12809
intro 12810
mp 12793 12794 12811
intro 12812
mp 12784 12785 12813
+ 571 5
= 12815 283
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
imp 920 12820
imp 12821 89
imp 12822 89
all 12823
imp 12824 89
mp 293 1197 1197
intro 12826
intro 12827
mp 295 1197 12828
intro 12829
dne 12830
+ 7307 5
= 12832 561
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
imp 4548 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
= 6 283
imp 12843 89
s 168
+ 12845 1
= 12846 561
imp 12847 89
all 12848
imp 12849 89
+ 571 168
= 12851 283
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
imp 12850 12856
imp 12857 89
spec 12840 6 1197
imp 11086 89
s 283
+ 12861 1
= 12862 5
imp 12863 89
all 12864
imp 12865 89
imp 12860 12866
imp 1871 12867
spec 210 6 1197
spec 12868 283 12869
mp 3625 12870 1197
mp 12844 12871 1197
mp 12850 1197 12872
+ 288 6
= 12874 168
spec 12853 1 1197
+ 568 168
= 12877 1
s 289
s 7291
= 12880 193
refl 12879
law 12882
subst 12881 289 17 1197 12883
addS 288 5
law 12885
subst 12878 12879 168 12884 12886
mp 12875 12876 12887
intro 12888
mp 12855 12873 12889
intro 12890
mp 12858 12859 12891
intro 12892
mp 12842 1197 12893
intro 12894
+ 571 0
= 12896 283
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
imp 8034 12901
imp 12902 89
spec 12840 0 1197
spec 220 112 1197
mp 8034 1197 12905
* 283 193
+ 12907 0
= 12908 168
spec 12898 193 1197
+ 7721 0
= 12911 1
+ 288 283
= 7565 1
+ 64 1
+ 64 168
= 12915 12916
= 1 561
= 1 168
refl 6
law 12920
subst 12919 6 283 1197 12921
refl 283
law 12923
subst 12918 283 6 12922 12924
+ 58 6
refl 12926
law 12927
subst 12917 6 283 12925 12928
subst 12914 12874 168 12887 12929
mulS 283 1
law 12931
add0 12907
law 12933
subst 12912 12907 12913 12932 12934
subst 12912 12913 168 12930 12935
mp 12909 12910 12936
intro 12937
mp 12900 12906 12938
intro 12939
mp 12903 12904 12940
intro 12941
mp 12842 1197 12942
intro 12943
mp 12844 12895 12944
intro 12945
dne 12946
mp 12842 1197 12947
intro 12948
gen 12949
mp 292 12831 12950
intro 12951
dne 12952
intro 12953
mp 295 1197 7454
intro 12955
dne 12956
mp 287 12954 12957
mp 12825 1197 12958
intro 12959
gen 12960
mp 298 1197 12961
intro 12962
dne 12963
intro 12964
gen 12965
mp 12773 12814 12966
gen 12967
mp 301 12761 12968
intro 12969
= 8 283
imp 12971 89
all 12972
imp 12973 89
imp 12974 268
imp 229 12975
all 12976
imp 12977 272
imp 12978 89
imp 12979 89
imp 229 12980
imp 12981 89
imp 12982 89
all 12983
imp 12984 89
imp 280 12985
all 12986
imp 3589 268
imp 229 12988
all 12989
imp 12990 200
imp 12991 89
imp 12992 89
imp 229 12993
imp 12994 89
imp 12995 89
all 12996
imp 12997 89
ind 280
= 59 168
imp 13000 89
all 13001
imp 13002 89
imp 3589 13003
imp 229 13004
all 13005
imp 102 89
imp 13006 13007
imp 13008 89
imp 13009 89
imp 220 13010
imp 13011 89
spec 12996 193 1197
= 216 0
imp 13014 89
all 13015
imp 13016 89
spec 181 0 1197
imp 108 229
imp 225 13019
all 13020
spec 125 51 1197
spec 13021 1 13022
spec 13020 0 13023
mp 229 13024 1197
mp 3589 13025 1197
mp 13017 13018 13026
intro 13027
dne 13028
intro 13029
intro 13030
gen 13031
mp 13006 1197 13032
mp 102 13033 7094
intro 13034
mp 13009 12795 13035
intro 13036
mp 13012 13013 13037
intro 13038
mp 12998 12999 13039
= 8 561
imp 13041 89
all 13042
imp 13043 89
imp 13044 268
imp 229 13045
all 13046
imp 635 89
imp 13047 13048
imp 13049 89
imp 13050 89
imp 229 13051
imp 13052 89
imp 13053 89
all 13054
imp 13055 89
* 5 168
= 216 13057
imp 13058 89
all 13059
imp 13060 89
* 17 283
= 59 13062
imp 13063 89
all 13064
imp 13065 89
imp 12974 13066
imp 229 13067
all 13068
= 113 13057
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
imp 13069 13074
imp 13075 89
imp 13076 89
imp 13061 13077
imp 13078 89
spec 13054 12337 1197
= 216 168
imp 13081 89
all 13082
imp 13083 89
spec 236 1 1197
spec 235 6 13085
mp 229 13086 1197
spec 220 5 1197
mp 13084 13087 13088
mp 13061 1197 13089
imp 12919 89
= 70 112
imp 13092 89
all 13093
imp 13094 89
= 70 148
imp 13096 89
all 13097
imp 13098 89
imp 13095 13099
spec 249 1 1197
spec 248 5 13101
spec 13100 168 13102
imp 363 416
imp 229 13104
spec 13105 1 1197
mp 229 13106 1197
spec 251 17 4549
spec 209 168 7819
mp 12974 13109 1197
mp 13091 13110 1197
mp 287 13108 13111
mp 264 13107 13112
mp 268 13103 13113
mp 13066 1197 13114
intro 13115
= 64 13057
spec 13064 5 1197
= 10479 13062
subst 842 1 168 1197 2999
* 1 283
= 288 13121
spec 66 168 1197
spec 13122 5 13123
subst 13119 168 1 13120 13124
mp 13117 13118 13125
intro 13126
mp 13066 1197 13127
intro 13128
mp 13091 13116 13129
intro 13130
dne 13131
intro 13132
intro 13133
gen 13134
mp 13069 1197 13135
= 8 13057
imp 13137 89
all 13138
imp 13139 89
spec 6412 1 6413
spec 7974 12337 13141
mp 121 13142 1197
spec 259 1 1197
spec 258 6 13144
mp 13084 13145 13088
mp 13140 13143 13146
mp 13073 13136 13147
intro 13148
mp 13076 13090 13149
intro 13150
mp 13079 13080 13151
intro 13152
intro 13153
mp 121 1197 1197
intro 13155
intro 13156
mp 273 1197 13157
intro 13158
dne 13159
mp 121 13154 13160
intro 13161
mp 271 1197 1197
intro 13163
intro 13164
mp 273 1197 13165
intro 13166
dne 13167
mp 271 13162 13168
intro 13169
mp 274 1197 1197
intro 13171
intro 13172
mp 276 1197 13173
intro 13174
dne 13175
mp 274 13170 13176
intro 13177
mp 276 1197 6567
intro 13179
dne 13180
mp 229 13178 13181
intro 13182
mp 277 13183 1197
mp 13056 1197 13184
intro 13185
gen 13186
mp 279 1197 13187
intro 13188
dne 13189
intro 13190
gen 13191
mp 12987 13040 13192
gen 13193
mp 282 12970 13194
intro 13195
+ 8513 1
= 13197 69
imp 13198 89
all 13199
imp 13200 89
= 25 8513
imp 13202 89
all 13203
imp 13204 89
= 113 9367
imp 13206 89
all 13207
imp 13208 89
+ 9367 1
= 13210 5
imp 13211 89
all 13212
imp 13213 89
imp 13214 121
imp 13209 13215
spec 7975 8510 7976
spec 13216 59 13217
= 5 8510
spec 7826 8510 7827
= 1 8513
refl 8510
law 13222
subst 13221 8510 5 8536 13223
mp 13219 13220 13224
mp 13205 13218 13225
= 13210 148
imp 13227 89
all 13228
imp 13229 89
imp 229 13230
imp 10182 13231
= 147 9378
imp 13233 89
all 13234
imp 13235 89
imp 108 13236
imp 8026 13237
all 13238
= 1405 112
imp 13240 89
all 13241
imp 13242 89
* 364 17
+ 13244 1
= 13245 148
imp 13246 89
all 13247
imp 13248 89
imp 108 13249
imp 13243 13250
all 13251
all 13252
spec 157 5 1197
spec 13253 5 13254
spec 13239 51 13255
spec 13232 1 13256
mp 6598 13257 6600
mp 229 13258 1197
mp 13201 13226 13259
intro 13260
gen 13261
gen 13262
mp 260 13196 13263
intro 13264
+ 11089 1
= 13266 11087
imp 13267 89
all 13268
imp 13269 89
= 9245 18
imp 13271 89
all 13272
imp 13273 89
imp 13274 7972
all 13275
spec 166 5 1197
spec 13276 1 13277
spec 164 51 13278
= 169 11087
imp 13280 89
all 13281
imp 13282 89
= 13266 168
imp 13284 89
all 13285
imp 13286 89
+ 9530 1
= 13288 283
imp 13289 89
all 13290
imp 13291 89
= 13288 5
imp 13293 89
all 13294
imp 13295 89
imp 1871 13296
imp 13292 13297
+ 8691 1
= 13299 17
imp 13300 89
all 13301
imp 13302 89
= 13299 5
imp 13304 89
all 13305
imp 13306 89
imp 108 13307
imp 13303 13308
all 13309
spec 125 11087 1197
spec 13310 6 13311
spec 13298 11119 13312
= 11087 6
imp 11091 13296
spec 110 11087 1197
spec 13315 6 13316
subst 12919 6 8678 11108 12921
subst 11091 8678 6 13318 11088
mp 13314 13317 13319
mp 13287 13313 13320
= 7 11087
imp 13322 89
all 13323
imp 13324 89
= 665 168
imp 13326 89
all 13327
imp 13328 89
imp 186 1871
imp 13329 13330
spec 1884 193 1885
spec 13331 11119 13332
mp 173 13333 1197
= 193 11119
imp 11118 186
spec 110 193 1197
spec 13336 11119 13337
subst 11122 11119 216 11121 11136
subst 11118 216 11119 13339 11138
mp 13335 13338 13340
mp 13325 13334 13341
mp 13283 13321 13342
mp 13270 13279 13343
intro 13344
gen 13345
gen 13346
mp 253 13265 13347
intro 13348
= 9024 348
imp 13350 89
all 13351
imp 13352 89
* 112 64
= 13354 69
spec 13351 64 1197
* 127 9177
= 13357 1
* 238 5
* 9378 17
= 13360 10479
refl 13359
law 13362
subst 13361 238 17 1197 13363
= 1 13360
spec 9887 1 9888
spec 9413 5 13366
subst 13365 13359 13354 13367 13363
subst 13358 13359 69 13364 13368
mp 13355 13356 13369
intro 13370
mp 13353 1197 13371
intro 13372
gen 13373
mp 241 1197 13374
intro 13375
dne 13376
intro 13377
gen 13378
gen 13379
gen 13380
mp 250 13349 13381
intro 13382
+ 10651 1
= 13384 69
imp 13385 89
all 13386
imp 13387 89
= 216 10651
imp 13389 89
all 13390
imp 13391 89
= 13384 5
imp 13393 89
all 13394
imp 13395 89
imp 13396 229
imp 13392 13397
spec 13021 10651 13022
spec 13398 59 13399
= 51 10651
= 51 1
imp 13402 229
spec 110 51 1197
spec 13403 10651 13404
= 1 10651
refl 10651
law 13407
subst 13406 10651 51 10666 13408
mp 13401 13405 13409
mp 13392 13400 13410
= 13384 148
imp 13412 89
all 13413
imp 13414 89
imp 229 13415
imp 493 13416
= 8045 9378
imp 13418 89
all 13419
imp 13420 89
imp 108 13421
imp 359 13422
all 13423
spec 8060 5 8061
spec 13424 51 13425
spec 13417 1 13426
mp 225 13427 1197
mp 229 13428 1197
mp 13388 13411 13429
intro 13430
intro 13431
gen 13432
gen 13433
mp 237 13383 13434
intro 13435
imp 97 220
spec 175 0 1197
spec 13437 1 13438
mp 97 13439 3573
gen 13440
mp 221 13436 13441
intro 13442
spec 1884 1 1885
spec 1913 5 13444
spec 2384 1 2385
mp 108 13446 1197
mp 187 13447 1197
mp 186 13445 13448
mp 204 13449 1197
mp 1858 1859 13450
intro 13451
dne 13452
intro 13453
intro 13454
gen 13455
gen 13456
mp 215 13443 13457
intro 13458
mp 192 12652 1197
spec 2706 1 1197
+ 561 5
= 13462 1
= 1 133
refl 135
law 13465
subst 13464 135 17 1197 13466
subst 891 17 135 13467 3591
= 13462 128
+ 51 6419
+ 112 193
+ 127 6
= 1 13472
= 13472 1
+ 112 216
+ 127 8678
= 13476 1
+ 51 113
+ 51 6229
= 13479 216
spec 8916 1 8917
refl 13478
law 13482
subst 13480 113 6419 13481 13483
+ 127 216
+ 51 128
= 13485 13486
spec 8928 51 8929
spec 13487 1 13488
subst 13477 13478 13470 13484 13489
= 13472 128
refl 13471
law 13492
subst 13491 193 216 11138 13493
subst 13474 13475 13470 13490 13494
subst 13473 13471 13470 13495 13493
+ 9322 1
+ 8659 5
= 13498 1
+ 8659 1
= 13500 13486
spec 10526 112 10527
spec 13501 1 13502
subst 13499 13478 13470 13484 13503
= 13462 13
refl 665
law 13506
subst 13505 283 9322 9548 13507
subst 13463 13497 13470 13504 13508
subst 13463 13470 13471 13496 13509
subst 13469 193 5 11890 13510
subst 13463 135 17 13468 13511
mp 1101 13461 13512
intro 13513
mp 2708 1197 13514
intro 13515
gen 13516
mp 196 13460 13517
intro 13518
dne 13519
mp 1104 1197 13520
intro 13521
= 112 113
= 1 9534
refl 11094
law 13525
subst 13524 11094 17 11507 13526
subst 13523 0 1 12657 13527
subst 1479 25 5 1197 13528
mp 37 1197 13529
intro 13530
dne 13531
mp 1104 1197 13532
intro 13533
mp 192 13522 13534
intro 13535
dne 13536
mp 1104 1197 13537
intro 13538
gen 13539
mp 107 1197 13540
intro 13541
dne 13542
intro 13543
intro 13544
gen 13545
gen 13546
mp 211 13459 13547
intro 13548
imp 186 89
= 8 168
imp 13551 89
all 13552
imp 13553 89
imp 13550 13554
all 13555
imp 206 13556
all 13557
imp 97 89
imp 13559 3589
all 13560
ind 206
mp 97 1197 3573
intro 13563
dne 13564
intro 13565
gen 13566
mp 13561 13562 13567
= 25 283
imp 13569 89
all 13570
imp 13571 89
spec 175 1 1197
spec 174 17 13573
imp 13048 363
spec 13575 1 1197
imp 635 3358
spec 175 17 1197
spec 13577 1 13578
mp 121 13579 1197
subst 1881 193 5 11890 13580
mp 1104 1197 13581
intro 13582
mp 272 13576 13583
mp 264 13574 13584
subst 13044 193 5 11890 13585
mp 13572 1197 13586
intro 13587
gen 13588
mp 196 13460 13589
intro 13590
dne 13591
mp 13554 1197 13592
intro 13593
spec 97 6 1197
subst 12974 0 1 12657 13595
mp 13554 1197 13596
intro 13597
mp 192 13594 13598
intro 13599
dne 13600
intro 13601
gen 13602
intro 13603
gen 13604
mp 13558 13568 13605
mp 207 13549 13606
intro 13607
= 193 0
imp 13609 89
= 6 193
imp 13611 89
all 13612
imp 13613 89
imp 13610 13614
imp 198 13615
all 13616
= 0 0
imp 13618 89
= 0 193
imp 13620 89
all 13621
imp 13622 89
imp 13619 13623
ind 198
mp 13618 1197 3565
intro 13626
dne 13627
intro 13628
mp 13624 13625 13629
= 193 193
spec 13612 1 1197
refl 193
law 13633
mp 13631 13632 13634
intro 13635
intro 13636
intro 13637
gen 13638
mp 13617 13630 13639
mp 199 13608 13640
intro 13641
mp 186 13445 1197
spec 110 1 1197
spec 109 5 13644
subst 839 5 1 1197 2404
mp 842 13645 13646
mp 204 13643 13647
mp 1858 1859 13648
intro 13649
intro 13650
gen 13651
gen 13652
mp 190 13642 13653
intro 13654
nz 1
law 13656
+ 5 193
= 13658 11092
+ 1 6
= 13660 11124
= 6 0
imp 13661 13662
+ 1 168
= 13664 13
= 168 5
imp 13665 13666
all 13667
spec 46 193 1197
spec 13668 0 13669
spec 13663 5 13670
+ 17 6
= 13672 1
= 1 11094
refl 11092
law 13675
subst 13674 11092 5 11098 13676
subst 11070 5 11092 13677 1197
+ 17 8678
= 13679 1
+ 17 216
= 13681 11080
spec 8769 51 8770
spec 13682 1 13683
subst 13680 10014 11067 11078 13684
= 13672 25
refl 13658
law 13687
subst 13686 193 216 11138 13688
subst 13673 10013 11067 13685 13689
subst 13673 11067 7 11113 13690
subst 13673 7 11092 13678 13691
mp 13659 13671 13692
mp 13609 13657 13693
mp 89 1197 13694
intro 13695
gen 13696
mp 179 1197 13697
intro 13698
dne 13699
intro 13700
gen 13701
mp 182 13655 13702
intro 13703
spec 13327 1 1197
+ 283 5
= 13706 193
= 1 135
refl 25
law 13709
subst 13708 25 5 1197 13710
subst 839 5 25 13711 2404
= 13706 1
+ 51 42
s 25
s 135
= 1 13716
= 13716 1
+ 42 51
+ 5 112
+ 13720 51
= 13721 1
+ 1 11071
spec 10015 17 10017
+ 1 11089
+ 5 9530
= 13726 8
refl 13725
law 13728
subst 13727 11089 11071 11502 13729
+ 13720 1
= 13731 8767
spec 22 17 8459
spec 13732 51 13733
subst 13722 13725 13723 13730 13734
subst 13722 13723 13714 13724 13735
s 42
= 1 13721
+ 42 0
s 13739
+ 13720 0
s 13741
= 13742 193
add0 42
law 13744
refl 13740
law 13746
subst 13743 13739 42 13745 13747
addS 42 0
law 13749
subst 13722 13740 13737 13748 13750
refl 13719
law 13752
subst 13738 13719 13737 13751 13753
= 13716 193
spec 6420 1 6421
refl 13715
law 13757
subst 13755 25 42 13756 13758
subst 13718 13737 13719 13754 13759
subst 13718 13719 13714 13736 13760
subst 13717 13715 13714 13761 13758
+ 9322 5
= 13763 1
+ 51 135
= 13765 216
refl 11080
law 13767
subst 13766 25 42 13756 13768
= 13497 13478
spec 10526 17 10527
spec 13770 1 13771
subst 13764 11080 13714 13769 13772
= 13706 13
refl 169
law 13775
subst 13774 168 11071 11517 13776
subst 13713 11079 13714 13773 13777
subst 13713 13714 13715 13762 13778
subst 13707 25 5 13712 13779
mp 170 13705 13780
intro 13781
mp 13329 1197 13782
intro 13783
gen 13784
mp 107 1197 13785
intro 13786
dne 13787
intro 13788
gen 13789
gen 13790
mp 176 13704 13791
intro 13792
spec 130 1 1197
+ 113 5
= 13795 18
= 9245 113
= 6229 112
imp 13797 13798
= 6106 8
= 6105 5
imp 13800 13801
all 13802
spec 40 113 1197
spec 13803 17 13804
spec 13799 5 13805
+ 6229 17
= 13807 1
+ 1 13720
+ 133 5
= 1 13810
= 13810 1
+ 17 127
+ 13813 5
= 13814 1
+ 5 6419
spec 32 112 8785
+ 17 6229
= 13818 25
refl 8767
law 13820
subst 13819 113 6419 13481 13821
+ 13813 1
+ 17 128
= 13823 13824
spec 8416 112 8417
spec 13825 1 13826
subst 13815 8767 13816 13822 13827
subst 13815 13816 13809 13817 13828
= 13810 13
spec 8916 5 8917
refl 159
law 13832
subst 13830 135 13720 13831 13833
subst 13812 13731 13809 13829 13834
subst 13811 159 13809 13835 13833
+ 6419 5
+ 5 127
+ 13838 17
= 13839 1
+ 1 135
+ 5 133
= 13842 8
refl 13841
law 13844
subst 13843 135 13720 13831 13845
+ 13838 1
= 13847 8937
spec 22 112 8459
spec 13848 5 13849
subst 13840 13841 13809 13846 13850
= 13807 42
refl 13795
law 13853
subst 13852 113 6419 13481 13854
subst 13808 13837 13809 13851 13855
subst 13808 13809 159 13836 13856
subst 13808 159 18 1197 13857
mp 13796 13806 13858
mp 114 13794 13859
intro 13860
mp 132 1197 13861
intro 13862
gen 13863
mp 162 1197 13864
intro 13865
dne 13866
intro 13867
gen 13868
gen 13869
gen 13870
mp 167 13793 13871
intro 13872
* 364 112
+ 13874 1
= 13875 146
imp 13876 89
all 13877
imp 13878 89
* 512 127
+ 13880 1
= 13881 13874
imp 13882 89
all 13883
imp 13884 89
+ 9153 9024
+ 13874 13886
= 13887 146
spec 13883 13886 1197
+ 9178 64
+ 13880 13890
= 13891 9671
= 1 8300
refl 475
law 13894
subst 13893 475 127 1197 13895
subst 773 127 475 13896 7262
* 8300 5
+ 9178 13898
+ 13880 13899
* 8300 1
= 13900 13901
= 1 6229
refl 113
law 13904
subst 13903 113 17 1197 13905
subst 891 17 113 13906 3591
= 13900 1
+ 9153 9293
+ 8340 13909
+ 64 13910
* 475 113
* 8300 6229
= 1 13913
= 13913 1
+ 5 364
* 13916 6419
+ 17 512
* 13918 13838
= 13919 1
+ 64 9153
+ 8340 9293
+ 13921 13922
+ 9177 9178
* 127 512
+ 8359 13925
+ 13924 13926
= 13927 1
+ 9153 13922
+ 64 13929
+ 9178 13926
+ 9177 13931
= 13932 9196
+ 9178 8386
+ 8359 10511
= 13934 13935
spec 11561 8340 11562
spec 13936 9293 13937
refl 13930
law 13939
subst 13933 13929 13910 13938 13940
+ 13924 1
+ 9177 10511
= 13942 13943
spec 9313 9153 9314
spec 13944 13922 13945
subst 13928 13930 13911 13941 13946
* 5 6419
* 364 6419
+ 13948 13949
* 17 13838
* 512 13838
+ 13951 13952
= 13953 1
+ 13921 13949
+ 13924 13952
= 13956 13942
= 13952 1
+ 8675 13874
+ 8997 13880
= 13960 1
+ 8340 13874
+ 8359 13880
= 13963 8386
spec 9004 112 9005
refl 13962
law 13966
subst 13964 13874 9293 13965 13967
+ 1 13880
= 13960 13969
refl 13959
law 13971
subst 13970 8675 8340 9006 13972
subst 13961 13962 13922 13968 13973
* 512 8
+ 8997 9003
= 13975 13976
* 519 8
* 519 5
+ 13979 11705
= 13978 13980
all 13981
spec 74 364 1197
spec 13982 1 13983
spec 13977 112 13984
subst 13958 13959 13922 13974 13985
refl 13955
law 13987
subst 13957 13949 13922 13986 13988
+ 1 13952
= 13953 13990
= 13951 1
+ 59 9153
+ 69 9178
= 13994 11381
refl 13993
law 13996
subst 13995 59 64 10571 13997
spec 8527 1 8528
spec 72 112 13999
subst 13992 13993 13921 13998 14000
refl 13950
law 14002
subst 13991 13948 13921 14001 14003
subst 13954 13955 13923 13989 14004
* 13918 1
+ 70 9003
= 14006 14007
* 135 1
+ 238 59
= 14009 14010
all 14011
spec 80 5 1197
spec 14012 364 14013
spec 14008 6419 14014
subst 13920 13950 13923 14005 14015
subst 13920 13923 13911 13947 14016
* 13916 113
* 13918 6229
= 14019 14006
refl 14018
law 14021
subst 14020 113 6419 13481 14022
* 1 6229
= 13913 14024
spec 8621 5 8622
refl 13912
law 14027
subst 14025 475 13916 14026 14028
subst 13915 14018 13917 14023 14029
subst 13915 13917 13911 14017 14030
subst 13914 13912 13911 14031 14028
+ 8340 9153
+ 64 14033
+ 9293 14034
+ 8359 9178
+ 9177 14036
+ 13925 14037
= 14038 1
+ 9293 14033
+ 64 14040
+ 13925 14036
+ 9177 14042
= 14043 9196
= 14042 1
+ 9293 9153
+ 8340 14046
+ 13925 9178
+ 8359 14048
= 14049 8386
+ 13925 1
+ 1 13925
= 14051 14052
spec 15 9293 1197
spec 14053 9153 14054
refl 14047
law 14056
subst 14050 14046 13909 14055 14057
+ 13925 8386
+ 8359 14051
= 14059 14060
* 364 519
+ 14062 8
+ 14062 1
+ 5 14064
= 14063 14065
all 14066
spec 34 9293 1197
spec 14067 8340 14068
spec 14061 9153 14069
subst 14045 14047 13910 14058 14070
refl 14041
law 14072
subst 14044 14040 13910 14071 14073
+ 13925 9196
+ 9177 14051
= 14075 14076
spec 14067 64 14068
spec 14077 14033 14078
subst 14039 14041 13911 14074 14079
* 475 1
+ 9153 14081
+ 9293 14082
+ 13925 13899
= 14084 14051
= 13899 1
+ 64 8340
+ 9153 14087
+ 9177 8359
+ 9178 14089
= 14090 1
+ 9153 8340
+ 64 14092
+ 9178 8359
+ 9177 14094
= 14095 9196
spec 11382 8340 11383
refl 14093
law 14098
subst 14096 14092 14033 14097 14099
+ 9178 9196
= 14101 13943
spec 11561 64 11562
spec 14102 8340 14103
subst 14091 14093 14034 14100 14104
= 13899 10511
= 13898 1
* 13916 1
* 13918 5
= 14109 1
+ 59 8675
+ 69 8997
= 14112 1
+ 64 8675
+ 9177 8997
= 14115 9196
refl 14114
law 14117
subst 14116 8675 8340 9006 14118
= 14112 9010
refl 14111
law 14121
subst 14120 59 64 10571 14122
subst 14113 14114 14087 14119 14123
spec 14008 1 14014
subst 14110 14111 14087 14124 14125
= 13898 64
refl 14081
law 14128
subst 14127 475 13916 14026 14129
subst 14107 14108 14087 14126 14130
refl 14082
law 14132
subst 14106 14081 14087 14131 14133
subst 14086 14088 14034 14105 14134
refl 14083
law 14136
subst 14085 14082 14034 14135 14137
+ 1 13899
= 13900 14139
+ 13874 14082
refl 14141
law 14142
subst 14140 13874 9293 13965 14143
subst 13908 14083 14035 14138 14144
subst 13908 14035 13911 14080 14145
subst 13908 13911 13912 14032 14146
subst 13902 113 17 13907 14147
subst 13892 475 127 13897 14148
mp 13888 13889 14149
intro 14150
mp 13885 1197 14151
intro 14152
gen 14153
mp 116 1197 14154
intro 14155
dne 14156
mp 13879 1197 14157
intro 14158
gen 14159
mp 131 1197 14160
intro 14161
dne 14162
intro 14163
intro 14164
gen 14165
gen 14166
gen 14167
gen 14168
mp 158 13873 14169
intro 14170
+ 364 112
+ 14172 1
= 14173 133
imp 14174 89
all 14175
imp 14176 89
+ 512 127
+ 14178 1
= 14179 14172
imp 14180 89
all 14181
imp 14182 89
+ 14172 8
= 14184 133
spec 14181 8 1197
+ 14178 18
= 14187 6419
+ 8300 1
= 14187 14189
= 14187 1
+ 112 364
+ 5 14192
+ 1 14193
+ 475 113
+ 8300 6229
= 1 14196
= 14196 1
+ 13916 6419
+ 13918 13838
= 14200 1
+ 1 14192
+ 5 14202
spec 32 14192 8785
+ 364 6419
+ 5 14205
+ 512 13838
+ 17 14207
= 14208 25
= 14207 1
+ 1 14172
+ 5 14178
= 14212 8
spec 8621 112 8622
refl 14211
law 14215
subst 14213 14172 14192 14214 14216
+ 512 8
+ 5 3996
= 14218 14219
+ 519 8
+ 5 4001
= 14221 14222
all 14223
spec 34 364 1197
spec 14224 1 14225
spec 14220 112 14226
subst 14210 14211 14202 14217 14227
refl 14206
law 14229
subst 14209 14205 14202 14228 14230
+ 13918 1
+ 17 3996
= 14232 14233
spec 8416 364 8417
spec 14234 6419 14235
subst 14201 14206 14203 14231 14236
subst 14201 14203 14194 14204 14237
+ 13916 113
+ 13918 6229
= 14240 14232
refl 14239
law 14242
subst 14241 113 6419 13481 14243
+ 1 6229
= 14196 14245
refl 14195
law 14247
subst 14246 475 13916 14026 14248
subst 14198 14239 14199 14244 14249
subst 14198 14199 14194 14238 14250
subst 14197 14195 14194 14251 14248
+ 14192 13
+ 127 512
+ 14254 8468
= 14255 1
+ 1 13916
+ 112 14257
+ 5 13918
+ 127 14259
= 14260 1
+ 112 13916
+ 1 14262
+ 127 13918
+ 5 14264
= 14265 8
+ 127 25
= 14267 13824
spec 8928 5 8929
spec 14268 364 14269
refl 14263
law 14271
subst 14266 14262 14193 14270 14272
spec 8938 13916 8939
subst 14261 14263 14194 14273 14274
+ 364 13
+ 112 14276
+ 512 8468
+ 127 14278
= 14279 128
= 14278 1
+ 1 475
+ 5 8300
= 14283 8
refl 14282
law 14285
subst 14284 475 13916 14026 14286
spec 14220 5 14226
subst 14281 14282 14257 14287 14288
refl 14277
law 14290
subst 14280 14276 14257 14289 14291
+ 14254 1
+ 127 3996
= 14293 14294
+ 475 1
= 14296 8925
all 14297
spec 23 112 1197
spec 14298 364 14299
spec 14295 13 14300
subst 14256 14277 14258 14292 14301
subst 14256 14258 14194 14275 14302
+ 14192 8
+ 14254 18
= 14305 14293
refl 14304
law 14307
subst 14306 8 13 8727 14308
+ 1 18
= 14187 14310
refl 14184
law 14312
subst 14311 14172 14192 14214 14313
subst 14191 14304 14253 14309 14314
subst 14191 14253 14194 14303 14315
subst 14191 14194 14195 14252 14316
subst 14190 113 17 13907 14317
subst 14188 475 127 13897 14318
mp 14185 14186 14319
intro 14320
mp 14183 1197 14321
intro 14322
gen 14323
mp 116 1197 14324
intro 14325
dne 14326
mp 14177 1197 14327
intro 14328
gen 14329
mp 131 1197 14330
intro 14331
dne 14332
intro 14333
intro 14334
gen 14335
gen 14336
gen 14337
gen 14338
mp 145 14171 14339
intro 14340
= 8936 17
spec 13241 8 1197
+ 364 18
= 14344 1
= 14344 13
= 1 6105
subst 14347 6229 112 1197 6236
subst 971 112 6229 14348 3620
+ 1 13838
+ 6105 5
= 1 14351
= 14351 1
+ 6416 5
= 14354 1
+ 5 7293
spec 32 127 8785
+ 17 475
= 14358 25
spec 8692 1 8693
refl 8937
law 14361
subst 14359 128 7293 14360 14362
+ 6416 1
+ 17 1405
= 14364 14365
spec 8416 127 8417
spec 14366 1 14367
subst 14355 8937 14356 14363 14368
subst 14355 14356 14350 14357 14369
= 14351 13
spec 8692 5 8693
refl 9245
law 14373
subst 14371 6229 13838 14372 14374
subst 14353 13847 14350 14370 14375
subst 14352 9245 14350 14376 14374
+ 127 13
+ 364 8468
= 14379 1
+ 5 6105
= 14381 8
refl 14245
law 14383
subst 14382 6229 13838 14372 14384
all 14220
spec 34 127 1197
spec 14386 1 14387
spec 8927 5 14388
subst 14380 14245 14350 14385 14389
= 14344 1405
refl 8936
law 14392
subst 14391 8 13 8727 14393
subst 14345 14378 14350 14390 14394
subst 14345 14350 9245 14377 14395
subst 14346 6229 112 14349 14396
subst 14345 113 17 13907 14397
mp 14342 14343 14398
intro 14399
mp 13243 1197 14400
intro 14401
gen 14402
mp 116 1197 14403
intro 14404
dne 14405
mp 7972 1197 14406
intro 14407
gen 14408
mp 116 1197 14409
intro 14410
dne 14411
intro 14412
intro 14413
gen 14414
gen 14415
gen 14416
mp 126 14341 14417
intro 14418
= 11092 1
spec 106 0 1197
= 11094 1
subst 14422 5 1 1197 11098
mp 14420 14421 14423
intro 14424
intro 14425
gen 14426
gen 14427
mp 111 14419 14428
intro 14429
= 11119 193
spec 100 51 1197
= 1 6
subst 14433 193 216 11138 13634
subst 11123 216 193 14434 11121
mp 14431 14432 14435
intro 14436
gen 14437
mp 103 14430 14438
intro 14439
spec 95 1 1197
spec 3 1 1197
mp 3 14441 14442
intro 14443
gen 14444
mp 98 14440 14445
intro 14446
= 11124 1
spec 90 0 1197
mp 14448 14449 11128
intro 14450
gen 14451
mp 93 14447 14452
intro 14453
* 69 193
* 5 193
* 17 14456
= 14455 14457
imp 84 14458
all 14459
* 59 0
* 1 0
* 5 14462
= 14461 14463
ind 84
* 69 0
= 14466 1
* 5 0
* 17 0
= 14469 70
= 1 14468
mul0 1
law 14472
refl 14462
law 14474
subst 14471 14462 0 14473 14475
refl 14468
law 14477
subst 14470 0 14462 14476 14478
= 1 14469
mul0 5
law 14481
subst 14480 14468 0 14482 14478
subst 3555 14468 14463 14479 14483
mul0 59
law 14485
subst 14467 0 14463 14484 14486
mp 14464 14465 14487
* 348 6
= 14489 1
+ 82 69
* 348 5
+ 14492 348
= 14493 1
+ 83 69
+ 11812 348
= 14496 1
+ 59 5
* 17 14498
+ 69 17
* 112 14500
= 14501 238
* 17 6
= 1 14503
mulS 5 1
law 14505
refl 14456
law 14507
subst 14504 14456 14498 14506 14508
refl 14499
law 14510
subst 14502 14498 14456 14509 14511
= 1 14501
+ 69 1
* 112 14514
+ 11812 238
= 14515 14516
spec 9381 59 9382
spec 14517 5 14518
subst 14513 14499 14495 14519 14511
subst 14497 14499 14457 14512 14520
= 14493 10876
refl 14491
law 14523
subst 14522 82 83 1197 14524
subst 14494 14495 14457 14521 14525
mulS 69 1
law 14527
subst 14490 14491 14457 14526 14528
intro 14529
gen 14530
mp 14460 14488 14531
gen 14532
gen 14533
mp 87 14454 14534
intro 14535
+ 112 17
* 14537 5
= 14538 1
* 1 18
* 5 14537
= 14541 1
+ 10479 64
+ 9153 9177
= 14544 1
+ 70 64
+ 148 9177
+ 148 1
= 14547 14548
spec 66 1 1197
spec 65 5 14550
refl 14546
law 14552
subst 14549 64 59 14551 14553
+ 1 9177
= 14544 14555
spec 65 17 14550
refl 14543
law 14558
subst 14556 10479 70 14557 14559
subst 14545 14546 77 14554 14560
* 5 113
+ 9153 59
= 14562 14563
spec 73 17 8564
spec 14564 5 14565
subst 14542 14543 77 14561 14566
* 14537 1
* 1 14537
= 14568 14569
spec 66 18 1197
spec 14570 1 14571
subst 14539 14540 77 14567 14572
gen 14573
gen 14574
gen 14575
mp 81 14536 14576
intro 14577
* 17 13658
* 17 193
+ 69 14580
= 14579 14581
imp 72 14582
all 14583
* 5 11124
+ 59 14468
= 14585 14586
ind 72
* 17 11092
= 14589 1
= 69 1
+ 59 0
+ 69 0
= 14593 14514
refl 14592
law 14595
subst 14594 0 14468 14483 14596
= 1 14593
add0 59
law 14599
subst 14598 14592 59 14600 14596
subst 14591 14592 14586 14597 14601
= 14589 70
refl 14585
law 14604
subst 14603 11124 1 11128 14605
subst 14590 59 14586 14602 14606
mp 14587 14588 14607
* 112 13672
= 14609 1
* 17 9
s 18
* 112 14612
= 14613 1
+ 68 17
* 112 18
+ 14616 112
= 14617 1
+ 71 17
+ 348 148
+ 14620 112
= 14621 1
+ 70 17
+ 69 14623
+ 148 112
+ 348 14625
+ 348 1
= 14626 14627
* 112 6
= 1 14629
mulS 17 1
law 14631
refl 14580
law 14633
subst 14630 14580 14623 14632 14634
refl 14624
law 14636
subst 14628 14623 14580 14635 14637
+ 14620 1
+ 348 14548
= 14639 14640
+ 9148 5
+ 14642 1
+ 9148 8
= 14643 14644
all 14645
spec 23 69 1197
spec 14646 70 14647
spec 14641 17 14648
subst 14622 14624 14581 14638 14649
= 14617 6419
refl 14615
law 14652
subst 14651 68 71 1197 14653
subst 14618 14619 14581 14650 14654
mulS 17 8
law 14656
subst 14614 14615 14581 14655 14657
= 14609 238
addS 5 1
law 14660
refl 14579
law 14662
subst 14659 13658 9 14661 14663
subst 14610 14611 14581 14658 14664
intro 14665
gen 14666
mp 14584 14608 14667
gen 14668
gen 14669
mp 75 14578 14670
intro 14671
= 14456 12677
imp 65 14673
all 14674
= 14462 48
ind 65
= 14468 1
* 0 5
= 1 14679
spec 49 1 1197
refl 48
law 14682
subst 14680 48 0 14681 14683
subst 14678 0 48 14684 14473
mp 14676 14677 14685
= 14503 1
= 14500 1
+ 64 5
* 6 17
= 1 14690
spec 62 1 1197
spec 61 5 14692
refl 12677
law 14694
subst 14691 12677 14689 14693 14695
= 14500 42
refl 14498
law 14698
subst 14697 59 64 1197 14699
subst 14688 14689 12677 14696 14700
subst 14687 14498 12677 14701 14506
intro 14702
gen 14703
mp 14675 14686 14704
gen 14705
mp 67 14672 14706
intro 14707
* 6 193
+ 14456 193
= 14709 14710
imp 61 14711
all 14712
+ 14462 0
= 12796 14714
ind 61
= 12800 1
+ 14468 0
= 1 14718
add0 14462
law 14720
refl 14714
law 14722
subst 14719 14714 14462 14721 14723
subst 3555 14462 14714 14724 14476
subst 14717 0 14714 14725 12804
mp 14715 14716 14726
* 168 6
= 14728 1
+ 11346 168
= 14730 1
+ 60 6
+ 69 5
+ 14733 168
= 14734 1
+ 60 5
s 14736
+ 14733 17
s 14738
= 14739 1
+ 14498 1
s 14741
+ 14500 5
s 14743
= 14744 1
+ 14498 193
+ 14500 6
= 14747 13660
refl 14746
law 14749
subst 14748 14498 14456 14509 14750
= 1 14747
addS 14498 1
law 14753
subst 14752 14746 14742 14754 14750
subst 14745 14746 14710 14751 14755
= 14739 193
+ 14733 1
+ 14514 5
= 14758 14759
+ 445 1
+ 14627 5
= 14761 14762
all 14763
spec 29 59 1197
spec 14764 1 14765
spec 14760 5 14766
refl 14737
law 14768
subst 14757 14736 14741 14767 14769
subst 14740 14742 14710 14756 14770
addS 60 5
law 14772
subst 14735 14737 14710 14771 14773
= 14730 13664
subst 14775 58 60 1197 12928
subst 14731 14732 14710 14774 14776
mulS 6 1
law 14778
subst 14729 12926 14710 14777 14779
intro 14780
gen 14781
mp 14713 14727 14782
gen 14783
mp 63 14708 14784
intro 14785
* 51 193
= 14787 193
imp 56 14788
all 14789
* 51 0
= 14791 0
ind 56
mul0 51
law 14794
mp 14792 14793 14795
* 51 6
= 14797 1
+ 55 51
+ 8986 51
= 14800 1
+ 55 0
s 14802
+ 8986 0
s 14804
= 14805 1
s 55
s 8986
= 14808 193
refl 14807
law 14810
subst 14809 55 1 1197 14811
= 14805 193
add0 55
law 14814
refl 14803
law 14816
subst 14813 14802 55 14815 14817
subst 14806 14807 193 14812 14818
addS 55 0
law 14820
subst 14801 14803 193 14819 14821
mulS 51 1
law 14823
subst 14798 14799 193 14822 14824
intro 14825
gen 14826
mp 14790 14796 14827
mp 57 14786 14828
intro 14829
= 8510 1
+ 14462 1
+ 14468 5
= 14833 1
= 14833 13
refl 14832
law 14836
subst 14835 14462 0 14473 14837
subst 14834 2 1 14442 14838
mulS 1 0
law 14840
subst 14831 14832 1 14839 14841
gen 14842
mp 54 14830 14843
intro 14844
* 0 193
= 14846 0
imp 49 14847
all 14848
* 0 0
= 14850 0
ind 49
mul0 0
law 14853
mp 14851 14852 14854
* 0 6
= 14856 1
+ 48 0
+ 14679 0
= 14859 1
add0 48
law 14861
subst 14860 48 0 1197 14862
mulS 0 1
law 14864
subst 14857 14858 0 14863 14865
intro 14866
gen 14867
mp 14849 14855 14868
mp 50 14845 14869
intro 14870
= 113 25
imp 14872 3033
= 128 8
imp 14874 3057
all 14875
spec 40 17 1197
spec 14876 5 14877
spec 14873 1 14878
= 135 1
= 13720 1
spec 14 5 11120
subst 14881 13 8 14882 1197
subst 14880 42 8 14883 13756
mp 36 14879 14884
intro 14885
gen 14886
gen 14887
gen 14888
mp 47 14871 14889
intro 14890
+ 17 193
= 14892 13658
imp 14893 37
imp 38 14894
all 14895
= 11092 11124
imp 14897 104
ind 38
subst 14422 11124 1 11128 1197
subst 2381 11092 1 14900 13677
intro 14901
mp 14898 14899 14902
= 13715 9
inj 25 8
law 14905
+ 112 6
= 14907 1
subst 14908 13658 9 14661 1197
= 1 14907
addS 17 1
law 14911
refl 14892
law 14913
subst 14910 14892 13715 14912 14914
subst 13718 14892 9 14909 14915
mp 14904 14906 14916
mp 36 1197 14917
intro 14918
intro 14919
gen 14920
mp 14896 14903 14921
gen 14922
gen 14923
mp 41 14891 14924
intro 14925
+ 112 18
= 14927 1
+ 14537 5
= 14929 1
+ 8468 1
+ 17 112
+ 14932 1
= 14933 9223
spec 8416 17 8417
spec 14934 1 14935
= 14929 13
spec 6420 5 6421
refl 19
law 14939
subst 14937 18 8468 14938 14940
subst 14930 14931 31 14936 14941
= 1 14929
+ 14537 1
= 14944 9222
spec 9247 5 9248
spec 14945 1 14946
subst 14943 19 20 14947 14940
subst 14928 19 31 14942 14948
gen 14949
gen 14950
gen 14951
mp 35 14926 14952
intro 14953
+ 17 13
+ 135 17
= 1 14956
spec 9247 1 9248
spec 8415 5 14958
refl 26
law 14960
subst 14957 26 14955 14959 14961
= 14927 113
refl 20
law 14964
subst 14963 8 13 8727 14965
subst 14928 14955 26 14962 14966
subst 14930 20 26 14967 14947
gen 14968
gen 14969
gen 14970
mp 30 14954 14971
intro 14972
+ 18 193
+ 17 13658
= 14974 14975
imp 21 14976
all 14977
+ 8 0
+ 5 11124
= 14979 14980
ind 21
+ 18 0
= 14983 1
= 18 25
= 1 11092
refl 11124
law 14987
subst 14986 11124 1 11128 14988
refl 8
law 14990
subst 14985 1 11124 14989 14991
add0 8
law 14993
subst 14984 8 14980 14992 14994
mp 14981 14982 14995
+ 14537 6
= 14997 1
s 19
s 14929
= 15000 1
s 20
s 14927
= 15003 1
+ 17 9
+ 112 14612
= 15006 113
= 1 13672
subst 15008 13658 9 14661 13688
refl 15005
law 15010
subst 15007 9 13658 15009 15011
= 1 15006
addS 17 8
law 15014
subst 15013 15005 15002 15015 15011
subst 15004 15005 14975 15012 15016
= 15000 193
refl 14999
law 15019
subst 15018 19 20 1197 15020
subst 15001 15002 14975 15017 15021
addS 18 1
law 15023
subst 14998 14999 14975 15022 15024
intro 15025
gen 15026
mp 14978 14996 15027
gen 15028
gen 15029
mp 24 14973 15030
intro 15031
= 13658 11062
imp 14 15033
all 15034
= 11124 2
ind 14
+ 0 5
= 1 15038
refl 2
law 15040
subst 15039 2 1 14442 15041
subst 14420 1 2 15042 11128
mp 15036 15037 15043
= 14612 1
s 13
= 1 11065
spec 11 1 1197
spec 10 5 15048
subst 15047 11062 15046 15049 11140
= 14612 193
refl 9
law 15052
subst 15051 8 13 1197 15053
subst 15045 15046 11062 15050 15054
subst 13673 9 11062 15055 14661
intro 15056
gen 15057
mp 15035 15044 15058
gen 15059
mp 16 15032 15060
intro 15061
+ 6 193
s 13658
= 15063 15064
imp 10 15065
all 15066
+ 193 0
= 15068 11125
ind 10
+ 6 0
= 15071 1
subst 13611 1 11124 14989 13634
add0 193
law 15074
subst 15072 193 11125 15073 15075
mp 15069 15070 15076
+ 168 6
= 15078 1
s 7
s 11068
= 15081 1
s 9
s 14612
= 15084 193
refl 15083
law 15086
subst 15085 9 13658 15009 15087
= 15081 193
refl 15080
law 15090
subst 15089 7 9 1197 15091
subst 15082 15083 15064 15088 15092
addS 6 1
law 15094
subst 15079 15080 15064 15093 15095
intro 15096
gen 15097
mp 15067 15077 15098
gen 15099
mp 12 15062 15100
intro 15101
+ 0 193
= 15103 193
imp 3 15104
all 15105
+ 0 0
= 15107 0
ind 3
add0 0
law 15110
mp 15108 15109 15111
+ 0 6
= 15113 1
s 2
s 15038
= 15116 193
refl 15115
law 15118
subst 15117 2 1 1197 15119
addS 0 1
law 15121
subst 15114 15115 193 15120 15122
intro 15123
gen 15124
mp 15106 15112 15125
mp 4 15102 15126"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 1 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n4 = n5)))))))) → ((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (n5 = n6)))))))) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → ((((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n3) → False)) → False)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → (n4 = n5)))))))) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n5) * n3))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → (n1 = n0)))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n1)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n4 = n5)))))))) → (∃ n4 : Nat, ((n1 + n4) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)))))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (n5 = n6)))))))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → (((∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + n4)))))) → False) → (∃ n5 : Nat, (((Nat.succ n2) + n5) = n3))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n5) * n1))) + n4)))))))) → (∃ n4 : Nat, ((n3 + n4) = n2)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n1)) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → (n4 = n5)))))))) → ((∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n5) * n3))) + n4)))))))) → (n1 = n0))))))))) :=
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
