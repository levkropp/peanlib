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
  peanis_table% "v n2
v n0
+ 0 1
v n3
s 3
* 4 0
v n1
+ 5 6
= 2 7
bot
imp 8 9
all 10
imp 11 9
s 7
+ 13 1
= 14 4
imp 15 9
all 16
imp 17 9
z
= 6 19
imp 18 20
imp 21 9
imp 12 22
imp 23 9
all 24
all 25
all 26"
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
= 8 6
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 1
= 25 5
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 1
= 97 17
imp 98 83
all 99
imp 100 83
= 97 5
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
= 7 5
imp 111 83
all 112
imp 113 83
imp 114 83
all 115
s 17
+ 117 1
= 118 5
imp 119 83
all 120
imp 121 83
imp 88 83
imp 122 123
all 124
all 125
= 1 0
imp 127 83
s 1
= 5 129
imp 130 83
all 131
imp 132 83
imp 128 133
all 134
imp 123 122
imp 92 136
all 137
all 138
= 8 17
imp 140 83
all 141
imp 142 83
imp 143 88
imp 92 144
all 145
all 146
s 96
* 148 17
+ 149 5
s 150
+ 151 1
= 152 148
imp 153 83
all 154
imp 155 83
= 5 0
imp 156 157
= 25 150
imp 159 83
all 160
imp 161 83
hyp
+ 69 1
+ 5 164
* 117 5
+ 166 1
= 165 167
spec 160 164 163
* 96 17
+ 170 5
+ 17 171
= 172 1
* 5 17
+ 5 174
+ 1 175
= 1 150
= 150 1
+ 175 1
* 17 96
+ 17 180
+ 181 5
= 182 1
+ 1 174
+ 5 184
+ 96 8
+ 5 97
= 186 187
all 188
spec 34 5 163
spec 189 1 190
spec 32 174 191
+ 174 1
+ 5 193
+ 180 5
+ 17 195
= 196 25
+ 180 1
+ 1 180
= 198 199
spec 15 174 163
spec 200 1 201
refl 194
law 203
subst 197 193 184 202 204
+ 181 1
+ 17 198
= 206 207
+ 96 5
+ 209 1
= 210 186
all 211
spec 23 5 163
spec 212 174 213
spec 208 1 214
subst 183 194 185 205 215
subst 183 185 176 192 216
= 150 13
= 149 1
+ 51 17
* 220 5
+ 51 96
* 222 17
= 223 1
* 51 5
+ 225 69
* 51 17
+ 227 170
= 228 1
+ 5 69
+ 17 170
= 231 25
* 96 1
* 1 96
= 233 234
spec 66 17 163
spec 235 5 236
refl 230
law 238
subst 232 69 174 237 239
+ 1 170
= 228 241
spec 56 5 163
refl 226
law 244
subst 242 225 5 243 245
subst 229 230 175 240 246
* 222 1
+ 55 233
= 248 249
+ 51 5
* 251 1
+ 55 59
= 252 253
all 254
spec 80 51 163
spec 255 17 256
spec 250 5 257
subst 224 226 175 247 258
* 1 17
= 149 260
= 148 1
+ 17 51
+ 1 96
= 97 264
spec 15 17 163
spec 265 51 266
+ 96 51
= 1 268
= 268 1
+ 17 0
s 271
+ 96 0
s 273
= 274 129
add0 17
law 276
refl 272
law 278
subst 275 271 17 277 279
addS 17 0
law 281
subst 270 272 117 280 282
refl 263
law 284
subst 269 263 117 283 285
subst 262 263 220 267 286
refl 166
law 288
subst 261 117 220 287 289
subst 219 221 175 259 290
refl 167
law 292
subst 218 166 175 291 293
subst 178 179 176 217 294
subst 177 167 176 295 293
= 172 25
= 171 1
= 171 13
refl 164
law 300
subst 299 69 174 237 301
subst 298 193 184 202 302
refl 165
law 304
subst 297 164 184 303 305
subst 173 185 176 192 306
subst 173 176 167 296 307
mp 168 169 308
intro 309
mp 162 163 310
imp 157 83
= 17 129
imp 313 83
all 314
spec 134 5 163
mp 312 316 163
= 17 0
v n4
s 319
+ 320 1
* 320 96
+ 322 17
= 321 323
imp 324 83
all 325
imp 326 83
+ 323 1
= 328 320
imp 329 83
all 330
imp 331 83
= 150 148
s 323
+ 334 1
= 335 320
imp 336 83
all 337
imp 338 83
v n5
s 340
* 341 319
+ 342 96
s 343
+ 344 1
= 345 5
imp 346 83
all 347
imp 348 83
= 323 1
imp 350 83
imp 349 351
spec 125 150 163
spec 352 148 353
mp 339 354 163
+ 343 1
= 356 5
imp 357 83
all 358
imp 359 83
= 8 343
imp 361 83
all 362
imp 363 83
imp 364 350
imp 360 365
spec 146 150 163
spec 366 148 367
mp 332 368 163
mp 327 369 163
mp 333 355 370
intro 371
= 328 334
imp 373 83
all 374
imp 375 83
= 356 344
imp 377 83
all 378
imp 379 83
imp 349 360
imp 380 381
v n6
s 383
* 384 340
+ 385 319
+ 386 1
= 387 17
imp 388 83
all 389
imp 390 83
= 387 5
imp 392 83
all 393
imp 394 83
imp 92 395
imp 391 396
all 397
spec 109 150 163
spec 398 151 399
spec 382 148 400
spec 86 150 163
mp 376 401 402
mp 339 403 163
mp 332 372 404
intro 405
dne 406
intro 407
* 148 1
+ 409 5
+ 148 410
= 411 150
spec 325 410 163
* 320 5
+ 414 17
+ 320 415
* 320 1
+ 417 17
= 416 418
= 1 96
refl 17
law 421
subst 420 17 129 163 422
= 416 1
+ 5 96
+ 234 425
+ 1 426
+ 51 427
* 148 129
+ 429 5
* 320 6
+ 431 17
= 1 432
= 432 1
+ 234 96
+ 1 435
+ 51 436
+ 437 5
* 5 319
+ 439 319
+ 5 440
+ 51 441
+ 442 17
= 443 1
+ 436 5
+ 51 445
+ 441 17
+ 51 447
+ 51 1
= 448 449
= 447 1
+ 435 5
+ 1 452
+ 440 17
+ 5 454
= 455 8
= 454 1
+ 234 209
+ 319 17
+ 439 459
+ 439 1
= 460 461
+ 319 1
+ 1 319
= 463 464
spec 15 96 163
spec 465 5 466
refl 458
law 468
subst 462 209 425 467 469
+ 440 1
+ 439 463
= 471 472
* 17 340
+ 474 5
+ 475 1
+ 474 8
= 476 477
all 478
spec 23 234 163
spec 479 96 480
spec 473 5 481
subst 457 458 426 470 482
refl 453
law 484
subst 456 452 426 483 485
+ 441 1
+ 5 471
= 487 488
spec 23 1 163
spec 22 435 490
spec 489 5 491
subst 451 453 427 486 492
refl 446
law 494
subst 450 445 427 493 495
+ 442 1
+ 51 487
= 497 498
+ 251 1
+ 51 8
= 500 501
all 502
spec 23 51 163
spec 503 436 504
spec 499 5 505
subst 444 446 428 496 506
= 432 42
= 431 1
* 222 449
+ 51 319
* 511 251
= 512 1
+ 449 435
spec 503 1 504
spec 502 435 515
* 51 449
* 96 449
+ 517 518
* 51 251
* 319 251
+ 520 521
= 522 1
+ 449 518
+ 251 521
= 525 500
= 521 1
+ 96 234
spec 465 234 466
* 96 51
+ 530 233
* 319 51
* 319 5
+ 532 533
= 534 1
+ 96 233
+ 319 533
= 537 463
* 319 1
* 1 319
= 539 540
spec 66 96 163
spec 541 1 542
refl 536
law 544
subst 538 233 234 543 545
+ 1 533
= 534 547
spec 53 96 163
refl 531
law 550
subst 548 530 96 549 551
subst 535 536 528 546 552
* 319 449
+ 532 539
= 554 555
* 340 8
* 340 5
* 340 1
+ 558 559
= 557 560
all 561
spec 74 96 163
spec 562 51 563
spec 556 1 564
subst 527 531 528 553 565
subst 527 528 435 529 566
refl 524
law 568
subst 526 518 435 567 569
+ 1 521
= 522 571
= 520 1
* 51 51
+ 574 55
+ 574 225
= 576 1
+ 51 55
+ 51 225
= 579 449
spec 56 1 163
refl 578
law 582
subst 580 55 1 581 583
+ 1 225
= 576 585
spec 56 51 163
refl 575
law 588
subst 586 574 51 587 589
subst 577 578 449 584 590
= 517 575
* 51 8
+ 225 55
= 593 594
all 595
spec 74 51 163
spec 596 51 597
spec 592 1 598
subst 573 575 449 591 599
refl 519
law 601
subst 572 517 449 600 602
subst 523 524 514 570 603
* 511 1
+ 55 539
= 605 606
spec 255 96 256
spec 607 449 608
subst 513 519 514 604 609
subst 513 514 437 516 610
* 222 129
* 511 6
= 613 605
= 6 1
+ 1 51
spec 15 1 163
spec 14 51 617
+ 5 51
= 1 619
= 619 1
+ 1 0
s 622
+ 5 0
s 624
= 625 129
add0 1
law 627
refl 623
law 629
subst 626 622 1 628 630
addS 1 0
law 632
subst 621 623 129 631 633
refl 616
law 635
subst 620 616 129 634 636
subst 615 616 449 618 637
refl 612
law 639
subst 614 129 449 638 640
* 1 6
= 431 642
= 320 1
spec 465 51 466
+ 319 51
= 1 646
= 646 1
+ 319 0
s 649
= 650 129
add0 96
law 652
refl 274
law 654
subst 651 273 96 653 655
addS 96 0
law 657
subst 648 274 148 656 658
refl 268
law 660
subst 647 268 148 659 661
subst 644 268 222 645 662
refl 429
law 664
subst 643 148 222 663 665
subst 509 612 510 641 666
subst 509 510 437 611 667
refl 430
law 669
subst 508 429 437 668 670
subst 434 438 428 507 671
subst 433 430 428 672 670
+ 234 5
+ 1 674
+ 222 675
+ 439 17
+ 5 677
+ 511 678
= 679 1
+ 96 675
+ 51 681
+ 319 678
+ 51 683
= 684 449
= 683 1
+ 96 674
+ 1 687
+ 319 677
+ 5 689
= 690 8
= 689 1
+ 319 461
= 693 472
+ 340 8
+ 340 1
+ 5 696
= 695 697
all 698
spec 34 96 163
spec 699 234 700
spec 694 5 701
subst 692 458 426 470 702
refl 688
law 704
subst 691 687 426 703 705
+ 319 8
+ 5 463
= 707 708
spec 699 1 700
spec 709 674 710
subst 686 688 427 706 711
refl 682
law 713
subst 685 681 427 712 714
+ 511 1
+ 51 463
= 716 717
spec 503 96 504
spec 718 675 719
subst 680 682 428 715 720
+ 222 410
+ 511 415
= 723 716
= 415 1
+ 1 234
+ 726 5
+ 5 439
+ 728 1
+ 5 461
= 729 730
spec 22 234 490
spec 731 5 732
= 415 42
= 414 1
* 511 5
= 736 1
+ 225 533
= 738 1
+ 1 233
+ 5 533
= 741 8
refl 740
law 743
subst 742 233 234 543 744
= 738 547
refl 249
law 747
subst 746 55 1 581 748
subst 739 740 726 745 749
spec 607 1 608
subst 737 249 726 750 751
= 414 64
refl 409
law 754
subst 753 148 222 663 755
subst 735 248 726 752 756
refl 410
law 758
subst 734 409 726 757 759
subst 725 727 675 733 760
refl 722
law 762
subst 724 410 675 761 763
+ 1 415
= 416 765
refl 411
law 767
subst 766 148 222 663 768
subst 424 722 676 764 769
subst 424 676 428 721 770
subst 424 428 430 673 771
subst 419 129 17 423 772
mp 412 413 773
intro 774
mp 327 408 775
mp 318 163 776
intro 777
gen 778
mp 315 317 779
intro 780
dne 781
mp 157 163 782
intro 783
mp 157 163 163
intro 785
mp 312 784 786
intro 787
dne 788
intro 789
mp 158 311 790
intro 791
gen 792
gen 793
gen 794
intro 795
= 118 17
imp 797 83
all 798
imp 799 83
spec 115 5 163
+ 148 1
= 802 17
imp 803 83
all 804
imp 805 83
= 802 5
imp 807 83
all 808
imp 809 83
imp 92 810
imp 806 811
= 321 17
imp 813 83
all 814
imp 815 83
= 321 5
imp 817 83
all 818
imp 819 83
imp 92 820
imp 816 821
all 822
spec 109 6 163
spec 823 1 824
spec 812 5 825
= 17 1
imp 827 83
imp 828 810
imp 105 829
spec 138 5 163
spec 830 1 831
mp 92 832 163
mp 123 833 163
mp 122 826 834
mp 143 835 163
mp 800 801 836
intro 837
dne 838
intro 839
intro 840
gen 841
gen 842
mp 147 796 843
intro 844
spec 134 1 163
mp 128 846 163
= 321 96
imp 848 83
all 849
imp 850 83
spec 849 1 163
+ 320 5
= 853 1
= 1 459
refl 209
law 856
subst 855 209 17 163 857
subst 420 17 209 858 422
= 853 463
= 1 17
refl 5
law 862
subst 861 5 129 163 863
+ 51 264
+ 96 129
+ 319 6
= 1 867
= 867 1
+ 96 449
+ 319 251
= 871 1
+ 51 97
+ 319 5
+ 51 874
= 875 449
spec 465 1 466
refl 873
law 878
subst 876 97 264 877 879
+ 319 449
= 881 717
spec 699 51 700
spec 882 1 883
subst 872 873 865 880 884
= 867 463
refl 866
law 887
subst 886 129 449 638 888
subst 869 870 865 885 889
subst 868 866 865 890 888
+ 222 1
+ 511 5
= 893 1
spec 718 1 719
subst 894 873 865 880 895
= 853 13
refl 802
law 898
subst 897 148 222 663 899
subst 854 892 865 896 900
subst 854 865 866 891 901
subst 860 129 5 864 902
subst 854 209 17 859 903
mp 803 852 904
intro 905
mp 851 163 906
intro 907
gen 908
mp 132 847 909
intro 910
dne 911
mp 806 163 912
intro 913
= 96 1
= 96 97
= 1 5
refl 1
law 918
subst 917 1 0 163 919
= 1 273
refl 271
law 922
subst 921 271 17 277 923
subst 916 0 1 920 924
subst 915 25 5 163 925
mp 37 163 926
intro 927
dne 928
mp 806 163 929
intro 930
mp 128 914 931
intro 932
dne 933
mp 806 163 934
intro 935
gen 936
mp 91 163 937
intro 938
dne 939
intro 940
intro 941
gen 942
gen 943
mp 139 845 944
intro 945
= 129 0
imp 947 83
= 6 129
imp 949 83
all 950
imp 951 83
imp 948 952
imp 134 953
all 954
= 0 0
imp 956 83
= 0 129
imp 958 83
all 959
imp 960 83
imp 957 961
ind 134
refl 0
law 964
mp 956 163 965
intro 966
dne 967
intro 968
mp 962 963 969
= 129 129
spec 950 1 163
refl 129
law 973
mp 971 972 974
intro 975
intro 976
intro 977
gen 978
mp 955 970 979
mp 135 946 980
intro 981
mp 122 826 163
spec 94 1 163
spec 93 5 984
subst 861 5 1 163 863
mp 917 985 986
mp 143 983 987
mp 800 801 988
intro 989
intro 990
gen 991
gen 992
mp 126 982 993
intro 994
nz 1
law 996
+ 5 129
= 998 624
+ 1 6
= 1000 622
= 6 0
imp 1001 1002
+ 1 117
= 1004 13
= 117 5
imp 1005 1006
all 1007
spec 46 129 163
spec 1008 0 1009
spec 1003 5 1010
+ 17 6
= 1012 1
+ 117 5
= 1014 1
= 1 271
add0 5
law 1017
refl 624
law 1019
subst 1016 624 5 1018 1020
subst 1015 5 624 1021 163
+ 51 13
= 1 1014
+ 220 5
= 1025 1
+ 51 18
= 1027 449
= 25 42
spec 15 5 163
spec 1029 1 1030
refl 501
law 1032
subst 1028 8 13 1031 1033
+ 220 1
+ 51 25
= 1035 1036
spec 503 5 504
spec 1037 1 1038
subst 1026 501 1023 1034 1039
= 1014 13
= 117 1
spec 1029 51 1030
= 1 263
= 263 1
= 272 129
refl 625
law 1047
subst 1046 624 5 1018 1048
addS 5 0
law 1050
subst 1045 625 6 1049 1051
refl 619
law 1053
subst 1044 619 6 1052 1054
subst 1042 619 251 1043 1055
refl 7
law 1057
subst 1041 6 251 1056 1058
subst 1015 500 1023 1040 1059
subst 1024 7 1023 1060 1058
+ 5 449
+ 17 251
= 1063 1
+ 17 449
= 1065 1036
spec 189 51 190
spec 1066 1 1067
subst 1064 501 1023 1034 1068
= 1012 25
refl 998
law 1071
subst 1070 129 449 638 1072
subst 1013 1062 1023 1069 1073
subst 1013 1023 7 1061 1074
subst 1013 7 624 1022 1075
mp 999 1011 1076
mp 947 997 1077
mp 83 163 1078
intro 1079
gen 1080
mp 113 163 1081
intro 1082
dne 1083
intro 1084
gen 1085
mp 116 995 1086
intro 1087
= 463 17
imp 1089 83
all 1090
imp 1091 83
= 696 96
imp 1093 83
all 1094
imp 1095 83
= 707 17
spec 1094 8 163
+ 340 18
= 1099 1
= 1 874
refl 97
law 1102
subst 1101 97 17 163 1103
subst 420 17 97 1104 422
= 1099 13
= 1 319
+ 340 17
= 1 1108
refl 874
law 1110
subst 1109 874 96 163 1111
refl 96
law 1113
subst 1107 96 874 1112 1114
+ 5 319
+ 1 1116
+ 874 1
+ 1108 5
= 1 1119
= 1119 1
+ 1116 1
+ 17 340
+ 1123 5
= 1124 1
+ 5 464
spec 32 319 191
+ 340 5
+ 17 1128
= 1129 25
+ 1 340
= 696 1131
spec 15 319 163
spec 1132 1 1133
refl 708
law 1135
subst 1130 463 464 1134 1136
+ 1123 1
+ 17 696
= 1138 1139
spec 212 319 213
spec 1140 1 1141
subst 1125 708 1126 1137 1142
subst 1125 1126 1117 1127 1143
= 1119 13
spec 1132 5 1133
refl 1118
law 1147
subst 1145 874 1116 1146 1148
subst 1121 1122 1117 1144 1149
subst 1120 1118 1117 1150 1148
+ 319 13
+ 5 17
+ 340 1153
= 1154 1
+ 1 874
+ 5 1108
= 1157 8
refl 1156
law 1159
subst 1158 874 1116 1146 1160
+ 383 8
+ 383 1
+ 5 1163
= 1162 1164
all 1165
spec 34 319 163
spec 1166 1 1167
spec 698 5 1168
subst 1155 1156 1117 1161 1169
= 1099 696
refl 707
law 1172
subst 1171 8 13 1031 1173
subst 1100 1152 1117 1170 1174
subst 1100 1117 1118 1151 1175
subst 1106 874 96 1115 1176
subst 1100 97 17 1105 1177
mp 1097 1098 1178
intro 1179
mp 1096 163 1180
intro 1181
gen 1182
mp 100 163 1183
intro 1184
dne 1185
mp 1092 163 1186
intro 1187
gen 1188
mp 100 163 1189
intro 1190
dne 1191
intro 1192
intro 1193
gen 1194
gen 1195
gen 1196
mp 110 1088 1197
intro 1198
= 624 1
spec 90 0 163
= 271 1
subst 1202 5 1 163 1018
mp 1200 1201 1203
intro 1204
intro 1205
gen 1206
gen 1207
mp 95 1199 1208
intro 1209
= 616 129
spec 84 51 163
= 1 6
subst 1213 129 449 638 974
subst 621 449 129 1214 618
mp 1211 1212 1215
intro 1216
gen 1217
mp 87 1210 1218
intro 1219
+ 96 17
* 1221 5
= 1222 1
* 1 18
* 5 1221
= 1225 1
+ 260 64
* 5 96
+ 1228 174
= 1229 1
+ 70 64
* 96 5
+ 1232 174
+ 1232 1
= 1233 1234
spec 66 1 163
spec 65 5 1236
refl 1231
law 1238
subst 1235 64 59 1237 1239
= 1229 184
spec 65 17 1236
refl 1227
law 1243
subst 1241 260 70 1242 1244
subst 1230 1231 77 1240 1245
* 5 97
+ 1228 59
= 1247 1248
spec 74 1 163
spec 73 17 1250
spec 1249 5 1251
subst 1226 1227 77 1246 1252
* 1221 1
* 1 1221
= 1254 1255
spec 66 18 163
spec 1256 1 1257
subst 1223 1224 77 1253 1258
gen 1259
gen 1260
gen 1261
mp 81 1220 1262
intro 1263
* 17 998
* 17 129
+ 69 1266
= 1265 1267
imp 72 1268
all 1269
* 5 622
* 5 0
+ 59 1272
= 1271 1273
ind 72
* 17 624
= 1276 1
= 69 1
+ 59 0
+ 69 0
= 1280 164
* 17 0
= 1 1282
mul0 5
law 1284
refl 1272
law 1286
subst 1283 1272 0 1285 1287
refl 1279
law 1289
subst 1281 0 1272 1288 1290
= 1 1280
add0 59
law 1293
subst 1292 1279 59 1294 1290
subst 1278 1279 1273 1291 1295
= 1276 70
refl 1271
law 1298
subst 1297 622 1 628 1299
subst 1277 59 1273 1296 1300
mp 1274 1275 1301
* 96 1012
= 1303 1
* 17 9
s 18
* 96 1306
= 1307 1
+ 68 17
* 96 18
+ 1310 96
= 1311 1
+ 71 17
+ 170 1232
+ 1314 96
= 1315 1
+ 70 17
+ 69 1317
+ 1232 96
+ 170 1319
+ 170 1
= 1320 1321
* 96 6
= 1 1323
mulS 17 1
law 1325
refl 1266
law 1327
subst 1324 1266 1317 1326 1328
refl 1318
law 1330
subst 1322 1317 1266 1329 1331
+ 1314 1
+ 170 1234
= 1333 1334
* 319 96
+ 1336 5
+ 1337 1
+ 1336 8
= 1338 1339
all 1340
spec 23 69 163
spec 1341 70 1342
spec 1335 17 1343
subst 1316 1318 1267 1332 1344
= 1311 264
refl 1309
law 1347
subst 1346 68 71 163 1348
subst 1312 1313 1267 1345 1349
mulS 17 8
law 1351
subst 1308 1309 1267 1350 1352
= 1303 233
addS 5 1
law 1355
refl 1265
law 1357
subst 1354 998 9 1356 1358
subst 1304 1305 1267 1353 1359
intro 1360
gen 1361
mp 1270 1302 1362
gen 1363
gen 1364
mp 75 1264 1365
intro 1366
* 5 129
* 129 5
= 1368 1369
imp 65 1370
all 1371
* 1 0
= 1373 48
ind 65
= 1272 1
* 0 5
= 1 1377
spec 49 1 163
refl 48
law 1380
subst 1378 48 0 1379 1381
mul0 1
law 1383
subst 1376 0 48 1382 1384
mp 1374 1375 1385
* 17 6
= 1387 1
+ 59 5
+ 69 17
= 1390 1
+ 64 5
* 6 17
= 1 1393
spec 62 1 163
spec 61 5 1395
refl 1369
law 1397
subst 1394 1369 1392 1396 1398
= 1390 42
refl 1389
law 1401
subst 1400 59 64 163 1402
subst 1391 1392 1369 1399 1403
mulS 5 1
law 1405
subst 1388 1389 1369 1404 1406
intro 1407
gen 1408
mp 1372 1386 1409
gen 1410
mp 67 1367 1411
intro 1412
* 6 129
+ 1368 129
= 1414 1415
imp 61 1416
all 1417
* 129 0
+ 1373 0
= 1419 1420
ind 61
* 6 0
= 1423 1
= 0 1
+ 1272 0
= 1 1426
add0 1373
law 1428
refl 1420
law 1430
subst 1427 1420 1373 1429 1431
= 1 1272
refl 1373
law 1434
subst 1433 1373 0 1384 1435
subst 1425 1373 1420 1432 1436
mul0 129
law 1438
subst 1424 0 1420 1437 1439
mp 1421 1422 1440
* 117 6
= 1442 1
+ 58 6
+ 166 117
= 1445 1
+ 60 6
+ 69 5
+ 1448 117
= 1449 1
+ 60 5
s 1451
+ 1448 17
s 1453
= 1454 1
+ 1389 1
s 1456
+ 1390 5
s 1458
= 1459 1
+ 1389 129
+ 1390 6
= 1462 1000
= 1 1387
refl 1368
law 1465
subst 1464 1368 1389 1406 1466
refl 1461
law 1468
subst 1463 1389 1368 1467 1469
= 1 1462
addS 1389 1
law 1472
subst 1471 1461 1457 1473 1469
subst 1460 1461 1415 1470 1474
= 1454 129
+ 1448 1
+ 164 5
= 1477 1478
+ 171 1
+ 1321 5
= 1480 1481
all 1482
spec 29 59 163
spec 1483 1 1484
spec 1479 5 1485
refl 1452
law 1487
subst 1476 1451 1456 1486 1488
subst 1455 1457 1415 1475 1489
addS 60 5
law 1491
subst 1450 1452 1415 1490 1492
= 1445 1004
refl 1444
law 1495
subst 1494 58 60 163 1496
subst 1446 1447 1415 1493 1497
mulS 6 1
law 1499
subst 1443 1444 1415 1498 1500
intro 1501
gen 1502
mp 1418 1441 1503
gen 1504
mp 63 1413 1505
intro 1506
* 51 129
= 1508 129
imp 56 1509
all 1510
* 51 0
= 1512 0
ind 56
mul0 51
law 1515
mp 1513 1514 1516
* 51 6
= 1518 1
+ 55 51
+ 225 51
= 1521 1
+ 55 0
s 1523
+ 225 0
s 1525
= 1526 1
s 55
s 225
= 1529 129
refl 1528
law 1531
subst 1530 55 1 163 1532
= 1526 129
add0 55
law 1535
refl 1524
law 1537
subst 1534 1523 55 1536 1538
subst 1527 1528 129 1533 1539
addS 55 0
law 1541
subst 1522 1524 129 1540 1542
mulS 51 1
law 1544
subst 1519 1520 129 1543 1545
intro 1546
gen 1547
mp 1511 1517 1548
mp 57 1507 1549
intro 1550
* 5 51
= 1552 1
+ 1373 1
+ 1272 5
= 1555 1
spec 3 1 163
= 1555 13
refl 1554
law 1559
subst 1558 1373 0 1384 1560
subst 1556 2 1 1557 1561
mulS 1 0
law 1563
subst 1553 1554 1 1562 1564
gen 1565
mp 54 1551 1566
intro 1567
* 0 129
= 1569 0
imp 49 1570
all 1571
* 0 0
= 1573 0
ind 49
mul0 0
law 1576
mp 1574 1575 1577
* 0 6
= 1579 1
+ 48 0
+ 1377 0
= 1582 1
add0 48
law 1584
subst 1583 48 0 163 1585
mulS 0 1
law 1587
subst 1580 1581 0 1586 1588
intro 1589
gen 1590
mp 1572 1578 1591
mp 50 1568 1592
intro 1593
= 97 25
= 96 17
imp 1595 1596
= 463 8
= 319 5
imp 1598 1599
all 1600
spec 40 17 163
spec 1601 5 1602
spec 1597 1 1603
= 209 1
= 425 1
spec 14 5 617
subst 1606 13 8 1607 163
spec 265 1 266
subst 1605 42 8 1608 1609
mp 36 1604 1610
intro 1611
gen 1612
gen 1613
gen 1614
mp 47 1594 1615
intro 1616
+ 17 129
= 1618 998
imp 1619 37
imp 38 1620
all 1621
= 624 622
imp 1623 88
ind 38
subst 1202 622 1 628 163
subst 827 624 1 1626 1021
intro 1627
mp 1624 1625 1628
s 25
= 1630 9
inj 25 8
law 1632
s 209
= 1634 1
+ 96 6
= 1636 1
subst 1637 998 9 1356 163
= 1 1636
addS 17 1
law 1640
refl 1618
law 1642
subst 1639 1618 1630 1641 1643
subst 1635 1618 9 1638 1644
mp 1631 1633 1645
mp 36 163 1646
intro 1647
intro 1648
gen 1649
mp 1622 1629 1650
gen 1651
gen 1652
mp 41 1617 1653
intro 1654
+ 96 18
= 1656 1
+ 1221 5
= 1658 1
+ 1153 1
+ 17 96
+ 1661 1
+ 17 97
= 1662 1663
spec 212 17 213
spec 1664 1 1665
= 1658 13
spec 265 5 266
refl 19
law 1669
subst 1667 18 1153 1668 1670
subst 1659 1660 31 1666 1671
= 1 1658
+ 1221 1
+ 96 25
= 1674 1675
= 1118 707
all 1677
spec 23 17 163
spec 1678 5 1679
spec 1676 1 1680
subst 1673 19 20 1681 1670
subst 1657 19 31 1672 1682
gen 1683
gen 1684
gen 1685
mp 35 1655 1686
intro 1687
+ 17 13
+ 209 17
= 1 1690
spec 1678 1 1679
spec 211 5 1692
refl 26
law 1694
subst 1691 26 1689 1693 1695
= 1656 97
refl 20
law 1698
subst 1697 8 13 1031 1699
subst 1657 1689 26 1696 1700
subst 1659 20 26 1701 1681
gen 1702
gen 1703
gen 1704
mp 30 1688 1705
intro 1706
+ 18 129
+ 17 998
= 1708 1709
imp 21 1710
all 1711
+ 8 0
+ 5 622
= 1713 1714
ind 21
+ 18 0
= 1717 1
= 18 25
= 1 624
refl 622
law 1721
subst 1720 622 1 628 1722
refl 8
law 1724
subst 1719 1 622 1723 1725
add0 8
law 1727
subst 1718 8 1714 1726 1728
mp 1715 1716 1729
+ 1221 6
= 1731 1
s 19
s 1658
= 1734 1
s 20
s 1656
= 1737 1
+ 17 9
+ 96 1306
= 1740 97
= 1 1012
subst 1742 998 9 1356 1072
refl 1739
law 1744
subst 1741 9 998 1743 1745
= 1 1740
addS 17 8
law 1748
subst 1747 1739 1736 1749 1745
subst 1738 1739 1709 1746 1750
= 1734 129
refl 1733
law 1753
subst 1752 19 20 163 1754
subst 1735 1736 1709 1751 1755
addS 18 1
law 1757
subst 1732 1733 1709 1756 1758
intro 1759
gen 1760
mp 1712 1730 1761
gen 1762
gen 1763
mp 24 1707 1764
intro 1765
+ 129 5
= 998 1767
imp 14 1768
all 1769
= 622 2
ind 14
+ 0 5
= 1 1773
refl 2
law 1775
subst 1774 2 1 1557 1776
subst 1200 1 2 1777 628
mp 1771 1772 1778
= 1306 1
s 13
+ 6 17
= 1 1782
spec 11 1 163
spec 10 5 1784
refl 1767
law 1786
subst 1783 1767 1781 1785 1787
= 1306 129
refl 9
law 1790
subst 1789 8 13 163 1791
subst 1780 1781 1767 1788 1792
subst 1013 9 1767 1793 1356
intro 1794
gen 1795
mp 1770 1779 1796
gen 1797
mp 16 1766 1798
intro 1799
+ 6 129
s 998
= 1801 1802
imp 10 1803
all 1804
+ 129 0
= 1806 623
ind 10
+ 6 0
= 1809 1
subst 949 1 622 1723 974
add0 129
law 1812
subst 1810 129 623 1811 1813
mp 1807 1808 1814
+ 117 6
= 1816 1
s 7
s 1014
= 1819 1
s 9
s 1306
= 1822 129
refl 1821
law 1824
subst 1823 9 998 1743 1825
= 1819 129
refl 1818
law 1828
subst 1827 7 9 163 1829
subst 1820 1821 1802 1826 1830
addS 6 1
law 1832
subst 1817 1818 1802 1831 1833
intro 1834
gen 1835
mp 1805 1815 1836
gen 1837
mp 12 1800 1838
intro 1839
+ 0 129
= 1841 129
imp 3 1842
all 1843
+ 0 0
= 1845 0
ind 3
add0 0
law 1848
mp 1846 1847 1849
+ 0 6
= 1851 1
s 2
s 1773
= 1854 129
refl 1853
law 1856
subst 1855 2 1 163 1857
addS 0 1
law 1859
subst 1852 1853 129 1858 1860
intro 1861
gen 1862
mp 1844 1850 1863
mp 4 1840 1864"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∀ n3 : Nat, (((n1 + n3) = (((Nat.succ n0) * n1) + n2)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (((Nat.succ n0) * n1) + n2)) + n3) = (Nat.succ n0)) → False)) → False) → (n1 = 0)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = (((Nat.succ n0) * n1) + n2))) ∧ ((∃ n3 : Nat, (((Nat.succ (((Nat.succ n0) * n1) + n2)) + n3) = (Nat.succ n0))) → (n1 = 0)))))) :=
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
