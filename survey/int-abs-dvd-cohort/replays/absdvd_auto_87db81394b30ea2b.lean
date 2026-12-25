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
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
v n1
* 17 2
z
= 18 19
+ 10 2
+ 4 17
= 21 22
v n2
+ 24 17
s 25
+ 26 2
= 27 4
imp 28 6
all 29
imp 30 6
imp 23 31
imp 20 32
imp 16 33
imp 9 34
all 35
all 36
all 37
all 38
all 39"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 25 5
imp 85 80
all 86
imp 87 80
s 17
+ 89 1
= 90 6
imp 91 80
all 92
imp 93 80
imp 88 94
all 95
all 96
= 1 0
imp 98 80
s 1
= 5 100
imp 101 80
all 102
imp 103 80
imp 99 104
all 105
imp 88 80
= 8 17
imp 108 80
all 109
imp 110 80
imp 107 111
all 112
all 113
= 8 0
imp 115 98
all 116
all 117
v n3
+ 119 1
= 120 17
imp 121 80
all 122
imp 123 80
* 17 100
* 5 100
= 125 126
imp 127 37
imp 124 128
all 129
all 130
all 131
all 128
all 133
all 134
= 56 0
= 5 0
imp 99 137
imp 136 138
all 139
all 140
imp 137 80
s 18
+ 143 1
= 144 119
imp 145 80
all 146
imp 147 80
hyp
= 61 0
+ 119 5
v n4
= 151 152
v n5
s 154
+ 155 1
= 156 119
imp 157 80
all 158
+ 119 17
s 160
+ 161 1
= 162 152
imp 163 80
all 164
imp 165 80
+ 152 1
+ 143 167
= 168 119
spec 164 167 149
s 120
+ 154 5
+ 171 172
= 173 152
= 1 17
refl 5
law 176
subst 175 5 0 149 177
+ 119 0
s 179
+ 180 172
= 181 1
+ 100 5
= 181 183
+ 152 17
v n6
= 1 186
+ 154 119
= 1 188
refl 185
law 190
subst 189 185 154 149 191
refl 154
law 193
subst 187 154 185 192 194
+ 17 152
+ 1 196
+ 51 197
s 185
+ 199 1
s 188
+ 201 5
= 1 202
= 202 1
+ 51 196
+ 205 1
+ 119 154
+ 51 207
+ 208 5
= 209 1
+ 196 1
+ 51 211
+ 207 5
+ 51 213
+ 51 1
= 214 215
= 213 1
+ 1 152
+ 17 218
+ 119 8
+ 5 120
= 220 221
+ 152 8
+ 5 167
= 223 224
all 225
spec 34 17 149
spec 226 1 227
spec 222 152 228
+ 17 167
+ 119 172
= 231 120
+ 154 1
+ 1 154
= 233 234
spec 15 152 149
spec 235 1 236
refl 230
law 238
subst 232 167 218 237 239
+ 207 1
+ 119 233
= 241 242
+ 152 5
+ 244 1
= 245 223
all 246
spec 23 17 149
spec 247 152 248
spec 243 1 249
subst 217 230 219 240 250
subst 217 219 197 229 251
refl 212
law 253
subst 216 211 197 252 254
+ 208 1
+ 51 241
= 256 257
+ 51 5
+ 259 1
+ 51 8
= 260 261
all 262
spec 23 51 149
spec 263 196 264
spec 258 1 265
subst 210 212 198 255 266
= 202 13
= 201 1
+ 196 51
+ 207 51
= 271 1
+ 51 152
+ 17 273
+ 119 215
+ 51 120
= 275 276
spec 226 51 227
spec 277 152 278
+ 152 51
+ 17 280
+ 154 51
+ 119 282
= 283 120
spec 235 51 236
refl 281
law 286
subst 284 280 273 285 287
spec 243 51 249
subst 272 281 274 288 289
subst 272 274 205 279 290
s 196
= 1 271
+ 196 0
s 294
+ 207 0
s 296
= 297 100
add0 196
law 299
refl 295
law 301
subst 298 294 196 300 302
addS 196 0
law 304
subst 272 295 292 303 305
refl 270
law 307
subst 293 270 292 306 308
= 201 100
spec 235 17 236
refl 199
law 312
subst 310 185 196 311 313
subst 269 292 270 309 314
subst 269 270 205 291 315
refl 200
law 317
subst 268 199 205 316 318
subst 204 206 198 267 319
subst 203 200 198 320 318
+ 51 17
+ 322 218
+ 51 119
+ 5 154
+ 324 325
= 326 1
+ 51 219
+ 119 325
+ 51 329
= 330 215
refl 328
law 332
subst 331 219 197 229 333
+ 324 1
= 335 276
spec 263 17 264
spec 336 218 337
subst 327 328 198 334 338
+ 322 167
+ 324 172
= 341 335
refl 340
law 343
subst 342 167 218 237 344
+ 1 172
= 181 346
+ 17 0
s 348
= 180 1
+ 17 51
+ 1 119
= 120 352
spec 15 17 149
spec 353 51 354
+ 119 51
= 1 356
= 356 1
= 180 100
add0 17
law 360
refl 349
law 362
subst 359 348 17 361 363
addS 17 0
law 365
subst 358 349 89 364 366
refl 351
law 368
subst 357 351 89 367 369
subst 350 89 351 370 364
subst 350 351 322 355 371
+ 349 167
refl 373
law 374
subst 347 349 322 372 375
subst 182 340 323 345 376
subst 182 323 198 339 377
subst 182 198 200 321 378
subst 184 185 154 195 379
subst 182 156 119 149 380
subst 174 0 5 178 381
mp 169 170 382
intro 383
mp 166 149 384
intro 385
gen 386
mp 159 149 387
intro 388
dne 389
intro 390
= 185 1
= 233 154
= 1 5
refl 1
law 395
subst 394 1 0 149 396
add0 152
law 398
subst 393 0 1 397 399
= 1 172
refl 167
law 402
subst 401 167 151 149 403
subst 392 167 152 400 404
mp 153 391 405
intro 406
spec 140 1 149
spec 139 5 408
mp 150 409 149
mp 142 410 149
mp 98 407 411
intro 412
* 5 17
= 414 1
= 1 66
* 1 17
= 67 417
spec 63 5 149
spec 418 1 419
refl 56
law 421
subst 416 56 61 420 422
subst 415 56 0 149 423
mp 150 413 424
mp 148 149 425
intro 426
= 167 119
s 152
+ 429 1
= 430 119
imp 431 80
all 432
+ 143 233
= 434 119
spec 164 233 149
s 42
+ 186 5
+ 437 438
= 439 152
= 1 119
refl 17
law 442
subst 441 17 0 149 443
+ 0 17
s 445
+ 446 438
= 447 1
= 447 183
= 1 154
+ 186 17
= 1 451
refl 172
law 453
subst 452 172 152 149 454
refl 152
law 456
subst 450 152 172 455 457
+ 1 325
+ 51 459
s 172
+ 461 1
s 451
+ 463 5
= 1 464
= 464 1
+ 51 325
+ 467 1
+ 17 186
+ 51 469
+ 470 5
= 471 1
+ 325 1
+ 51 473
+ 469 5
+ 51 475
= 476 215
= 475 1
+ 5 234
all 222
spec 34 5 149
spec 480 1 481
spec 32 154 482
+ 5 233
+ 17 438
= 485 25
+ 186 1
+ 1 186
= 487 488
spec 15 154 149
spec 489 1 490
refl 484
law 492
subst 486 233 234 491 493
+ 469 1
+ 17 487
= 495 496
+ 151 1
= 498 220
all 499
spec 23 5 149
spec 500 154 501
spec 497 1 502
subst 478 484 479 494 503
subst 478 479 459 483 504
refl 474
law 506
subst 477 473 459 505 507
+ 470 1
+ 51 495
= 509 510
spec 263 325 264
spec 511 1 512
subst 472 474 460 508 513
= 464 13
= 463 1
+ 325 51
+ 469 51
= 518 1
+ 51 154
+ 5 520
+ 17 215
+ 51 25
= 522 523
spec 480 51 481
spec 524 154 525
+ 5 282
+ 186 51
+ 17 528
= 529 25
spec 489 51 490
refl 527
law 532
subst 530 282 520 531 533
spec 497 51 502
subst 519 527 521 534 535
subst 519 521 467 526 536
s 325
= 1 518
+ 325 0
s 540
+ 469 0
s 542
= 543 100
add0 325
law 545
refl 541
law 547
subst 544 540 325 546 548
addS 325 0
law 550
subst 519 541 538 549 551
refl 517
law 553
subst 539 517 538 552 554
= 463 100
spec 489 5 490
refl 461
law 558
subst 556 172 325 557 559
subst 516 538 517 555 560
subst 516 517 467 537 561
refl 462
law 563
subst 515 461 467 562 564
subst 466 468 460 514 565
subst 465 462 460 566 564
+ 259 234
+ 5 186
+ 322 569
= 570 1
+ 51 479
+ 17 569
+ 51 573
= 574 215
refl 572
law 576
subst 575 479 459 483 577
+ 322 1
= 579 523
spec 263 5 264
spec 580 234 581
subst 571 572 460 578 582
+ 259 233
+ 322 438
= 585 579
refl 584
law 587
subst 586 233 234 491 588
+ 1 438
= 447 590
+ 0 5
s 592
= 446 1
+ 5 51
= 25 42
spec 15 5 149
spec 596 51 597
= 1 351
= 351 1
+ 5 0
s 601
= 349 100
add0 5
law 604
refl 602
law 606
subst 603 601 5 605 607
addS 5 0
law 609
subst 600 602 6 608 610
refl 595
law 612
subst 599 595 6 611 613
= 446 100
spec 3 5 149
refl 593
law 617
subst 615 592 5 616 618
subst 594 6 595 614 619
subst 594 595 259 598 620
+ 593 233
refl 622
law 623
subst 591 593 259 621 624
subst 448 584 568 589 625
subst 448 568 460 583 626
subst 448 460 462 567 627
subst 449 172 152 458 628
subst 448 430 119 149 629
subst 440 0 17 444 630
mp 435 436 631
intro 632
mp 166 149 633
intro 634
gen 635
mp 433 149 636
intro 637
dne 638
intro 639
= 172 1
= 167 152
add0 119
law 643
subst 642 0 5 178 644
subst 641 151 119 645 149
mp 428 640 646
mp 148 149 647
intro 648
mp 142 427 649
intro 650
dne 651
intro 652
intro 653
intro 654
intro 655
gen 656
gen 657
gen 658
gen 659
gen 660
intro 661
spec 105 1 149
mp 99 663 149
= 17 0
* 0 100
= 125 666
* 119 100
= 668 666
= 119 0
imp 669 670
* 152 100
= 672 126
= 152 5
imp 673 674
all 675
spec 134 17 149
spec 676 0 677
spec 671 1 678
mp 667 679 149
intro 680
* 119 6
= 682 1
* 119 17
= 684 1
* 0 6
= 1 686
spec 49 100 149
refl 666
law 689
subst 687 666 0 688 690
subst 685 0 666 691 149
* 119 1
= 682 693
subst 175 5 100 149 177
refl 125
law 696
subst 694 100 5 695 697
subst 683 66 666 692 698
mp 667 681 699
mp 665 149 700
intro 701
gen 702
mp 103 664 703
intro 704
dne 705
intro 706
intro 707
gen 708
gen 709
mp 141 662 710
intro 711
imp 124 80
= 126 125
= 25 119
imp 715 80
all 716
imp 717 80
= 120 152
imp 719 80
all 720
imp 721 80
= 125 668
= 17 119
imp 723 724
imp 722 725
= 167 17
imp 727 80
all 728
imp 729 80
= 668 126
= 119 5
imp 731 732
imp 730 733
all 734
spec 131 5 149
spec 735 17 736
spec 726 1 737
= 167 5
imp 739 80
all 740
imp 741 80
imp 742 80
= 8 152
imp 744 80
all 745
imp 746 80
imp 743 747
spec 113 17 149
spec 748 5 749
mp 713 750 149
mp 718 738 751
= 1 682
subst 753 125 126 149 697
mp 714 752 754
subst 175 5 17 755 177
mp 37 149 756
intro 757
imp 428 80
all 759
imp 760 80
= 668 125
= 119 17
imp 762 763
imp 761 764
= 233 17
imp 766 80
all 767
imp 768 80
imp 769 675
all 770
spec 131 17 149
spec 771 5 772
spec 765 1 773
mp 124 774 149
mp 127 775 149
mp 37 149 776
intro 777
mp 713 758 778
intro 779
dne 780
intro 781
gen 782
gen 783
gen 784
mp 135 712 785
intro 786
* 1 6
= 788 0
= 152 1
= 152 167
+ 152 0
= 1 792
refl 179
law 794
subst 793 179 119 644 795
subst 791 0 1 397 796
subst 790 120 17 149 797
intro 798
+ 61 1
= 800 0
+ 414 1
= 802 0
imp 803 98
spec 117 61 149
spec 804 1 805
+ 414 5
= 807 1
* 5 89
= 1 809
mulS 1 5
law 811
refl 788
law 813
subst 810 788 800 812 814
subst 808 788 0 149 815
mp 801 806 816
mp 98 799 817
intro 818
+ 682 788
+ 682 0
= 820 821
+ 1 809
+ 1 0
= 823 824
= 809 0
imp 825 826
s 119
* 17 828
+ 1 829
= 830 13
= 829 5
imp 831 832
all 833
spec 46 788 149
spec 834 0 835
spec 827 682 836
* 152 89
+ 838 809
= 839 1
* 120 6
* 244 89
= 842 1
* 17 6
* 119 89
= 845 1
+ 838 0
= 1 847
add0 682
law 849
refl 821
law 851
subst 848 821 682 850 852
= 1 838
refl 682
law 855
subst 854 682 844 149 856
subst 846 682 821 853 857
* 1 89
= 842 859
refl 841
law 861
subst 860 120 17 149 862
subst 843 844 821 858 863
* 5 119
+ 865 119
+ 61 866
+ 1 867
= 1 842
* 352 259
+ 5 152
* 871 322
= 872 1
+ 1 61
+ 874 866
+ 5 414
+ 876 1
+ 5 802
= 877 878
spec 23 1 149
spec 22 61 880
spec 879 866 881
* 1 259
* 119 259
+ 883 884
* 5 322
* 152 322
+ 886 887
= 888 1
+ 874 884
+ 876 887
= 891 877
= 887 1
+ 119 865
= 167 218
spec 15 119 149
spec 895 865 896
* 119 51
* 119 5
+ 898 899
* 152 51
* 152 17
+ 901 902
= 903 1
+ 119 899
+ 152 902
= 906 167
* 152 1
* 1 152
= 908 909
spec 63 119 149
spec 910 5 911
refl 905
law 913
subst 907 899 865 912 914
+ 1 902
= 903 916
spec 53 119 149
refl 900
law 919
subst 917 898 119 918 920
subst 904 905 894 915 921
* 152 215
+ 901 908
= 923 924
* 154 8
* 154 5
* 154 1
+ 927 928
= 926 929
all 930
spec 71 119 149
spec 931 51 932
spec 925 5 933
subst 893 900 894 922 934
subst 893 894 866 897 935
refl 890
law 937
subst 892 884 866 936 938
+ 1 887
= 888 940
= 886 1
+ 52 61
* 5 51
+ 944 414
+ 1 414
= 945 946
spec 53 1 149
refl 943
law 949
subst 947 52 1 948 950
* 5 215
+ 944 56
= 952 953
spec 71 1 149
spec 70 51 955
spec 954 5 956
subst 942 943 874 951 957
refl 885
law 959
subst 941 883 874 958 960
subst 889 890 875 939 961
* 871 1
+ 56 908
= 963 964
spec 77 1 149
spec 76 119 966
spec 965 259 967
subst 873 885 875 962 968
subst 873 875 868 882 969
* 352 6
* 871 89
= 972 963
= 89 1
subst 974 595 259 598 614
refl 971
law 976
subst 973 6 259 975 977
spec 895 1 896
subst 860 120 352 979 862
subst 843 971 870 978 980
subst 843 870 868 970 981
subst 869 841 868 982 862
+ 866 874
* 17 152
+ 985 152
+ 986 876
= 987 1
+ 61 119
+ 1 989
+ 865 990
+ 414 152
+ 5 992
+ 985 993
= 994 1
+ 865 989
+ 1 996
+ 985 992
+ 5 998
= 999 8
+ 985 802
+ 985 1
+ 414 1002
= 1001 1003
* 119 154
+ 1005 8
+ 1005 1
+ 5 1007
= 1006 1008
all 1009
spec 34 865 149
spec 1010 61 1011
spec 1004 119 1012
refl 997
law 1014
subst 1000 996 867 1013 1015
+ 985 8
+ 5 1002
= 1017 1018
spec 1010 1 1011
spec 1019 989 1020
subst 995 997 868 1016 1021
+ 119 874
+ 865 1023
+ 152 876
+ 985 1025
= 1026 1002
= 1025 1
+ 119 61
+ 1 1029
+ 152 414
+ 5 1031
= 1032 8
spec 895 61 896
refl 1030
law 1035
subst 1033 1029 989 1034 1036
+ 154 8
= 1038 484
all 1039
spec 34 119 149
spec 1040 1 1041
spec 225 61 1042
subst 1028 1030 990 1037 1043
refl 1024
law 1045
subst 1027 1023 990 1044 1046
+ 986 1
+ 985 167
= 1048 1049
+ 1005 5
+ 1051 1
= 1052 1006
all 1053
spec 23 865 149
spec 1054 119 1055
spec 1050 874 1056
subst 988 1024 991 1047 1057
subst 988 991 868 1022 1058
+ 866 788
+ 986 809
= 1061 1048
= 809 1
= 809 56
subst 1064 6 259 975 814
subst 1063 883 874 958 1065
refl 1060
law 1067
subst 1062 788 874 1066 1068
= 839 823
= 838 1
= 838 908
subst 1072 6 259 975 856
subst 1071 884 866 936 1073
refl 820
law 1075
subst 1070 682 866 1074 1076
subst 840 1060 984 1069 1077
subst 840 984 868 1059 1078
subst 840 868 841 983 1079
subst 840 841 821 864 1080
mp 822 837 1081
mp 789 819 1082
mp 763 149 1083
intro 1084
gen 1085
mp 123 149 1086
intro 1087
dne 1088
intro 1089
intro 1090
gen 1091
gen 1092
gen 1093
mp 132 787 1094
intro 1095
+ 5 100
= 1097 0
= 100 0
imp 1098 1099
imp 116 1100
all 1101
= 824 0
= 0 0
imp 1103 1104
ind 116
refl 0
law 1107
intro 1108
mp 1105 1106 1109
= 9 0
nz 8
law 1112
= 143 1
+ 17 6
= 1 1115
addS 5 1
law 1117
refl 1097
law 1119
subst 1116 1097 9 1118 1120
subst 1114 1097 0 149 1121
mp 1111 1113 1122
intro 1123
dne 1124
intro 1125
intro 1126
gen 1127
mp 1102 1110 1128
gen 1129
mp 118 1096 1130
intro 1131
= 90 5
imp 1133 80
all 1134
imp 1135 80
imp 1136 80
= 8 89
imp 1138 80
all 1139
imp 1140 80
imp 1137 1141
all 1142
imp 113 1143
all 1144
imp 83 80
imp 115 80
all 1147
imp 1148 80
imp 1146 1149
all 1150
ind 113
spec 83 1 149
mp 83 149 1153
intro 1154
dne 1155
intro 1156
gen 1157
mp 1151 1152 1158
= 25 828
imp 1160 80
all 1161
imp 1162 80
= 8 429
imp 1164 80
all 1165
imp 1166 80
= 8 119
imp 1168 80
all 1169
imp 1170 80
spec 96 1 149
spec 95 17 1172
= 120 5
imp 1174 80
all 1175
imp 1176 80
imp 1177 80
spec 748 1 149
+ 828 1
= 1180 17
imp 1181 80
all 1182
imp 1183 80
= 430 5
imp 1185 80
all 1186
imp 1187 80
= 430 6
imp 1189 80
all 1190
imp 1191 80
imp 742 1192
spec 96 17 149
spec 1193 1 1194
mp 1177 1195 149
subst 1188 100 5 695 1196
mp 1184 149 1197
intro 1198
mp 1178 1179 1199
mp 1171 1173 1200
subst 1167 100 5 695 1201
mp 1163 149 1202
intro 1203
gen 1204
mp 103 664 1205
intro 1206
dne 1207
mp 1141 149 1208
intro 1209
= 8 828
imp 1211 80
all 1212
imp 1213 80
spec 83 6 149
subst 1214 0 1 397 1215
mp 1141 149 1216
intro 1217
mp 99 1210 1218
intro 1219
dne 1220
intro 1221
gen 1222
intro 1223
gen 1224
mp 1145 1159 1225
mp 114 1132 1226
intro 1227
imp 1099 80
= 6 100
imp 1230 80
all 1231
imp 1232 80
imp 1229 1233
imp 105 1234
all 1235
imp 1104 80
= 0 100
imp 1238 80
all 1239
imp 1240 80
imp 1237 1241
ind 105
mp 1104 149 1108
intro 1244
dne 1245
intro 1246
mp 1242 1243 1247
= 100 100
spec 1231 1 149
refl 100
law 1251
mp 1249 1250 1252
intro 1253
intro 1254
intro 1255
gen 1256
mp 1236 1248 1257
mp 106 1228 1258
intro 1259
= 1180 89
imp 1261 80
all 1262
imp 1263 80
spec 1262 1 149
+ 828 5
= 1266 100
= 1 151
refl 25
law 1269
subst 1268 25 5 149 1270
subst 175 5 25 1271 177
= 1266 1
+ 51 42
s 25
s 151
= 1 1276
= 1276 1
+ 42 51
+ 5 119
+ 1280 51
= 1281 1
+ 1 322
+ 5 215
= 1284 261
spec 34 1 149
spec 33 51 1286
spec 1285 17 1287
+ 1 351
+ 5 356
= 1290 8
refl 1289
law 1292
subst 1291 351 322 355 1293
+ 1280 1
= 1295 221
spec 22 17 880
spec 1296 51 1297
subst 1282 1289 1283 1294 1298
subst 1282 1283 1274 1288 1299
= 1 1281
+ 42 0
s 1302
+ 1280 0
s 1304
= 1305 100
add0 42
law 1307
refl 1303
law 1309
subst 1306 1302 42 1308 1310
addS 42 0
law 1312
subst 1282 1303 437 1311 1313
refl 1279
law 1315
subst 1301 1279 437 1314 1316
= 1276 100
spec 353 1 354
refl 1275
law 1320
subst 1318 25 42 1319 1321
subst 1278 437 1279 1317 1322
subst 1278 1279 1274 1300 1323
subst 1277 1275 1274 1324 1321
+ 324 5
= 1326 1
+ 51 151
= 1328 215
refl 523
law 1330
subst 1329 25 42 1319 1331
spec 336 1 337
subst 1327 523 1274 1332 1333
= 1266 13
= 828 1
subst 1336 351 322 355 370
refl 90
law 1338
subst 1335 89 322 1337 1339
subst 1273 579 1274 1334 1340
subst 1273 1274 1275 1325 1341
subst 1267 25 5 1272 1342
mp 91 1265 1343
intro 1344
mp 1264 149 1345
intro 1346
gen 1347
mp 87 149 1348
intro 1349
dne 1350
intro 1351
gen 1352
gen 1353
mp 97 1260 1354
intro 1355
spec 81 1 149
spec 3 1 149
mp 3 1357 1358
intro 1359
gen 1360
mp 84 1356 1361
intro 1362
* 160 5
= 1364 1
* 1 18
* 5 160
= 1367 1
+ 417 61
+ 865 414
= 1370 1
+ 67 61
+ 899 414
+ 899 1
= 1373 1374
spec 63 1 149
spec 62 5 1376
refl 1372
law 1378
subst 1375 61 56 1377 1379
= 1370 946
spec 62 17 1376
refl 1369
law 1383
subst 1381 417 67 1382 1384
subst 1371 1372 74 1380 1385
* 5 120
+ 865 56
= 1387 1388
spec 70 17 955
spec 1389 5 1390
subst 1368 1369 74 1386 1391
* 160 1
* 1 160
= 1393 1394
spec 63 18 149
spec 1395 1 1396
subst 1365 1366 74 1392 1397
gen 1398
gen 1399
gen 1400
mp 78 1363 1401
intro 1402
* 17 1097
+ 66 125
= 1404 1405
imp 69 1406
all 1407
* 5 824
* 5 0
+ 56 1410
= 1409 1411
ind 69
* 17 601
= 1414 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1418 1419
* 17 0
= 1 1421
mul0 5
law 1423
refl 1410
law 1425
subst 1422 1410 0 1424 1426
refl 1417
law 1428
subst 1420 0 1410 1427 1429
= 1 1418
add0 56
law 1432
subst 1431 1417 56 1433 1429
subst 1416 1417 1411 1430 1434
= 1414 67
add0 1
law 1437
refl 1409
law 1439
subst 1436 824 1 1438 1440
subst 1415 56 1411 1435 1441
mp 1412 1413 1442
* 119 1115
= 1444 1
* 17 9
* 119 143
= 1447 1
+ 65 17
* 119 18
+ 1450 119
= 1451 1
+ 68 17
+ 684 899
+ 1454 119
= 1455 1
+ 67 17
+ 66 1457
+ 899 119
+ 684 1459
+ 684 1
= 1460 1461
mulS 17 1
law 1463
subst 753 125 1457 1464 697
refl 1458
law 1466
subst 1462 1457 125 1465 1467
+ 1454 1
+ 684 1374
= 1469 1470
* 152 119
+ 1472 5
+ 1473 1
+ 1472 8
= 1474 1475
all 1476
spec 23 66 149
spec 1477 67 1478
spec 1471 17 1479
subst 1456 1458 1405 1468 1480
= 1451 352
refl 1449
law 1483
subst 1482 65 68 149 1484
subst 1452 1453 1405 1481 1485
mulS 17 8
law 1487
subst 1448 1449 1405 1486 1488
= 1444 693
refl 1404
law 1491
subst 1490 1097 9 1118 1492
subst 1445 1446 1405 1489 1493
intro 1494
gen 1495
mp 1408 1443 1496
gen 1497
gen 1498
mp 72 1403 1499
intro 1500
* 100 5
= 126 1502
imp 62 1503
all 1504
* 1 0
= 1506 48
ind 62
= 1410 1
* 0 5
= 1 1510
spec 49 1 149
refl 48
law 1513
subst 1511 48 0 1512 1514
mul0 1
law 1516
subst 1509 0 48 1515 1517
mp 1507 1508 1518
= 844 1
+ 56 5
+ 66 17
= 1522 1
+ 61 5
* 6 17
= 1 1525
spec 59 1 149
spec 58 5 1527
refl 1502
law 1529
subst 1526 1502 1524 1528 1530
= 1522 42
refl 1521
law 1533
subst 1532 56 61 149 1534
subst 1523 1524 1502 1531 1535
mulS 5 1
law 1537
subst 1520 1521 1502 1536 1538
intro 1539
gen 1540
mp 1505 1519 1541
gen 1542
mp 64 1501 1543
intro 1544
* 6 100
+ 126 100
= 1546 1547
imp 58 1548
all 1549
* 100 0
+ 1506 0
= 1551 1552
ind 58
* 6 0
= 1555 1
= 0 1
+ 1410 0
= 1 1558
add0 1506
law 1560
refl 1552
law 1562
subst 1559 1552 1506 1561 1563
= 1 1410
refl 1506
law 1566
subst 1565 1506 0 1517 1567
subst 1557 1506 1552 1564 1568
mul0 100
law 1570
subst 1556 0 1552 1569 1571
mp 1553 1554 1572
* 89 6
= 1574 1
+ 55 6
* 89 5
+ 1577 89
= 1578 1
+ 57 6
+ 66 5
+ 1581 89
= 1582 1
+ 57 5
s 1584
+ 1581 17
s 1586
= 1587 1
+ 1521 1
s 1589
+ 1522 5
s 1591
= 1592 1
+ 1521 100
+ 1522 6
+ 1 6
= 1595 1596
= 1 844
refl 126
law 1599
subst 1598 126 1521 1538 1600
refl 1594
law 1602
subst 1597 1521 126 1601 1603
= 1 1595
addS 1521 1
law 1606
subst 1605 1594 1590 1607 1603
subst 1593 1594 1547 1604 1608
= 1587 100
+ 1581 1
+ 1419 5
= 1611 1612
+ 684 5
+ 1614 1
+ 1461 5
= 1615 1616
all 1617
spec 29 56 149
spec 1618 1 1619
spec 1613 5 1620
refl 1585
law 1622
subst 1610 1584 1589 1621 1623
subst 1588 1590 1547 1609 1624
addS 57 5
law 1626
subst 1583 1585 1547 1625 1627
+ 1 89
= 1578 1629
refl 1576
law 1631
subst 1630 55 57 149 1632
subst 1579 1580 1547 1628 1633
mulS 6 1
law 1635
subst 1575 1576 1547 1634 1636
intro 1637
gen 1638
mp 1550 1573 1639
gen 1640
mp 60 1545 1641
intro 1642
= 944 1
+ 1506 1
+ 1410 5
= 1646 1
= 1646 13
refl 1645
law 1649
subst 1648 1506 0 1517 1650
subst 1647 2 1 1358 1651
mulS 1 0
law 1653
subst 1644 1645 1 1652 1654
gen 1655
mp 54 1643 1656
intro 1657
= 666 0
imp 49 1659
all 1660
* 0 0
= 1662 0
ind 49
mul0 0
law 1665
mp 1663 1664 1666
= 686 1
+ 48 0
+ 1510 0
= 1670 1
add0 48
law 1672
subst 1671 48 0 149 1673
mulS 0 1
law 1675
subst 1668 1669 0 1674 1676
intro 1677
gen 1678
mp 1661 1667 1679
mp 50 1658 1680
intro 1681
= 120 25
imp 1683 763
= 167 8
imp 1685 674
all 1686
spec 40 17 149
spec 1687 5 1688
spec 1684 1 1689
= 151 1
= 1280 1
spec 15 1 149
spec 14 5 1693
subst 1692 13 8 1694 149
subst 1691 42 8 1695 1319
mp 36 1690 1696
intro 1697
gen 1698
gen 1699
gen 1700
mp 47 1682 1701
intro 1702
+ 17 100
= 1704 1097
imp 1705 37
imp 38 1706
all 1707
= 601 824
= 5 1
imp 1709 1710
ind 38
= 17 1
= 348 1
subst 1714 824 1 1438 149
= 1 348
refl 601
law 1717
subst 1716 601 5 605 1718
subst 1713 601 1 1715 1719
intro 1720
mp 1711 1712 1721
= 1275 9
inj 25 8
law 1724
+ 119 6
= 1726 1
subst 1727 1097 9 1118 149
= 1 1726
addS 17 1
law 1730
refl 1704
law 1732
subst 1729 1704 1275 1731 1733
subst 1278 1704 9 1728 1734
mp 1723 1725 1735
mp 36 149 1736
intro 1737
intro 1738
gen 1739
mp 1708 1722 1740
gen 1741
gen 1742
mp 41 1703 1743
intro 1744
+ 119 18
= 1746 1
+ 160 5
= 1748 1
+ 5 17
+ 1750 1
+ 17 119
+ 1752 1
+ 17 120
= 1753 1754
spec 500 17 501
spec 1755 1 1756
= 1748 13
spec 353 5 354
refl 19
law 1760
subst 1758 18 1750 1759 1761
subst 1749 1751 31 1757 1762
= 1 1748
+ 160 1
+ 119 25
= 1765 1766
spec 247 5 248
spec 1767 1 1768
subst 1764 19 20 1769 1761
subst 1747 19 31 1763 1770
gen 1771
gen 1772
gen 1773
mp 35 1745 1774
intro 1775
+ 17 13
+ 151 17
= 1 1778
spec 247 1 248
spec 499 5 1780
refl 26
law 1782
subst 1779 26 1777 1781 1783
= 1746 120
spec 596 1 597
refl 20
law 1787
subst 1785 8 13 1786 1788
subst 1747 1777 26 1784 1789
subst 1749 20 26 1790 1769
gen 1791
gen 1792
gen 1793
mp 30 1776 1794
intro 1795
+ 18 100
+ 17 1097
= 1797 1798
imp 21 1799
all 1800
+ 8 0
+ 5 824
= 1802 1803
ind 21
+ 18 0
= 1806 1
= 18 25
= 1 601
refl 824
law 1810
subst 1809 824 1 1438 1811
refl 8
law 1813
subst 1808 1 824 1812 1814
add0 8
law 1816
subst 1807 8 1803 1815 1817
mp 1804 1805 1818
+ 160 6
= 1820 1
s 19
s 1748
= 1823 1
s 20
s 1746
= 1826 1
+ 17 9
+ 119 143
= 1829 120
refl 1828
law 1831
subst 1830 9 1097 1121 1832
= 1 1829
addS 17 8
law 1835
subst 1834 1828 1825 1836 1832
subst 1827 1828 1798 1833 1837
= 1823 100
refl 1822
law 1840
subst 1839 19 20 149 1841
subst 1824 1825 1798 1838 1842
addS 18 1
law 1844
subst 1821 1822 1798 1843 1845
intro 1846
gen 1847
mp 1801 1819 1848
gen 1849
gen 1850
mp 24 1796 1851
intro 1852
= 1097 183
imp 14 1854
all 1855
= 824 2
ind 14
= 601 1
= 1 592
refl 2
law 1861
subst 1860 2 1 1358 1862
subst 1859 1 2 1863 1438
mp 1857 1858 1864
= 1115 1
s 13
+ 6 17
= 1 1868
spec 11 1 149
spec 10 5 1870
refl 183
law 1872
subst 1869 183 1867 1871 1873
= 143 100
refl 9
law 1876
subst 1875 8 13 149 1877
subst 1114 1867 183 1874 1878
subst 1866 9 183 1879 1118
intro 1880
gen 1881
mp 1856 1865 1882
gen 1883
mp 16 1853 1884
intro 1885
+ 6 100
s 1097
= 1887 1888
imp 10 1889
all 1890
+ 100 0
s 824
= 1892 1893
ind 10
+ 6 0
= 1896 1
subst 1230 1 824 1812 1252
add0 100
law 1899
subst 1897 100 1893 1898 1900
mp 1894 1895 1901
+ 89 6
= 1903 1
s 7
+ 89 5
s 1906
= 1907 1
s 9
s 143
= 1910 100
refl 1909
law 1912
subst 1911 9 1097 1121 1913
= 1907 100
refl 1905
law 1916
subst 1915 7 9 149 1917
subst 1908 1909 1888 1914 1918
addS 6 1
law 1920
subst 1904 1905 1888 1919 1921
intro 1922
gen 1923
mp 1891 1902 1924
gen 1925
mp 12 1886 1926
intro 1927
+ 0 100
= 1929 100
imp 3 1930
all 1931
+ 0 0
= 1933 0
ind 3
add0 0
law 1936
mp 1934 1935 1937
+ 0 6
= 1939 1
s 2
= 593 100
refl 1941
law 1943
subst 1942 2 1 149 1944
addS 0 1
law 1946
subst 1940 1941 100 1945 1947
intro 1948
gen 1949
mp 1932 1938 1950
mp 4 1928 1951"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → (((n3 * n4) = 0) → (((n0 + n4) = (n1 + n3)) → ((∀ n5 : Nat, ((((Nat.succ (n3 + n4)) + n5) = n2) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (((n3 * n4) = 0) → (((n0 + n4) = (n1 + n3)) → (∃ n5 : Nat, (((Nat.succ (n3 + n4)) + n5) = n2))))))))))) :=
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
