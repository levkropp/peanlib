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
z
v n1
* 1 2
s 1
s 4
v n0
* 5 6
+ 3 7
+ 1 8
+ 0 9
* 5 2
* 1 6
+ 11 12
+ 0 13
+ 1 14
= 10 15
bot
imp 16 17
all 18
imp 19 17
imp 20 17
all 21
imp 22 17
+ 0 8
+ 0 24
+ 1 13
+ 1 26
= 25 27
imp 28 17
all 29
imp 30 17
imp 31 17
all 32
imp 33 17
imp 34 17
imp 23 35
imp 36 17
all 37"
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
* 0 1
= 31 0
all 32
s 0
* 34 1
= 35 1
all 36
* 6 1
* 5 1
+ 39 1
= 38 40
all 41
all 42
* 1 5
= 39 44
all 45
all 46
* 17 8
* 17 5
* 17 1
+ 49 50
= 48 51
all 52
all 53
all 54
* 18 1
+ 50 39
= 56 57
all 58
all 59
all 60
* 0 5
s 34
* 63 1
+ 62 64
+ 17 65
+ 17 66
* 63 5
+ 68 31
+ 0 69
+ 0 70
= 67 71
bot
imp 72 73
all 74
imp 75 73
imp 76 73
all 77
imp 78 73
+ 0 65
+ 17 80
+ 17 69
+ 0 82
= 81 83
imp 84 73
all 85
imp 86 73
imp 87 73
all 88
imp 89 73
hyp
* 0 0
+ 92 64
+ 0 93
+ 5 94
* 63 0
+ 96 31
+ 5 97
+ 0 98
= 95 99
imp 100 73
all 101
imp 102 73
spec 88 0 91
+ 92 96
+ 0 105
+ 1 106
+ 96 92
+ 1 108
+ 0 109
= 107 110
spec 101 0 91
+ 5 106
= 113 1
+ 5 108
+ 0 115
= 1 116
= 116 1
spec 3 1 91
= 116 2
= 115 1
+ 1 0
add0 1
law 123
= 115 8
= 108 1
+ 0 0
add0 0
law 128
+ 0 92
= 130 2
mul0 0
law 132
refl 130
law 134
subst 131 92 0 133 135
+ 1 92
= 108 137
= 96 1
+ 34 34
* 140 0
mul0 140
law 142
* 1 0
= 96 144
= 1 140
= 140 1
+ 34 0
s 148
s 1
= 149 150
add0 34
law 152
refl 149
law 154
subst 151 148 34 153 155
addS 34 0
law 157
subst 147 149 63 156 158
refl 140
law 160
subst 146 140 63 159 161
refl 96
law 163
subst 145 63 140 162 164
subst 139 141 0 143 165
refl 108
law 167
subst 138 96 0 166 168
subst 126 130 127 136 169
subst 126 127 0 129 170
refl 109
law 172
subst 125 108 0 171 173
subst 121 122 1 124 174
refl 110
law 176
subst 120 109 1 175 177
subst 118 2 1 119 178
subst 117 110 1 179 177
= 113 8
= 106 1
= 106 2
= 105 1
+ 0 96
= 185 2
refl 185
law 187
subst 186 96 0 166 188
+ 1 96
= 105 190
refl 105
law 192
subst 191 92 0 133 193
subst 184 185 127 189 194
subst 184 127 0 129 195
refl 106
law 197
subst 183 105 0 196 198
subst 182 127 0 129 199
refl 107
law 201
subst 181 106 0 200 202
subst 114 122 1 124 203
subst 114 1 110 180 204
mp 111 112 205
intro 206
mp 103 104 207
intro 208
mp 90 91 209
+ 5 65
+ 5 211
= 212 71
imp 213 73
all 214
imp 215 73
spec 77 1 91
+ 31 96
+ 1 218
+ 1 219
+ 64 92
+ 0 221
+ 0 222
= 220 223
spec 214 0 91
+ 62 96
+ 5 226
+ 5 227
= 228 1
+ 1 1
+ 68 92
+ 0 231
+ 0 232
= 1 233
= 233 1
+ 0 230
spec 3 230 91
= 233 2
= 232 1
= 232 2
= 231 1
+ 230 0
add0 230
law 243
+ 230 92
+ 5 5
+ 246 92
+ 246 1
= 247 248
refl 245
law 250
subst 249 92 0 133 251
= 231 137
= 68 1
* 140 1
* 140 5
= 256 1
+ 35 35
* 34 5
+ 259 259
= 260 1
+ 1 35
+ 5 259
= 263 8
spec 36 1 91
refl 262
law 266
subst 264 35 1 265 267
+ 1 259
= 260 269
refl 258
law 271
subst 270 35 1 265 272
subst 261 262 230 268 273
= 255 258
+ 34 5
* 276 1
+ 35 39
= 277 278
all 279
spec 60 34 91
spec 280 34 281
spec 275 1 282
subst 257 258 230 274 283
= 68 44
refl 64
law 286
subst 285 63 140 162 287
subst 254 255 230 284 288
refl 221
law 290
subst 253 64 230 289 291
subst 241 245 242 252 292
subst 241 242 230 244 293
refl 222
law 295
subst 240 221 230 294 296
subst 239 236 230 237 297
refl 223
law 299
subst 238 222 230 298 300
subst 235 236 230 237 301
subst 234 223 230 302 300
= 228 8
= 227 1
= 227 8
= 226 1
= 226 190
spec 32 1 91
refl 218
law 310
subst 308 31 0 309 311
subst 307 185 127 189 312
subst 307 127 0 129 313
refl 219
law 315
subst 306 218 0 314 316
subst 305 122 1 124 317
refl 220
law 319
subst 304 219 1 318 320
subst 229 230 223 303 321
mp 224 225 322
intro 323
mp 216 217 324
intro 325
mp 79 210 326
intro 327
gen 328
intro 329
v n3
+ 331 17
* 332 5
= 333 1
* 1 18
* 5 332
= 336 1
* 1 17
+ 338 44
* 5 331
* 5 17
+ 340 341
= 342 1
+ 50 44
* 331 5
+ 345 341
+ 345 1
= 346 347
spec 46 1 91
spec 45 5 349
refl 344
law 351
subst 348 44 39 350 352
+ 1 341
= 342 354
spec 45 17 349
refl 339
law 357
subst 355 338 50 356 358
subst 343 344 57 353 359
+ 331 1
* 5 361
+ 340 39
= 362 363
spec 54 1 91
spec 53 17 365
spec 364 5 366
subst 337 339 57 360 367
* 332 1
* 1 332
= 369 370
spec 46 18 91
spec 371 1 372
subst 334 335 57 368 373
gen 374
gen 375
gen 376
mp 61 330 377
intro 378
+ 5 150
* 17 380
* 17 150
+ 49 382
= 381 383
imp 52 384
all 385
* 5 122
* 5 0
+ 39 388
= 387 389
ind 52
+ 5 0
* 17 392
= 393 1
= 49 1
+ 39 0
+ 49 0
+ 49 1
= 397 398
* 17 0
= 1 400
mul0 5
law 402
refl 388
law 404
subst 401 388 0 403 405
refl 396
law 407
subst 399 0 388 406 408
= 1 397
add0 39
law 411
subst 410 396 39 412 408
subst 395 396 389 409 413
= 393 50
refl 387
law 416
subst 415 122 1 124 417
subst 394 39 389 414 418
mp 390 391 419
+ 17 6
* 331 421
= 422 1
* 17 9
s 18
* 331 425
= 426 1
+ 48 17
* 331 18
+ 429 331
= 430 1
+ 51 17
* 331 17
+ 433 345
+ 434 331
= 435 1
+ 50 17
+ 49 437
+ 345 331
+ 433 439
+ 433 1
= 440 441
* 331 6
= 1 443
mulS 17 1
law 445
refl 382
law 447
subst 444 382 437 446 448
refl 438
law 450
subst 442 437 382 449 451
+ 434 1
+ 433 347
= 453 454
v n4
* 456 331
+ 457 5
+ 458 1
+ 457 8
= 459 460
all 461
spec 23 49 91
spec 462 50 463
spec 455 17 464
subst 436 438 383 452 465
+ 1 331
= 430 467
refl 428
law 469
subst 468 48 51 91 470
subst 431 432 383 466 471
mulS 17 8
law 473
subst 427 428 383 472 474
* 331 1
= 422 476
addS 5 1
law 478
refl 381
law 480
subst 477 380 9 479 481
subst 423 424 383 475 482
intro 483
gen 484
mp 386 420 485
gen 486
gen 487
mp 55 379 488
intro 489
* 5 150
* 150 5
= 491 492
imp 45 493
all 494
= 144 31
ind 45
= 388 1
= 1 62
refl 31
law 500
subst 499 31 0 309 501
mul0 1
law 503
subst 498 0 31 502 504
mp 496 497 505
* 17 6
= 507 1
+ 39 5
+ 49 17
= 510 1
+ 44 5
* 6 17
= 1 513
spec 42 1 91
spec 41 5 515
refl 492
law 517
subst 514 492 512 516 518
+ 1 17
= 510 520
refl 509
law 522
subst 521 39 44 91 523
subst 511 512 492 519 524
mulS 5 1
law 526
subst 508 509 492 525 527
intro 528
gen 529
mp 495 506 530
gen 531
mp 47 490 532
intro 533
* 6 150
+ 491 150
= 535 536
imp 41 537
all 538
* 150 0
+ 144 0
= 540 541
ind 41
* 6 0
= 544 1
= 0 1
+ 388 0
= 1 547
add0 144
law 549
refl 541
law 551
subst 548 541 144 550 552
= 1 388
refl 144
law 555
subst 554 144 0 504 556
subst 546 144 541 553 557
mul0 150
law 559
subst 545 0 541 558 560
mp 542 543 561
s 17
* 563 6
= 564 1
+ 38 6
* 563 5
+ 567 563
= 568 1
+ 40 6
+ 49 5
+ 571 563
= 572 1
+ 40 5
s 574
+ 571 17
s 576
= 577 1
+ 509 1
s 579
+ 510 5
s 581
= 582 1
+ 509 150
+ 510 6
+ 1 6
= 585 586
= 1 507
refl 491
law 589
subst 588 491 509 527 590
refl 584
law 592
subst 587 509 491 591 593
= 1 585
addS 509 1
law 596
subst 595 584 580 597 593
subst 583 584 536 594 598
= 577 150
+ 571 1
+ 398 5
= 601 602
+ 433 5
+ 604 1
+ 441 5
= 605 606
all 607
spec 29 39 91
spec 608 1 609
spec 603 5 610
refl 575
law 612
subst 600 574 579 611 613
subst 578 580 536 599 614
addS 40 5
law 616
subst 573 575 536 615 617
+ 1 563
= 568 619
refl 566
law 621
subst 620 38 40 91 622
subst 569 570 536 618 623
mulS 6 1
law 625
subst 565 566 536 624 626
intro 627
gen 628
mp 539 562 629
gen 630
mp 43 534 631
intro 632
* 34 150
= 634 150
imp 36 635
all 636
* 34 0
= 638 0
ind 36
mul0 34
law 641
mp 639 640 642
* 34 6
= 644 1
+ 35 34
+ 259 34
= 647 1
+ 35 0
s 649
+ 259 0
s 651
= 652 1
s 35
s 259
= 655 150
refl 654
law 657
subst 656 35 1 91 658
= 652 150
add0 35
law 661
refl 650
law 663
subst 660 649 35 662 664
subst 653 654 150 659 665
addS 35 0
law 667
subst 648 650 150 666 668
mulS 34 1
law 670
subst 645 646 150 669 671
intro 672
gen 673
mp 637 643 674
mp 37 633 675
intro 676
* 0 150
= 678 0
imp 32 679
all 680
= 92 0
ind 32
mp 682 683 133
* 0 6
= 685 1
+ 31 0
+ 62 0
= 688 1
add0 31
law 690
subst 689 31 0 91 691
mulS 0 1
law 693
subst 686 687 0 692 694
intro 695
gen 696
mp 681 684 697
mp 33 677 698
intro 699
+ 332 5
= 701 1
+ 331 18
= 703 1
+ 17 13
+ 331 5
+ 706 17
= 1 707
+ 706 1
+ 331 8
= 709 710
+ 456 5
+ 712 1
+ 456 8
= 713 714
all 715
spec 23 17 91
spec 716 1 717
spec 711 5 718
refl 26
law 720
subst 708 26 705 719 721
= 703 361
= 25 520
spec 15 5 91
spec 724 1 725
refl 20
law 727
subst 723 8 13 726 728
subst 704 705 26 722 729
+ 332 1
+ 331 25
= 731 732
spec 716 5 717
spec 733 1 734
subst 702 20 26 730 735
gen 736
gen 737
gen 738
mp 30 700 739
intro 740
+ 18 150
+ 17 380
= 742 743
imp 21 744
all 745
+ 8 0
+ 5 122
= 747 748
ind 21
+ 18 0
= 751 1
= 18 25
= 1 392
refl 122
law 755
subst 754 122 1 124 756
refl 8
law 758
subst 753 1 122 757 759
add0 8
law 761
subst 752 8 748 760 762
mp 749 750 763
+ 332 6
= 765 1
s 19
s 701
= 768 1
s 20
s 703
= 771 1
+ 17 9
+ 331 425
= 774 361
= 1 421
refl 380
law 777
subst 776 380 9 479 778
refl 773
law 780
subst 775 9 380 779 781
= 1 774
addS 17 8
law 784
subst 783 773 770 785 781
subst 772 773 743 782 786
= 768 150
refl 767
law 789
subst 788 19 20 91 790
subst 769 770 743 787 791
addS 18 1
law 793
subst 766 767 743 792 794
intro 795
gen 796
mp 746 764 797
gen 798
gen 799
mp 24 741 800
intro 801
+ 150 5
= 380 803
imp 14 804
all 805
= 122 2
ind 14
= 392 1
+ 0 5
= 1 810
refl 2
law 812
subst 811 2 1 119 813
subst 809 1 2 814 124
mp 807 808 815
= 421 1
= 425 1
s 13
+ 6 17
= 1 820
spec 11 1 91
spec 10 5 822
refl 803
law 824
subst 821 803 819 823 825
= 425 150
refl 9
law 828
subst 827 8 13 91 829
subst 818 819 803 826 830
subst 817 9 803 831 479
intro 832
gen 833
mp 806 816 834
gen 835
mp 16 802 836
intro 837
+ 6 150
s 380
= 839 840
imp 10 841
all 842
+ 150 0
s 122
= 844 845
ind 10
+ 6 0
= 848 1
= 6 150
refl 150
law 851
subst 850 1 122 757 852
add0 150
law 854
subst 849 150 845 853 855
mp 846 847 856
+ 563 6
= 858 1
s 7
+ 563 5
s 861
= 862 1
s 9
s 425
= 865 150
refl 864
law 867
subst 866 9 380 779 868
= 862 150
refl 860
law 871
subst 870 7 9 91 872
subst 863 864 840 869 873
addS 6 1
law 875
subst 859 860 840 874 876
intro 877
gen 878
mp 843 857 879
gen 880
mp 12 838 881
intro 882
+ 0 150
= 884 150
imp 3 885
all 886
= 127 0
ind 3
mp 888 889 129
+ 0 6
= 891 1
s 2
s 810
= 894 150
refl 893
law 896
subst 895 2 1 91 897
addS 0 1
law 899
subst 892 893 150 898 900
intro 901
gen 902
mp 887 890 903
mp 4 883 904"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + (0 + ((0 * n1) + ((Nat.succ (Nat.succ 0)) * n2)))) = (0 + (n0 + (((Nat.succ (Nat.succ 0)) * n1) + (0 * n2))))) → False)) → False) → False)) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + (n0 + ((0 * n1) + ((Nat.succ (Nat.succ 0)) * n2)))) = (0 + (0 + (((Nat.succ (Nat.succ 0)) * n1) + (0 * n2))))) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, ((n0 + (0 + ((0 * n1) + ((Nat.succ (Nat.succ 0)) * n2)))) = (0 + (n0 + (((Nat.succ (Nat.succ 0)) * n1) + (0 * n2))))))) ∧ (∃ n1 : Nat, (∃ n2 : Nat, ((n0 + (n0 + ((0 * n1) + ((Nat.succ (Nat.succ 0)) * n2)))) = (0 + (0 + (((Nat.succ (Nat.succ 0)) * n1) + (0 * n2))))))))) :=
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
