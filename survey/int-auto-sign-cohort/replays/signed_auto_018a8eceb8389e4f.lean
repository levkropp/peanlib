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
  peanis_table% "z
* 0 0
+ 1 1
+ 2 0
s 3
v n0
+ 4 5
= 6 3
bot
imp 7 8
all 9
imp 10 8
+ 0 0
s 12
+ 13 5
= 14 12
imp 15 8
all 16
imp 17 8
imp 18 8
imp 18 19
imp 20 8
imp 21 8
imp 22 21
imp 11 23
imp 23 11
imp 25 8
imp 24 26
imp 27 8
s 0
* 0 29
+ 30 1
+ 31 0
s 32
+ 33 5
= 34 32
imp 35 8
all 36
imp 37 8
+ 29 0
s 39
+ 40 5
= 41 12
imp 42 8
all 43
imp 44 8
imp 45 8
imp 18 46
imp 47 8
imp 48 8
+ 0 29
= 14 50
imp 51 8
all 52
imp 53 8
imp 54 8
imp 18 55
imp 56 8
imp 49 57
imp 38 58
imp 58 38
imp 60 8
imp 59 61
imp 62 8
+ 1 30
+ 64 0
s 65
+ 66 5
= 67 65
imp 68 8
all 69
imp 70 8
= 14 39
imp 72 8
all 73
imp 74 8
imp 75 8
imp 18 76
imp 77 8
imp 78 8
s 50
+ 80 5
= 81 12
imp 82 8
all 83
imp 84 8
imp 85 8
imp 18 86
imp 87 8
imp 79 88
imp 71 89
imp 89 71
imp 91 8
imp 90 92
imp 93 8
v n1
s 95
s 96
* 0 97
+ 98 1
+ 99 0
s 100
+ 101 5
= 102 100
imp 103 8
all 104
imp 105 8
+ 97 0
s 107
+ 108 5
= 109 12
imp 110 8
all 111
imp 112 8
imp 113 8
imp 18 114
imp 115 8
imp 116 8
+ 0 97
= 14 118
imp 119 8
all 120
imp 121 8
imp 122 8
imp 18 123
imp 124 8
imp 117 125
imp 106 126
imp 126 106
imp 128 8
imp 127 129
imp 130 8
+ 1 98
+ 132 0
s 133
+ 134 5
= 135 133
imp 136 8
all 137
imp 138 8
= 14 107
imp 140 8
all 141
imp 142 8
imp 143 8
imp 18 144
imp 145 8
imp 146 8
s 118
+ 148 5
= 149 12
imp 150 8
all 151
imp 152 8
imp 153 8
imp 18 154
imp 155 8
imp 147 156
imp 139 157
imp 157 139
imp 159 8
imp 158 160
imp 161 8
* 29 0
+ 163 1
+ 164 0
s 165
+ 166 5
+ 1 163
+ 168 0
= 167 169
imp 170 8
all 171
imp 172 8
imp 54 19
imp 174 8
imp 175 8
imp 45 19
imp 177 8
imp 176 178
imp 173 179
imp 179 173
imp 181 8
imp 180 182
imp 183 8
* 29 29
+ 185 1
+ 186 0
s 187
+ 188 5
+ 30 163
+ 190 0
= 189 191
imp 192 8
all 193
imp 194 8
imp 54 46
imp 196 8
imp 197 8
imp 45 55
imp 199 8
imp 198 200
imp 195 201
imp 201 195
imp 203 8
imp 202 204
imp 205 8
+ 163 30
+ 207 0
s 208
+ 209 5
+ 1 185
+ 211 0
= 210 212
imp 213 8
all 214
imp 215 8
imp 54 76
imp 217 8
imp 218 8
imp 45 86
imp 220 8
imp 219 221
imp 216 222
imp 222 216
imp 224 8
imp 223 225
imp 226 8
* 29 97
+ 228 1
+ 229 0
s 230
+ 231 5
+ 98 163
+ 233 0
= 232 234
imp 235 8
all 236
imp 237 8
imp 54 114
imp 239 8
imp 240 8
imp 45 123
imp 242 8
imp 241 243
imp 238 244
imp 244 238
imp 246 8
imp 245 247
imp 248 8
+ 163 98
+ 250 0
s 251
+ 252 5
+ 1 228
+ 254 0
= 253 255
imp 256 8
all 257
imp 258 8
imp 54 144
imp 260 8
imp 261 8
imp 45 154
imp 263 8
imp 262 264
imp 259 265
imp 265 259
imp 267 8
imp 266 268
imp 269 8
s 169
+ 271 5
= 272 165
imp 273 8
all 274
imp 275 8
imp 85 19
imp 277 8
imp 278 8
imp 75 19
imp 280 8
imp 279 281
imp 276 282
imp 282 276
imp 284 8
imp 283 285
imp 286 8
s 191
+ 288 5
= 289 187
imp 290 8
all 291
imp 292 8
imp 85 46
imp 294 8
imp 295 8
imp 75 55
imp 297 8
imp 296 298
imp 293 299
imp 299 293
imp 301 8
imp 300 302
imp 303 8
s 212
+ 305 5
= 306 208
imp 307 8
all 308
imp 309 8
imp 85 76
imp 311 8
imp 312 8
imp 75 86
imp 314 8
imp 313 315
imp 310 316
imp 316 310
imp 318 8
imp 317 319
imp 320 8
s 234
+ 322 5
= 323 230
imp 324 8
all 325
imp 326 8
imp 85 114
imp 328 8
imp 329 8
imp 75 123
imp 331 8
imp 330 332
imp 327 333
imp 333 327
imp 335 8
imp 334 336
imp 337 8
s 255
+ 339 5
= 340 251
imp 341 8
all 342
imp 343 8
imp 85 144
imp 345 8
imp 346 8
imp 75 154
imp 348 8
imp 347 349
imp 344 350
imp 350 344
imp 352 8
imp 351 353
imp 354 8
v n2
s 356
s 357
* 358 0
+ 359 1
+ 360 0
s 361
+ 362 5
+ 1 359
+ 364 0
= 363 365
imp 366 8
all 367
imp 368 8
+ 0 358
= 14 370
imp 371 8
all 372
imp 373 8
imp 374 19
imp 375 8
imp 376 8
+ 358 0
s 378
+ 379 5
= 380 12
imp 381 8
all 382
imp 383 8
imp 384 19
imp 385 8
imp 377 386
imp 369 387
imp 387 369
imp 389 8
imp 388 390
imp 391 8
* 358 29
+ 393 1
+ 394 0
s 395
+ 396 5
+ 30 359
+ 398 0
= 397 399
imp 400 8
all 401
imp 402 8
imp 374 46
imp 404 8
imp 405 8
imp 384 55
imp 407 8
imp 406 408
imp 403 409
imp 409 403
imp 411 8
imp 410 412
imp 413 8
+ 359 30
+ 415 0
s 416
+ 417 5
+ 1 393
+ 419 0
= 418 420
imp 421 8
all 422
imp 423 8
imp 374 76
imp 425 8
imp 426 8
imp 384 86
imp 428 8
imp 427 429
imp 424 430
imp 430 424
imp 432 8
imp 431 433
imp 434 8
* 358 97
+ 436 1
+ 437 0
s 438
+ 439 5
+ 98 359
+ 441 0
= 440 442
imp 443 8
all 444
imp 445 8
imp 374 114
imp 447 8
imp 448 8
imp 384 123
imp 450 8
imp 449 451
imp 446 452
imp 452 446
imp 454 8
imp 453 455
imp 456 8
+ 359 98
+ 458 0
s 459
+ 460 5
+ 1 436
+ 462 0
= 461 463
imp 464 8
all 465
imp 466 8
imp 374 144
imp 468 8
imp 469 8
imp 384 154
imp 471 8
imp 470 472
imp 467 473
imp 473 467
imp 475 8
imp 474 476
imp 477 8
s 365
+ 479 5
= 480 361
imp 481 8
all 482
imp 483 8
s 370
+ 485 5
= 486 12
imp 487 8
all 488
imp 489 8
imp 490 19
imp 491 8
imp 492 8
= 14 378
imp 494 8
all 495
imp 496 8
imp 497 19
imp 498 8
imp 493 499
imp 484 500
imp 500 484
imp 502 8
imp 501 503
imp 504 8
s 399
+ 506 5
= 507 395
imp 508 8
all 509
imp 510 8
imp 490 46
imp 512 8
imp 513 8
imp 497 55
imp 515 8
imp 514 516
imp 511 517
imp 517 511
imp 519 8
imp 518 520
imp 521 8
s 420
+ 523 5
= 524 416
imp 525 8
all 526
imp 527 8
imp 490 76
imp 529 8
imp 530 8
imp 497 86
imp 532 8
imp 531 533
imp 528 534
imp 534 528
imp 536 8
imp 535 537
imp 538 8
s 442
+ 540 5
= 541 438
imp 542 8
all 543
imp 544 8
imp 490 114
imp 546 8
imp 547 8
imp 497 123
imp 549 8
imp 548 550
imp 545 551
imp 551 545
imp 553 8
imp 552 554
imp 555 8
s 463
+ 557 5
= 558 459
imp 559 8
all 560
imp 561 8
imp 490 144
imp 563 8
imp 564 8
imp 497 154
imp 566 8
imp 565 567
imp 562 568
imp 568 562
imp 570 8
imp 569 571
imp 572 8
imp 573 8
imp 556 574
imp 575 8
imp 576 8
imp 539 577
imp 578 8
imp 579 8
imp 522 580
imp 581 8
imp 582 8
imp 505 583
imp 584 8
imp 585 8
imp 478 586
imp 587 8
imp 588 8
imp 457 589
imp 590 8
imp 591 8
imp 435 592
imp 593 8
imp 594 8
imp 414 595
imp 596 8
imp 597 8
imp 392 598
imp 599 8
imp 600 8
imp 355 601
imp 602 8
imp 603 8
imp 338 604
imp 605 8
imp 606 8
imp 321 607
imp 608 8
imp 609 8
imp 304 610
imp 611 8
imp 612 8
imp 287 613
imp 614 8
imp 615 8
imp 270 616
imp 617 8
imp 618 8
imp 249 619
imp 620 8
imp 621 8
imp 227 622
imp 623 8
imp 624 8
imp 206 625
imp 626 8
imp 627 8
imp 184 628
imp 629 8
imp 630 8
imp 162 631
imp 632 8
imp 633 8
imp 131 634
imp 635 8
imp 636 8
imp 94 637
imp 638 8
imp 639 8
imp 63 640
imp 641 8
imp 642 8
imp 28 643
imp 644 8
all 645
all 646"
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
* 0 51
* 0 0
+ 148 149
+ 150 0
s 151
+ 152 1
= 153 151
imp 154 83
all 155
imp 156 83
+ 0 0
s 158
+ 159 1
= 160 158
imp 161 83
all 162
imp 163 83
+ 51 0
s 165
+ 166 1
= 167 158
imp 168 83
all 169
imp 170 83
imp 171 83
imp 164 172
imp 173 83
imp 174 83
+ 0 51
= 160 176
imp 177 83
all 178
imp 179 83
imp 180 83
imp 164 181
imp 182 83
imp 175 183
imp 157 184
imp 184 157
imp 186 83
imp 185 187
imp 188 83
+ 149 148
+ 190 0
s 191
+ 192 1
= 193 191
imp 194 83
all 195
imp 196 83
= 160 165
imp 198 83
all 199
imp 200 83
imp 201 83
imp 164 202
imp 203 83
imp 204 83
s 176
+ 206 1
= 207 158
imp 208 83
all 209
imp 210 83
imp 211 83
imp 164 212
imp 213 83
imp 205 214
imp 197 215
imp 215 197
imp 217 83
imp 216 218
imp 219 83
s 6
* 0 221
+ 222 149
+ 223 0
s 224
+ 225 1
= 226 224
imp 227 83
all 228
imp 229 83
+ 221 0
s 231
+ 232 1
= 233 158
imp 234 83
all 235
imp 236 83
imp 237 83
imp 164 238
imp 239 83
imp 240 83
+ 0 221
= 160 242
imp 243 83
all 244
imp 245 83
imp 246 83
imp 164 247
imp 248 83
imp 241 249
imp 230 250
imp 250 230
imp 252 83
imp 251 253
imp 254 83
+ 149 222
+ 256 0
s 257
+ 258 1
= 259 257
imp 260 83
all 261
imp 262 83
= 160 231
imp 264 83
all 265
imp 266 83
imp 267 83
imp 164 268
imp 269 83
imp 270 83
s 242
+ 272 1
= 273 158
imp 274 83
all 275
imp 276 83
imp 277 83
imp 164 278
imp 279 83
imp 271 280
imp 263 281
imp 281 263
imp 283 83
imp 282 284
imp 285 83
* 51 0
+ 287 149
+ 288 0
s 289
+ 290 1
+ 149 287
+ 292 0
= 291 293
imp 294 83
all 295
imp 296 83
imp 164 83
imp 180 298
imp 299 83
imp 300 83
imp 171 298
imp 302 83
imp 301 303
imp 297 304
imp 304 297
imp 306 83
imp 305 307
imp 308 83
* 51 51
+ 310 149
+ 311 0
s 312
+ 313 1
+ 148 287
+ 315 0
= 314 316
imp 317 83
all 318
imp 319 83
imp 180 172
imp 321 83
imp 322 83
imp 171 181
imp 324 83
imp 323 325
imp 320 326
imp 326 320
imp 328 83
imp 327 329
imp 330 83
+ 287 148
+ 332 0
s 333
+ 334 1
+ 149 310
+ 336 0
= 335 337
imp 338 83
all 339
imp 340 83
imp 180 202
imp 342 83
imp 343 83
imp 171 212
imp 345 83
imp 344 346
imp 341 347
imp 347 341
imp 349 83
imp 348 350
imp 351 83
* 51 221
+ 353 149
+ 354 0
s 355
+ 356 1
+ 222 287
+ 358 0
= 357 359
imp 360 83
all 361
imp 362 83
imp 180 238
imp 364 83
imp 365 83
imp 171 247
imp 367 83
imp 366 368
imp 363 369
imp 369 363
imp 371 83
imp 370 372
imp 373 83
+ 287 222
+ 375 0
s 376
+ 377 1
+ 149 353
+ 379 0
= 378 380
imp 381 83
all 382
imp 383 83
imp 180 268
imp 385 83
imp 386 83
imp 171 278
imp 388 83
imp 387 389
imp 384 390
imp 390 384
imp 392 83
imp 391 393
imp 394 83
s 293
+ 396 1
= 397 289
imp 398 83
all 399
imp 400 83
imp 211 298
imp 402 83
imp 403 83
imp 201 298
imp 405 83
imp 404 406
imp 401 407
imp 407 401
imp 409 83
imp 408 410
imp 411 83
s 316
+ 413 1
= 414 312
imp 415 83
all 416
imp 417 83
imp 211 172
imp 419 83
imp 420 83
imp 201 181
imp 422 83
imp 421 423
imp 418 424
imp 424 418
imp 426 83
imp 425 427
imp 428 83
s 337
+ 430 1
= 431 333
imp 432 83
all 433
imp 434 83
imp 211 202
imp 436 83
imp 437 83
imp 201 212
imp 439 83
imp 438 440
imp 435 441
imp 441 435
imp 443 83
imp 442 444
imp 445 83
s 359
+ 447 1
= 448 355
imp 449 83
all 450
imp 451 83
imp 211 238
imp 453 83
imp 454 83
imp 201 247
imp 456 83
imp 455 457
imp 452 458
imp 458 452
imp 460 83
imp 459 461
imp 462 83
s 380
+ 464 1
= 465 376
imp 466 83
all 467
imp 468 83
imp 211 268
imp 470 83
imp 471 83
imp 201 278
imp 473 83
imp 472 474
imp 469 475
imp 475 469
imp 477 83
imp 476 478
imp 479 83
s 117
* 481 0
+ 482 149
+ 483 0
s 484
+ 485 1
+ 149 482
+ 487 0
= 486 488
imp 489 83
all 490
imp 491 83
+ 0 481
= 160 493
imp 494 83
all 495
imp 496 83
imp 497 298
imp 498 83
imp 499 83
+ 481 0
s 501
+ 502 1
= 503 158
imp 504 83
all 505
imp 506 83
imp 507 298
imp 508 83
imp 500 509
imp 492 510
imp 510 492
imp 512 83
imp 511 513
imp 514 83
* 481 51
+ 516 149
+ 517 0
s 518
+ 519 1
+ 148 482
+ 521 0
= 520 522
imp 523 83
all 524
imp 525 83
imp 497 172
imp 527 83
imp 528 83
imp 507 181
imp 530 83
imp 529 531
imp 526 532
imp 532 526
imp 534 83
imp 533 535
imp 536 83
+ 482 148
+ 538 0
s 539
+ 540 1
+ 149 516
+ 542 0
= 541 543
imp 544 83
all 545
imp 546 83
imp 497 202
imp 548 83
imp 549 83
imp 507 212
imp 551 83
imp 550 552
imp 547 553
imp 553 547
imp 555 83
imp 554 556
imp 557 83
* 481 221
+ 559 149
+ 560 0
s 561
+ 562 1
+ 222 482
+ 564 0
= 563 565
imp 566 83
all 567
imp 568 83
imp 497 238
imp 570 83
imp 571 83
imp 507 247
imp 573 83
imp 572 574
imp 569 575
imp 575 569
imp 577 83
imp 576 578
imp 579 83
+ 482 222
+ 581 0
s 582
+ 583 1
+ 149 559
+ 585 0
= 584 586
imp 587 83
all 588
imp 589 83
imp 497 268
imp 591 83
imp 592 83
imp 507 278
imp 594 83
imp 593 595
imp 590 596
imp 596 590
imp 598 83
imp 597 599
imp 600 83
s 488
+ 602 1
= 603 484
imp 604 83
all 605
imp 606 83
s 493
+ 608 1
= 609 158
imp 610 83
all 611
imp 612 83
imp 613 298
imp 614 83
imp 615 83
= 160 501
imp 617 83
all 618
imp 619 83
imp 620 298
imp 621 83
imp 616 622
imp 607 623
imp 623 607
imp 625 83
imp 624 626
imp 627 83
s 522
+ 629 1
= 630 518
imp 631 83
all 632
imp 633 83
imp 613 172
imp 635 83
imp 636 83
imp 620 181
imp 638 83
imp 637 639
imp 634 640
imp 640 634
imp 642 83
imp 641 643
imp 644 83
s 543
+ 646 1
= 647 539
imp 648 83
all 649
imp 650 83
imp 613 202
imp 652 83
imp 653 83
imp 620 212
imp 655 83
imp 654 656
imp 651 657
imp 657 651
imp 659 83
imp 658 660
imp 661 83
s 565
+ 663 1
= 664 561
imp 665 83
all 666
imp 667 83
imp 613 238
imp 669 83
imp 670 83
imp 620 247
imp 672 83
imp 671 673
imp 668 674
imp 674 668
imp 676 83
imp 675 677
imp 678 83
s 586
+ 680 1
= 681 582
imp 682 83
all 683
imp 684 83
imp 613 268
imp 686 83
imp 687 83
imp 620 278
imp 689 83
imp 688 690
imp 685 691
imp 691 685
imp 693 83
imp 692 694
imp 695 83
imp 696 83
imp 679 697
imp 698 83
imp 699 83
imp 662 700
imp 701 83
imp 702 83
imp 645 703
imp 704 83
imp 705 83
imp 628 706
imp 707 83
imp 708 83
imp 601 709
imp 710 83
imp 711 83
imp 580 712
imp 713 83
imp 714 83
imp 558 715
imp 716 83
imp 717 83
imp 537 718
imp 719 83
imp 720 83
imp 515 721
imp 722 83
imp 723 83
imp 480 724
imp 725 83
imp 726 83
imp 463 727
imp 728 83
imp 729 83
imp 446 730
imp 731 83
imp 732 83
imp 429 733
imp 734 83
imp 735 83
imp 412 736
imp 737 83
imp 738 83
imp 395 739
imp 740 83
imp 741 83
imp 374 742
imp 743 83
imp 744 83
imp 352 745
imp 746 83
imp 747 83
imp 331 748
imp 749 83
imp 750 83
imp 309 751
imp 752 83
imp 753 83
imp 286 754
imp 755 83
imp 756 83
imp 255 757
imp 758 83
imp 759 83
imp 220 760
imp 761 83
imp 762 83
imp 189 763
imp 764 83
+ 149 149
+ 766 0
s 767
+ 768 1
= 769 767
imp 770 83
all 771
imp 772 83
imp 164 298
imp 774 83
imp 775 83
imp 776 775
imp 773 777
imp 777 773
imp 779 83
imp 778 780
imp 781 83
hyp
= 767 767
= 769 5
imp 785 83
all 786
imp 787 83
= 767 1
imp 789 83
imp 788 790
spec 125 767 783
spec 791 767 792
mp 773 793 783
+ 767 1
= 795 767
imp 796 83
all 797
imp 798 83
= 795 5
imp 800 83
all 801
imp 802 83
= 8 767
imp 804 83
all 805
imp 806 83
imp 807 789
imp 803 808
spec 146 767 783
spec 809 767 810
= 795 768
imp 812 83
all 813
imp 814 83
imp 788 803
imp 815 816
= 795 17
imp 818 83
all 819
imp 820 83
imp 92 803
imp 821 822
all 823
spec 109 767 783
spec 824 768 825
spec 817 767 826
spec 86 767 783
mp 815 827 828
mp 773 829 783
mp 799 811 830
+ 767 0
= 832 767
spec 797 0 783
= 832 1
= 1 767
add0 0
law 837
+ 1 0
= 767 839
= 766 1
+ 0 149
= 842 2
mul0 0
law 844
refl 842
law 846
subst 843 149 0 845 847
+ 1 149
= 766 849
refl 766
law 851
subst 850 149 0 845 852
subst 841 842 158 848 853
subst 841 158 0 838 854
refl 767
law 856
subst 840 766 0 855 857
subst 789 158 0 838 858
subst 836 767 0 859 857
= 832 839
refl 832
law 862
subst 861 767 0 859 863
subst 835 158 0 838 864
subst 835 0 767 860 865
mp 833 834 866
intro 867
mp 799 831 868
mp 784 794 869
intro 870
mp 773 871 783
intro 872
dne 873
intro 874
mp 778 783 875
= 158 158
= 160 5
imp 878 83
all 879
imp 880 83
= 158 1
imp 882 83
imp 881 883
spec 125 158 783
spec 884 158 885
mp 164 886 783
+ 158 1
= 888 158
imp 889 83
all 890
imp 891 83
= 888 5
imp 893 83
all 894
imp 895 83
= 8 158
imp 897 83
all 898
imp 899 83
imp 900 882
imp 896 901
spec 146 158 783
spec 902 158 903
= 888 159
imp 905 83
all 906
imp 907 83
imp 881 896
imp 908 909
= 888 17
imp 911 83
all 912
imp 913 83
imp 92 896
imp 914 915
all 916
spec 109 158 783
spec 917 159 918
spec 910 158 919
spec 86 158 783
mp 908 920 921
mp 164 922 783
mp 892 904 923
+ 158 0
= 925 158
spec 890 0 783
= 925 1
= 1 158
refl 158
law 930
subst 929 158 0 838 931
= 925 839
refl 925
law 934
subst 933 158 0 838 935
subst 928 158 0 838 936
subst 928 0 158 932 937
mp 926 927 938
intro 939
mp 892 924 940
mp 877 887 941
intro 942
mp 164 783 783
intro 944
intro 945
mp 774 783 946
intro 947
dne 948
mp 164 943 949
intro 950
mp 775 951 783
intro 952
dne 953
intro 954
mp 776 783 955
mp 775 951 956
intro 957
mp 777 958 783
intro 959
dne 960
intro 961
mp 779 876 962
intro 963
mp 782 783 964
= 151 151
= 153 5
imp 967 83
all 968
imp 969 83
= 151 1
imp 971 83
imp 970 972
spec 125 151 783
spec 973 151 974
mp 157 975 783
+ 151 1
= 977 151
imp 978 83
all 979
imp 980 83
= 977 5
imp 982 83
all 983
imp 984 83
= 8 151
imp 986 83
all 987
imp 988 83
imp 989 971
imp 985 990
spec 146 151 783
spec 991 151 992
= 977 152
imp 994 83
all 995
imp 996 83
imp 970 985
imp 997 998
= 977 17
imp 1000 83
all 1001
imp 1002 83
imp 92 985
imp 1003 1004
all 1005
spec 109 151 783
spec 1006 152 1007
spec 999 151 1008
spec 86 151 783
mp 997 1009 1010
mp 157 1011 783
mp 981 993 1012
+ 151 0
= 1014 151
spec 979 0 783
= 1014 1
= 1 151
= 151 839
= 150 1
= 150 849
spec 49 51 783
refl 150
law 1023
subst 1021 148 0 1022 1024
subst 1020 842 158 848 1025
subst 1020 158 0 838 1026
refl 151
law 1028
subst 1019 150 0 1027 1029
subst 971 158 0 838 1030
subst 1018 151 0 1031 1029
= 1014 839
refl 1014
law 1034
subst 1033 151 0 1031 1035
subst 1017 158 0 838 1036
subst 1017 0 151 1032 1037
mp 1015 1016 1038
intro 1039
mp 981 1013 1040
mp 966 976 1041
intro 1042
mp 157 1043 783
intro 1044
dne 1045
intro 1046
mp 185 783 1047
mp 182 783 946
intro 1049
dne 1050
mp 164 943 1051
intro 1052
mp 173 783 946
intro 1054
dne 1055
mp 164 943 1056
intro 1057
mp 174 1058 783
intro 1059
dne 1060
intro 1061
mp 175 783 1062
mp 183 1053 1063
intro 1064
mp 184 1065 783
intro 1066
dne 1067
intro 1068
mp 186 1048 1069
intro 1070
mp 189 783 1071
= 191 191
= 193 5
imp 1074 83
all 1075
imp 1076 83
= 191 1
imp 1078 83
imp 1077 1079
spec 125 191 783
spec 1080 191 1081
mp 197 1082 783
+ 191 1
= 1084 191
imp 1085 83
all 1086
imp 1087 83
= 1084 5
imp 1089 83
all 1090
imp 1091 83
= 8 191
imp 1093 83
all 1094
imp 1095 83
imp 1096 1078
imp 1092 1097
spec 146 191 783
spec 1098 191 1099
= 1084 192
imp 1101 83
all 1102
imp 1103 83
imp 1077 1092
imp 1104 1105
= 1084 17
imp 1107 83
all 1108
imp 1109 83
imp 92 1092
imp 1110 1111
all 1112
spec 109 191 783
spec 1113 192 1114
spec 1106 191 1115
spec 86 191 783
mp 1104 1116 1117
mp 197 1118 783
mp 1088 1100 1119
+ 191 0
= 1121 191
spec 1086 0 783
= 1121 1
= 1 191
= 191 839
= 190 1
+ 0 148
= 1128 2
refl 1128
law 1130
subst 1129 148 0 1022 1131
+ 1 148
= 190 1133
refl 190
law 1135
subst 1134 149 0 845 1136
subst 1127 1128 158 1132 1137
subst 1127 158 0 838 1138
refl 191
law 1140
subst 1126 190 0 1139 1141
subst 1078 158 0 838 1142
subst 1125 191 0 1143 1141
= 1121 839
refl 1121
law 1146
subst 1145 191 0 1143 1147
subst 1124 158 0 838 1148
subst 1124 0 191 1144 1149
mp 1122 1123 1150
intro 1151
mp 1088 1120 1152
mp 1073 1083 1153
intro 1154
mp 197 1155 783
intro 1156
dne 1157
intro 1158
mp 216 783 1159
mp 213 783 946
intro 1161
dne 1162
mp 164 943 1163
intro 1164
mp 203 783 946
intro 1166
dne 1167
mp 164 943 1168
intro 1169
mp 204 1170 783
intro 1171
dne 1172
intro 1173
mp 205 783 1174
mp 214 1165 1175
intro 1176
mp 215 1177 783
intro 1178
dne 1179
intro 1180
mp 217 1160 1181
intro 1182
mp 220 783 1183
s 129
* 0 1185
+ 1186 149
+ 1187 0
= 1188 1188
* 0 481
+ 1190 149
+ 1191 0
s 1192
+ 1193 1
= 1194 5
imp 1195 83
all 1196
imp 1197 83
= 224 1
imp 1199 83
imp 1198 1200
spec 125 1188 783
spec 1201 1188 1202
mp 230 1203 783
+ 224 1
= 1205 224
imp 1206 83
all 1207
imp 1208 83
+ 1192 1
= 1210 5
imp 1211 83
all 1212
imp 1213 83
= 8 1192
imp 1215 83
all 1216
imp 1217 83
imp 1218 1199
imp 1214 1219
spec 146 1188 783
spec 1220 1188 1221
= 1205 225
imp 1223 83
all 1224
imp 1225 83
= 1210 1193
imp 1227 83
all 1228
imp 1229 83
imp 1198 1214
imp 1230 1231
s 96
s 1233
* 0 1234
+ 1235 149
+ 1236 0
+ 1237 1
= 1238 17
imp 1239 83
all 1240
imp 1241 83
= 1238 5
imp 1243 83
all 1244
imp 1245 83
imp 92 1246
imp 1242 1247
all 1248
s 1188
spec 109 1188 783
spec 1249 1250 1251
spec 1232 1188 1252
spec 86 1188 783
mp 1226 1253 1254
mp 230 1255 783
mp 1209 1222 1256
+ 1188 0
= 1258 1188
spec 1207 0 783
+ 224 0
= 1261 1
= 1 224
= 224 839
= 223 1
= 223 849
= 222 1
+ 51 1
+ 51 1268
* 0 1269
spec 49 1269 783
= 222 48
= 221 1
+ 1268 51
+ 51 5
+ 1275 51
= 1276 1
+ 1 51
+ 51 1278
+ 5 51
+ 51 1280
= 1281 1268
spec 15 1 783
spec 14 51 1283
refl 1279
law 1285
subst 1282 1278 1268 1284 1286
+ 1275 1
+ 51 8
= 1288 1289
all 1290
spec 23 51 783
spec 1291 1 1292
spec 1290 51 1293
subst 1277 1279 1269 1287 1294
s 1268
= 1 1276
+ 1268 0
s 1298
+ 1275 0
s 1300
= 1301 129
add0 1268
law 1303
refl 1299
law 1305
subst 1302 1298 1268 1304 1306
addS 1268 0
law 1308
subst 1277 1299 1296 1307 1309
refl 1274
law 1311
subst 1297 1274 1296 1310 1312
= 221 129
= 6 1
= 1 1280
= 1280 1
s 839
+ 5 0
s 1319
= 1320 129
add0 1
law 1322
refl 1318
law 1324
subst 1321 839 1 1323 1325
addS 1 0
law 1327
subst 1317 1318 129 1326 1328
refl 1278
law 1330
subst 1316 1278 129 1329 1331
subst 1315 1278 1268 1284 1332
refl 1185
law 1334
subst 1314 129 1268 1333 1335
subst 1273 1296 1274 1313 1336
subst 1273 1274 1269 1295 1337
refl 1186
law 1339
subst 1272 1185 1269 1338 1340
subst 1267 1270 0 1271 1341
refl 1187
law 1343
subst 1266 1186 0 1342 1344
subst 1265 842 158 848 1345
subst 1265 158 0 838 1346
refl 1188
law 1348
subst 1264 1187 0 1347 1349
subst 1199 158 0 838 1350
subst 1263 1188 0 1351 1349
= 1261 839
refl 1258
law 1354
subst 1353 1188 0 1351 1355
subst 1262 158 0 838 1356
subst 1262 0 1188 1352 1357
mp 1259 1260 1358
intro 1359
mp 1209 1257 1360
mp 1189 1204 1361
intro 1362
mp 230 1363 783
intro 1364
dne 1365
intro 1366
mp 251 783 1367
mp 248 783 946
intro 1369
dne 1370
mp 164 943 1371
intro 1372
mp 239 783 946
intro 1374
dne 1375
mp 164 943 1376
intro 1377
mp 240 1378 783
intro 1379
dne 1380
intro 1381
mp 241 783 1382
mp 249 1373 1383
intro 1384
mp 250 1385 783
intro 1386
dne 1387
intro 1388
mp 252 1368 1389
intro 1390
mp 255 783 1391
+ 149 1186
+ 1393 0
= 1394 1394
+ 149 1190
+ 1396 0
s 1397
+ 1398 1
= 1399 5
imp 1400 83
all 1401
imp 1402 83
= 257 1
imp 1404 83
imp 1403 1405
spec 125 1394 783
spec 1406 1394 1407
mp 263 1408 783
+ 257 1
= 1410 257
imp 1411 83
all 1412
imp 1413 83
+ 1397 1
= 1415 5
imp 1416 83
all 1417
imp 1418 83
= 8 1397
imp 1420 83
all 1421
imp 1422 83
imp 1423 1404
imp 1419 1424
spec 146 1394 783
spec 1425 1394 1426
= 1410 258
imp 1428 83
all 1429
imp 1430 83
= 1415 1398
imp 1432 83
all 1433
imp 1434 83
imp 1403 1419
imp 1435 1436
+ 149 1235
+ 1438 0
+ 1439 1
= 1440 17
imp 1441 83
all 1442
imp 1443 83
= 1440 5
imp 1445 83
all 1446
imp 1447 83
imp 92 1448
imp 1444 1449
all 1450
s 1394
spec 109 1394 783
spec 1451 1452 1453
spec 1437 1394 1454
spec 86 1394 783
mp 1431 1455 1456
mp 263 1457 783
mp 1414 1427 1458
+ 1394 0
= 1460 1394
spec 1412 0 783
+ 257 0
= 1463 1
= 1 257
= 257 839
= 256 1
+ 0 1186
+ 0 222
= 1469 2
refl 1468
law 1471
subst 1470 1186 0 1342 1472
+ 1 222
= 256 1474
refl 1393
law 1476
subst 1475 149 0 845 1477
subst 1467 1468 158 1473 1478
subst 1467 158 0 838 1479
refl 1394
law 1481
subst 1466 1393 0 1480 1482
subst 1404 158 0 838 1483
subst 1465 1394 0 1484 1482
= 1463 839
refl 1460
law 1487
subst 1486 1394 0 1484 1488
subst 1464 158 0 838 1489
subst 1464 0 1394 1485 1490
mp 1461 1462 1491
intro 1492
mp 1414 1459 1493
mp 1395 1409 1494
intro 1495
mp 263 1496 783
intro 1497
dne 1498
intro 1499
mp 282 783 1500
mp 279 783 946
intro 1502
dne 1503
mp 164 943 1504
intro 1505
mp 269 783 946
intro 1507
dne 1508
mp 164 943 1509
intro 1510
mp 270 1511 783
intro 1512
dne 1513
intro 1514
mp 271 783 1515
mp 280 1506 1516
intro 1517
mp 281 1518 783
intro 1519
dne 1520
intro 1521
mp 283 1501 1522
intro 1523
mp 286 783 1524
= 289 293
= 291 5
imp 1527 83
all 1528
imp 1529 83
= 289 1
imp 1531 83
imp 1530 1532
spec 125 289 783
spec 1533 293 1534
mp 297 1535 783
+ 293 1
= 1537 289
imp 1538 83
all 1539
imp 1540 83
+ 289 1
= 1542 293
imp 1543 83
all 1544
imp 1545 83
= 1542 5
imp 1547 83
all 1548
imp 1549 83
= 8 289
imp 1551 83
all 1552
imp 1553 83
imp 1554 1531
imp 1550 1555
spec 146 289 783
spec 1556 293 1557
= 1542 290
imp 1559 83
all 1560
imp 1561 83
imp 1530 1550
imp 1562 1563
= 1542 17
imp 1565 83
all 1566
imp 1567 83
imp 92 1550
imp 1568 1569
all 1570
spec 109 289 783
spec 1571 290 1572
spec 1564 293 1573
spec 86 289 783
mp 1562 1574 1575
mp 297 1576 783
mp 1546 1558 1577
+ 293 0
= 1579 289
spec 1539 0 783
= 1579 1
= 1 289
= 289 839
= 288 1
= 288 849
mul0 51
law 1587
refl 288
law 1589
subst 1586 287 0 1588 1590
subst 1585 842 158 848 1591
subst 1585 158 0 838 1592
refl 289
law 1594
subst 1584 288 0 1593 1595
subst 1531 158 0 838 1596
subst 1583 289 0 1597 1595
= 1579 839
= 293 1
= 293 839
= 292 1
+ 0 287
= 1603 2
refl 1603
law 1605
subst 1604 287 0 1588 1606
+ 1 287
= 292 1608
refl 292
law 1610
subst 1609 149 0 845 1611
subst 1602 1603 158 1607 1612
subst 1602 158 0 838 1613
refl 293
law 1615
subst 1601 292 0 1614 1616
subst 1600 158 0 838 1617
refl 1579
law 1619
subst 1599 293 0 1618 1620
subst 1582 158 0 838 1621
subst 1582 0 289 1598 1622
mp 1580 1581 1623
intro 1624
mp 1541 1578 1625
mp 1526 1536 1626
intro 1627
mp 297 1628 783
intro 1629
dne 1630
intro 1631
mp 305 783 1632
= 165 158
= 167 5
imp 1635 83
all 1636
imp 1637 83
= 165 1
imp 1639 83
imp 1638 1640
spec 125 165 783
spec 1641 158 1642
mp 171 1643 783
= 888 165
imp 1645 83
all 1646
imp 1647 83
+ 165 1
= 1649 158
imp 1650 83
all 1651
imp 1652 83
= 1649 5
imp 1654 83
all 1655
imp 1656 83
= 8 165
imp 1658 83
all 1659
imp 1660 83
imp 1661 1639
imp 1657 1662
spec 146 165 783
spec 1663 158 1664
= 1649 166
imp 1666 83
all 1667
imp 1668 83
imp 1638 1657
imp 1669 1670
= 1649 17
imp 1672 83
all 1673
imp 1674 83
imp 92 1657
imp 1675 1676
all 1677
spec 109 165 783
spec 1678 166 1679
spec 1671 158 1680
spec 86 165 783
mp 1669 1681 1682
mp 171 1683 783
mp 1653 1665 1684
+ 158 51
= 1686 165
spec 1646 51 783
= 1686 1
= 1 165
add0 51
law 1691
refl 165
law 1693
subst 1690 165 51 1692 1694
spec 3 51 783
= 1686 1278
refl 1686
law 1698
subst 1697 158 0 838 1699
subst 1689 176 51 1696 1700
subst 1689 51 165 1695 1701
mp 1687 1688 1702
intro 1703
mp 1648 1685 1704
mp 1634 1644 1705
intro 1706
mp 171 783 783
intro 1708
intro 1709
mp 302 783 1710
intro 1711
dne 1712
mp 171 1707 1713
intro 1714
mp 299 783 946
intro 1716
dne 1717
mp 164 943 1718
intro 1719
mp 300 1720 783
intro 1721
dne 1722
intro 1723
mp 301 783 1724
mp 303 1715 1725
intro 1726
mp 304 1727 783
intro 1728
dne 1729
intro 1730
mp 306 1633 1731
intro 1732
mp 309 783 1733
= 312 316
= 314 5
imp 1736 83
all 1737
imp 1738 83
= 312 1
imp 1740 83
imp 1739 1741
spec 125 312 783
spec 1742 316 1743
mp 320 1744 783
+ 316 1
= 1746 312
imp 1747 83
all 1748
imp 1749 83
+ 312 1
= 1751 316
imp 1752 83
all 1753
imp 1754 83
= 1751 5
imp 1756 83
all 1757
imp 1758 83
= 8 312
imp 1760 83
all 1761
imp 1762 83
imp 1763 1740
imp 1759 1764
spec 146 312 783
spec 1765 316 1766
= 1751 313
imp 1768 83
all 1769
imp 1770 83
imp 1739 1759
imp 1771 1772
= 1751 17
imp 1774 83
all 1775
imp 1776 83
imp 92 1759
imp 1777 1778
all 1779
spec 109 312 783
spec 1780 313 1781
spec 1773 316 1782
spec 86 312 783
mp 1771 1783 1784
mp 320 1785 783
mp 1755 1767 1786
+ 316 51
= 1788 312
spec 1748 51 783
= 1788 1
= 1 312
= 312 839
= 311 1
+ 51 149
= 1795 1268
refl 1795
law 1797
subst 1796 149 0 845 1798
= 311 849
spec 56 51 783
refl 311
law 1802
subst 1800 310 51 1801 1803
subst 1794 1795 165 1799 1804
subst 1794 165 51 1692 1805
refl 312
law 1807
subst 1793 311 51 1806 1808
subst 1740 165 51 1692 1809
subst 1792 312 51 1810 1808
= 1788 1278
= 316 1
= 316 839
= 315 1
= 315 1608
refl 315
law 1817
subst 1816 148 0 1022 1818
subst 1815 1603 158 1607 1819
subst 1815 158 0 838 1820
refl 316
law 1822
subst 1814 315 0 1821 1823
subst 1813 158 0 838 1824
refl 1788
law 1826
subst 1812 316 0 1825 1827
subst 1791 176 51 1696 1828
subst 1791 51 312 1811 1829
mp 1789 1790 1830
intro 1831
mp 1750 1787 1832
mp 1735 1745 1833
intro 1834
mp 320 1835 783
intro 1836
dne 1837
intro 1838
mp 327 783 1839
mp 324 783 1710
intro 1841
dne 1842
mp 171 1707 1843
intro 1844
mp 321 783 1710
intro 1846
dne 1847
mp 171 1707 1848
intro 1849
mp 322 1850 783
intro 1851
dne 1852
intro 1853
mp 323 783 1854
mp 325 1845 1855
intro 1856
mp 326 1857 783
intro 1858
dne 1859
intro 1860
mp 328 1840 1861
intro 1862
mp 331 783 1863
intro 783
+ 159 0
= 1866 176
spec 178 0 783
= 1866 1
= 1 176
refl 176
law 1871
subst 1870 176 51 1696 1872
= 1866 839
= 159 129
refl 159
law 1876
subst 1875 158 0 838 1877
refl 1866
law 1879
subst 1874 159 51 1878 1880
subst 1869 165 51 1692 1881
subst 1869 51 176 1873 1882
mp 1867 1868 1883
intro 1884
mp 180 783 1885
= 1866 165
spec 199 0 783
subst 1869 51 165 1695 1882
mp 1887 1888 1889
intro 1890
mp 201 1886 1891
intro 1892
mp 343 783 1893
mp 83 1865 1894
intro 1895
mp 344 1896 783
intro 1897
dne 1898
intro 1899
intro 1900
mp 348 783 1901
+ 334 0
= 1903 337
spec 339 0 783
= 1903 1
= 1 337
= 337 1
= 337 839
= 336 1
+ 0 310
= 1911 2
refl 1911
law 1913
subst 1912 310 51 1801 1914
+ 1 310
= 336 1916
refl 336
law 1918
subst 1917 149 0 845 1919
subst 1910 1911 176 1915 1920
subst 1910 176 51 1696 1921
refl 337
law 1923
subst 1909 336 51 1922 1924
subst 1908 165 51 1692 1925
subst 1907 337 51 1926 1924
= 1903 839
= 334 129
= 333 1
= 333 839
= 332 1
= 332 1133
refl 332
law 1934
subst 1933 287 0 1588 1935
subst 1932 1128 158 1132 1936
subst 1932 158 0 838 1937
refl 333
law 1939
subst 1931 332 0 1938 1940
subst 1930 158 0 838 1941
refl 334
law 1943
subst 1929 333 0 1942 1944
refl 1903
law 1946
subst 1928 334 51 1945 1947
subst 1906 165 51 1692 1948
subst 1906 51 337 1927 1949
mp 1904 1905 1950
intro 1951
intro 1952
mp 349 1902 1953
intro 1954
mp 352 783 1955
* 51 1185
+ 1957 149
+ 1958 0
+ 1186 287
+ 1960 0
= 1959 1961
* 51 481
+ 1963 149
+ 1964 0
s 1965
+ 1966 1
= 1967 5
imp 1968 83
all 1969
imp 1970 83
= 355 1
imp 1972 83
imp 1971 1973
spec 125 1959 783
spec 1974 1961 1975
mp 363 1976 783
+ 359 1
= 1978 355
imp 1979 83
all 1980
imp 1981 83
+ 355 1
= 1983 359
imp 1984 83
all 1985
imp 1986 83
+ 1965 1
= 1988 5
imp 1989 83
all 1990
imp 1991 83
= 8 1965
imp 1993 83
all 1994
imp 1995 83
imp 1996 1972
imp 1992 1997
spec 146 1959 783
spec 1998 1961 1999
= 1983 356
imp 2001 83
all 2002
imp 2003 83
= 1988 1966
imp 2005 83
all 2006
imp 2007 83
imp 1971 1992
imp 2008 2009
* 51 1234
+ 2011 149
+ 2012 0
+ 2013 1
= 2014 17
imp 2015 83
all 2016
imp 2017 83
= 2014 5
imp 2019 83
all 2020
imp 2021 83
imp 92 2022
imp 2018 2023
all 2024
s 1959
spec 109 1959 783
spec 2025 2026 2027
spec 2010 1961 2028
spec 86 1959 783
mp 2004 2029 2030
mp 363 2031 783
mp 1987 2000 2032
s 51
+ 2034 1
+ 1961 2035
= 2036 1959
spec 1980 2035 783
+ 2034 5
+ 359 2039
= 2040 1
= 1 355
+ 1269 0
add0 1269
law 2044
= 355 839
= 354 1
+ 1269 149
+ 51 1275
+ 2049 149
+ 2049 1
= 2050 2051
refl 2048
law 2053
subst 2052 149 0 845 2054
= 354 849
= 353 1
* 51 1269
* 51 2049
= 2059 1
* 51 1268
+ 310 2061
* 51 1275
+ 310 2063
= 2064 1
+ 51 2061
+ 51 2063
= 2067 1268
= 2063 1
+ 310 55
* 51 5
+ 310 2071
= 2072 1
+ 51 55
+ 51 2071
= 2075 1268
spec 56 1 783
refl 2074
law 2078
subst 2076 55 1 2077 2079
+ 1 2071
= 2072 2081
refl 2070
law 2083
subst 2082 310 51 1801 2084
subst 2073 2074 1268 2080 2085
= 2061 2070
* 51 8
+ 2071 55
= 2088 2089
all 2090
spec 74 51 783
spec 2091 51 2092
spec 2087 1 2093
subst 2069 2070 1268 2086 2094
refl 2066
law 2096
subst 2068 2061 1268 2095 2097
+ 1 2063
= 2064 2099
refl 2062
law 2101
subst 2100 310 51 1801 2102
subst 2065 2066 1269 2098 2103
spec 2087 1268 2093
subst 2060 2062 1269 2104 2105
= 353 55
refl 1957
law 2108
subst 2107 1185 1269 1338 2109
subst 2057 2058 1269 2106 2110
refl 1958
law 2112
subst 2056 1957 1269 2111 2113
subst 2047 2048 2043 2055 2114
subst 2047 2043 1269 2045 2115
refl 1959
law 2117
subst 2046 1958 1269 2116 2118
subst 1972 2043 1269 2045 2119
subst 2042 1959 1269 2120 2118
+ 0 1269
spec 3 1269 783
+ 0 2035
+ 0 2039
= 2125 2
= 2039 1
+ 51 51
+ 2128 1
= 2129 1269
spec 1291 51 1292
spec 2130 1 2131
= 2039 13
= 1 2128
= 2128 1
= 166 129
refl 166
law 2137
subst 2136 165 51 1692 2138
addS 51 0
law 2140
subst 2135 166 2034 2139 2141
refl 2128
law 2143
subst 2134 2128 2034 2142 2144
refl 2035
law 2146
subst 2133 2034 2128 2145 2147
subst 2127 2129 1269 2132 2148
refl 2124
law 2150
subst 2126 2035 1269 2149 2151
+ 1 2039
= 2040 2153
= 359 1
= 359 839
= 358 1
= 358 1608
refl 1960
law 2159
subst 2158 1186 0 1342 2160
subst 2157 1603 158 1607 2161
subst 2157 158 0 838 2162
refl 1961
law 2164
subst 2156 1960 0 2163 2165
subst 2155 158 0 838 2166
refl 2036
law 2168
subst 2154 1961 0 2167 2169
subst 2041 2124 2122 2152 2170
subst 2041 2122 1269 2123 2171
subst 2041 1269 1959 2121 2172
mp 2037 2038 2173
intro 2174
mp 1982 2033 2175
mp 1962 1977 2176
intro 2177
mp 363 2178 783
intro 2179
dne 2180
intro 2181
mp 370 783 2182
mp 367 783 1710
intro 2184
dne 2185
mp 171 1707 2186
intro 2187
+ 1185 0
= 2189 158
= 503 5
imp 2191 83
all 2192
imp 2193 83
= 231 1
imp 2195 83
imp 2194 2196
spec 125 2189 783
spec 2197 158 2198
mp 237 2199 783
= 888 231
imp 2201 83
all 2202
imp 2203 83
+ 231 1
= 2205 158
imp 2206 83
all 2207
imp 2208 83
+ 501 1
= 2210 5
imp 2211 83
all 2212
imp 2213 83
= 8 501
imp 2215 83
all 2216
imp 2217 83
imp 2218 2195
imp 2214 2219
spec 146 2189 783
spec 2220 158 2221
= 2205 232
imp 2223 83
all 2224
imp 2225 83
= 2210 502
imp 2227 83
all 2228
imp 2229 83
imp 2194 2214
imp 2230 2231
+ 1234 0
+ 2233 1
= 2234 17
imp 2235 83
all 2236
imp 2237 83
= 2234 5
imp 2239 83
all 2240
imp 2241 83
imp 92 2242
imp 2238 2243
all 2244
s 2189
spec 109 2189 783
spec 2245 2246 2247
spec 2232 158 2248
spec 86 2189 783
mp 2226 2249 2250
mp 237 2251 783
mp 2209 2222 2252
+ 158 2035
= 2254 2189
spec 2202 2035 783
+ 158 2039
= 2257 1
= 1 231
= 231 839
refl 2189
law 2261
subst 2260 1185 1269 1338 2262
subst 2195 2043 1269 2045 2263
subst 2259 2189 1269 2264 2262
= 2257 2153
refl 2254
law 2267
subst 2266 158 0 838 2268
subst 2258 2124 2122 2152 2269
subst 2258 2122 1269 2123 2270
subst 2258 1269 2189 2265 2271
mp 2255 2256 2272
intro 2273
mp 2204 2253 2274
mp 2190 2200 2275
intro 2276
mp 237 783 783
intro 2278
intro 2279
mp 364 783 2280
intro 2281
dne 2282
mp 237 2277 2283
intro 2284
mp 365 2285 783
intro 2286
dne 2287
intro 2288
mp 366 783 2289
mp 368 2188 2290
intro 2291
mp 369 2292 783
intro 2293
dne 2294
intro 2295
mp 371 2183 2296
intro 2297
mp 374 783 2298
+ 159 1268
= 2300 2189
spec 265 1268 783
+ 159 1275
= 2303 1
+ 1 1275
= 2303 2305
refl 2300
law 2307
subst 2306 159 51 1878 2308
subst 2304 1269 2189 2265 2309
mp 2301 2302 2310
intro 2311
mp 267 1886 2312
intro 2313
mp 386 783 2314
mp 83 1865 2315
intro 2316
mp 387 2317 783
intro 2318
dne 2319
intro 2320
intro 2321
mp 391 783 2322
+ 287 1186
+ 2324 0
s 2325
+ 2326 1268
+ 149 1957
+ 2328 0
= 2327 2329
spec 382 1268 783
+ 377 1275
= 2332 1
= 1 380
= 380 1
= 380 839
= 379 1
+ 0 1957
+ 0 353
= 2339 2
refl 2338
law 2341
subst 2340 1957 1269 2111 2342
+ 1 353
= 379 2344
refl 2328
law 2346
subst 2345 149 0 845 2347
subst 2337 2338 2122 2343 2348
subst 2337 2122 1269 2123 2349
refl 2329
law 2351
subst 2336 2328 1269 2350 2352
subst 2335 2043 1269 2045 2353
subst 2334 2329 1269 2354 2352
= 2332 2305
= 377 129
= 376 1
= 376 839
= 375 1
= 375 1474
refl 2324
law 2362
subst 2361 287 0 1588 2363
subst 2360 1468 158 1473 2364
subst 2360 158 0 838 2365
refl 2325
law 2367
subst 2359 2324 0 2366 2368
subst 2358 158 0 838 2369
refl 2326
law 2371
subst 2357 2325 0 2370 2372
refl 2327
law 2374
subst 2356 2326 51 2373 2375
subst 2333 1269 2329 2355 2376
mp 2330 2331 2377
intro 2378
intro 2379
mp 392 2323 2380
intro 2381
mp 395 783 2382
= 293 289
= 397 5
imp 2385 83
all 2386
imp 2387 83
imp 1600 83
imp 2388 2389
spec 125 293 783
spec 2390 289 2391
mp 401 2392 783
= 1537 5
imp 2394 83
all 2395
imp 2396 83
= 8 293
imp 2398 83
all 2399
imp 2400 83
imp 2401 1600
imp 2397 2402
spec 146 293 783
spec 2403 289 2404
= 1537 396
imp 2406 83
all 2407
imp 2408 83
imp 2388 2397
imp 2409 2410
= 1537 17
imp 2412 83
all 2413
imp 2414 83
imp 92 2397
imp 2415 2416
all 2417
spec 109 293 783
spec 2418 396 2419
spec 2411 289 2420
spec 86 293 783
mp 2409 2421 2422
mp 401 2423 783
mp 1541 2405 2424
+ 289 0
= 2426 293
spec 1544 0 783
= 2426 1
= 1 293
subst 2430 293 0 1618 1616
= 2426 839
refl 2426
law 2433
subst 2432 289 0 1597 2434
subst 2429 158 0 838 2435
subst 2429 0 293 2431 2436
mp 2427 2428 2437
intro 2438
mp 1546 2425 2439
mp 2384 2393 2440
intro 2441
mp 401 2442 783
intro 2443
dne 2444
intro 2445
mp 408 783 2446
mp 405 783 946
intro 2448
dne 2449
mp 164 943 2450
intro 2451
= 176 158
= 207 5
imp 2454 83
all 2455
imp 2456 83
= 176 1
imp 2458 83
imp 2457 2459
spec 125 176 783
spec 2460 158 2461
mp 211 2462 783
= 888 176
imp 2464 83
all 2465
imp 2466 83
+ 176 1
= 2468 158
imp 2469 83
all 2470
imp 2471 83
= 2468 5
imp 2473 83
all 2474
imp 2475 83
= 8 176
imp 2477 83
all 2478
imp 2479 83
imp 2480 2458
imp 2476 2481
spec 146 176 783
spec 2482 158 2483
= 2468 206
imp 2485 83
all 2486
imp 2487 83
imp 2457 2476
imp 2488 2489
= 2468 17
imp 2491 83
all 2492
imp 2493 83
imp 92 2476
imp 2494 2495
all 2496
spec 109 176 783
spec 2497 206 2498
spec 2490 158 2499
spec 86 176 783
mp 2488 2500 2501
mp 211 2502 783
mp 2472 2484 2503
= 1686 176
spec 2465 51 783
subst 1689 51 176 1873 1701
mp 2505 2506 2507
intro 2508
mp 2467 2504 2509
mp 2453 2463 2510
intro 2511
mp 211 783 783
intro 2513
intro 2514
mp 402 783 2515
intro 2516
dne 2517
mp 211 2512 2518
intro 2519
mp 403 2520 783
intro 2521
dne 2522
intro 2523
mp 404 783 2524
mp 406 2452 2525
intro 2526
mp 407 2527 783
intro 2528
dne 2529
intro 2530
mp 409 2447 2531
intro 2532
mp 412 783 2533
mp 201 783 1891
mp 180 2535 1885
intro 2536
intro 2537
intro 2538
mp 425 783 2539
+ 413 0
= 2541 312
spec 416 0 783
= 2541 1
= 2541 839
= 413 129
refl 413
law 2547
subst 2546 316 0 1825 2548
refl 2541
law 2550
subst 2545 413 51 2549 2551
subst 2544 165 51 1692 2552
subst 2544 51 312 1811 2553
mp 2542 2543 2554
intro 2555
intro 2556
mp 426 2540 2557
intro 2558
mp 429 783 2559
= 337 333
= 431 5
imp 2562 83
all 2563
imp 2564 83
imp 1908 83
imp 2565 2566
spec 125 337 783
spec 2567 333 2568
mp 435 2569 783
+ 333 1
= 2571 337
imp 2572 83
all 2573
imp 2574 83
+ 337 1
= 2576 333
imp 2577 83
all 2578
imp 2579 83
= 2576 5
imp 2581 83
all 2582
imp 2583 83
= 8 337
imp 2585 83
all 2586
imp 2587 83
imp 2588 1908
imp 2584 2589
spec 146 337 783
spec 2590 333 2591
= 2576 430
imp 2593 83
all 2594
imp 2595 83
imp 2565 2584
imp 2596 2597
= 2576 17
imp 2599 83
all 2600
imp 2601 83
imp 92 2584
imp 2602 2603
all 2604
spec 109 337 783
spec 2605 430 2606
spec 2598 333 2607
spec 86 337 783
mp 2596 2608 2609
mp 435 2610 783
mp 2580 2592 2611
+ 333 51
= 2613 337
spec 2573 51 783
= 2613 1
= 2613 1278
refl 2613
law 2618
subst 2617 333 0 1942 2619
subst 2616 176 51 1696 2620
subst 2616 51 337 1927 2621
mp 2614 2615 2622
intro 2623
mp 2575 2612 2624
mp 2561 2570 2625
intro 2626
mp 435 2627 783
intro 2628
dne 2629
intro 2630
mp 442 783 2631
mp 439 783 2515
intro 2633
dne 2634
mp 211 2512 2635
intro 2636
mp 436 783 2515
intro 2638
dne 2639
mp 211 2512 2640
intro 2641
mp 437 2642 783
intro 2643
dne 2644
intro 2645
mp 438 783 2646
mp 440 2637 2647
intro 2648
mp 441 2649 783
intro 2650
dne 2651
intro 2652
mp 443 2632 2653
intro 2654
mp 446 783 2655
+ 0 1185
= 2300 2657
spec 244 1268 783
= 1 242
= 242 1
= 242 2
refl 2657
law 2663
subst 2662 1185 1269 1338 2664
subst 2661 2122 1269 2123 2665
subst 2660 2657 1269 2666 2664
subst 2304 1269 2657 2667 2309
mp 2658 2659 2668
intro 2669
mp 246 2535 2670
intro 2671
intro 2672
intro 2673
mp 459 783 2674
s 1961
+ 2676 1268
= 2677 1959
spec 450 1268 783
+ 447 1275
= 2680 1
= 2680 2305
= 447 129
refl 2676
law 2684
subst 2683 1961 0 2167 2685
refl 2677
law 2687
subst 2682 2676 51 2686 2688
subst 2681 1269 1959 2121 2689
mp 2678 2679 2690
intro 2691
intro 2692
mp 460 2675 2693
intro 2694
mp 463 783 2695
= 2329 2325
+ 149 1963
+ 2698 0
s 2699
+ 2700 1
= 2701 5
imp 2702 83
all 2703
imp 2704 83
imp 2335 83
imp 2705 2706
spec 125 2329 783
spec 2707 2325 2708
mp 469 2709 783
+ 376 1
= 2711 380
imp 2712 83
all 2713
imp 2714 83
+ 380 1
= 2716 376
imp 2717 83
all 2718
imp 2719 83
+ 2699 1
= 2721 5
imp 2722 83
all 2723
imp 2724 83
= 8 2699
imp 2726 83
all 2727
imp 2728 83
imp 2729 2335
imp 2725 2730
spec 146 2329 783
spec 2731 2325 2732
= 2716 464
imp 2734 83
all 2735
imp 2736 83
= 2721 2700
imp 2738 83
all 2739
imp 2740 83
imp 2705 2725
imp 2741 2742
+ 149 2011
+ 2744 0
+ 2745 1
= 2746 17
imp 2747 83
all 2748
imp 2749 83
= 2746 5
imp 2751 83
all 2752
imp 2753 83
imp 92 2754
imp 2750 2755
all 2756
s 2329
spec 109 2329 783
spec 2757 2758 2759
spec 2743 2325 2760
spec 86 2329 783
mp 2737 2761 2762
mp 469 2763 783
mp 2720 2733 2764
+ 2325 2035
= 2766 2329
spec 2713 2035 783
+ 376 2039
= 2769 1
= 2769 2153
refl 2766
law 2772
subst 2771 2325 0 2370 2773
subst 2770 2124 2122 2152 2774
subst 2770 2122 1269 2123 2775
subst 2770 1269 2329 2355 2776
mp 2767 2768 2777
intro 2778
mp 2715 2765 2779
mp 2697 2710 2780
intro 2781
mp 469 2782 783
intro 2783
dne 2784
intro 2785
mp 476 783 2786
= 2657 158
= 609 5
imp 2789 83
all 2790
imp 2791 83
imp 2661 83
imp 2792 2793
spec 125 2657 783
spec 2794 158 2795
mp 277 2796 783
= 888 242
imp 2798 83
all 2799
imp 2800 83
+ 242 1
= 2802 158
imp 2803 83
all 2804
imp 2805 83
+ 493 1
= 2807 5
imp 2808 83
all 2809
imp 2810 83
= 8 493
imp 2812 83
all 2813
imp 2814 83
imp 2815 2661
imp 2811 2816
spec 146 2657 783
spec 2817 158 2818
= 2802 272
imp 2820 83
all 2821
imp 2822 83
= 2807 608
imp 2824 83
all 2825
imp 2826 83
imp 2792 2811
imp 2827 2828
+ 0 1234
+ 2830 1
= 2831 17
imp 2832 83
all 2833
imp 2834 83
= 2831 5
imp 2836 83
all 2837
imp 2838 83
imp 92 2839
imp 2835 2840
all 2841
s 2657
spec 109 2657 783
spec 2842 2843 2844
spec 2829 158 2845
spec 86 2657 783
mp 2823 2846 2847
mp 277 2848 783
mp 2806 2819 2849
= 2254 2657
spec 2799 2035 783
subst 2258 1269 2657 2667 2271
mp 2851 2852 2853
intro 2854
mp 2801 2850 2855
mp 2788 2797 2856
intro 2857
mp 277 783 783
intro 2859
intro 2860
mp 473 783 2861
intro 2862
dne 2863
mp 277 2858 2864
intro 2865
mp 470 783 2515
intro 2867
dne 2868
mp 211 2512 2869
intro 2870
mp 471 2871 783
intro 2872
dne 2873
intro 2874
mp 472 783 2875
mp 474 2866 2876
intro 2877
mp 475 2878 783
intro 2879
dne 2880
intro 2881
mp 477 2787 2882
intro 2883
mp 480 783 2884
* 221 0
+ 2886 149
+ 2887 0
+ 149 2886
+ 2889 0
= 2888 2890
* 1234 0
+ 2892 149
+ 2893 0
s 2894
+ 2895 1
= 2896 5
imp 2897 83
all 2898
imp 2899 83
= 484 1
imp 2901 83
imp 2900 2902
spec 125 2888 783
spec 2903 2890 2904
mp 492 2905 783
+ 488 1
= 2907 484
imp 2908 83
all 2909
imp 2910 83
+ 484 1
= 2912 488
imp 2913 83
all 2914
imp 2915 83
+ 2894 1
= 2917 5
imp 2918 83
all 2919
imp 2920 83
= 8 2894
imp 2922 83
all 2923
imp 2924 83
imp 2925 2901
imp 2921 2926
spec 146 2888 783
spec 2927 2890 2928
= 2912 485
imp 2930 83
all 2931
imp 2932 83
= 2917 2895
imp 2934 83
all 2935
imp 2936 83
imp 2900 2921
imp 2937 2938
v n4
s 2940
s 2941
* 2942 0
+ 2943 149
+ 2944 0
+ 2945 1
= 2946 17
imp 2947 83
all 2948
imp 2949 83
= 2946 5
imp 2951 83
all 2952
imp 2953 83
imp 92 2954
imp 2950 2955
all 2956
s 2888
spec 109 2888 783
spec 2957 2958 2959
spec 2939 2890 2960
spec 86 2888 783
mp 2933 2961 2962
mp 492 2963 783
mp 2916 2929 2964
+ 2890 0
= 2966 2888
spec 2909 0 783
+ 488 0
= 2969 1
= 1 484
= 484 839
= 483 1
= 483 849
= 482 1
* 2049 0
mul0 2049
law 2977
* 1 0
= 482 2979
= 481 1
+ 51 17
+ 2982 51
= 2983 1
+ 17 51
+ 51 2985
= 2986 1268
= 25 42
spec 15 5 783
spec 2988 51 2989
refl 1281
law 2991
subst 2987 1280 1275 2990 2992
+ 2982 1
+ 51 25
= 2994 2995
spec 1291 5 1292
spec 2996 51 2997
subst 2984 1281 2049 2993 2998
s 1275
= 1 2983
+ 2982 0
s 3002
= 3003 129
add0 1275
law 3005
refl 1301
law 3007
subst 3004 1300 1275 3006 3008
addS 1275 0
law 3010
subst 2984 1301 3000 3009 3011
refl 1276
law 3013
subst 3001 1276 3000 3012 3014
= 481 129
= 117 1
= 1 2985
= 2985 1
+ 17 0
s 3020
= 3021 129
add0 5
law 3023
refl 1320
law 3025
subst 3022 1319 5 3024 3026
addS 5 0
law 3028
subst 3019 1320 6 3027 3029
refl 1280
law 3031
subst 3018 1280 6 3030 3032
subst 3017 1280 1275 2990 3033
refl 221
law 3035
subst 3016 6 1275 3034 3036
subst 2981 3000 1276 3015 3037
subst 2981 1276 2049 2999 3038
refl 2886
law 3040
subst 2980 221 2049 3039 3041
subst 2975 2976 0 2978 3042
refl 2887
law 3044
subst 2974 2886 0 3043 3045
subst 2973 842 158 848 3046
subst 2973 158 0 838 3047
refl 2888
law 3049
subst 2972 2887 0 3048 3050
subst 2901 158 0 838 3051
subst 2971 2888 0 3052 3050
= 2969 839
= 488 1
= 488 839
= 487 1
+ 0 2886
+ 0 482
= 3059 2
refl 3058
law 3061
subst 3060 2886 0 3043 3062
+ 1 482
= 487 3064
refl 2889
law 3066
subst 3065 149 0 845 3067
subst 3057 3058 158 3063 3068
subst 3057 158 0 838 3069
refl 2890
law 3071
subst 3056 2889 0 3070 3072
subst 3055 158 0 838 3073
refl 2966
law 3075
subst 3054 2890 0 3074 3076
subst 2970 158 0 838 3077
subst 2970 0 2888 3053 3078
mp 2967 2968 3079
intro 3080
mp 2911 2965 3081
mp 2891 2906 3082
intro 3083
mp 492 3084 783
intro 3085
dne 3086
intro 3087
mp 511 783 3088
= 231 158
s 2233
+ 3091 1
= 3092 5
imp 3093 83
all 3094
imp 3095 83
= 501 1
imp 3097 83
imp 3096 3098
spec 125 231 783
spec 3099 158 3100
mp 507 3101 783
= 888 501
imp 3103 83
all 3104
imp 3105 83
= 2210 158
imp 3107 83
all 3108
imp 3109 83
= 8 2233
imp 3111 83
all 3112
imp 3113 83
imp 3114 3097
imp 2242 3115
spec 146 231 783
spec 3116 158 3117
= 2234 3091
imp 3119 83
all 3120
imp 3121 83
imp 3096 2242
imp 3122 3123
+ 2942 0
+ 3125 1
= 3126 17
imp 3127 83
all 3128
imp 3129 83
= 3126 5
imp 3131 83
all 3132
imp 3133 83
imp 92 3134
imp 3130 3135
all 3136
spec 109 231 783
spec 3137 232 3138
spec 3124 158 3139
spec 86 231 783
mp 2230 3140 3141
mp 507 3142 783
mp 3110 3118 3143
= 2257 231
spec 3104 2039 783
+ 2034 17
+ 158 3147
= 3148 1
= 1 501
+ 2049 0
add0 2049
law 3152
= 501 839
refl 231
law 3155
subst 3154 221 2049 3039 3156
subst 3097 3151 2049 3153 3157
subst 3150 231 2049 3158 3156
+ 0 2049
spec 3 2049 783
+ 0 3147
= 3162 2
= 3147 1
+ 2128 5
spec 2130 5 2131
= 3147 42
refl 2039
law 3168
subst 3167 2034 2128 2145 3169
subst 3164 3165 2049 3166 3170
refl 2125
law 3172
subst 3163 2039 2049 3171 3173
+ 1 3147
= 3148 3175
refl 2257
law 3177
subst 3176 158 0 838 3178
subst 3149 2125 3160 3174 3179
subst 3149 3160 2049 3161 3180
subst 3149 2049 231 3159 3181
mp 3145 3146 3182
intro 3183
mp 3106 3144 3184
mp 3090 3102 3185
intro 3186
mp 507 783 783
intro 3188
intro 3189
mp 508 783 3190
intro 3191
dne 3192
mp 507 3187 3193
intro 3194
mp 498 783 946
intro 3196
dne 3197
mp 164 943 3198
intro 3199
mp 499 3200 783
intro 3201
dne 3202
intro 3203
mp 500 783 3204
mp 509 3195 3205
intro 3206
mp 510 3207 783
intro 3208
dne 3209
intro 3210
mp 512 3089 3211
intro 3212
mp 515 783 3213
* 221 51
+ 3215 149
+ 3216 0
+ 148 2886
+ 3218 0
= 3217 3219
* 1234 51
+ 3221 149
+ 3222 0
s 3223
+ 3224 1
= 3225 5
imp 3226 83
all 3227
imp 3228 83
= 518 1
imp 3230 83
imp 3229 3231
spec 125 3217 783
spec 3232 3219 3233
mp 526 3234 783
+ 522 1
= 3236 518
imp 3237 83
all 3238
imp 3239 83
+ 518 1
= 3241 522
imp 3242 83
all 3243
imp 3244 83
+ 3223 1
= 3246 5
imp 3247 83
all 3248
imp 3249 83
= 8 3223
imp 3251 83
all 3252
imp 3253 83
imp 3254 3230
imp 3250 3255
spec 146 3217 783
spec 3256 3219 3257
= 3241 519
imp 3259 83
all 3260
imp 3261 83
= 3246 3224
imp 3263 83
all 3264
imp 3265 83
imp 3229 3250
imp 3266 3267
* 2942 51
+ 3269 149
+ 3270 0
+ 3271 1
= 3272 17
imp 3273 83
all 3274
imp 3275 83
= 3272 5
imp 3277 83
all 3278
imp 3279 83
imp 92 3280
imp 3276 3281
all 3282
s 3217
spec 109 3217 783
spec 3283 3284 3285
spec 3268 3219 3286
spec 86 3217 783
mp 3262 3287 3288
mp 526 3289 783
mp 3245 3258 3290
+ 3219 2039
= 3292 3217
spec 3238 2039 783
+ 522 3147
= 3295 1
= 1 518
= 518 839
= 517 1
+ 51 2982
+ 3300 149
+ 3300 1
= 3301 3302
refl 2050
law 3304
subst 3303 149 0 845 3305
= 517 849
= 516 1
* 2049 51
* 3300 51
= 3310 1
* 1275 51
+ 310 3312
* 2982 51
+ 310 3314
= 3315 1
+ 51 3312
+ 51 3314
= 3318 1268
= 3314 1
* 5 51
+ 310 3321
* 17 51
+ 310 3323
= 3324 1
+ 51 3321
+ 51 3323
= 3327 1268
spec 53 5 783
refl 3326
law 3330
subst 3328 3321 5 3329 3331
+ 1 3323
= 3324 3333
refl 3322
law 3335
subst 3334 310 51 1801 3336
subst 3325 3326 1275 3332 3337
* 2982 1
+ 55 70
= 3339 3340
* 1275 1
+ 55 59
= 3342 3343
all 3344
spec 80 51 783
spec 3345 5 3346
spec 3341 51 3347
subst 3320 3322 1275 3338 3348
refl 3317
law 3350
subst 3319 3312 1275 3349 3351
+ 1 3314
= 3315 3353
refl 3313
law 3355
subst 3354 310 51 1801 3356
subst 3316 3317 2049 3352 3357
* 3300 1
+ 55 3339
= 3359 3360
spec 3345 1275 3346
spec 3361 51 3362
subst 3311 3313 2049 3358 3363
= 516 52
refl 3215
law 3366
subst 3365 221 2049 3039 3367
subst 3308 3309 2049 3364 3368
refl 3216
law 3370
subst 3307 3215 2049 3369 3371
subst 3299 2050 3151 3306 3372
subst 3299 3151 2049 3153 3373
refl 3217
law 3375
subst 3298 3216 2049 3374 3376
subst 3230 3151 2049 3153 3377
subst 3297 3217 2049 3378 3376
= 3295 3175
= 522 1
= 522 839
= 521 1
= 521 3064
refl 3218
law 3385
subst 3384 148 0 1022 3386
subst 3383 3058 158 3063 3387
subst 3383 158 0 838 3388
refl 3219
law 3390
subst 3382 3218 0 3389 3391
subst 3381 158 0 838 3392
refl 3292
law 3394
subst 3380 3219 0 3393 3395
subst 3296 2125 3160 3174 3396
subst 3296 3160 2049 3161 3397
subst 3296 2049 3217 3379 3398
mp 3293 3294 3399
intro 3400
mp 3240 3291 3401
mp 3220 3235 3402
intro 3403
mp 526 3404 783
intro 3405
dne 3406
intro 3407
mp 533 783 3408
mp 530 783 3190
intro 3410
dne 3411
mp 507 3187 3412
intro 3413
mp 527 783 1710
intro 3415
dne 3416
mp 171 1707 3417
intro 3418
mp 528 3419 783
intro 3420
dne 3421
intro 3422
mp 529 783 3423
mp 531 3414 3424
intro 3425
mp 532 3426 783
intro 3427
dne 3428
intro 3429
mp 534 3409 3430
intro 3431
mp 537 783 3432
= 2303 242
spec 495 1275 783
+ 159 2982
= 3436 1
= 1 493
= 493 1
= 493 2
refl 242
law 3441
subst 3440 221 2049 3039 3442
subst 3439 3160 2049 3161 3443
subst 3438 242 2049 3444 3442
+ 1 2982
= 3436 3446
refl 2303
law 3448
subst 3447 159 51 1878 3449
subst 3437 2049 242 3445 3450
mp 3434 3435 3451
intro 3452
mp 497 783 3453
mp 201 3454 1891
intro 3455
mp 549 783 3456
mp 83 1865 3457
intro 3458
mp 550 3459 783
intro 3460
dne 3461
intro 3462
intro 3463
mp 554 783 3464
+ 2886 148
+ 3466 0
s 3467
+ 3468 1275
+ 149 3215
+ 3470 0
= 3469 3471
spec 545 1275 783
+ 540 2982
= 3474 1
= 1 543
= 543 1
= 543 839
= 542 1
+ 0 3215
+ 0 516
= 3481 2
refl 3480
law 3483
subst 3482 3215 2049 3369 3484
+ 1 516
= 542 3486
refl 3470
law 3488
subst 3487 149 0 845 3489
subst 3479 3480 3160 3485 3490
subst 3479 3160 2049 3161 3491
refl 3471
law 3493
subst 3478 3470 2049 3492 3494
subst 3477 3151 2049 3153 3495
subst 3476 3471 2049 3496 3494
= 3474 3446
= 540 129
= 539 1
= 539 839
= 538 1
= 538 1133
refl 3466
law 3504
subst 3503 2886 0 3043 3505
subst 3502 1128 158 1132 3506
subst 3502 158 0 838 3507
refl 3467
law 3509
subst 3501 3466 0 3508 3510
subst 3500 158 0 838 3511
refl 3468
law 3513
subst 3499 3467 0 3512 3514
refl 3469
law 3516
subst 3498 3468 51 3515 3517
subst 3475 2049 3471 3497 3518
mp 3472 3473 3519
intro 3520
intro 3521
mp 555 3465 3522
intro 3523
mp 558 783 3524
* 221 1185
+ 3526 149
+ 3527 0
+ 1186 2886
+ 3529 0
= 3528 3530
* 1234 481
+ 3532 149
+ 3533 0
s 3534
+ 3535 1
= 3536 5
imp 3537 83
all 3538
imp 3539 83
= 561 1
imp 3541 83
imp 3540 3542
spec 125 3528 783
spec 3543 3530 3544
mp 569 3545 783
+ 565 1
= 3547 561
imp 3548 83
all 3549
imp 3550 83
+ 561 1
= 3552 565
imp 3553 83
all 3554
imp 3555 83
+ 3534 1
= 3557 5
imp 3558 83
all 3559
imp 3560 83
= 8 3534
imp 3562 83
all 3563
imp 3564 83
imp 3565 3541
imp 3561 3566
spec 146 3528 783
spec 3567 3530 3568
= 3552 562
imp 3570 83
all 3571
imp 3572 83
= 3557 3535
imp 3574 83
all 3575
imp 3576 83
imp 3540 3561
imp 3577 3578
* 2942 1234
+ 3580 149
+ 3581 0
+ 3582 1
= 3583 17
imp 3584 83
all 3585
imp 3586 83
= 3583 5
imp 3588 83
all 3589
imp 3590 83
imp 92 3591
imp 3587 3592
all 3593
s 3528
spec 109 3528 783
spec 3594 3595 3596
spec 3579 3530 3597
spec 86 3528 783
mp 3573 3598 3599
mp 569 3600 783
mp 3556 3569 3601
s 2034
s 3603
* 2034 5
+ 3604 3605
+ 3606 59
* 2034 1
+ 3607 3608
+ 3530 3609
= 3610 3528
spec 3549 3609 783
* 2034 17
+ 3604 3613
+ 3614 69
+ 3615 3605
+ 565 3616
= 3617 1
+ 5 5
+ 64 3619
+ 1 3620
+ 1 3621
+ 51 3622
+ 51 3623
+ 51 3624
+ 51 3625
= 1 561
+ 3626 0
add0 3626
law 3629
= 561 839
= 560 1
+ 3626 149
* 5 17
+ 17 17
+ 3634 3635
+ 5 3636
+ 5 3637
+ 51 3638
+ 51 3639
+ 51 3640
+ 51 3641
+ 3642 149
+ 3642 1
= 3643 3644
refl 3633
law 3646
subst 3645 149 0 845 3647
= 560 849
= 559 1
* 2049 1269
* 3300 2049
= 3652 1
+ 51 3621
+ 51 3654
+ 1269 3655
+ 51 3637
+ 51 3657
+ 2049 3658
= 3659 1
+ 1268 3655
+ 51 3661
+ 1275 3658
+ 51 3663
= 3664 1268
= 3663 1
+ 1 3655
+ 51 3667
+ 5 3658
+ 51 3669
= 3670 1268
= 3669 1
+ 1 3654
+ 51 3673
+ 5 3657
+ 51 3675
= 3676 1268
+ 5 1268
= 3678 1289
spec 34 1 783
spec 33 51 3680
spec 3679 3621 3681
refl 3674
law 3683
subst 3677 3673 3623 3682 3684
spec 3679 3654 3681
subst 3672 3674 3624 3685 3686
refl 3668
law 3688
subst 3671 3667 3624 3687 3689
spec 1290 3655 1293
subst 3666 3668 3625 3690 3691
refl 3662
law 3693
subst 3665 3661 3625 3692 3694
+ 51 1288
= 2051 3696
spec 1291 1268 1292
spec 3697 3655 3698
subst 3660 3662 3626 3695 3699
* 1275 1269
+ 2058 3701
* 2982 2049
+ 2059 3703
= 3704 1
+ 1269 3701
+ 2049 3703
= 3707 2051
= 3703 1
+ 1269 3620
+ 2049 3636
= 3711 1
+ 1268 3620
+ 51 3713
+ 1275 3636
+ 51 3715
= 3716 1268
spec 1290 3620 1293
refl 3714
law 3719
subst 3717 3713 3654 3718 3720
spec 3697 3620 3698
subst 3712 3714 3655 3721 3722
* 5 1269
+ 2058 3724
* 17 2049
+ 2059 3726
= 3727 1
+ 1269 3724
+ 2049 3726
= 3730 2051
= 3726 1
+ 64 5
+ 5 3733
+ 3634 1
+ 17 3735
+ 3634 25
= 3736 3737
+ 96 8
+ 5 97
= 3739 3740
all 3741
spec 34 5 783
spec 3742 64 3743
spec 3738 5 3744
* 5 1268
+ 3321 3746
* 17 1275
+ 3323 3748
= 3749 1
+ 5 3746
+ 17 3748
= 3752 25
= 3748 1
+ 5 64
spec 2988 64 2989
+ 3321 59
+ 3323 69
= 3758 1
+ 5 59
+ 17 69
= 3761 25
* 1 17
= 70 3763
spec 66 5 783
spec 3764 1 3765
refl 3760
law 3767
subst 3762 59 64 3766 3768
+ 1 69
= 3758 3770
refl 3757
law 3772
subst 3771 3321 5 3329 3773
subst 3759 3760 3755 3769 3774
* 17 1268
+ 3323 70
= 3776 3777
* 96 8
* 96 5
* 96 1
+ 3780 3781
= 3779 3782
all 3783
spec 74 5 783
spec 3784 51 3785
spec 3778 1 3786
subst 3754 3757 3755 3775 3787
subst 3754 3755 3733 3756 3788
refl 3751
law 3790
subst 3753 3746 3733 3789 3791
+ 1 3748
= 3749 3793
refl 3747
law 3795
subst 3794 3321 5 3329 3796
subst 3750 3751 3734 3792 3797
spec 3778 1268 3786
subst 3732 3747 3734 3798 3799
subst 3732 3734 3620 3745 3800
refl 3729
law 3802
subst 3731 3724 3620 3801 3803
+ 1 3726
= 3727 3805
refl 3725
law 3807
subst 3806 2058 1269 2106 3808
subst 3728 3729 3710 3804 3809
spec 3341 1269 3347
subst 3709 3725 3710 3810 3811
subst 3709 3710 3655 3723 3812
refl 3706
law 3814
subst 3708 3701 3655 3813 3815
+ 1 3703
= 3704 3817
refl 3702
law 3819
subst 3818 2058 1269 2106 3820
subst 3705 3706 3656 3816 3821
spec 3361 1269 3362
subst 3653 3702 3656 3822 3823
subst 3653 3656 3626 3700 3824
* 2049 1185
* 3300 221
= 3827 3359
refl 3826
law 3829
subst 3828 1185 1269 1338 3830
* 1 221
= 559 3832
refl 3526
law 3834
subst 3833 221 2049 3039 3835
subst 3650 3826 3651 3831 3836
subst 3650 3651 3626 3825 3837
refl 3527
law 3839
subst 3649 3526 3626 3838 3840
subst 3632 3633 3628 3648 3841
subst 3632 3628 3626 3630 3842
refl 3528
law 3844
subst 3631 3527 3626 3843 3845
subst 3541 3628 3626 3630 3846
subst 3627 3528 3626 3847 3845
+ 0 3626
spec 3 3626 783
+ 0 3609
+ 0 3616
= 3852 2
= 3616 1
+ 51 3620
+ 51 3855
+ 51 3856
+ 51 3857
+ 1 1
+ 3858 3859
+ 51 3636
+ 51 3861
+ 51 3862
+ 51 3863
+ 3864 3619
= 3865 1
+ 3857 3859
+ 51 3867
+ 3863 3619
+ 51 3869
= 3870 1268
= 3869 1
+ 3856 3859
+ 51 3873
+ 3862 3619
+ 51 3875
= 3876 1268
= 3875 1
+ 3855 3859
+ 51 3879
+ 3861 3619
+ 51 3881
= 3882 1268
= 3881 1
+ 3620 3859
+ 51 3885
+ 3636 3619
+ 51 3887
= 3888 1268
= 3887 1
+ 1 3619
+ 1 3891
+ 64 3892
+ 5 3635
+ 5 3894
+ 3634 3895
= 3896 1
+ 64 3891
+ 1 3898
+ 3634 3894
+ 5 3900
= 3901 8
+ 3634 8
+ 5 3735
= 3903 3904
* 17 96
+ 3906 8
+ 3906 1
+ 5 3908
= 3907 3909
all 3910
spec 34 64 783
spec 3911 1 3912
spec 3905 3619 3913
refl 3899
law 3915
subst 3902 3898 3621 3914 3916
spec 3905 3891 3913
subst 3897 3899 3622 3917 3918
+ 3619 3859
+ 64 3920
+ 3635 3619
+ 3634 3922
= 3923 3735
= 3922 1
+ 1 13
+ 5 3926
+ 5 17
+ 5 3928
+ 17 3929
= 3930 1
+ 5 13
+ 1 3932
+ 17 3928
+ 5 3934
= 3935 8
spec 3742 1 3743
spec 32 5 3937
refl 3933
law 3939
subst 3936 3932 3891 3938 3940
spec 32 13 3937
subst 3931 3933 3892 3941 3942
+ 5 3859
+ 5 3944
+ 17 3619
+ 17 3946
= 3947 25
= 3946 1
+ 1 8
+ 5 18
= 3951 8
spec 2988 1 2989
refl 3950
law 3954
subst 3952 8 13 3953 3955
spec 32 1 3937
subst 3949 3950 3926 3956 3957
refl 3945
law 3959
subst 3948 3944 3926 3958 3960
+ 3635 1
+ 17 25
= 3962 3963
+ 96 5
+ 3965 1
= 3966 3739
all 3967
spec 23 5 783
spec 3968 5 3969
spec 3964 3859 3970
subst 3925 3945 3927 3961 3971
subst 3925 3927 3892 3943 3972
refl 3921
law 3974
subst 3924 3920 3892 3973 3975
+ 3636 1
+ 3634 3962
= 3977 3978
+ 3906 5
+ 3980 1
= 3981 3907
all 3982
spec 23 64 783
spec 3983 3619 3984
spec 3979 3859 3985
subst 3890 3921 3893 3976 3986
subst 3890 3893 3622 3919 3987
refl 3886
law 3989
subst 3889 3885 3622 3988 3990
+ 3861 1
+ 51 3977
= 3992 3993
spec 1291 3620 1292
spec 3994 3859 3995
subst 3884 3886 3623 3991 3996
refl 3880
law 3998
subst 3883 3879 3623 3997 3999
+ 3862 1
+ 51 3992
= 4001 4002
spec 1291 3855 1292
spec 4003 3859 4004
subst 3878 3880 3624 4000 4005
refl 3874
law 4007
subst 3877 3873 3624 4006 4008
+ 3863 1
+ 51 4001
= 4010 4011
spec 1291 3856 1292
spec 4012 3859 4013
subst 3872 3874 3625 4009 4014
refl 3868
law 4016
subst 3871 3867 3625 4015 4017
+ 3864 1
+ 51 4010
= 4019 4020
spec 1291 3857 1292
spec 4021 3859 4022
subst 3866 3868 3626 4018 4023
+ 3858 3608
+ 3864 3605
= 4026 4019
= 3605 1
* 2128 1
* 2128 5
= 4030 1
+ 55 55
+ 2071 2071
= 4033 1
+ 1 55
+ 5 2071
= 4036 8
refl 4035
law 4038
subst 4037 55 1 2077 4039
= 4033 2081
refl 4032
law 4042
subst 4041 55 1 2077 4043
subst 4034 4035 3859 4040 4044
= 4029 4032
spec 3345 51 3346
spec 4046 1 4047
subst 4031 4032 3859 4045 4048
= 3605 64
refl 3608
law 4051
subst 4050 2034 2128 2145 4052
subst 4028 4029 3859 4049 4053
refl 4025
law 4055
subst 4027 3608 3859 4054 4056
+ 1 3605
= 3616 4058
= 3615 1
+ 51 3619
+ 51 4061
+ 51 4062
+ 51 4063
+ 4064 64
+ 51 3635
+ 51 4066
+ 51 4067
+ 51 4068
+ 4069 3634
= 4070 1
+ 4063 64
+ 51 4072
+ 4068 3634
+ 51 4074
= 4075 1268
= 4074 1
+ 4062 64
+ 51 4078
+ 4067 3634
+ 51 4080
= 4081 1268
= 4080 1
+ 4061 64
+ 51 4084
+ 4066 3634
+ 51 4086
= 4087 1268
= 4086 1
+ 3619 64
+ 51 4090
+ 3635 3634
+ 51 4092
= 4093 1268
= 4092 1
+ 5 3755
+ 17 3634
+ 17 4097
= 4098 25
refl 4096
law 4100
subst 4099 3755 3733 3756 4101
spec 3964 64 3970
subst 4095 4096 3734 4102 4103
subst 4095 3734 3620 3745 4104
refl 4091
law 4106
subst 4094 4090 3620 4105 4107
+ 4066 1
+ 51 3962
= 4109 4110
spec 1291 3619 1292
spec 4111 64 4112
subst 4089 4091 3855 4108 4113
refl 4085
law 4115
subst 4088 4084 3855 4114 4116
+ 4067 1
+ 51 4109
= 4118 4119
spec 1291 4061 1292
spec 4120 64 4121
subst 4083 4085 3856 4117 4122
refl 4079
law 4124
subst 4082 4078 3856 4123 4125
+ 4068 1
+ 51 4118
= 4127 4128
spec 1291 4062 1292
spec 4129 64 4130
subst 4077 4079 3857 4126 4131
refl 4073
law 4133
subst 4076 4072 3857 4132 4134
+ 4069 1
+ 51 4127
= 4136 4137
spec 1291 4063 1292
spec 4138 64 4139
subst 4071 4073 3858 4135 4140
+ 4064 59
+ 4069 69
= 4143 4136
refl 4142
law 4145
subst 4144 59 64 3766 4146
= 3615 3770
= 3614 1
+ 51 2128
+ 51 4150
+ 4151 3619
+ 4151 3635
= 4153 1
+ 4150 3619
+ 51 4155
+ 4150 3635
+ 51 4157
= 4158 1268
= 4157 1
+ 2128 3619
+ 51 4161
+ 2128 3635
+ 51 4163
= 4164 1268
spec 2130 3619 2131
refl 4162
law 4167
subst 4165 4161 4062 4166 4168
+ 4150 1
+ 51 2129
= 4170 4171
spec 1291 2128 1292
spec 4172 3619 4173
subst 4160 4162 4063 4169 4174
refl 4156
law 4176
subst 4159 4155 4063 4175 4177
+ 4151 1
+ 51 4170
= 4179 4180
spec 1291 4150 1292
spec 4181 3619 4182
subst 4154 4156 4064 4178 4183
+ 4151 3605
+ 4151 3613
= 4186 4179
= 3613 1
* 2128 17
= 4189 1
* 51 17
+ 4191 4191
= 4192 1
+ 17 4191
= 4194 25
spec 56 5 783
refl 4036
law 4197
subst 4195 2071 5 4196 4198
+ 1 4191
= 4192 4200
refl 4033
law 4202
subst 4201 2071 5 4196 4203
subst 4193 4036 3619 4199 4204
spec 4046 5 4047
subst 4190 4033 3619 4205 4206
= 3613 3763
refl 3605
law 4209
subst 4208 2034 2128 2145 4210
subst 4188 4030 3619 4207 4211
refl 4185
law 4213
subst 4187 3605 3619 4212 4214
+ 1 3613
= 3614 4216
= 3604 1
+ 4150 51
= 4219 1
+ 2128 51
+ 51 4221
= 4222 1268
spec 2130 51 2131
refl 4222
law 4225
subst 4223 4221 4150 4224 4226
spec 4172 51 4173
subst 4220 4222 4151 4227 4228
s 4150
= 1 4219
+ 4150 0
s 4232
= 4233 129
add0 4150
law 4235
refl 4233
law 4237
subst 4234 4232 4150 4236 4238
addS 4150 0
law 4240
subst 4220 4233 4230 4239 4241
refl 4219
law 4243
subst 4231 4219 4230 4242 4244
= 3604 129
= 3603 1
s 2128
= 1 4221
= 4221 1
+ 2128 0
s 4251
= 4252 129
add0 2128
law 4254
refl 4252
law 4256
subst 4253 4251 2128 4255 4257
addS 2128 0
law 4259
subst 4250 4252 4248 4258 4260
refl 4221
law 4262
subst 4249 4221 4248 4261 4263
= 3603 129
refl 3603
law 4266
subst 4265 2034 2128 2145 4267
subst 4247 4248 4221 4264 4268
subst 4247 4221 4150 4224 4269
refl 3604
law 4271
subst 4246 3603 4150 4270 4272
subst 4218 4230 4219 4245 4273
subst 4218 4219 4151 4229 4274
refl 3606
law 4276
subst 4217 3604 4151 4275 4277
subst 4149 4185 4152 4215 4278
subst 4149 4152 4064 4184 4279
refl 3607
law 4281
subst 4148 3606 4064 4280 4282
subst 4060 4142 4065 4147 4283
subst 4060 4065 3858 4141 4284
refl 3609
law 4286
subst 4059 3607 3858 4285 4287
subst 3854 4025 3860 4057 4288
subst 3854 3860 3626 4024 4289
refl 3851
law 4291
subst 3853 3609 3626 4290 4292
+ 1 3616
= 3617 4294
= 565 1
= 565 839
= 564 1
= 564 3064
refl 3529
law 4300
subst 4299 1186 0 1342 4301
subst 4298 3058 158 3063 4302
subst 4298 158 0 838 4303
refl 3530
law 4305
subst 4297 3529 0 4304 4306
subst 4296 158 0 838 4307
refl 3610
law 4309
subst 4295 3530 0 4308 4310
subst 3618 3851 3849 4293 4311
subst 3618 3849 3626 3850 4312
subst 3618 3626 3528 3848 4313
mp 3611 3612 4314
intro 4315
mp 3551 3602 4316
mp 3531 3546 4317
intro 4318
mp 569 4319 783
intro 4320
dne 4321
intro 4322
mp 576 783 4323
mp 573 783 3190
intro 4325
dne 4326
mp 507 3187 4327
intro 4328
mp 570 783 2280
intro 4330
dne 4331
mp 237 2277 4332
intro 4333
mp 571 4334 783
intro 4335
dne 4336
intro 4337
mp 572 783 4338
mp 574 4329 4339
intro 4340
mp 575 4341 783
intro 4342
dne 4343
intro 4344
mp 577 4324 4345
intro 4346
mp 580 783 4347
mp 267 3454 2312
intro 4349
mp 592 783 4350
mp 83 1865 4351
intro 4352
mp 593 4353 783
intro 4354
dne 4355
intro 4356
intro 4357
mp 597 783 4358
+ 2886 1186
+ 4360 0
s 4361
+ 3603 3605
+ 4363 59
+ 4364 3608
+ 4362 4365
+ 149 3526
+ 4367 0
= 4366 4368
spec 588 4365 783
+ 3603 3613
+ 4371 69
+ 4372 3605
+ 583 4373
= 4374 1
= 1 586
= 586 1
= 586 839
= 585 1
+ 0 3526
+ 0 559
= 4381 2
refl 4380
law 4383
subst 4382 3526 3626 3838 4384
+ 1 559
= 585 4386
refl 4367
law 4388
subst 4387 149 0 845 4389
subst 4379 4380 3849 4385 4390
subst 4379 3849 3626 3850 4391
refl 4368
law 4393
subst 4378 4367 3626 4392 4394
subst 4377 3628 3626 3630 4395
subst 4376 4368 3626 4396 4394
+ 51 4365
+ 51 4373
= 4399 1268
= 4373 1
+ 3857 3608
+ 3863 3605
= 4403 4010
refl 4402
law 4405
subst 4404 3608 3859 4054 4406
= 4373 4058
= 4372 1
+ 4063 59
+ 4068 69
= 4411 4127
refl 4410
law 4413
subst 4412 59 64 3766 4414
= 4372 3770
= 4371 1
+ 4150 3605
+ 4150 3613
= 4419 4170
refl 4418
law 4421
subst 4420 3605 3619 4212 4422
= 4371 4216
refl 4363
law 4425
subst 4424 3603 4150 4270 4426
subst 4417 4418 4155 4423 4427
subst 4417 4155 4063 4175 4428
refl 4364
law 4430
subst 4416 4363 4063 4429 4431
subst 4409 4410 4072 4415 4432
subst 4409 4072 3857 4132 4433
refl 4365
law 4435
subst 4408 4364 3857 4434 4436
subst 4401 4402 3867 4407 4437
subst 4401 3867 3625 4015 4438
refl 4398
law 4440
subst 4400 4365 3625 4439 4441
+ 1 4373
= 4374 4443
= 583 129
= 582 1
= 582 839
= 581 1
= 581 1474
refl 4360
law 4450
subst 4449 2886 0 3043 4451
subst 4448 1468 158 1473 4452
subst 4448 158 0 838 4453
refl 4361
law 4455
subst 4447 4360 0 4454 4456
subst 4446 158 0 838 4457
refl 4362
law 4459
subst 4445 4361 0 4458 4460
refl 4366
law 4462
subst 4444 4362 51 4461 4463
subst 4375 4398 3626 4442 4464
subst 4375 3626 4368 4397 4465
mp 4369 4370 4466
intro 4467
intro 4468
mp 598 4359 4469
intro 4470
mp 601 783 4471
= 2890 2888
+ 149 2892
+ 4474 0
s 4475
+ 4476 1
= 4477 5
imp 4478 83
all 4479
imp 4480 83
imp 3055 83
imp 4481 4482
spec 125 2890 783
spec 4483 2888 4484
mp 607 4485 783
+ 4475 1
= 4487 5
imp 4488 83
all 4489
imp 4490 83
= 8 4475
imp 4492 83
all 4493
imp 4494 83
imp 4495 3055
imp 4491 4496
spec 146 2890 783
spec 4497 2888 4498
= 2907 602
imp 4500 83
all 4501
imp 4502 83
= 4487 4476
imp 4504 83
all 4505
imp 4506 83
imp 4481 4491
imp 4507 4508
+ 149 2943
+ 4510 0
+ 4511 1
= 4512 17
imp 4513 83
all 4514
imp 4515 83
= 4512 5
imp 4517 83
all 4518
imp 4519 83
imp 92 4520
imp 4516 4521
all 4522
s 2890
spec 109 2890 783
spec 4523 4524 4525
spec 4509 2888 4526
spec 86 2890 783
mp 4503 4527 4528
mp 607 4529 783
mp 2911 4499 4530
+ 2888 0
= 4532 2890
spec 2914 0 783
+ 484 0
= 4535 1
= 1 488
subst 4537 2890 0 3074 3072
= 4535 839
refl 4532
law 4540
subst 4539 2888 0 3052 4541
subst 4536 158 0 838 4542
subst 4536 0 2890 4538 4543
mp 4533 4534 4544
intro 4545
mp 2916 4531 4546
mp 4473 4486 4547
intro 4548
mp 607 4549 783
intro 4550
dne 4551
intro 4552
mp 624 783 4553
mp 621 783 946
intro 4555
dne 4556
mp 164 943 4557
intro 4558
= 242 158
s 2830
+ 4561 1
= 4562 5
imp 4563 83
all 4564
imp 4565 83
imp 3439 83
imp 4566 4567
spec 125 242 783
spec 4568 158 4569
mp 613 4570 783
= 888 493
imp 4572 83
all 4573
imp 4574 83
= 2807 158
imp 4576 83
all 4577
imp 4578 83
= 8 2830
imp 4580 83
all 4581
imp 4582 83
imp 4583 3439
imp 2839 4584
spec 146 242 783
spec 4585 158 4586
= 2831 4561
imp 4588 83
all 4589
imp 4590 83
imp 4566 2839
imp 4591 4592
+ 0 2942
+ 4594 1
= 4595 17
imp 4596 83
all 4597
imp 4598 83
= 4595 5
imp 4600 83
all 4601
imp 4602 83
imp 92 4603
imp 4599 4604
all 4605
spec 109 242 783
spec 4606 272 4607
spec 4593 158 4608
spec 86 242 783
mp 2827 4609 4610
mp 613 4611 783
mp 4579 4587 4612
= 2257 242
spec 4573 2039 783
subst 3149 2049 242 3445 3181
mp 4614 4615 4616
intro 4617
mp 4575 4613 4618
mp 4560 4571 4619
intro 4620
mp 613 783 783
intro 4622
intro 4623
mp 614 783 4624
intro 4625
dne 4626
mp 613 4621 4627
intro 4628
mp 615 4629 783
intro 4630
dne 4631
intro 4632
mp 616 783 4633
mp 622 4559 4634
intro 4635
mp 623 4636 783
intro 4637
dne 4638
intro 4639
mp 625 4554 4640
intro 4641
mp 628 783 4642
= 2303 231
spec 618 1275 783
subst 3437 2049 231 3159 3450
mp 4644 4645 4646
intro 4647
mp 620 783 4648
mp 180 4649 1885
intro 4650
intro 4651
intro 4652
mp 641 783 4653
s 3219
+ 4655 1275
= 4656 3217
spec 632 1275 783
+ 629 2982
= 4659 1
= 4659 3446
= 629 129
refl 4655
law 4663
subst 4662 3219 0 3393 4664
refl 4656
law 4666
subst 4661 4655 51 4665 4667
subst 4660 2049 3217 3379 4668
mp 4657 4658 4669
intro 4670
intro 4671
mp 642 4654 4672
intro 4673
mp 645 783 4674
= 3471 3467
+ 149 3221
+ 4677 0
s 4678
+ 4679 1
= 4680 5
imp 4681 83
all 4682
imp 4683 83
imp 3477 83
imp 4684 4685
spec 125 3471 783
spec 4686 3467 4687
mp 651 4688 783
+ 539 1
= 4690 543
imp 4691 83
all 4692
imp 4693 83
+ 543 1
= 4695 539
imp 4696 83
all 4697
imp 4698 83
+ 4678 1
= 4700 5
imp 4701 83
all 4702
imp 4703 83
= 8 4678
imp 4705 83
all 4706
imp 4707 83
imp 4708 3477
imp 4704 4709
spec 146 3471 783
spec 4710 3467 4711
= 4695 646
imp 4713 83
all 4714
imp 4715 83
= 4700 4679
imp 4717 83
all 4718
imp 4719 83
imp 4684 4704
imp 4720 4721
+ 149 3269
+ 4723 0
+ 4724 1
= 4725 17
imp 4726 83
all 4727
imp 4728 83
= 4725 5
imp 4730 83
all 4731
imp 4732 83
imp 92 4733
imp 4729 4734
all 4735
s 3471
spec 109 3471 783
spec 4736 4737 4738
spec 4722 3467 4739
spec 86 3471 783
mp 4716 4740 4741
mp 651 4742 783
mp 4699 4712 4743
+ 3467 2039
= 4745 3471
spec 4692 2039 783
+ 539 3147
= 4748 1
= 4748 3175
refl 4745
law 4751
subst 4750 3467 0 3512 4752
subst 4749 2125 3160 3174 4753
subst 4749 3160 2049 3161 4754
subst 4749 2049 3471 3497 4755
mp 4746 4747 4756
intro 4757
mp 4694 4744 4758
mp 4676 4689 4759
intro 4760
mp 651 4761 783
intro 4762
dne 4763
intro 4764
mp 658 783 4765
mp 655 783 2515
intro 4767
dne 4768
mp 211 2512 4769
intro 4770
mp 652 783 4624
intro 4772
dne 4773
mp 613 4621 4774
intro 4775
mp 653 4776 783
intro 4777
dne 4778
intro 4779
mp 654 783 4780
mp 656 4771 4781
intro 4782
mp 657 4783 783
intro 4784
dne 4785
intro 4786
mp 659 4766 4787
intro 4788
mp 662 783 4789
mp 246 4649 2670
intro 4791
intro 4792
intro 4793
mp 675 783 4794
s 3530
+ 4796 4365
= 4797 3528
spec 666 4365 783
+ 663 4373
= 4800 1
= 4800 4443
= 663 129
refl 4796
law 4804
subst 4803 3530 0 4308 4805
refl 4797
law 4807
subst 4802 4796 51 4806 4808
subst 4801 4398 3626 4442 4809
subst 4801 3626 3528 3848 4810
mp 4798 4799 4811
intro 4812
intro 4813
mp 676 4795 4814
intro 4815
mp 679 783 4816
= 4368 4361
+ 149 3532
+ 4819 0
s 4820
+ 4821 1
= 4822 5
imp 4823 83
all 4824
imp 4825 83
imp 4377 83
imp 4826 4827
spec 125 4368 783
spec 4828 4361 4829
mp 685 4830 783
+ 582 1
= 4832 586
imp 4833 83
all 4834
imp 4835 83
+ 586 1
= 4837 582
imp 4838 83
all 4839
imp 4840 83
+ 4820 1
= 4842 5
imp 4843 83
all 4844
imp 4845 83
= 8 4820
imp 4847 83
all 4848
imp 4849 83
imp 4850 4377
imp 4846 4851
spec 146 4368 783
spec 4852 4361 4853
= 4837 680
imp 4855 83
all 4856
imp 4857 83
= 4842 4821
imp 4859 83
all 4860
imp 4861 83
imp 4826 4846
imp 4862 4863
+ 149 3580
+ 4865 0
+ 4866 1
= 4867 17
imp 4868 83
all 4869
imp 4870 83
= 4867 5
imp 4872 83
all 4873
imp 4874 83
imp 92 4875
imp 4871 4876
all 4877
s 4368
spec 109 4368 783
spec 4878 4879 4880
spec 4864 4361 4881
spec 86 4368 783
mp 4858 4882 4883
mp 685 4884 783
mp 4841 4854 4885
+ 4361 3609
= 4887 4368
spec 4834 3609 783
+ 582 3616
= 4890 1
= 4890 4294
refl 4887
law 4893
subst 4892 4361 0 4458 4894
subst 4891 3851 3849 4293 4895
subst 4891 3849 3626 3850 4896
subst 4891 3626 4368 4397 4897
mp 4888 4889 4898
intro 4899
mp 4836 4886 4900
mp 4818 4831 4901
intro 4902
mp 685 4903 783
intro 4904
dne 4905
intro 4906
mp 692 783 4907
mp 689 783 2861
intro 4909
dne 4910
mp 277 2858 4911
intro 4912
mp 686 783 4624
intro 4914
dne 4915
mp 613 4621 4916
intro 4917
mp 687 4918 783
intro 4919
dne 4920
intro 4921
mp 688 783 4922
mp 690 4913 4923
intro 4924
mp 691 4925 783
intro 4926
dne 4927
intro 4928
mp 693 4908 4929
intro 4930
mp 696 4817 4931
intro 4932
mp 699 4790 4933
intro 4934
mp 702 4675 4935
intro 4936
mp 705 4643 4937
intro 4938
mp 708 4472 4939
intro 4940
mp 711 4348 4941
intro 4942
mp 714 3525 4943
intro 4944
mp 717 3433 4945
intro 4946
mp 720 3214 4947
intro 4948
mp 723 2885 4949
intro 4950
mp 726 2696 4951
intro 4952
mp 729 2656 4953
intro 4954
mp 732 2560 4955
intro 4956
mp 735 2534 4957
intro 4958
mp 738 2383 4959
intro 4960
mp 741 2299 4961
intro 4962
mp 744 1956 4963
intro 4964
mp 747 1864 4965
intro 4966
mp 750 1734 4967
intro 4968
mp 753 1525 4969
intro 4970
mp 756 1392 4971
intro 4972
mp 759 1184 4973
intro 4974
mp 762 1072 4975
intro 4976
mp 765 965 4977
intro 4978
gen 4979
gen 4980
intro 4981
= 118 17
imp 4983 83
all 4984
imp 4985 83
spec 115 5 783
+ 1233 1
= 4988 17
imp 4989 83
all 4990
imp 4991 83
= 4988 5
imp 4993 83
all 4994
imp 4995 83
imp 92 4996
imp 4992 4997
+ 2941 1
= 4999 17
imp 5000 83
all 5001
imp 5002 83
= 4999 5
imp 5004 83
all 5005
imp 5006 83
imp 92 5007
imp 5003 5008
all 5009
spec 109 6 783
spec 5010 1 5011
spec 4998 5 5012
= 17 1
imp 5014 83
imp 5015 4996
imp 105 5016
spec 138 5 783
spec 5017 1 5018
mp 92 5019 783
mp 123 5020 783
mp 122 5013 5021
mp 143 5022 783
mp 4986 4987 5023
intro 5024
dne 5025
intro 5026
intro 5027
gen 5028
gen 5029
mp 147 4982 5030
intro 5031
spec 134 1 783
mp 128 5033 783
= 4999 96
imp 5035 83
all 5036
imp 5037 83
spec 5036 1 783
+ 2941 5
= 5040 1
= 1 96
+ 2940 17
= 1 5043
refl 3965
law 5045
subst 5044 3965 17 783 5046
refl 17
law 5048
subst 5042 17 3965 5047 5049
+ 2940 1
= 5040 5051
= 1 17
refl 5
law 5054
subst 5053 5 129 783 5055
+ 1 96
+ 51 5057
+ 96 129
+ 2940 6
= 1 5060
= 5060 1
+ 96 1268
+ 2940 1275
= 5064 1
+ 51 97
+ 2940 5
+ 51 5067
= 5068 1268
+ 1 2940
= 5051 5070
spec 15 96 783
spec 5071 1 5072
refl 5066
law 5074
subst 5069 97 5057 5073 5075
+ 2940 1268
+ 51 5051
= 5077 5078
v n5
+ 5080 8
+ 5080 1
+ 5 5082
= 5081 5083
all 5084
spec 34 96 783
spec 5085 51 5086
spec 5079 1 5087
subst 5065 5066 5058 5076 5088
= 5060 5051
refl 5059
law 5091
subst 5090 129 1268 1333 5092
subst 5062 5063 5058 5089 5093
subst 5061 5059 5058 5094 5092
+ 51 96
+ 5096 1
+ 51 2940
+ 5098 5
= 5099 1
+ 5098 1
= 5101 5078
spec 1291 96 1292
spec 5102 1 5103
subst 5100 5066 5058 5076 5104
= 5040 13
= 2941 1
+ 96 51
spec 5071 51 5072
+ 2940 51
= 1 5110
= 5110 1
+ 96 0
s 5113
+ 2940 0
s 5115
= 5116 129
add0 96
law 5118
refl 5114
law 5120
subst 5117 5113 96 5119 5121
addS 96 0
law 5123
subst 5112 5114 1233 5122 5124
refl 5108
law 5126
subst 5111 5108 1233 5125 5127
subst 5107 5108 5096 5109 5128
refl 4988
law 5130
subst 5106 1233 5096 5129 5131
subst 5041 5097 5058 5105 5132
subst 5041 5058 5059 5095 5133
subst 5052 129 5 5056 5134
subst 5041 3965 17 5050 5135
mp 4989 5039 5136
intro 5137
mp 5038 783 5138
intro 5139
gen 5140
mp 132 5034 5141
intro 5142
dne 5143
mp 4992 783 5144
intro 5145
= 96 1
= 96 97
= 1 5
refl 1
law 5150
subst 5149 1 0 783 5151
= 1 5113
add0 17
law 5154
refl 3020
law 5156
subst 5153 3020 17 5155 5157
subst 5148 0 1 5152 5158
subst 5147 25 5 783 5159
mp 37 783 5160
intro 5161
dne 5162
mp 4992 783 5163
intro 5164
mp 128 5146 5165
intro 5166
dne 5167
mp 4992 783 5168
intro 5169
gen 5170
mp 91 783 5171
intro 5172
dne 5173
intro 5174
intro 5175
gen 5176
gen 5177
mp 139 5032 5178
intro 5179
= 129 0
imp 5181 83
= 6 129
imp 5183 83
all 5184
imp 5185 83
imp 5182 5186
imp 134 5187
all 5188
= 0 0
imp 5190 83
= 0 129
imp 5192 83
all 5193
imp 5194 83
imp 5191 5195
ind 134
refl 0
law 5198
mp 5190 783 5199
intro 5200
dne 5201
intro 5202
mp 5196 5197 5203
= 129 129
spec 5184 1 783
refl 129
law 5207
mp 5205 5206 5208
intro 5209
intro 5210
intro 5211
gen 5212
mp 5189 5204 5213
mp 135 5180 5214
intro 5215
mp 122 5013 783
spec 94 1 783
spec 93 5 5218
subst 5053 5 1 783 5055
mp 5149 5219 5220
mp 143 5217 5221
mp 4986 4987 5222
intro 5223
intro 5224
gen 5225
gen 5226
mp 126 5216 5227
intro 5228
nz 1
law 5230
+ 5 129
= 5232 1319
+ 1 6
= 5234 839
= 6 0
imp 5235 5236
+ 1 117
= 5238 13
= 117 5
imp 5239 5240
all 5241
spec 46 129 783
spec 5242 0 5243
spec 5237 5 5244
+ 17 6
= 5246 1
+ 117 5
= 5248 1
= 1 3020
refl 1319
law 5251
subst 5250 1319 5 3024 5252
subst 5249 5 1319 5253 783
+ 51 13
= 1 5248
+ 2982 5
= 5257 1
+ 51 18
= 5259 1268
refl 1289
law 5261
subst 5260 8 13 3953 5262
spec 2996 1 2997
subst 5258 1289 5255 5263 5264
= 5248 13
refl 7
law 5267
subst 5266 6 1275 3034 5268
subst 5249 1288 5255 5265 5269
subst 5256 7 5255 5270 5268
+ 17 1275
= 5272 1
+ 17 1268
= 5274 2995
spec 3742 51 3743
spec 5275 1 5276
subst 5273 1289 5255 5263 5277
= 5246 25
refl 5232
law 5280
subst 5279 129 1268 1333 5281
subst 5247 3678 5255 5278 5282
subst 5247 5255 7 5271 5283
subst 5247 7 1319 5254 5284
mp 5233 5245 5285
mp 5181 5231 5286
mp 83 783 5287
intro 5288
gen 5289
mp 113 783 5290
intro 5291
dne 5292
intro 5293
gen 5294
mp 116 5229 5295
intro 5296
= 5051 17
imp 5298 83
all 5299
imp 5300 83
= 5082 96
imp 5302 83
all 5303
imp 5304 83
+ 2940 8
= 5306 17
spec 5303 8 783
+ 5080 18
= 5309 1
= 1 5067
refl 97
law 5312
subst 5311 97 17 783 5313
subst 5042 17 97 5314 5049
= 5309 13
= 1 2940
+ 5080 17
= 1 5318
refl 5067
law 5320
subst 5319 5067 96 783 5321
refl 96
law 5323
subst 5317 96 5067 5322 5324
+ 5 2940
+ 1 5326
+ 5067 1
+ 5318 5
= 1 5329
= 5329 1
+ 5326 1
+ 17 5080
+ 5333 5
= 5334 1
+ 5 5070
spec 32 2940 3937
+ 5 5051
+ 5080 5
+ 17 5339
= 5340 25
+ 1 5080
= 5082 5342
spec 15 2940 783
spec 5343 1 5344
refl 5338
law 5346
subst 5341 5051 5070 5345 5347
+ 5333 1
+ 17 5082
= 5349 5350
spec 3968 2940 3969
spec 5351 1 5352
subst 5335 5338 5336 5348 5353
subst 5335 5336 5327 5337 5354
= 5329 13
spec 5343 5 5344
refl 5328
law 5358
subst 5356 5067 5326 5357 5359
subst 5331 5332 5327 5355 5360
subst 5330 5328 5327 5361 5359
+ 2940 13
+ 5080 3928
= 5364 1
+ 1 5067
+ 5 5318
= 5367 8
refl 5366
law 5369
subst 5368 5067 5326 5357 5370
v n6
+ 5372 8
+ 5372 1
+ 5 5374
= 5373 5375
all 5376
spec 34 2940 783
spec 5377 1 5378
spec 5084 5 5379
subst 5365 5366 5327 5371 5380
= 5309 5082
refl 5306
law 5383
subst 5382 8 13 3953 5384
subst 5310 5363 5327 5381 5385
subst 5310 5327 5328 5362 5386
subst 5316 5067 96 5325 5387
subst 5310 97 17 5315 5388
mp 5307 5308 5389
intro 5390
mp 5305 783 5391
intro 5392
gen 5393
mp 100 783 5394
intro 5395
dne 5396
mp 5301 783 5397
intro 5398
gen 5399
mp 100 783 5400
intro 5401
dne 5402
intro 5403
intro 5404
gen 5405
gen 5406
gen 5407
mp 110 5297 5408
intro 5409
= 1319 1
spec 90 0 783
= 3020 1
subst 5413 5 1 783 3024
mp 5411 5412 5414
intro 5415
intro 5416
gen 5417
gen 5418
mp 95 5410 5419
intro 5420
= 1278 129
spec 84 51 783
= 1 6
subst 5424 129 1268 1333 5208
subst 1317 1268 129 5425 1284
mp 5422 5423 5426
intro 5427
gen 5428
mp 87 5421 5429
intro 5430
+ 96 17
* 5432 5
= 5433 1
* 1 18
* 5 5432
= 5436 1
+ 3763 64
* 5 96
+ 5439 3634
= 5440 1
+ 70 64
+ 3780 3634
+ 3780 1
= 5443 5444
spec 66 1 783
spec 65 5 5446
refl 5442
law 5448
subst 5445 64 59 5447 5449
+ 1 3634
= 5440 5451
spec 65 17 5446
refl 5438
law 5454
subst 5452 3763 70 5453 5455
subst 5441 5442 77 5450 5456
* 5 97
+ 5439 59
= 5458 5459
spec 74 1 783
spec 73 17 5461
spec 5460 5 5462
subst 5437 5438 77 5457 5463
* 5432 1
* 1 5432
= 5465 5466
spec 66 18 783
spec 5467 1 5468
subst 5434 5435 77 5464 5469
gen 5470
gen 5471
gen 5472
mp 81 5431 5473
intro 5474
* 17 5232
* 17 129
+ 69 5477
= 5476 5478
imp 72 5479
all 5480
* 5 839
* 5 0
+ 59 5483
= 5482 5484
ind 72
* 17 1319
= 5487 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 5491 5492
* 17 0
= 1 5494
mul0 5
law 5496
refl 5483
law 5498
subst 5495 5483 0 5497 5499
refl 5490
law 5501
subst 5493 0 5483 5500 5502
= 1 5491
add0 59
law 5505
subst 5504 5490 59 5506 5502
subst 5489 5490 5484 5503 5507
= 5487 70
refl 5482
law 5510
subst 5509 839 1 1323 5511
subst 5488 59 5484 5508 5512
mp 5485 5486 5513
* 96 5246
= 5515 1
* 17 9
s 18
* 96 5518
= 5519 1
+ 68 17
* 96 18
+ 5522 96
= 5523 1
+ 71 17
* 96 17
+ 5526 3780
+ 5527 96
= 5528 1
+ 70 17
+ 69 5530
+ 3780 96
+ 5526 5532
+ 5526 1
= 5533 5534
* 96 6
= 1 5536
mulS 17 1
law 5538
refl 5477
law 5540
subst 5537 5477 5530 5539 5541
refl 5531
law 5543
subst 5535 5530 5477 5542 5544
+ 5527 1
+ 5526 5444
= 5546 5547
* 2940 96
+ 5549 5
+ 5550 1
+ 5549 8
= 5551 5552
all 5553
spec 23 69 783
spec 5554 70 5555
spec 5548 17 5556
subst 5529 5531 5478 5545 5557
= 5523 5057
refl 5521
law 5560
subst 5559 68 71 783 5561
subst 5524 5525 5478 5558 5562
mulS 17 8
law 5564
subst 5520 5521 5478 5563 5565
= 5515 3781
addS 5 1
law 5568
refl 5476
law 5570
subst 5567 5232 9 5569 5571
subst 5516 5517 5478 5566 5572
intro 5573
gen 5574
mp 5481 5514 5575
gen 5576
gen 5577
mp 75 5475 5578
intro 5579
* 5 129
* 129 5
= 5581 5582
imp 65 5583
all 5584
= 2979 48
ind 65
= 5483 1
* 0 5
= 1 5589
spec 49 1 783
refl 48
law 5592
subst 5590 48 0 5591 5593
mul0 1
law 5595
subst 5588 0 48 5594 5596
mp 5586 5587 5597
* 17 6
= 5599 1
+ 59 5
+ 69 17
= 5602 1
* 6 17
= 1 5604
spec 62 1 783
spec 61 5 5606
refl 5582
law 5608
subst 5605 5582 3733 5607 5609
= 5602 42
refl 5601
law 5612
subst 5611 59 64 783 5613
subst 5603 3733 5582 5610 5614
mulS 5 1
law 5616
subst 5600 5601 5582 5615 5617
intro 5618
gen 5619
mp 5585 5598 5620
gen 5621
mp 67 5580 5622
intro 5623
* 6 129
+ 5581 129
= 5625 5626
imp 61 5627
all 5628
* 129 0
+ 2979 0
= 5630 5631
ind 61
* 6 0
= 5634 1
= 0 1
+ 5483 0
= 1 5637
add0 2979
law 5639
refl 5631
law 5641
subst 5638 5631 2979 5640 5642
= 1 5483
refl 2979
law 5645
subst 5644 2979 0 5596 5646
subst 5636 2979 5631 5643 5647
mul0 129
law 5649
subst 5635 0 5631 5648 5650
mp 5632 5633 5651
* 117 6
= 5653 1
+ 58 6
* 117 5
+ 5656 117
= 5657 1
+ 60 6
+ 69 5
+ 5660 117
= 5661 1
+ 60 5
s 5663
+ 5660 17
s 5665
= 5666 1
+ 5601 1
s 5668
+ 5602 5
s 5670
= 5671 1
+ 5601 129
+ 5602 6
= 5674 5234
= 1 5599
refl 5581
law 5677
subst 5676 5581 5601 5617 5678
refl 5673
law 5680
subst 5675 5601 5581 5679 5681
= 1 5674
addS 5601 1
law 5684
subst 5683 5673 5669 5685 5681
subst 5672 5673 5626 5682 5686
= 5666 129
+ 5660 1
+ 5492 5
= 5689 5690
+ 5526 5
+ 5692 1
+ 5534 5
= 5693 5694
all 5695
spec 29 59 783
spec 5696 1 5697
spec 5691 5 5698
refl 5664
law 5700
subst 5688 5663 5668 5699 5701
subst 5667 5669 5626 5687 5702
addS 60 5
law 5704
subst 5662 5664 5626 5703 5705
= 5657 5238
refl 5655
law 5708
subst 5707 58 60 783 5709
subst 5658 5659 5626 5706 5710
mulS 6 1
law 5712
subst 5654 5655 5626 5711 5713
intro 5714
gen 5715
mp 5629 5652 5716
gen 5717
mp 63 5624 5718
intro 5719
* 51 129
= 5721 129
imp 56 5722
all 5723
= 287 0
ind 56
mp 5725 5726 1588
* 51 6
= 5728 1
+ 55 51
+ 2071 51
= 5731 1
+ 55 0
s 5733
+ 2071 0
s 5735
= 5736 1
s 55
s 2071
= 5739 129
refl 5738
law 5741
subst 5740 55 1 783 5742
= 5736 129
add0 55
law 5745
refl 5734
law 5747
subst 5744 5733 55 5746 5748
subst 5737 5738 129 5743 5749
addS 55 0
law 5751
subst 5732 5734 129 5750 5752
mulS 51 1
law 5754
subst 5729 5730 129 5753 5755
intro 5756
gen 5757
mp 5724 5727 5758
mp 57 5720 5759
intro 5760
= 3321 1
+ 2979 1
+ 5483 5
= 5764 1
spec 3 1 783
= 5764 13
refl 5763
law 5768
subst 5767 2979 0 5596 5769
subst 5765 2 1 5766 5770
mulS 1 0
law 5772
subst 5762 5763 1 5771 5773
gen 5774
mp 54 5761 5775
intro 5776
* 0 129
= 5778 0
imp 49 5779
all 5780
= 149 0
ind 49
mp 5782 5783 845
* 0 6
= 5785 1
+ 48 0
+ 5589 0
= 5788 1
add0 48
law 5790
subst 5789 48 0 783 5791
mulS 0 1
law 5793
subst 5786 5787 0 5792 5794
intro 5795
gen 5796
mp 5781 5784 5797
mp 50 5777 5798
intro 5799
= 97 25
= 96 17
imp 5801 5802
= 5051 8
= 2940 5
imp 5804 5805
all 5806
spec 40 17 783
spec 5807 5 5808
spec 5803 1 5809
= 3965 1
+ 5 96
= 5812 1
spec 14 5 1283
subst 5813 13 8 5814 783
= 97 5057
spec 15 17 783
spec 5816 1 5817
subst 5811 42 8 5815 5818
mp 36 5810 5819
intro 5820
gen 5821
gen 5822
gen 5823
mp 47 5800 5824
intro 5825
+ 17 129
= 5827 5232
imp 5828 37
imp 38 5829
all 5830
= 1319 839
imp 5832 88
ind 38
subst 5413 839 1 1323 783
subst 5014 1319 1 5835 5253
intro 5836
mp 5833 5834 5837
s 25
= 5839 9
inj 25 8
law 5841
s 3965
= 5843 1
+ 96 6
= 5845 1
subst 5846 5232 9 5569 783
= 1 5845
addS 17 1
law 5849
refl 5827
law 5851
subst 5848 5827 5839 5850 5852
subst 5844 5827 9 5847 5853
mp 5840 5842 5854
mp 36 783 5855
intro 5856
intro 5857
gen 5858
mp 5831 5838 5859
gen 5860
gen 5861
mp 41 5826 5862
intro 5863
+ 96 18
= 5865 1
+ 5432 5
= 5867 1
+ 3928 1
+ 17 96
+ 5870 1
+ 17 97
= 5871 5872
spec 3968 17 3969
spec 5873 1 5874
= 5867 13
spec 5816 5 5817
refl 19
law 5878
subst 5876 18 3928 5877 5879
subst 5868 5869 31 5875 5880
= 1 5867
+ 5432 1
+ 96 25
= 5883 5884
= 5328 5306
all 5886
spec 23 17 783
spec 5887 5 5888
spec 5885 1 5889
subst 5882 19 20 5890 5879
subst 5866 19 31 5881 5891
gen 5892
gen 5893
gen 5894
mp 35 5864 5895
intro 5896
+ 17 13
+ 3965 17
= 1 5899
spec 5887 1 5888
spec 3967 5 5901
refl 26
law 5903
subst 5900 26 5898 5902 5904
= 5865 97
refl 20
law 5907
subst 5906 8 13 3953 5908
subst 5866 5898 26 5905 5909
subst 5868 20 26 5910 5890
gen 5911
gen 5912
gen 5913
mp 30 5897 5914
intro 5915
+ 18 129
+ 17 5232
= 5917 5918
imp 21 5919
all 5920
+ 8 0
+ 5 839
= 5922 5923
ind 21
+ 18 0
= 5926 1
= 18 25
= 1 1319
refl 839
law 5930
subst 5929 839 1 1323 5931
refl 8
law 5933
subst 5928 1 839 5932 5934
add0 8
law 5936
subst 5927 8 5923 5935 5937
mp 5924 5925 5938
+ 5432 6
= 5940 1
s 19
s 5867
= 5943 1
s 20
s 5865
= 5946 1
+ 17 9
+ 96 5518
= 5949 97
= 1 5246
subst 5951 5232 9 5569 5281
refl 5948
law 5953
subst 5950 9 5232 5952 5954
= 1 5949
addS 17 8
law 5957
subst 5956 5948 5945 5958 5954
subst 5947 5948 5918 5955 5959
= 5943 129
refl 5942
law 5962
subst 5961 19 20 783 5963
subst 5944 5945 5918 5960 5964
addS 18 1
law 5966
subst 5941 5942 5918 5965 5967
intro 5968
gen 5969
mp 5921 5939 5970
gen 5971
gen 5972
mp 24 5916 5973
intro 5974
+ 129 5
= 5232 5976
imp 14 5977
all 5978
= 839 2
ind 14
+ 0 5
= 1 5982
refl 2
law 5984
subst 5983 2 1 5766 5985
subst 5411 1 2 5986 1323
mp 5980 5981 5987
= 5518 1
s 13
+ 6 17
= 1 5991
spec 11 1 783
spec 10 5 5993
refl 5976
law 5995
subst 5992 5976 5990 5994 5996
= 5518 129
refl 9
law 5999
subst 5998 8 13 783 6000
subst 5989 5990 5976 5997 6001
subst 5247 9 5976 6002 5569
intro 6003
gen 6004
mp 5979 5988 6005
gen 6006
mp 16 5975 6007
intro 6008
+ 6 129
s 5232
= 6010 6011
imp 10 6012
all 6013
+ 129 0
= 6015 1318
ind 10
+ 6 0
= 6018 1
subst 5183 1 839 5932 5208
add0 129
law 6021
subst 6019 129 1318 6020 6022
mp 6016 6017 6023
+ 117 6
= 6025 1
s 7
s 5248
= 6028 1
s 9
s 5518
= 6031 129
refl 6030
law 6033
subst 6032 9 5232 5952 6034
= 6028 129
refl 6027
law 6037
subst 6036 7 9 783 6038
subst 6029 6030 6011 6035 6039
addS 6 1
law 6041
subst 6026 6027 6011 6040 6042
intro 6043
gen 6044
mp 6014 6024 6045
gen 6046
mp 12 6009 6047
intro 6048
+ 0 129
= 6050 129
imp 3 6051
all 6052
= 158 0
ind 3
mp 6054 6055 838
+ 0 6
= 6057 1
s 2
s 5982
= 6060 129
refl 6059
law 6062
subst 6061 2 1 783 6063
addS 0 1
law 6065
subst 6058 6059 129 6064 6066
intro 6067
gen 6068
mp 6053 6056 6069
mp 4 6049 6070"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + (0 * 0)) + 0)) + n2) = (((0 * 0) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + (0 * 0)) + 0)) + n2) = (((0 * 0) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (((0 * (Nat.succ 0)) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ 0)) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (((0 * (Nat.succ 0)) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ 0)) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + (0 * (Nat.succ 0))) + 0)) + n2) = (((0 * 0) + (0 * (Nat.succ 0))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + (0 * (Nat.succ 0))) + 0)) + n2) = (((0 * 0) + (0 * (Nat.succ 0))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ 0) * 0) + (0 * 0)) + 0)) + n2) = (((0 * 0) + ((Nat.succ 0) * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ 0) * 0) + (0 * 0)) + 0)) + n2) = (((0 * 0) + ((Nat.succ 0) * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0)) + n2) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0)) + n2) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + ((Nat.succ 0) * 0)) + 0)) + n2) = ((((Nat.succ 0) * 0) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + ((Nat.succ 0) * 0)) + 0)) + n2) = ((((Nat.succ 0) * 0) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0)) + n2) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0)) + n2) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0)) + n2) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0)) + n2) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0)) + n2) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0)) + n2) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0)) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0)) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0)) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0)) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((Nat.succ (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((Nat.succ (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ (((0 * 0) + (0 * 0)) + 0)) + n2) = (((0 * 0) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (((0 * 0) + (0 * 0)) + 0)) + n2) = (((0 * 0) + (0 * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (((0 * (Nat.succ 0)) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ 0)) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))))) → (∃ n2 : Nat, (((Nat.succ (((0 * (Nat.succ 0)) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ 0)) + (0 * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (((0 * 0) + (0 * (Nat.succ 0))) + 0)) + n2) = (((0 * 0) + (0 * (Nat.succ 0))) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (((0 * 0) + (0 * (Nat.succ 0))) + 0)) + n2) = (((0 * 0) + (0 * (Nat.succ 0))) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1))))))) → (∃ n2 : Nat, (((Nat.succ (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ ((((Nat.succ 0) * 0) + (0 * 0)) + 0)) + n2) = (((0 * 0) + ((Nat.succ 0) * 0)) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ ((((Nat.succ 0) * 0) + (0 * 0)) + 0)) + n2) = (((0 * 0) + ((Nat.succ 0) * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))))) → (∃ n2 : Nat, (((Nat.succ ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0)) + n2) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0)) + n2) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1))))))) → (∃ n2 : Nat, (((Nat.succ ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (((0 * 0) + ((Nat.succ 0) * 0)) + 0)) + n2) = ((((Nat.succ 0) * 0) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (((0 * 0) + ((Nat.succ 0) * 0)) + 0)) + n2) = ((((Nat.succ 0) * 0) + (0 * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0)) + n2) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))))) → (∃ n2 : Nat, (((Nat.succ (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0)) + n2) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0)) + n2) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0)) + n2) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0)) + n2) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1))))))) → (∃ n2 : Nat, (((Nat.succ (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0)) + n2) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0)) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0)) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))))) → (∃ n2 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0)) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0)) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1))))))) → (∃ n2 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n0)) + 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0))))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ 0)))))) → (∃ n2 : Nat, (((Nat.succ (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ 0))) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0))))) ∧ ((((∃ n2 : Nat, (((Nat.succ (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1)))))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ n1)) + 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = (0 + (Nat.succ (Nat.succ n1))))))) → (∃ n2 : Nat, (((Nat.succ (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0))))) ∧ (((∃ n2 : Nat, (((Nat.succ (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0))) → ((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n0)))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, (((Nat.succ (0 + 0)) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((Nat.succ (0 + (Nat.succ (Nat.succ n1)))) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((Nat.succ (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0)) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0))))))))))))))))))))))))))))))) :=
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
