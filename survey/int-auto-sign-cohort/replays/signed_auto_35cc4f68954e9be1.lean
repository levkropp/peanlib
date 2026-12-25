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
s 0
+ 2 3
+ 2 0
= 4 5
+ 0 0
+ 0 3
= 7 8
= 8 7
bot
imp 10 11
imp 9 12
imp 13 11
imp 14 11
imp 9 11
imp 10 16
imp 17 11
imp 15 18
imp 6 19
* 0 3
+ 21 1
+ 22 3
+ 22 0
= 23 24
+ 3 3
= 26 7
imp 27 11
imp 9 28
imp 29 11
imp 30 11
+ 3 0
= 32 8
imp 33 11
imp 10 34
imp 35 11
imp 31 36
imp 25 37
+ 1 21
+ 39 3
+ 39 0
= 40 41
= 8 32
imp 43 11
imp 9 44
imp 45 11
imp 46 11
= 7 26
imp 48 11
imp 10 49
imp 50 11
imp 47 51
imp 42 52
v n0
s 54
s 55
* 0 56
+ 57 1
+ 58 3
+ 58 0
= 59 60
+ 56 3
= 62 7
imp 63 11
imp 9 64
imp 65 11
imp 66 11
+ 56 0
= 68 8
imp 69 11
imp 10 70
imp 71 11
imp 67 72
imp 61 73
+ 1 57
+ 75 3
+ 75 0
= 76 77
= 8 68
imp 79 11
imp 9 80
imp 81 11
imp 82 11
= 7 62
imp 84 11
imp 10 85
imp 86 11
imp 83 87
imp 78 88
* 3 0
+ 90 1
+ 91 3
+ 1 90
+ 93 0
= 92 94
imp 33 12
imp 96 11
imp 97 11
imp 27 16
imp 99 11
imp 98 100
imp 95 101
* 3 3
+ 103 1
+ 104 3
+ 21 90
+ 106 0
= 105 107
imp 33 28
imp 109 11
imp 110 11
imp 27 34
imp 112 11
imp 111 113
imp 108 114
+ 90 21
+ 116 3
+ 1 103
+ 118 0
= 117 119
imp 33 44
imp 121 11
imp 122 11
imp 27 49
imp 124 11
imp 123 125
imp 120 126
* 3 56
+ 128 1
+ 129 3
+ 57 90
+ 131 0
= 130 132
imp 33 64
imp 134 11
imp 135 11
imp 27 70
imp 137 11
imp 136 138
imp 133 139
+ 90 57
+ 141 3
+ 1 128
+ 143 0
= 142 144
imp 33 80
imp 146 11
imp 147 11
imp 27 85
imp 149 11
imp 148 150
imp 145 151
+ 93 3
+ 91 0
= 153 154
imp 48 12
imp 156 11
imp 157 11
imp 43 16
imp 159 11
imp 158 160
imp 155 161
+ 106 3
+ 104 0
= 163 164
imp 48 28
imp 166 11
imp 167 11
imp 43 34
imp 169 11
imp 168 170
imp 165 171
+ 118 3
+ 116 0
= 173 174
imp 48 44
imp 176 11
imp 177 11
imp 43 49
imp 179 11
imp 178 180
imp 175 181
+ 131 3
+ 129 0
= 183 184
imp 48 64
imp 186 11
imp 187 11
imp 43 70
imp 189 11
imp 188 190
imp 185 191
+ 143 3
+ 141 0
= 193 194
imp 48 80
imp 196 11
imp 197 11
imp 43 85
imp 199 11
imp 198 200
imp 195 201
v n1
s 203
s 204
* 205 0
+ 206 1
+ 207 3
+ 1 206
+ 209 0
= 208 210
+ 205 0
= 212 8
imp 213 12
imp 214 11
imp 215 11
+ 205 3
= 217 7
imp 218 16
imp 219 11
imp 216 220
imp 211 221
* 205 3
+ 223 1
+ 224 3
+ 21 206
+ 226 0
= 225 227
imp 213 28
imp 229 11
imp 230 11
imp 218 34
imp 232 11
imp 231 233
imp 228 234
+ 206 21
+ 236 3
+ 1 223
+ 238 0
= 237 239
imp 213 44
imp 241 11
imp 242 11
imp 218 49
imp 244 11
imp 243 245
imp 240 246
* 205 56
+ 248 1
+ 249 3
+ 57 206
+ 251 0
= 250 252
imp 213 64
imp 254 11
imp 255 11
imp 218 70
imp 257 11
imp 256 258
imp 253 259
+ 206 57
+ 261 3
+ 1 248
+ 263 0
= 262 264
imp 213 80
imp 266 11
imp 267 11
imp 218 85
imp 269 11
imp 268 270
imp 265 271
+ 209 3
+ 207 0
= 273 274
= 7 217
imp 276 12
imp 277 11
imp 278 11
= 8 212
imp 280 16
imp 281 11
imp 279 282
imp 275 283
+ 226 3
+ 224 0
= 285 286
imp 276 28
imp 288 11
imp 289 11
imp 280 34
imp 291 11
imp 290 292
imp 287 293
+ 238 3
+ 236 0
= 295 296
imp 276 44
imp 298 11
imp 299 11
imp 280 49
imp 301 11
imp 300 302
imp 297 303
+ 251 3
+ 249 0
= 305 306
imp 276 64
imp 308 11
imp 309 11
imp 280 70
imp 311 11
imp 310 312
imp 307 313
+ 263 3
+ 261 0
= 315 316
imp 276 80
imp 318 11
imp 319 11
imp 280 85
imp 321 11
imp 320 322
imp 317 323
imp 324 11
imp 314 325
imp 326 11
imp 327 11
imp 304 328
imp 329 11
imp 330 11
imp 294 331
imp 332 11
imp 333 11
imp 284 334
imp 335 11
imp 336 11
imp 272 337
imp 338 11
imp 339 11
imp 260 340
imp 341 11
imp 342 11
imp 247 343
imp 344 11
imp 345 11
imp 235 346
imp 347 11
imp 348 11
imp 222 349
imp 350 11
imp 351 11
imp 202 352
imp 353 11
imp 354 11
imp 192 355
imp 356 11
imp 357 11
imp 182 358
imp 359 11
imp 360 11
imp 172 361
imp 362 11
imp 363 11
imp 162 364
imp 365 11
imp 366 11
imp 152 367
imp 368 11
imp 369 11
imp 140 370
imp 371 11
imp 372 11
imp 127 373
imp 374 11
imp 375 11
imp 115 376
imp 377 11
imp 378 11
imp 102 379
imp 380 11
imp 381 11
imp 89 382
imp 383 11
imp 384 11
imp 74 385
imp 386 11
imp 387 11
imp 53 388
imp 389 11
imp 390 11
imp 38 391
imp 392 11
imp 393 11
imp 20 394
imp 395 11
all 396
all 397"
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
= 5 1
= 25 5
bot
imp 83 84
all 85
imp 86 84
imp 82 87
all 88
all 89
v n3
+ 91 1
= 92 17
imp 93 84
all 94
imp 95 84
= 92 5
imp 97 84
all 98
imp 99 84
imp 87 100
imp 96 101
all 102
all 103
all 104
= 7 5
imp 106 84
all 107
imp 108 84
imp 109 84
all 110
s 17
+ 112 1
= 113 5
imp 114 84
all 115
imp 116 84
imp 82 84
imp 117 118
all 119
all 120
* 0 51
* 0 0
+ 122 123
+ 124 51
+ 124 0
= 125 126
+ 0 0
+ 0 51
= 128 129
+ 51 51
= 131 128
imp 132 84
imp 130 133
imp 134 84
imp 135 84
= 129 128
+ 51 0
= 138 129
imp 139 84
imp 137 140
imp 141 84
imp 136 142
imp 127 143
+ 123 122
+ 145 51
+ 145 0
= 146 147
= 129 138
imp 149 84
imp 130 150
imp 151 84
imp 152 84
= 128 131
imp 154 84
imp 137 155
imp 156 84
imp 153 157
imp 148 158
s 1
s 160
* 0 161
+ 162 123
+ 163 51
+ 163 0
= 164 165
+ 161 51
= 167 128
imp 168 84
imp 130 169
imp 170 84
imp 171 84
+ 161 0
= 173 129
imp 174 84
imp 137 175
imp 176 84
imp 172 177
imp 166 178
+ 123 162
+ 180 51
+ 180 0
= 181 182
= 129 173
imp 184 84
imp 130 185
imp 186 84
imp 187 84
= 128 167
imp 189 84
imp 137 190
imp 191 84
imp 188 192
imp 183 193
* 51 0
+ 195 123
+ 196 51
+ 123 195
+ 198 0
= 197 199
imp 137 84
imp 139 201
imp 202 84
imp 203 84
imp 130 84
imp 132 205
imp 206 84
imp 204 207
imp 200 208
* 51 51
+ 210 123
+ 211 51
+ 122 195
+ 213 0
= 212 214
imp 139 133
imp 216 84
imp 217 84
imp 132 140
imp 219 84
imp 218 220
imp 215 221
+ 195 122
+ 223 51
+ 123 210
+ 225 0
= 224 226
imp 139 150
imp 228 84
imp 229 84
imp 132 155
imp 231 84
imp 230 232
imp 227 233
* 51 161
+ 235 123
+ 236 51
+ 162 195
+ 238 0
= 237 239
imp 139 169
imp 241 84
imp 242 84
imp 132 175
imp 244 84
imp 243 245
imp 240 246
+ 195 162
+ 248 51
+ 123 235
+ 250 0
= 249 251
imp 139 185
imp 253 84
imp 254 84
imp 132 190
imp 256 84
imp 255 257
imp 252 258
+ 198 51
+ 196 0
= 260 261
imp 154 201
imp 263 84
imp 264 84
imp 149 205
imp 266 84
imp 265 267
imp 262 268
+ 213 51
+ 211 0
= 270 271
imp 154 133
imp 273 84
imp 274 84
imp 149 140
imp 276 84
imp 275 277
imp 272 278
+ 225 51
+ 223 0
= 280 281
imp 154 150
imp 283 84
imp 284 84
imp 149 155
imp 286 84
imp 285 287
imp 282 288
+ 238 51
+ 236 0
= 290 291
imp 154 169
imp 293 84
imp 294 84
imp 149 175
imp 296 84
imp 295 297
imp 292 298
+ 250 51
+ 248 0
= 300 301
imp 154 185
imp 303 84
imp 304 84
imp 149 190
imp 306 84
imp 305 307
imp 302 308
s 6
* 310 0
+ 311 123
+ 312 51
+ 123 311
+ 314 0
= 313 315
+ 310 0
= 317 129
imp 318 201
imp 319 84
imp 320 84
+ 310 51
= 322 128
imp 323 205
imp 324 84
imp 321 325
imp 316 326
* 310 51
+ 328 123
+ 329 51
+ 122 311
+ 331 0
= 330 332
imp 318 133
imp 334 84
imp 335 84
imp 323 140
imp 337 84
imp 336 338
imp 333 339
+ 311 122
+ 341 51
+ 123 328
+ 343 0
= 342 344
imp 318 150
imp 346 84
imp 347 84
imp 323 155
imp 349 84
imp 348 350
imp 345 351
* 310 161
+ 353 123
+ 354 51
+ 162 311
+ 356 0
= 355 357
imp 318 169
imp 359 84
imp 360 84
imp 323 175
imp 362 84
imp 361 363
imp 358 364
+ 311 162
+ 366 51
+ 123 353
+ 368 0
= 367 369
imp 318 185
imp 371 84
imp 372 84
imp 323 190
imp 374 84
imp 373 375
imp 370 376
+ 314 51
+ 312 0
= 378 379
= 128 322
imp 381 201
imp 382 84
imp 383 84
= 129 317
imp 385 205
imp 386 84
imp 384 387
imp 380 388
+ 331 51
+ 329 0
= 390 391
imp 381 133
imp 393 84
imp 394 84
imp 385 140
imp 396 84
imp 395 397
imp 392 398
+ 343 51
+ 341 0
= 400 401
imp 381 150
imp 403 84
imp 404 84
imp 385 155
imp 406 84
imp 405 407
imp 402 408
+ 356 51
+ 354 0
= 410 411
imp 381 169
imp 413 84
imp 414 84
imp 385 175
imp 416 84
imp 415 417
imp 412 418
+ 368 51
+ 366 0
= 420 421
imp 381 185
imp 423 84
imp 424 84
imp 385 190
imp 426 84
imp 425 427
imp 422 428
imp 429 84
imp 419 430
imp 431 84
imp 432 84
imp 409 433
imp 434 84
imp 435 84
imp 399 436
imp 437 84
imp 438 84
imp 389 439
imp 440 84
imp 441 84
imp 377 442
imp 443 84
imp 444 84
imp 365 445
imp 446 84
imp 447 84
imp 352 448
imp 449 84
imp 450 84
imp 340 451
imp 452 84
imp 453 84
imp 327 454
imp 455 84
imp 456 84
imp 309 457
imp 458 84
imp 459 84
imp 299 460
imp 461 84
imp 462 84
imp 289 463
imp 464 84
imp 465 84
imp 279 466
imp 467 84
imp 468 84
imp 269 469
imp 470 84
imp 471 84
imp 259 472
imp 473 84
imp 474 84
imp 247 475
imp 476 84
imp 477 84
imp 234 478
imp 479 84
imp 480 84
imp 222 481
imp 482 84
imp 483 84
imp 209 484
imp 485 84
imp 486 84
imp 194 487
imp 488 84
imp 489 84
imp 179 490
imp 491 84
imp 492 84
imp 159 493
imp 494 84
imp 495 84
imp 144 496
imp 497 84
+ 123 123
+ 499 51
+ 499 0
= 500 501
imp 130 201
imp 503 84
imp 504 84
imp 137 205
imp 506 84
imp 505 507
imp 502 508
hyp
= 501 500
s 501
+ 512 1
= 513 500
imp 514 84
all 515
imp 516 84
= 513 5
imp 518 84
all 519
imp 520 84
= 501 1
imp 522 84
imp 521 523
spec 120 501 510
spec 524 500 525
+ 512 0
= 527 500
spec 515 0 510
= 527 1
= 1 500
= 500 1
spec 3 51 510
+ 1 51
= 500 534
= 499 1
add0 0
law 537
+ 0 123
= 539 2
mul0 0
law 541
refl 539
law 543
subst 540 123 0 542 544
+ 1 123
= 499 546
refl 499
law 548
subst 547 123 0 542 549
subst 536 539 128 545 550
subst 536 128 0 538 551
refl 500
law 553
subst 535 499 0 552 554
subst 532 129 51 533 555
subst 531 500 51 556 554
add0 51
law 558
+ 1 0
= 527 560
= 512 160
= 501 560
refl 501
law 564
subst 563 499 0 552 565
subst 522 128 0 538 566
refl 512
law 568
subst 562 501 0 567 569
refl 527
law 571
subst 561 512 51 570 572
subst 530 138 51 559 573
subst 530 51 500 557 574
mp 528 529 575
intro 576
mp 517 526 577
subst 531 500 501 510 554
mp 511 578 579
intro 580
mp 502 581 510
intro 582
dne 583
intro 584
mp 509 510 585
= 126 125
s 126
+ 588 1
= 589 125
imp 590 84
all 591
imp 592 84
= 589 5
imp 594 84
all 595
imp 596 84
= 126 1
imp 598 84
imp 597 599
spec 120 126 510
spec 600 125 601
+ 588 0
= 603 125
spec 591 0 510
= 603 1
= 1 125
= 125 1
= 125 534
= 124 1
= 124 546
spec 49 51 510
refl 124
law 613
subst 611 122 0 612 614
subst 610 539 128 545 615
subst 610 128 0 538 616
refl 125
law 618
subst 609 124 0 617 619
subst 608 129 51 533 620
subst 607 125 51 621 619
= 603 560
= 588 160
= 126 560
refl 126
law 626
subst 625 124 0 617 627
subst 598 128 0 538 628
refl 588
law 630
subst 624 126 0 629 631
refl 603
law 633
subst 623 588 51 632 634
subst 606 138 51 559 635
subst 606 51 125 622 636
mp 604 605 637
intro 638
mp 593 602 639
subst 607 125 126 510 619
mp 587 640 641
intro 642
mp 127 643 510
intro 644
dne 645
intro 646
mp 144 510 647
= 147 146
s 147
+ 650 1
= 651 146
imp 652 84
all 653
imp 654 84
= 651 5
imp 656 84
all 657
imp 658 84
= 147 1
imp 660 84
imp 659 661
spec 120 147 510
spec 662 146 663
+ 650 0
= 665 146
spec 653 0 510
= 665 1
= 1 146
= 146 1
= 146 534
= 145 1
+ 0 122
= 673 2
refl 673
law 675
subst 674 122 0 612 676
+ 1 122
= 145 678
refl 145
law 680
subst 679 123 0 542 681
subst 672 673 128 677 682
subst 672 128 0 538 683
refl 146
law 685
subst 671 145 0 684 686
subst 670 129 51 533 687
subst 669 146 51 688 686
= 665 560
= 650 160
= 147 560
refl 147
law 693
subst 692 145 0 684 694
subst 660 128 0 538 695
refl 650
law 697
subst 691 147 0 696 698
refl 665
law 700
subst 690 650 51 699 701
subst 668 138 51 559 702
subst 668 51 146 689 703
mp 666 667 704
intro 705
mp 655 664 706
subst 669 146 147 510 686
mp 649 707 708
intro 709
mp 148 710 510
intro 711
dne 712
intro 713
mp 159 510 714
= 165 164
* 0 310
+ 717 123
+ 718 0
s 719
+ 720 1
+ 718 51
= 721 722
imp 723 84
all 724
imp 725 84
s 112
* 0 727
+ 728 123
+ 729 0
s 730
+ 731 1
= 732 5
imp 733 84
all 734
imp 735 84
= 719 1
imp 737 84
imp 736 738
spec 120 165 510
spec 739 164 740
s 165
+ 742 0
= 743 164
spec 724 0 510
+ 720 0
= 746 1
= 1 722
= 722 1
= 722 534
= 718 1
= 718 546
= 717 1
+ 51 1
+ 51 754
* 0 755
spec 49 755 510
= 717 48
= 310 1
+ 754 51
+ 51 5
+ 761 51
= 762 1
+ 51 534
+ 5 51
+ 51 765
= 766 754
spec 15 1 510
spec 14 51 768
refl 764
law 770
subst 767 534 754 769 771
+ 761 1
+ 51 8
= 773 774
all 775
spec 23 51 510
spec 776 1 777
spec 775 51 778
subst 763 764 755 772 779
s 754
= 1 762
+ 754 0
s 783
+ 761 0
s 785
= 786 160
add0 754
law 788
refl 784
law 790
subst 787 783 754 789 791
addS 754 0
law 793
subst 763 784 781 792 794
refl 760
law 796
subst 782 760 781 795 797
= 310 160
= 6 1
= 1 765
= 765 1
s 560
+ 5 0
s 804
= 805 160
add0 1
law 807
refl 803
law 809
subst 806 560 1 808 810
addS 1 0
law 812
subst 802 803 160 811 813
refl 534
law 815
subst 801 534 160 814 816
subst 800 534 754 769 817
refl 161
law 819
subst 799 160 754 818 820
subst 759 781 760 798 821
subst 759 760 755 780 822
refl 162
law 824
subst 758 161 755 823 825
subst 753 756 0 757 826
refl 163
law 828
subst 752 162 0 827 829
subst 751 539 128 545 830
subst 751 128 0 538 831
refl 164
law 833
subst 750 163 0 832 834
subst 749 129 51 533 835
subst 748 164 51 836 834
= 746 560
= 720 160
= 719 560
refl 165
law 841
subst 840 163 0 832 842
subst 737 128 0 538 843
refl 742
law 845
subst 839 165 0 844 846
refl 743
law 848
subst 838 742 51 847 849
subst 747 138 51 559 850
subst 747 51 164 837 851
mp 744 745 852
intro 853
mp 726 741 854
subst 748 164 165 510 834
mp 716 855 856
intro 857
mp 166 858 510
intro 859
dne 860
intro 861
mp 179 510 862
= 182 181
+ 123 717
+ 865 0
s 866
+ 867 1
+ 865 51
= 868 869
imp 870 84
all 871
imp 872 84
+ 123 728
+ 874 0
s 875
+ 876 1
= 877 5
imp 878 84
all 879
imp 880 84
= 866 1
imp 882 84
imp 881 883
spec 120 182 510
spec 884 181 885
s 182
+ 887 0
= 888 181
spec 871 0 510
+ 867 0
= 891 1
= 1 869
= 869 1
= 869 534
= 865 1
+ 0 162
+ 0 717
= 898 2
refl 897
law 900
subst 899 162 0 827 901
+ 1 717
= 865 903
refl 180
law 905
subst 904 123 0 542 906
subst 896 897 128 902 907
subst 896 128 0 538 908
refl 181
law 910
subst 895 180 0 909 911
subst 894 129 51 533 912
subst 893 181 51 913 911
= 891 560
= 867 160
= 866 560
refl 182
law 918
subst 917 180 0 909 919
subst 882 128 0 538 920
refl 887
law 922
subst 916 182 0 921 923
refl 888
law 925
subst 915 887 51 924 926
subst 892 138 51 559 927
subst 892 51 181 914 928
mp 889 890 929
intro 930
mp 873 886 931
subst 893 181 182 510 911
mp 864 932 933
intro 934
mp 183 935 510
intro 936
dne 937
intro 938
mp 194 510 939
= 199 197
s 199
+ 942 1
= 943 197
imp 944 84
all 945
imp 946 84
= 943 5
imp 948 84
all 949
imp 950 84
= 199 1
imp 952 84
imp 951 953
spec 120 199 510
spec 954 197 955
+ 942 0
= 957 197
spec 945 0 510
= 957 1
= 1 197
= 197 1
= 197 534
= 196 1
= 196 546
mul0 51
law 966
refl 196
law 968
subst 965 195 0 967 969
subst 964 539 128 545 970
subst 964 128 0 538 971
refl 197
law 973
subst 963 196 0 972 974
subst 962 129 51 533 975
subst 961 197 51 976 974
= 957 560
= 942 160
= 199 560
= 198 1
+ 0 195
= 982 2
refl 982
law 984
subst 983 195 0 967 985
+ 1 195
= 198 987
refl 198
law 989
subst 988 123 0 542 990
subst 981 982 128 986 991
subst 981 128 0 538 992
refl 199
law 994
subst 980 198 0 993 995
subst 952 128 0 538 996
refl 942
law 998
subst 979 199 0 997 999
refl 957
law 1001
subst 978 942 51 1000 1002
subst 960 138 51 559 1003
subst 960 51 197 977 1004
mp 958 959 1005
intro 1006
mp 947 956 1007
subst 961 197 199 510 974
mp 941 1008 1009
intro 1010
mp 200 1011 510
intro 1012
dne 1013
intro 1014
mp 209 510 1015
= 214 212
s 214
+ 1018 1
= 1019 212
imp 1020 84
all 1021
imp 1022 84
= 1019 5
imp 1024 84
all 1025
imp 1026 84
= 214 1
imp 1028 84
imp 1027 1029
spec 120 214 510
spec 1030 212 1031
+ 1018 51
= 1033 212
spec 1021 51 510
= 1033 1
= 1 212
= 212 534
= 211 1
+ 51 123
= 1040 754
refl 1040
law 1042
subst 1041 123 0 542 1043
= 211 546
spec 56 51 510
refl 211
law 1047
subst 1045 210 51 1046 1048
subst 1039 1040 138 1044 1049
subst 1039 138 51 559 1050
refl 212
law 1052
subst 1038 211 51 1051 1053
subst 1037 212 131 1054 1053
= 1033 534
= 1018 160
= 214 560
= 213 1
= 213 987
refl 213
law 1061
subst 1060 122 0 612 1062
subst 1059 982 128 986 1063
subst 1059 128 0 538 1064
refl 214
law 1066
subst 1058 213 0 1065 1067
subst 1028 128 0 538 1068
refl 1018
law 1070
subst 1057 214 0 1069 1071
refl 1033
law 1073
subst 1056 1018 51 1072 1074
subst 1036 131 212 1055 1075
mp 1034 1035 1076
intro 1077
mp 1023 1032 1078
subst 1037 212 214 510 1053
mp 1017 1079 1080
intro 1081
mp 215 1082 510
intro 1083
dne 1084
intro 1085
mp 222 510 1086
intro 510
= 138 1
= 1 129
refl 129
law 1091
subst 1090 129 51 533 1092
subst 1089 51 129 1093 559
mp 139 510 1094
= 129 1
= 1 138
refl 138
law 1098
subst 1097 138 51 559 1099
subst 1096 51 138 1100 533
mp 149 1095 1101
intro 1102
mp 229 510 1103
mp 84 1088 1104
intro 1105
mp 230 1106 510
intro 1107
dne 1108
intro 1109
intro 1110
mp 234 510 1111
= 239 237
+ 717 195
+ 1114 0
s 1115
+ 1116 1
* 51 310
+ 1118 123
+ 1119 51
= 1117 1120
imp 1121 84
all 1122
imp 1123 84
+ 728 195
+ 1125 0
s 1126
+ 1127 1
= 1128 5
imp 1129 84
all 1130
imp 1131 84
= 1115 1
imp 1133 84
imp 1132 1134
spec 120 239 510
spec 1135 237 1136
s 239
s 51
+ 1139 1
+ 1138 1140
= 1141 237
spec 1122 1140 510
+ 1139 5
+ 1116 1144
= 1145 1
+ 51 755
= 1 1120
= 1120 1
+ 755 51
+ 51 761
+ 1151 51
= 1152 1
+ 51 760
+ 51 762
= 1155 754
refl 1154
law 1157
subst 1156 760 755 780 1158
+ 1151 1
+ 51 773
= 1160 1161
spec 776 754 777
spec 1162 51 1163
subst 1153 1154 1147 1159 1164
= 1120 534
= 1119 1
+ 755 0
add0 755
law 1169
+ 755 123
+ 1151 123
= 1172 1160
refl 1171
law 1174
subst 1173 123 0 542 1175
= 1119 546
= 1118 1
* 51 755
* 51 1151
= 1180 1
* 51 754
+ 210 1182
* 51 761
+ 210 1184
= 1185 1
+ 51 1182
+ 51 1184
= 1188 754
= 1184 1
+ 210 55
* 51 5
+ 210 1192
= 1193 1
+ 51 55
+ 51 1192
= 1196 754
spec 56 1 510
refl 1195
law 1199
subst 1197 55 1 1198 1200
+ 1 1192
= 1193 1202
refl 1191
law 1204
subst 1203 210 51 1046 1205
subst 1194 1195 754 1201 1206
= 1182 1191
* 51 8
+ 1192 55
= 1209 1210
all 1211
spec 74 51 510
spec 1212 51 1213
spec 1208 1 1214
subst 1190 1191 754 1207 1215
refl 1187
law 1217
subst 1189 1182 754 1216 1218
+ 1 1184
= 1185 1220
refl 1183
law 1222
subst 1221 210 51 1046 1223
subst 1186 1187 755 1219 1224
spec 1208 754 1214
subst 1181 1183 755 1225 1226
= 1118 55
refl 235
law 1229
subst 1228 161 755 823 1230
subst 1178 1179 755 1227 1231
refl 236
law 1233
subst 1177 235 755 1232 1234
subst 1167 1171 1168 1176 1235
subst 1167 1168 755 1170 1236
refl 237
law 1238
subst 1166 236 755 1237 1239
subst 1149 1150 1147 1165 1240
subst 1148 237 1147 1241 1239
+ 51 1140
+ 51 1144
= 1244 754
= 1144 1
+ 131 1
= 1247 755
spec 776 51 777
spec 1248 1 1249
= 1144 13
= 1 131
= 131 1
s 138
= 1254 160
refl 1254
law 1256
subst 1255 138 51 559 1257
addS 51 0
law 1259
subst 1253 1254 1139 1258 1260
refl 131
law 1262
subst 1252 131 1139 1261 1263
refl 1140
law 1265
subst 1251 1139 131 1264 1266
subst 1246 1247 755 1250 1267
refl 1243
law 1269
subst 1245 1140 755 1268 1270
+ 1 1144
= 1145 1272
= 1116 160
= 1115 560
= 1114 1
= 1114 987
refl 238
law 1278
subst 1277 162 0 827 1279
subst 1276 982 128 986 1280
subst 1276 128 0 538 1281
refl 239
law 1283
subst 1275 238 0 1282 1284
subst 1133 128 0 538 1285
refl 1138
law 1287
subst 1274 239 0 1286 1288
refl 1141
law 1290
subst 1273 1138 51 1289 1291
subst 1146 1243 1147 1271 1292
subst 1146 1147 237 1242 1293
mp 1142 1143 1294
intro 1295
mp 1124 1137 1296
subst 1148 237 239 510 1239
mp 1113 1297 1298
intro 1299
mp 240 1300 510
intro 1301
dne 1302
intro 1303
mp 247 510 1304
+ 195 717
+ 1306 51
s 1307
+ 1308 1
+ 123 1118
+ 1310 0
= 1309 1311
imp 1312 84
all 1313
imp 1314 84
+ 195 728
+ 1316 51
s 1317
+ 1318 1
= 1319 5
imp 1320 84
all 1321
imp 1322 84
= 1307 1
imp 1324 84
imp 1323 1325
spec 120 249 510
spec 1326 251 1327
s 249
+ 1329 1
= 1330 251
spec 1313 1 510
+ 1308 5
= 1333 1
= 1 1311
= 1311 1
= 1311 560
= 1310 1
+ 0 755
spec 3 755 510
+ 0 235
+ 0 1118
= 1342 2
refl 1341
law 1344
subst 1343 235 755 1232 1345
+ 1 1118
= 1310 1347
refl 250
law 1349
subst 1348 123 0 542 1350
subst 1338 1341 1339 1346 1351
subst 1338 1339 755 1340 1352
refl 251
law 1354
subst 1337 250 755 1353 1355
subst 1336 1168 755 1170 1356
subst 1335 251 755 1357 1355
= 1333 13
= 1308 1
= 1308 160
= 1307 534
= 1306 1
= 1306 903
refl 248
law 1365
subst 1364 195 0 967 1366
subst 1363 897 128 902 1367
subst 1363 128 0 538 1368
refl 249
law 1370
subst 1362 248 0 1369 1371
subst 1324 129 51 533 1372
refl 1329
law 1374
subst 1361 249 51 1373 1375
subst 1360 1139 131 1264 1376
refl 1330
law 1378
subst 1359 1329 131 1377 1379
subst 1334 1247 755 1250 1380
subst 1334 755 251 1358 1381
mp 1331 1332 1382
intro 1383
mp 1315 1328 1384
mp 252 1385 510
intro 1386
dne 1387
intro 1388
mp 259 510 1389
= 261 260
s 261
+ 1392 1
= 1393 260
imp 1394 84
all 1395
imp 1396 84
= 1393 5
imp 1398 84
all 1399
imp 1400 84
= 261 1
imp 1402 84
imp 1401 1403
spec 120 261 510
spec 1404 260 1405
+ 1392 0
= 1407 260
spec 1395 0 510
= 1407 1
= 1 260
= 260 1
= 260 534
refl 260
law 1414
subst 1413 198 0 993 1415
subst 1412 129 51 533 1416
subst 1411 260 51 1417 1415
= 1407 560
= 1392 160
= 261 560
refl 261
law 1422
subst 1421 196 0 972 1423
subst 1402 128 0 538 1424
refl 1392
law 1426
subst 1420 261 0 1425 1427
refl 1407
law 1429
subst 1419 1392 51 1428 1430
subst 1410 138 51 559 1431
subst 1410 51 260 1418 1432
mp 1408 1409 1433
intro 1434
mp 1397 1406 1435
subst 1411 260 261 510 1415
mp 1391 1436 1437
intro 1438
mp 262 1439 510
intro 1440
dne 1441
intro 1442
mp 269 510 1443
mp 149 510 1101
mp 139 1445 1094
intro 1446
intro 1447
intro 1448
mp 279 510 1449
= 281 280
s 281
+ 1452 1
= 1453 280
imp 1454 84
all 1455
imp 1456 84
= 1453 5
imp 1458 84
all 1459
imp 1460 84
= 281 1
imp 1462 84
imp 1461 1463
spec 120 281 510
spec 1464 280 1465
+ 1452 51
= 1467 280
spec 1455 51 510
= 1467 1
= 1 280
= 280 534
= 225 1
+ 0 210
= 1474 2
refl 1474
law 1476
subst 1475 210 51 1046 1477
+ 1 210
= 225 1479
refl 225
law 1481
subst 1480 123 0 542 1482
subst 1473 1474 129 1478 1483
subst 1473 129 51 533 1484
refl 280
law 1486
subst 1472 225 51 1485 1487
subst 1471 280 131 1488 1487
= 1467 534
= 1452 160
= 281 560
= 223 1
= 223 678
refl 223
law 1495
subst 1494 195 0 967 1496
subst 1493 673 128 677 1497
subst 1493 128 0 538 1498
refl 281
law 1500
subst 1492 223 0 1499 1501
subst 1462 128 0 538 1502
refl 1452
law 1504
subst 1491 281 0 1503 1505
refl 1467
law 1507
subst 1490 1452 51 1506 1508
subst 1470 131 280 1489 1509
mp 1468 1469 1510
intro 1511
mp 1457 1466 1512
subst 1471 280 281 510 1487
mp 1451 1513 1514
intro 1515
mp 282 1516 510
intro 1517
dne 1518
intro 1519
mp 289 510 1520
+ 1114 51
s 1522
+ 1523 1
+ 1119 0
= 1524 1525
imp 1526 84
all 1527
imp 1528 84
+ 1125 51
s 1530
+ 1531 1
= 1532 5
imp 1533 84
all 1534
imp 1535 84
= 1522 1
imp 1537 84
imp 1536 1538
spec 120 290 510
spec 1539 291 1540
s 290
+ 1542 1
= 1543 291
spec 1527 1 510
+ 1523 5
= 1546 1
= 1 1525
= 1525 1
= 1525 560
refl 291
law 1551
subst 1550 236 755 1237 1552
subst 1549 1168 755 1170 1553
subst 1548 291 755 1554 1552
= 1546 13
= 1523 1
= 1523 160
= 1522 534
refl 290
law 1560
subst 1559 238 0 1282 1561
subst 1537 129 51 533 1562
refl 1542
law 1564
subst 1558 290 51 1563 1565
subst 1557 1139 131 1264 1566
refl 1543
law 1568
subst 1556 1542 131 1567 1569
subst 1547 1247 755 1250 1570
subst 1547 755 291 1555 1571
mp 1544 1545 1572
intro 1573
mp 1529 1541 1574
mp 292 1575 510
intro 1576
dne 1577
intro 1578
mp 299 510 1579
= 301 300
+ 1306 0
s 1582
+ 1583 1
+ 1310 51
= 1584 1585
imp 1586 84
all 1587
imp 1588 84
+ 1316 0
s 1590
+ 1591 1
= 1592 5
imp 1593 84
all 1594
imp 1595 84
= 1582 1
imp 1597 84
imp 1596 1598
spec 120 301 510
spec 1599 300 1600
s 301
+ 1602 1140
= 1603 300
spec 1587 1140 510
+ 1583 1144
= 1606 1
= 1 1585
= 1585 1
= 1585 534
refl 300
law 1611
subst 1610 250 755 1353 1612
subst 1609 1150 1147 1165 1613
subst 1608 300 1147 1614 1612
= 1606 1272
= 1583 160
= 1582 560
refl 301
law 1619
subst 1618 248 0 1369 1620
subst 1597 128 0 538 1621
refl 1602
law 1623
subst 1617 301 0 1622 1624
refl 1603
law 1626
subst 1616 1602 51 1625 1627
subst 1607 1243 1147 1271 1628
subst 1607 1147 300 1615 1629
mp 1604 1605 1630
intro 1631
mp 1589 1601 1632
subst 1608 300 301 510 1612
mp 1581 1633 1634
intro 1635
mp 302 1636 510
intro 1637
dne 1638
intro 1639
mp 309 510 1640
= 315 313
* 727 0
+ 123 1643
+ 1644 0
s 1645
+ 1646 1
+ 1643 123
+ 1648 51
= 1647 1649
imp 1650 84
all 1651
imp 1652 84
s 91
s 1654
* 1655 0
+ 123 1656
+ 1657 0
s 1658
+ 1659 1
= 1660 5
imp 1661 84
all 1662
imp 1663 84
= 1645 1
imp 1665 84
imp 1664 1666
spec 120 315 510
spec 1667 313 1668
s 315
+ 1670 0
= 1671 313
spec 1651 0 510
+ 1646 0
= 1674 1
= 1 1649
= 1649 1
= 1649 534
= 1648 1
= 1648 546
= 1643 1
* 1151 0
mul0 1151
law 1683
* 1 0
= 1643 1685
= 727 1
+ 51 17
+ 1688 51
= 1689 1
+ 17 51
+ 51 1691
= 1692 754
= 25 42
spec 15 5 510
spec 1694 51 1695
refl 766
law 1697
subst 1693 765 761 1696 1698
+ 1688 1
+ 51 25
= 1700 1701
spec 776 5 777
spec 1702 51 1703
subst 1690 766 1151 1699 1704
s 761
= 1 1689
+ 1688 0
s 1708
= 1709 160
add0 761
law 1711
refl 786
law 1713
subst 1710 785 761 1712 1714
addS 761 0
law 1716
subst 1690 786 1706 1715 1717
refl 762
law 1719
subst 1707 762 1706 1718 1720
= 727 160
= 112 1
= 1 1691
= 1691 1
+ 17 0
s 1726
= 1727 160
add0 5
law 1729
refl 805
law 1731
subst 1728 804 5 1730 1732
addS 5 0
law 1734
subst 1725 805 6 1733 1735
refl 765
law 1737
subst 1724 765 6 1736 1738
subst 1723 765 761 1696 1739
refl 310
law 1741
subst 1722 6 761 1740 1742
subst 1687 1706 762 1721 1743
subst 1687 762 1151 1705 1744
refl 311
law 1746
subst 1686 310 1151 1745 1747
subst 1681 1682 0 1684 1748
refl 312
law 1750
subst 1680 311 0 1749 1751
subst 1679 539 128 545 1752
subst 1679 128 0 538 1753
refl 313
law 1755
subst 1678 312 0 1754 1756
subst 1677 129 51 533 1757
subst 1676 313 51 1758 1756
= 1674 560
= 1646 160
= 1645 560
= 1644 1
+ 0 311
+ 0 1643
= 1765 2
refl 1764
law 1767
subst 1766 311 0 1749 1768
+ 1 1643
= 1644 1770
refl 314
law 1772
subst 1771 123 0 542 1773
subst 1763 1764 128 1769 1774
subst 1763 128 0 538 1775
refl 315
law 1777
subst 1762 314 0 1776 1778
subst 1665 128 0 538 1779
refl 1670
law 1781
subst 1761 315 0 1780 1782
refl 1671
law 1784
subst 1760 1670 51 1783 1785
subst 1675 138 51 559 1786
subst 1675 51 313 1759 1787
mp 1672 1673 1788
intro 1789
mp 1653 1669 1790
subst 1676 313 315 510 1756
mp 1642 1791 1792
intro 1793
mp 316 1794 510
intro 1795
dne 1796
intro 1797
mp 327 510 1798
= 332 330
+ 122 1643
+ 1801 0
s 1802
+ 1803 1
* 727 51
+ 1805 123
+ 1806 51
= 1804 1807
imp 1808 84
all 1809
imp 1810 84
+ 122 1656
+ 1812 0
s 1813
+ 1814 1
= 1815 5
imp 1816 84
all 1817
imp 1818 84
= 1802 1
imp 1820 84
imp 1819 1821
spec 120 332 510
spec 1822 330 1823
s 332
+ 1825 1144
= 1826 330
spec 1809 1144 510
+ 1139 17
+ 1803 1829
= 1830 1
+ 51 1151
= 1 1807
= 1807 1
+ 51 1688
+ 1835 51
= 1836 1
+ 51 1689
= 1838 754
refl 1155
law 1840
subst 1839 762 1151 1705 1841
+ 1835 1
+ 51 1700
= 1843 1844
spec 776 761 777
spec 1845 51 1846
subst 1837 1155 1832 1842 1847
= 1807 534
= 1806 1
+ 1151 0
add0 1151
law 1852
+ 1835 123
= 1854 1843
refl 1172
law 1856
subst 1855 123 0 542 1857
= 1806 546
= 1805 1
* 1151 51
* 1835 51
= 1862 1
* 761 51
+ 210 1864
* 1688 51
+ 210 1866
= 1867 1
+ 51 1864
+ 51 1866
= 1870 754
= 1866 1
* 5 51
+ 210 1873
* 17 51
+ 210 1875
= 1876 1
+ 51 1873
+ 51 1875
= 1879 754
spec 53 5 510
refl 1878
law 1882
subst 1880 1873 5 1881 1883
+ 1 1875
= 1876 1885
refl 1874
law 1887
subst 1886 210 51 1046 1888
subst 1877 1878 761 1884 1889
* 1688 1
+ 55 70
= 1891 1892
* 761 1
+ 55 59
= 1894 1895
all 1896
spec 80 51 510
spec 1897 5 1898
spec 1893 51 1899
subst 1872 1874 761 1890 1900
refl 1869
law 1902
subst 1871 1864 761 1901 1903
+ 1 1866
= 1867 1905
refl 1865
law 1907
subst 1906 210 51 1046 1908
subst 1868 1869 1151 1904 1909
* 1835 1
+ 55 1891
= 1911 1912
spec 1897 761 1898
spec 1913 51 1914
subst 1863 1865 1151 1910 1915
= 1805 52
refl 328
law 1918
subst 1917 310 1151 1745 1919
subst 1860 1861 1151 1916 1920
refl 329
law 1922
subst 1859 328 1151 1921 1923
subst 1850 1172 1851 1858 1924
subst 1850 1851 1151 1853 1925
refl 330
law 1927
subst 1849 329 1151 1926 1928
subst 1834 1152 1832 1848 1929
subst 1833 330 1832 1930 1928
+ 51 1829
= 1932 754
= 1829 1
+ 131 5
spec 1248 5 1249
= 1829 42
refl 1144
law 1938
subst 1937 1139 131 1264 1939
subst 1934 1935 1151 1936 1940
refl 1244
law 1942
subst 1933 1144 1151 1941 1943
+ 1 1829
= 1830 1945
= 1803 160
= 1802 560
= 1801 1
= 1801 1770
refl 331
law 1951
subst 1950 122 0 612 1952
subst 1949 1764 128 1769 1953
subst 1949 128 0 538 1954
refl 332
law 1956
subst 1948 331 0 1955 1957
subst 1820 128 0 538 1958
refl 1825
law 1960
subst 1947 332 0 1959 1961
refl 1826
law 1963
subst 1946 1825 51 1962 1964
subst 1831 1244 1832 1944 1965
subst 1831 1832 330 1931 1966
mp 1827 1828 1967
intro 1968
mp 1811 1824 1969
subst 1833 330 332 510 1928
mp 1800 1970 1971
intro 1972
mp 333 1973 510
intro 1974
dne 1975
intro 1976
mp 340 510 1977
+ 1643 122
+ 1979 51
s 1980
+ 1981 1
+ 123 1805
+ 1983 0
= 1982 1984
imp 1985 84
all 1986
imp 1987 84
+ 1656 122
+ 1989 51
s 1990
+ 1991 1
= 1992 5
imp 1993 84
all 1994
imp 1995 84
= 1980 1
imp 1997 84
imp 1996 1998
spec 120 342 510
spec 1999 344 2000
s 342
+ 2002 5
= 2003 344
spec 1986 5 510
+ 1981 17
= 2006 1
= 1 1984
= 1984 1
= 1984 560
= 1983 1
+ 0 1151
spec 3 1151 510
+ 0 328
+ 0 1805
= 2015 2
refl 2014
law 2017
subst 2016 328 1151 1921 2018
+ 1 1805
= 1983 2020
refl 343
law 2022
subst 2021 123 0 542 2023
subst 2011 2014 2012 2019 2024
subst 2011 2012 1151 2013 2025
refl 344
law 2027
subst 2010 343 1151 2026 2028
subst 2009 1851 1151 1853 2029
subst 2008 344 1151 2030 2028
= 2006 42
= 1981 1
= 1981 160
= 1980 534
= 1979 1
= 1979 678
refl 341
law 2038
subst 2037 311 0 1749 2039
subst 2036 673 128 677 2040
subst 2036 128 0 538 2041
refl 342
law 2043
subst 2035 341 0 2042 2044
subst 1997 129 51 533 2045
refl 2002
law 2047
subst 2034 342 51 2046 2048
subst 2033 1139 131 1264 2049
refl 2003
law 2051
subst 2032 2002 131 2050 2052
subst 2007 1935 1151 1936 2053
subst 2007 1151 344 2031 2054
mp 2004 2005 2055
intro 2056
mp 1988 2001 2057
mp 345 2058 510
intro 2059
dne 2060
intro 2061
mp 352 510 2062
= 357 355
+ 717 1643
+ 2065 0
s 2066
+ 2067 1
* 727 310
+ 2069 123
+ 2070 51
= 2068 2071
imp 2072 84
all 2073
imp 2074 84
+ 728 1656
+ 2076 0
s 2077
+ 2078 1
= 2079 5
imp 2080 84
all 2081
imp 2082 84
= 2066 1
imp 2084 84
imp 2083 2085
spec 120 357 510
spec 2086 355 2087
s 357
s 1139
s 2090
* 1139 5
+ 2091 2092
+ 2093 59
* 1139 1
+ 2094 2095
+ 2089 2096
= 2097 355
spec 2073 2096 510
* 1139 17
+ 2091 2100
+ 2101 69
+ 2102 2092
+ 2067 2103
= 2104 1
+ 5 5
+ 64 2106
+ 1 2107
+ 1 2108
+ 51 2109
+ 51 2110
+ 51 2111
+ 51 2112
+ 51 2113
= 1 2071
= 2071 1
+ 2113 51
* 5 17
+ 17 17
+ 2118 2119
+ 5 2120
+ 5 2121
+ 51 2122
+ 51 2123
+ 51 2124
+ 51 2125
+ 2126 51
= 2127 1
+ 2112 51
+ 51 2129
+ 2125 51
+ 51 2131
= 2132 754
= 2131 1
+ 2111 51
+ 51 2135
+ 2124 51
+ 51 2137
= 2138 754
= 2137 1
+ 2110 51
+ 51 2141
+ 2123 51
+ 51 2143
= 2144 754
= 2143 1
+ 2109 51
+ 51 2147
+ 2122 51
+ 51 2149
= 2150 754
= 2149 1
+ 51 2108
+ 1 2153
+ 5 754
= 2155 774
spec 34 1 510
spec 33 51 2157
spec 2156 2108 2158
+ 2108 51
+ 1 2160
+ 2121 51
+ 5 2162
= 2163 8
= 2162 1
+ 51 2107
+ 1 2166
spec 2156 2107 2158
+ 2107 51
+ 1 2169
+ 2120 51
+ 5 2171
= 2172 8
= 2171 1
+ 51 2106
+ 64 2175
+ 2118 754
+ 2118 1
+ 51 2178
= 2177 2179
* 17 91
+ 2181 8
+ 2181 1
+ 5 2183
= 2182 2184
all 2185
spec 34 64 510
spec 2186 51 2187
spec 2180 2106 2188
+ 2106 51
+ 64 2190
+ 2119 51
+ 2118 2192
= 2193 2178
= 2192 1
+ 5 761
+ 17 754
= 2197 1701
+ 91 8
+ 5 92
= 2199 2200
all 2201
spec 34 5 510
spec 2202 51 2203
spec 2198 5 2204
+ 5 765
+ 17 1691
= 2207 25
refl 2206
law 2209
subst 2208 765 761 1696 2210
+ 2119 1
+ 17 25
= 2212 2213
+ 91 5
+ 2215 1
= 2216 2199
all 2217
spec 23 5 510
spec 2218 5 2219
spec 2214 51 2220
subst 2195 2206 2196 2211 2221
subst 2195 2196 2175 2205 2222
refl 2191
law 2224
subst 2194 2190 2175 2223 2225
+ 2120 1
+ 2118 2212
= 2227 2228
+ 2181 5
+ 2230 1
= 2231 2182
all 2232
spec 23 64 510
spec 2233 2106 2234
spec 2229 51 2235
subst 2174 2191 2176 2226 2236
subst 2174 2176 2166 2189 2237
refl 2170
law 2239
subst 2173 2169 2166 2238 2240
+ 2121 1
+ 5 2227
= 2242 2243
spec 23 1 510
spec 22 2107 2245
spec 2244 51 2246
subst 2165 2170 2167 2241 2247
subst 2165 2167 2153 2168 2248
refl 2161
law 2250
subst 2164 2160 2153 2249 2251
+ 2122 1
+ 5 2242
= 2253 2254
spec 22 2108 2245
spec 2255 51 2256
subst 2152 2161 2154 2252 2257
subst 2152 2154 2110 2159 2258
refl 2148
law 2260
subst 2151 2147 2110 2259 2261
+ 2123 1
+ 51 2253
= 2263 2264
spec 776 2109 777
spec 2265 51 2266
subst 2146 2148 2111 2262 2267
refl 2142
law 2269
subst 2145 2141 2111 2268 2270
+ 2124 1
+ 51 2263
= 2272 2273
spec 776 2110 777
spec 2274 51 2275
subst 2140 2142 2112 2271 2276
refl 2136
law 2278
subst 2139 2135 2112 2277 2279
+ 2125 1
+ 51 2272
= 2281 2282
spec 776 2111 777
spec 2283 51 2284
subst 2134 2136 2113 2280 2285
refl 2130
law 2287
subst 2133 2129 2113 2286 2288
+ 2126 1
+ 51 2281
= 2290 2291
spec 776 2112 777
spec 2292 51 2293
subst 2128 2130 2114 2289 2294
= 2071 534
= 2070 1
+ 2113 0
add0 2113
law 2299
+ 2113 123
+ 2126 123
= 2302 2290
refl 2301
law 2304
subst 2303 123 0 542 2305
= 2070 546
= 2069 1
* 1151 755
* 1835 1151
= 2310 1
+ 51 2153
+ 755 2312
+ 51 2121
+ 51 2314
+ 1151 2315
= 2316 1
+ 754 2312
+ 51 2318
+ 761 2315
+ 51 2320
= 2321 754
= 2320 1
+ 1 2312
+ 51 2324
+ 5 2315
+ 51 2326
= 2327 754
= 2326 1
+ 51 2154
+ 5 2314
+ 51 2331
= 2332 754
refl 2330
law 2334
subst 2333 2154 2110 2159 2335
spec 2156 2153 2158
subst 2329 2330 2111 2336 2337
refl 2325
law 2339
subst 2328 2324 2111 2338 2340
spec 775 2312 778
subst 2323 2325 2112 2341 2342
refl 2319
law 2344
subst 2322 2318 2112 2343 2345
spec 1162 2312 1163
subst 2317 2319 2113 2346 2347
* 761 755
+ 1179 2349
* 1688 1151
+ 1180 2351
= 2352 1
+ 755 2349
+ 1151 2351
= 2355 1160
= 2351 1
+ 755 2107
+ 1151 2120
= 2359 1
+ 754 2107
+ 51 2361
+ 761 2120
+ 51 2363
= 2364 754
spec 775 2107 778
refl 2362
law 2367
subst 2365 2361 2153 2366 2368
spec 1162 2107 1163
subst 2360 2362 2312 2369 2370
* 5 755
+ 1179 2372
* 17 1151
+ 1180 2374
= 2375 1
+ 755 2372
+ 1151 2374
= 2378 1160
= 2374 1
+ 64 5
+ 5 2381
+ 17 2178
+ 2118 25
= 2383 2384
spec 2202 64 2203
spec 2385 5 2386
* 5 754
+ 1873 2388
* 17 761
+ 1875 2390
= 2391 1
+ 5 2388
+ 17 2390
= 2394 25
= 2390 1
+ 5 64
spec 1694 64 1695
+ 1873 59
+ 1875 69
= 2400 1
+ 5 59
+ 17 69
= 2403 25
* 1 17
= 70 2405
spec 66 5 510
spec 2406 1 2407
refl 2402
law 2409
subst 2404 59 64 2408 2410
+ 1 69
= 2400 2412
refl 2399
law 2414
subst 2413 1873 5 1881 2415
subst 2401 2402 2397 2411 2416
* 17 754
+ 1875 70
= 2418 2419
* 91 8
* 91 5
* 91 1
+ 2422 2423
= 2421 2424
all 2425
spec 74 5 510
spec 2426 51 2427
spec 2420 1 2428
subst 2396 2399 2397 2417 2429
subst 2396 2397 2381 2398 2430
refl 2393
law 2432
subst 2395 2388 2381 2431 2433
+ 1 2390
= 2391 2435
refl 2389
law 2437
subst 2436 1873 5 1881 2438
subst 2392 2393 2382 2434 2439
spec 2420 754 2428
subst 2380 2389 2382 2440 2441
subst 2380 2382 2107 2387 2442
refl 2377
law 2444
subst 2379 2372 2107 2443 2445
+ 1 2374
= 2375 2447
refl 2373
law 2449
subst 2448 1179 755 1227 2450
subst 2376 2377 2358 2446 2451
spec 1893 755 1899
subst 2357 2373 2358 2452 2453
subst 2357 2358 2312 2371 2454
refl 2354
law 2456
subst 2356 2349 2312 2455 2457
+ 1 2351
= 2352 2459
refl 2350
law 2461
subst 2460 1179 755 1227 2462
subst 2353 2354 2313 2458 2463
spec 1913 755 1914
subst 2311 2350 2313 2464 2465
subst 2311 2313 2113 2348 2466
* 1151 161
* 1835 310
= 2469 1911
refl 2468
law 2471
subst 2470 161 755 823 2472
* 1 310
= 2069 2474
refl 353
law 2476
subst 2475 310 1151 1745 2477
subst 2308 2468 2309 2473 2478
subst 2308 2309 2113 2467 2479
refl 354
law 2481
subst 2307 353 2113 2480 2482
subst 2297 2301 2298 2306 2483
subst 2297 2298 2113 2300 2484
refl 355
law 2486
subst 2296 354 2113 2485 2487
subst 2116 2117 2114 2295 2488
subst 2115 355 2114 2489 2487
+ 51 2096
+ 51 2103
= 2492 754
= 2103 1
+ 51 2166
+ 51 2495
+ 51 2496
+ 1 1
+ 2497 2498
+ 51 2120
+ 51 2500
+ 51 2501
+ 51 2502
+ 2503 2106
= 2504 1
+ 2496 2498
+ 51 2506
+ 2502 2106
+ 51 2508
= 2509 754
= 2508 1
+ 2495 2498
+ 51 2512
+ 2501 2106
+ 51 2514
= 2515 754
= 2514 1
+ 2166 2498
+ 51 2518
+ 2500 2106
+ 51 2520
= 2521 754
= 2520 1
+ 2107 2498
+ 51 2524
+ 2120 2106
+ 51 2526
= 2527 754
= 2526 1
+ 1 2106
+ 1 2530
+ 64 2531
+ 5 2119
+ 5 2533
+ 2118 2534
= 2535 1
+ 64 2530
+ 1 2537
+ 2118 2533
+ 5 2539
= 2540 8
+ 2118 8
+ 5 2178
= 2542 2543
spec 2186 1 2187
spec 2544 2106 2545
refl 2538
law 2547
subst 2541 2537 2108 2546 2548
spec 2544 2530 2545
subst 2536 2538 2109 2549 2550
+ 2106 2498
+ 64 2552
+ 2119 2106
+ 2118 2554
= 2555 2178
= 2554 1
+ 1 13
+ 5 2558
+ 5 17
+ 5 2560
+ 17 2561
= 2562 1
+ 5 13
+ 1 2564
+ 17 2560
+ 5 2566
= 2567 8
spec 2202 1 2203
spec 32 5 2569
refl 2565
law 2571
subst 2568 2564 2530 2570 2572
spec 32 13 2569
subst 2563 2565 2531 2573 2574
+ 5 2498
+ 5 2576
+ 17 2106
+ 17 2578
= 2579 25
= 2578 1
+ 1 8
+ 5 18
= 2583 8
spec 1694 1 1695
refl 2582
law 2586
subst 2584 8 13 2585 2587
spec 32 1 2569
subst 2581 2582 2558 2588 2589
refl 2577
law 2591
subst 2580 2576 2558 2590 2592
spec 2214 2498 2220
subst 2557 2577 2559 2593 2594
subst 2557 2559 2531 2575 2595
refl 2553
law 2597
subst 2556 2552 2531 2596 2598
spec 2229 2498 2235
subst 2529 2553 2532 2599 2600
subst 2529 2532 2109 2551 2601
refl 2525
law 2603
subst 2528 2524 2109 2602 2604
+ 2500 1
+ 51 2227
= 2606 2607
spec 776 2107 777
spec 2608 2498 2609
subst 2523 2525 2110 2605 2610
refl 2519
law 2612
subst 2522 2518 2110 2611 2613
+ 2501 1
+ 51 2606
= 2615 2616
spec 776 2166 777
spec 2617 2498 2618
subst 2517 2519 2111 2614 2619
refl 2513
law 2621
subst 2516 2512 2111 2620 2622
+ 2502 1
+ 51 2615
= 2624 2625
spec 776 2495 777
spec 2626 2498 2627
subst 2511 2513 2112 2623 2628
refl 2507
law 2630
subst 2510 2506 2112 2629 2631
+ 2503 1
+ 51 2624
= 2633 2634
spec 776 2496 777
spec 2635 2498 2636
subst 2505 2507 2113 2632 2637
+ 2497 2095
+ 2503 2092
= 2640 2633
= 2092 1
* 131 1
* 131 5
= 2644 1
+ 55 55
+ 1192 1192
= 2647 1
+ 1 55
+ 5 1192
= 2650 8
refl 2649
law 2652
subst 2651 55 1 1198 2653
= 2647 1202
refl 2646
law 2656
subst 2655 55 1 1198 2657
subst 2648 2649 2498 2654 2658
= 2643 2646
spec 1897 51 1898
spec 2660 1 2661
subst 2645 2646 2498 2659 2662
= 2092 64
refl 2095
law 2665
subst 2664 1139 131 1264 2666
subst 2642 2643 2498 2663 2667
refl 2639
law 2669
subst 2641 2095 2498 2668 2670
+ 1 2092
= 2103 2672
= 2102 1
+ 51 2175
+ 51 2675
+ 51 2676
+ 2677 64
+ 51 2119
+ 51 2679
+ 51 2680
+ 51 2681
+ 2682 2118
= 2683 1
+ 2676 64
+ 51 2685
+ 2681 2118
+ 51 2687
= 2688 754
= 2687 1
+ 2675 64
+ 51 2691
+ 2680 2118
+ 51 2693
= 2694 754
= 2693 1
+ 2175 64
+ 51 2697
+ 2679 2118
+ 51 2699
= 2700 754
= 2699 1
+ 2106 64
+ 51 2703
+ 2119 2118
+ 51 2705
= 2706 754
= 2705 1
+ 5 2397
+ 17 2118
+ 17 2710
= 2711 25
refl 2709
law 2713
subst 2712 2397 2381 2398 2714
spec 2214 64 2220
subst 2708 2709 2382 2715 2716
subst 2708 2382 2107 2387 2717
refl 2704
law 2719
subst 2707 2703 2107 2718 2720
+ 2679 1
+ 51 2212
= 2722 2723
spec 776 2106 777
spec 2724 64 2725
subst 2702 2704 2166 2721 2726
refl 2698
law 2728
subst 2701 2697 2166 2727 2729
+ 2680 1
+ 51 2722
= 2731 2732
spec 776 2175 777
spec 2733 64 2734
subst 2696 2698 2495 2730 2735
refl 2692
law 2737
subst 2695 2691 2495 2736 2738
+ 2681 1
+ 51 2731
= 2740 2741
spec 776 2675 777
spec 2742 64 2743
subst 2690 2692 2496 2739 2744
refl 2686
law 2746
subst 2689 2685 2496 2745 2747
+ 2682 1
+ 51 2740
= 2749 2750
spec 776 2676 777
spec 2751 64 2752
subst 2684 2686 2497 2748 2753
+ 2677 59
+ 2682 69
= 2756 2749
refl 2755
law 2758
subst 2757 59 64 2408 2759
= 2102 2412
= 2101 1
+ 51 131
+ 51 2763
+ 2764 2106
+ 2764 2119
= 2766 1
+ 2763 2106
+ 51 2768
+ 2763 2119
+ 51 2770
= 2771 754
= 2770 1
+ 131 2106
+ 51 2774
+ 131 2119
+ 51 2776
= 2777 754
spec 1248 2106 1249
refl 2775
law 2780
subst 2778 2774 2675 2779 2781
+ 2763 1
+ 51 1247
= 2783 2784
spec 776 131 777
spec 2785 2106 2786
subst 2773 2775 2676 2782 2787
refl 2769
law 2789
subst 2772 2768 2676 2788 2790
+ 2764 1
+ 51 2783
= 2792 2793
spec 776 2763 777
spec 2794 2106 2795
subst 2767 2769 2677 2791 2796
+ 2764 2092
+ 2764 2100
= 2799 2792
= 2100 1
* 131 17
= 2802 1
* 51 17
+ 2804 2804
= 2805 1
+ 17 2804
= 2807 25
spec 56 5 510
refl 2650
law 2810
subst 2808 1192 5 2809 2811
+ 1 2804
= 2805 2813
refl 2647
law 2815
subst 2814 1192 5 2809 2816
subst 2806 2650 2106 2812 2817
spec 2660 5 2661
subst 2803 2647 2106 2818 2819
= 2100 2405
refl 2092
law 2822
subst 2821 1139 131 1264 2823
subst 2801 2644 2106 2820 2824
refl 2798
law 2826
subst 2800 2092 2106 2825 2827
+ 1 2100
= 2101 2829
= 2091 1
+ 2763 51
= 2832 1
+ 131 51
+ 51 2834
= 2835 754
spec 1248 51 1249
refl 2835
law 2838
subst 2836 2834 2763 2837 2839
spec 2785 51 2786
subst 2833 2835 2764 2840 2841
s 2763
= 1 2832
+ 2763 0
s 2845
= 2846 160
add0 2763
law 2848
refl 2846
law 2850
subst 2847 2845 2763 2849 2851
addS 2763 0
law 2853
subst 2833 2846 2843 2852 2854
refl 2832
law 2856
subst 2844 2832 2843 2855 2857
= 2091 160
= 2090 1
s 131
= 1 2834
= 2834 1
+ 131 0
s 2864
= 2865 160
add0 131
law 2867
refl 2865
law 2869
subst 2866 2864 131 2868 2870
addS 131 0
law 2872
subst 2863 2865 2861 2871 2873
refl 2834
law 2875
subst 2862 2834 2861 2874 2876
= 2090 160
refl 2090
law 2879
subst 2878 1139 131 1264 2880
subst 2860 2861 2834 2877 2881
subst 2860 2834 2763 2837 2882
refl 2091
law 2884
subst 2859 2090 2763 2883 2885
subst 2831 2843 2832 2858 2886
subst 2831 2832 2764 2842 2887
refl 2093
law 2889
subst 2830 2091 2764 2888 2890
subst 2762 2798 2765 2828 2891
subst 2762 2765 2677 2797 2892
refl 2094
law 2894
subst 2761 2093 2677 2893 2895
subst 2674 2755 2678 2760 2896
subst 2674 2678 2497 2754 2897
refl 2096
law 2899
subst 2673 2094 2497 2898 2900
subst 2494 2639 2499 2671 2901
subst 2494 2499 2113 2638 2902
refl 2491
law 2904
subst 2493 2096 2113 2903 2905
+ 1 2103
= 2104 2907
= 2067 160
= 2066 560
= 2065 1
= 2065 1770
refl 356
law 2913
subst 2912 162 0 827 2914
subst 2911 1764 128 1769 2915
subst 2911 128 0 538 2916
refl 357
law 2918
subst 2910 356 0 2917 2919
subst 2084 128 0 538 2920
refl 2089
law 2922
subst 2909 357 0 2921 2923
refl 2097
law 2925
subst 2908 2089 51 2924 2926
subst 2105 2491 2114 2906 2927
subst 2105 2114 355 2490 2928
mp 2098 2099 2929
intro 2930
mp 2075 2088 2931
subst 2115 355 357 510 2487
mp 2064 2932 2933
intro 2934
mp 358 2935 510
intro 2936
dne 2937
intro 2938
mp 365 510 2939
+ 1643 717
+ 2941 51
s 2942
+ 2943 1
+ 123 2069
+ 2945 0
= 2944 2946
imp 2947 84
all 2948
imp 2949 84
+ 1656 728
+ 2951 51
s 2952
+ 2953 1
= 2954 5
imp 2955 84
all 2956
imp 2957 84
= 2942 1
imp 2959 84
imp 2958 2960
spec 120 367 510
spec 2961 369 2962
s 367
+ 1139 2092
+ 2965 59
+ 2966 2095
+ 2964 2967
= 2968 369
spec 2948 2967 510
+ 1139 2100
+ 2971 69
+ 2972 2092
+ 2943 2973
= 2974 1
= 1 2946
= 2946 1
= 2946 560
= 2945 1
+ 0 2113
spec 3 2113 510
+ 0 353
+ 0 2069
= 2983 2
refl 2982
law 2985
subst 2984 353 2113 2480 2986
+ 1 2069
= 2945 2988
refl 368
law 2990
subst 2989 123 0 542 2991
subst 2979 2982 2980 2987 2992
subst 2979 2980 2113 2981 2993
refl 369
law 2995
subst 2978 368 2113 2994 2996
subst 2977 2298 2113 2300 2997
subst 2976 369 2113 2998 2996
+ 131 2111
spec 1248 2111 1249
+ 131 2967
+ 131 2973
= 3003 1247
= 2973 1
+ 2495 2095
+ 2501 2092
= 3007 2615
refl 3006
law 3009
subst 3008 2095 2498 2668 3010
= 2973 2672
= 2972 1
+ 2675 59
+ 2680 69
= 3015 2731
refl 3014
law 3017
subst 3016 59 64 2408 3018
= 2972 2412
= 2971 1
+ 131 2092
+ 131 2100
= 3023 1247
refl 3022
law 3025
subst 3024 2092 2106 2825 3026
= 2971 2829
refl 2965
law 3029
subst 3028 1139 131 1264 3030
subst 3021 3022 2774 3027 3031
subst 3021 2774 2675 2779 3032
refl 2966
law 3034
subst 3020 2965 2675 3033 3035
subst 3013 3014 2691 3019 3036
subst 3013 2691 2495 2736 3037
refl 2967
law 3039
subst 3012 2966 2495 3038 3040
subst 3005 3006 2512 3011 3041
subst 3005 2512 2111 2620 3042
refl 3002
law 3044
subst 3004 2967 2111 3043 3045
+ 1 2973
= 2974 3047
= 2943 1
= 2943 160
= 2942 534
= 2941 1
= 2941 903
refl 366
law 3054
subst 3053 311 0 1749 3055
subst 3052 897 128 902 3056
subst 3052 128 0 538 3057
refl 367
law 3059
subst 3051 366 0 3058 3060
subst 2959 129 51 533 3061
refl 2964
law 3063
subst 3050 367 51 3062 3064
subst 3049 1139 131 1264 3065
refl 2968
law 3067
subst 3048 2964 131 3066 3068
subst 2975 3002 3000 3046 3069
subst 2975 3000 2113 3001 3070
subst 2975 2113 369 2999 3071
mp 2969 2970 3072
intro 3073
mp 2950 2963 3074
mp 370 3075 510
intro 3076
dne 3077
intro 3078
mp 377 510 3079
= 379 378
+ 1648 0
s 3082
+ 3083 1
+ 1644 51
= 3084 3085
imp 3086 84
all 3087
imp 3088 84
+ 1656 123
+ 3090 0
s 3091
+ 3092 1
= 3093 5
imp 3094 84
all 3095
imp 3096 84
= 3082 1
imp 3098 84
imp 3097 3099
spec 120 379 510
spec 3100 378 3101
s 379
+ 3103 0
= 3104 378
spec 3087 0 510
+ 3083 0
= 3107 1
= 1 3085
= 3085 1
= 3085 534
refl 378
law 3112
subst 3111 314 0 1776 3113
subst 3110 129 51 533 3114
subst 3109 378 51 3115 3113
= 3107 560
= 3083 160
= 3082 560
refl 379
law 3120
subst 3119 312 0 1754 3121
subst 3098 128 0 538 3122
refl 3103
law 3124
subst 3118 379 0 3123 3125
refl 3104
law 3127
subst 3117 3103 51 3126 3128
subst 3108 138 51 559 3129
subst 3108 51 378 3116 3130
mp 3105 3106 3131
intro 3132
mp 3089 3102 3133
subst 3109 378 379 510 3113
mp 3081 3134 3135
intro 3136
mp 380 3137 510
intro 3138
dne 3139
intro 3140
mp 389 510 3141
+ 1801 51
s 3143
+ 3144 1
+ 1806 0
= 3145 3146
imp 3147 84
all 3148
imp 3149 84
+ 1812 51
s 3151
+ 3152 1
= 3153 5
imp 3154 84
all 3155
imp 3156 84
= 3143 1
imp 3158 84
imp 3157 3159
spec 120 390 510
spec 3160 391 3161
s 390
+ 3163 5
= 3164 391
spec 3148 5 510
+ 3144 17
= 3167 1
= 1 3146
= 3146 1
= 3146 560
refl 391
law 3172
subst 3171 329 1151 1926 3173
subst 3170 1851 1151 1853 3174
subst 3169 391 1151 3175 3173
= 3167 42
= 3144 1
= 3144 160
= 3143 534
refl 390
law 3181
subst 3180 331 0 1955 3182
subst 3158 129 51 533 3183
refl 3163
law 3185
subst 3179 390 51 3184 3186
subst 3178 1139 131 1264 3187
refl 3164
law 3189
subst 3177 3163 131 3188 3190
subst 3168 1935 1151 1936 3191
subst 3168 1151 391 3176 3192
mp 3165 3166 3193
intro 3194
mp 3150 3162 3195
mp 392 3196 510
intro 3197
dne 3198
intro 3199
mp 399 510 3200
= 401 400
+ 1979 0
s 3203
+ 3204 1
+ 1983 51
= 3205 3206
imp 3207 84
all 3208
imp 3209 84
+ 1989 0
s 3211
+ 3212 1
= 3213 5
imp 3214 84
all 3215
imp 3216 84
= 3203 1
imp 3218 84
imp 3217 3219
spec 120 401 510
spec 3220 400 3221
s 401
+ 3223 1144
= 3224 400
spec 3208 1144 510
+ 3204 1829
= 3227 1
= 1 3206
= 3206 1
= 3206 534
refl 400
law 3232
subst 3231 343 1151 2026 3233
subst 3230 1152 1832 1848 3234
subst 3229 400 1832 3235 3233
= 3227 1945
= 3204 160
= 3203 560
refl 401
law 3240
subst 3239 341 0 2042 3241
subst 3218 128 0 538 3242
refl 3223
law 3244
subst 3238 401 0 3243 3245
refl 3224
law 3247
subst 3237 3223 51 3246 3248
subst 3228 1244 1832 1944 3249
subst 3228 1832 400 3236 3250
mp 3225 3226 3251
intro 3252
mp 3210 3222 3253
subst 3229 400 401 510 3233
mp 3202 3254 3255
intro 3256
mp 402 3257 510
intro 3258
dne 3259
intro 3260
mp 409 510 3261
+ 2065 51
s 3263
+ 3264 1
+ 2070 0
= 3265 3266
imp 3267 84
all 3268
imp 3269 84
+ 2076 51
s 3271
+ 3272 1
= 3273 5
imp 3274 84
all 3275
imp 3276 84
= 3263 1
imp 3278 84
imp 3277 3279
spec 120 410 510
spec 3280 411 3281
s 410
+ 3283 2967
= 3284 411
spec 3268 2967 510
+ 3264 2973
= 3287 1
= 1 3266
= 3266 1
= 3266 560
refl 411
law 3292
subst 3291 354 2113 2485 3293
subst 3290 2298 2113 2300 3294
subst 3289 411 2113 3295 3293
= 3287 3047
= 3264 1
= 3264 160
= 3263 534
refl 410
law 3301
subst 3300 356 0 2917 3302
subst 3278 129 51 533 3303
refl 3283
law 3305
subst 3299 410 51 3304 3306
subst 3298 1139 131 1264 3307
refl 3284
law 3309
subst 3297 3283 131 3308 3310
subst 3288 3002 3000 3046 3311
subst 3288 3000 2113 3001 3312
subst 3288 2113 411 3296 3313
mp 3285 3286 3314
intro 3315
mp 3270 3282 3316
mp 412 3317 510
intro 3318
dne 3319
intro 3320
mp 419 510 3321
= 421 420
+ 2941 0
s 3324
+ 3325 1
+ 2945 51
= 3326 3327
imp 3328 84
all 3329
imp 3330 84
+ 2951 0
s 3332
+ 3333 1
= 3334 5
imp 3335 84
all 3336
imp 3337 84
= 3324 1
imp 3339 84
imp 3338 3340
spec 120 421 510
spec 3341 420 3342
s 421
+ 3344 2096
= 3345 420
spec 3329 2096 510
+ 3325 2103
= 3348 1
= 1 3327
= 3327 1
= 3327 534
refl 420
law 3353
subst 3352 368 2113 2994 3354
subst 3351 2117 2114 2295 3355
subst 3350 420 2114 3356 3354
= 3348 2907
= 3325 160
= 3324 560
refl 421
law 3361
subst 3360 366 0 3058 3362
subst 3339 128 0 538 3363
refl 3344
law 3365
subst 3359 421 0 3364 3366
refl 3345
law 3368
subst 3358 3344 51 3367 3369
subst 3349 2491 2114 2906 3370
subst 3349 2114 420 3357 3371
mp 3346 3347 3372
intro 3373
mp 3331 3343 3374
subst 3350 420 421 510 3354
mp 3323 3375 3376
intro 3377
mp 422 3378 510
intro 3379
dne 3380
intro 3381
mp 429 3322 3382
intro 3383
mp 432 3262 3384
intro 3385
mp 435 3201 3386
intro 3387
mp 438 3142 3388
intro 3389
mp 441 3080 3390
intro 3391
mp 444 2940 3392
intro 3393
mp 447 2063 3394
intro 3395
mp 450 1978 3396
intro 3397
mp 453 1799 3398
intro 3399
mp 456 1641 3400
intro 3401
mp 459 1580 3402
intro 3403
mp 462 1521 3404
intro 3405
mp 465 1450 3406
intro 3407
mp 468 1444 3408
intro 3409
mp 471 1390 3410
intro 3411
mp 474 1305 3412
intro 3413
mp 477 1112 3414
intro 3415
mp 480 1087 3416
intro 3417
mp 483 1016 3418
intro 3419
mp 486 940 3420
intro 3421
mp 489 863 3422
intro 3423
mp 492 715 3424
intro 3425
mp 495 648 3426
intro 3427
mp 498 586 3428
intro 3429
gen 3430
gen 3431
intro 3432
= 113 17
imp 3434 84
all 3435
imp 3436 84
spec 110 5 510
= 8 17
imp 3439 84
all 3440
imp 3441 84
+ 1654 1
= 3443 17
imp 3444 84
all 3445
imp 3446 84
= 3443 5
imp 3448 84
all 3449
imp 3450 84
imp 87 3451
imp 3447 3452
v n4
s 3454
+ 3455 1
= 3456 17
imp 3457 84
all 3458
imp 3459 84
= 3456 5
imp 3461 84
all 3462
imp 3463 84
imp 87 3464
imp 3460 3465
all 3466
spec 104 6 510
spec 3467 1 3468
spec 3453 5 3469
mp 117 3470 510
= 1 5
spec 89 1 510
spec 88 5 3473
= 1 17
refl 5
law 3476
subst 3475 5 1 510 3477
mp 3472 3474 3478
mp 3442 3471 3479
mp 3437 3438 3480
intro 3481
intro 3482
gen 3483
gen 3484
mp 121 3433 3485
intro 3486
= 160 0
nz 1
law 3489
+ 5 160
= 3491 804
+ 1 6
= 3493 560
= 6 0
imp 3494 3495
+ 1 112
= 3497 13
= 112 5
imp 3498 3499
all 3500
spec 46 160 510
spec 3501 0 3502
spec 3496 5 3503
+ 17 6
= 3505 1
+ 112 5
= 3507 1
= 1 1726
refl 804
law 3510
subst 3509 804 5 1730 3511
subst 3508 5 804 3512 510
+ 51 13
= 1 3507
+ 1688 5
= 3516 1
+ 51 18
= 3518 754
refl 774
law 3520
subst 3519 8 13 2585 3521
spec 1702 1 1703
subst 3517 774 3514 3522 3523
= 3507 13
refl 7
law 3526
subst 3525 6 761 1740 3527
subst 3508 773 3514 3524 3528
subst 3515 7 3514 3529 3527
+ 17 761
= 3531 1
spec 2198 1 2204
subst 3532 774 3514 3522 3533
= 3505 25
refl 3491
law 3536
subst 3535 160 754 818 3537
subst 3506 2155 3514 3534 3538
subst 3506 3514 7 3530 3539
subst 3506 7 804 3513 3540
mp 3492 3504 3541
mp 3488 3490 3542
mp 84 510 3543
intro 3544
gen 3545
mp 108 510 3546
intro 3547
dne 3548
intro 3549
gen 3550
mp 111 3487 3551
intro 3552
+ 3454 1
= 3554 17
imp 3555 84
all 3556
imp 3557 84
v n5
+ 3559 1
= 3560 91
imp 3561 84
all 3562
imp 3563 84
+ 3454 8
= 3565 17
spec 3562 8 510
+ 3559 18
= 3568 1
= 1 91
+ 3454 5
= 1 3571
refl 92
law 3573
subst 3572 92 17 510 3574
refl 17
law 3576
subst 3570 17 92 3575 3577
= 3568 13
= 1 3454
+ 3559 17
= 1 3581
refl 3571
law 3583
subst 3582 3571 91 510 3584
refl 91
law 3586
subst 3580 91 3571 3585 3587
+ 5 3454
+ 1 3589
+ 3571 1
+ 3581 5
= 1 3592
= 3592 1
+ 3589 1
+ 17 3559
+ 3596 5
= 3597 1
+ 1 3454
+ 5 3599
spec 32 3454 2569
+ 5 3554
+ 3559 5
+ 17 3603
= 3604 25
+ 1 3559
= 3560 3606
spec 15 3454 510
spec 3607 1 3608
refl 3602
law 3610
subst 3605 3554 3599 3609 3611
+ 3596 1
+ 17 3560
= 3613 3614
spec 2218 3454 2219
spec 3615 1 3616
subst 3598 3602 3600 3612 3617
subst 3598 3600 3590 3601 3618
= 3592 13
spec 3607 5 3608
refl 3591
law 3622
subst 3620 3571 3589 3621 3623
subst 3594 3595 3590 3619 3624
subst 3593 3591 3590 3625 3623
+ 3454 13
+ 3559 2560
= 3628 1
+ 1 3571
+ 5 3581
= 3631 8
refl 3630
law 3633
subst 3632 3571 3589 3621 3634
+ 3559 8
+ 5 3560
= 3636 3637
v n6
+ 3639 8
+ 3639 1
+ 5 3641
= 3640 3642
all 3643
spec 34 3454 510
spec 3644 1 3645
spec 3638 5 3646
subst 3629 3630 3590 3635 3647
= 3568 3560
refl 3565
law 3650
subst 3649 8 13 2585 3651
subst 3569 3627 3590 3648 3652
subst 3569 3590 3591 3626 3653
subst 3579 3571 91 3588 3654
subst 3569 92 17 3578 3655
mp 3566 3567 3656
intro 3657
mp 3564 510 3658
intro 3659
gen 3660
mp 95 510 3661
intro 3662
dne 3663
mp 3558 510 3664
intro 3665
gen 3666
mp 95 510 3667
intro 3668
dne 3669
intro 3670
intro 3671
gen 3672
gen 3673
gen 3674
mp 105 3553 3675
intro 3676
= 804 1
spec 85 0 510
= 1726 1
subst 3680 5 1 510 1730
mp 3678 3679 3681
intro 3682
intro 3683
gen 3684
gen 3685
mp 90 3677 3686
intro 3687
+ 91 17
* 3689 5
= 3690 1
* 1 18
* 5 3689
= 3693 1
+ 2405 64
* 5 91
+ 3696 2118
= 3697 1
+ 70 64
+ 2422 2118
+ 2422 1
= 3700 3701
spec 66 1 510
spec 65 5 3703
refl 3699
law 3705
subst 3702 64 59 3704 3706
+ 1 2118
= 3697 3708
spec 65 17 3703
refl 3695
law 3711
subst 3709 2405 70 3710 3712
subst 3698 3699 77 3707 3713
* 5 92
+ 3696 59
= 3715 3716
spec 74 1 510
spec 73 17 3718
spec 3717 5 3719
subst 3694 3695 77 3714 3720
* 3689 1
* 1 3689
= 3722 3723
spec 66 18 510
spec 3724 1 3725
subst 3691 3692 77 3721 3726
gen 3727
gen 3728
gen 3729
mp 81 3688 3730
intro 3731
* 17 3491
* 17 160
+ 69 3734
= 3733 3735
imp 72 3736
all 3737
* 5 560
* 5 0
+ 59 3740
= 3739 3741
ind 72
* 17 804
= 3744 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 3748 3749
* 17 0
= 1 3751
mul0 5
law 3753
refl 3740
law 3755
subst 3752 3740 0 3754 3756
refl 3747
law 3758
subst 3750 0 3740 3757 3759
= 1 3748
add0 59
law 3762
subst 3761 3747 59 3763 3759
subst 3746 3747 3741 3760 3764
= 3744 70
refl 3739
law 3767
subst 3766 560 1 808 3768
subst 3745 59 3741 3765 3769
mp 3742 3743 3770
* 91 3505
= 3772 1
* 17 9
s 18
* 91 3775
= 3776 1
+ 68 17
* 91 18
+ 3779 91
= 3780 1
+ 71 17
* 91 17
+ 3783 2422
+ 3784 91
= 3785 1
+ 70 17
+ 69 3787
+ 2422 91
+ 3783 3789
+ 3783 1
= 3790 3791
* 91 6
= 1 3793
mulS 17 1
law 3795
refl 3734
law 3797
subst 3794 3734 3787 3796 3798
refl 3788
law 3800
subst 3792 3787 3734 3799 3801
+ 3784 1
+ 3783 3701
= 3803 3804
* 3454 91
+ 3806 5
+ 3807 1
+ 3806 8
= 3808 3809
all 3810
spec 23 69 510
spec 3811 70 3812
spec 3805 17 3813
subst 3786 3788 3735 3802 3814
+ 1 91
= 3780 3816
refl 3778
law 3818
subst 3817 68 71 510 3819
subst 3781 3782 3735 3815 3820
mulS 17 8
law 3822
subst 3777 3778 3735 3821 3823
= 3772 2423
addS 5 1
law 3826
refl 3733
law 3828
subst 3825 3491 9 3827 3829
subst 3773 3774 3735 3824 3830
intro 3831
gen 3832
mp 3738 3771 3833
gen 3834
gen 3835
mp 75 3732 3836
intro 3837
* 5 160
* 160 5
= 3839 3840
imp 65 3841
all 3842
= 1685 48
ind 65
= 3740 1
* 0 5
= 1 3847
spec 49 1 510
refl 48
law 3850
subst 3848 48 0 3849 3851
mul0 1
law 3853
subst 3846 0 48 3852 3854
mp 3844 3845 3855
* 17 6
= 3857 1
+ 59 5
+ 69 17
= 3860 1
* 6 17
= 1 3862
spec 62 1 510
spec 61 5 3864
refl 3840
law 3866
subst 3863 3840 2381 3865 3867
= 3860 42
refl 3859
law 3870
subst 3869 59 64 510 3871
subst 3861 2381 3840 3868 3872
mulS 5 1
law 3874
subst 3858 3859 3840 3873 3875
intro 3876
gen 3877
mp 3843 3856 3878
gen 3879
mp 67 3838 3880
intro 3881
* 6 160
+ 3839 160
= 3883 3884
imp 61 3885
all 3886
* 160 0
+ 1685 0
= 3888 3889
ind 61
* 6 0
= 3892 1
= 0 1
+ 3740 0
= 1 3895
add0 1685
law 3897
refl 3889
law 3899
subst 3896 3889 1685 3898 3900
= 1 3740
refl 1685
law 3903
subst 3902 1685 0 3854 3904
subst 3894 1685 3889 3901 3905
mul0 160
law 3907
subst 3893 0 3889 3906 3908
mp 3890 3891 3909
* 112 6
= 3911 1
+ 58 6
* 112 5
+ 3914 112
= 3915 1
+ 60 6
+ 69 5
+ 3918 112
= 3919 1
+ 60 5
s 3921
+ 3918 17
s 3923
= 3924 1
+ 3859 1
s 3926
+ 3860 5
s 3928
= 3929 1
+ 3859 160
+ 3860 6
= 3932 3493
= 1 3857
refl 3839
law 3935
subst 3934 3839 3859 3875 3936
refl 3931
law 3938
subst 3933 3859 3839 3937 3939
= 1 3932
addS 3859 1
law 3942
subst 3941 3931 3927 3943 3939
subst 3930 3931 3884 3940 3944
= 3924 160
+ 3918 1
+ 3749 5
= 3947 3948
+ 3783 5
+ 3950 1
+ 3791 5
= 3951 3952
all 3953
spec 29 59 510
spec 3954 1 3955
spec 3949 5 3956
refl 3922
law 3958
subst 3946 3921 3926 3957 3959
subst 3925 3927 3884 3945 3960
addS 60 5
law 3962
subst 3920 3922 3884 3961 3963
= 3915 3497
refl 3913
law 3966
subst 3965 58 60 510 3967
subst 3916 3917 3884 3964 3968
mulS 6 1
law 3970
subst 3912 3913 3884 3969 3971
intro 3972
gen 3973
mp 3887 3910 3974
gen 3975
mp 63 3882 3976
intro 3977
* 51 160
= 3979 160
imp 56 3980
all 3981
= 195 0
ind 56
mp 3983 3984 967
* 51 6
= 3986 1
+ 55 51
+ 1192 51
= 3989 1
+ 55 0
s 3991
+ 1192 0
s 3993
= 3994 1
s 55
s 1192
= 3997 160
refl 3996
law 3999
subst 3998 55 1 510 4000
= 3994 160
add0 55
law 4003
refl 3992
law 4005
subst 4002 3991 55 4004 4006
subst 3995 3996 160 4001 4007
addS 55 0
law 4009
subst 3990 3992 160 4008 4010
mulS 51 1
law 4012
subst 3987 3988 160 4011 4013
intro 4014
gen 4015
mp 3982 3985 4016
mp 57 3978 4017
intro 4018
= 1873 1
+ 1685 1
+ 3740 5
= 4022 1
spec 3 1 510
= 4022 13
refl 4021
law 4026
subst 4025 1685 0 3854 4027
subst 4023 2 1 4024 4028
mulS 1 0
law 4030
subst 4020 4021 1 4029 4031
gen 4032
mp 54 4019 4033
intro 4034
* 0 160
= 4036 0
imp 49 4037
all 4038
= 123 0
ind 49
mp 4040 4041 542
* 0 6
= 4043 1
+ 48 0
+ 3847 0
= 4046 1
add0 48
law 4048
subst 4047 48 0 510 4049
mulS 0 1
law 4051
subst 4044 4045 0 4050 4052
intro 4053
gen 4054
mp 4039 4042 4055
mp 50 4035 4056
intro 4057
= 92 25
= 91 17
imp 4059 4060
= 3554 8
= 3454 5
imp 4062 4063
all 4064
spec 40 17 510
spec 4065 5 4066
spec 4061 1 4067
= 2215 1
+ 5 91
= 4070 1
spec 14 5 768
subst 4071 13 8 4072 510
= 92 3816
spec 15 17 510
spec 4074 1 4075
subst 4069 42 8 4073 4076
mp 36 4068 4077
intro 4078
gen 4079
gen 4080
gen 4081
mp 47 4058 4082
intro 4083
+ 17 160
= 4085 3491
imp 4086 37
imp 38 4087
all 4088
= 804 560
imp 4090 82
ind 38
= 17 1
subst 3680 560 1 808 510
subst 4093 804 1 4094 3512
intro 4095
mp 4091 4092 4096
s 25
= 4098 9
inj 25 8
law 4100
s 2215
= 4102 1
+ 91 6
= 4104 1
subst 4105 3491 9 3827 510
= 1 4104
addS 17 1
law 4108
refl 4085
law 4110
subst 4107 4085 4098 4109 4111
subst 4103 4085 9 4106 4112
mp 4099 4101 4113
mp 36 510 4114
intro 4115
intro 4116
gen 4117
mp 4089 4097 4118
gen 4119
gen 4120
mp 41 4084 4121
intro 4122
+ 91 18
= 4124 1
+ 3689 5
= 4126 1
+ 2560 1
+ 17 91
+ 4129 1
+ 17 92
= 4130 4131
spec 2218 17 2219
spec 4132 1 4133
= 4126 13
spec 4074 5 4075
refl 19
law 4137
subst 4135 18 2560 4136 4138
subst 4127 4128 31 4134 4139
= 1 4126
+ 3689 1
+ 91 25
= 4142 4143
= 3591 3565
all 4145
spec 23 17 510
spec 4146 5 4147
spec 4144 1 4148
subst 4141 19 20 4149 4138
subst 4125 19 31 4140 4150
gen 4151
gen 4152
gen 4153
mp 35 4123 4154
intro 4155
+ 17 13
+ 2215 17
= 1 4158
spec 4146 1 4147
spec 2217 5 4160
refl 26
law 4162
subst 4159 26 4157 4161 4163
= 4124 92
refl 20
law 4166
subst 4165 8 13 2585 4167
subst 4125 4157 26 4164 4168
subst 4127 20 26 4169 4149
gen 4170
gen 4171
gen 4172
mp 30 4156 4173
intro 4174
+ 18 160
+ 17 3491
= 4176 4177
imp 21 4178
all 4179
+ 8 0
+ 5 560
= 4181 4182
ind 21
+ 18 0
= 4185 1
= 18 25
= 1 804
refl 560
law 4189
subst 4188 560 1 808 4190
refl 8
law 4192
subst 4187 1 560 4191 4193
add0 8
law 4195
subst 4186 8 4182 4194 4196
mp 4183 4184 4197
+ 3689 6
= 4199 1
s 19
s 4126
= 4202 1
s 20
s 4124
= 4205 1
+ 17 9
+ 91 3775
= 4208 92
= 1 3505
subst 4210 3491 9 3827 3537
refl 4207
law 4212
subst 4209 9 3491 4211 4213
= 1 4208
addS 17 8
law 4216
subst 4215 4207 4204 4217 4213
subst 4206 4207 4177 4214 4218
= 4202 160
refl 4201
law 4221
subst 4220 19 20 510 4222
subst 4203 4204 4177 4219 4223
addS 18 1
law 4225
subst 4200 4201 4177 4224 4226
intro 4227
gen 4228
mp 4180 4198 4229
gen 4230
gen 4231
mp 24 4175 4232
intro 4233
+ 160 5
= 3491 4235
imp 14 4236
all 4237
= 560 2
ind 14
+ 0 5
= 1 4241
refl 2
law 4243
subst 4242 2 1 4024 4244
subst 3678 1 2 4245 808
mp 4239 4240 4246
= 3775 1
s 13
+ 6 17
= 1 4250
spec 11 1 510
spec 10 5 4252
refl 4235
law 4254
subst 4251 4235 4249 4253 4255
= 3775 160
refl 9
law 4258
subst 4257 8 13 510 4259
subst 4248 4249 4235 4256 4260
subst 3506 9 4235 4261 3827
intro 4262
gen 4263
mp 4238 4247 4264
gen 4265
mp 16 4234 4266
intro 4267
+ 6 160
s 3491
= 4269 4270
imp 10 4271
all 4272
+ 160 0
= 4274 803
ind 10
+ 6 0
= 4277 1
= 6 160
refl 160
law 4280
subst 4279 1 560 4191 4281
add0 160
law 4283
subst 4278 160 803 4282 4284
mp 4275 4276 4285
+ 112 6
= 4287 1
s 7
s 3507
= 4290 1
s 9
s 3775
= 4293 160
refl 4292
law 4295
subst 4294 9 3491 4211 4296
= 4290 160
refl 4289
law 4299
subst 4298 7 9 510 4300
subst 4291 4292 4270 4297 4301
addS 6 1
law 4303
subst 4288 4289 4270 4302 4304
intro 4305
gen 4306
mp 4273 4286 4307
gen 4308
mp 12 4268 4309
intro 4310
+ 0 160
= 4312 160
imp 3 4313
all 4314
= 128 0
ind 3
mp 4316 4317 538
+ 0 6
= 4319 1
s 2
s 4241
= 4322 160
refl 4321
law 4324
subst 4323 2 1 510 4325
addS 0 1
law 4327
subst 4320 4321 160 4326 4328
intro 4329
gen 4330
mp 4315 4318 4331
mp 4 4311 4332"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((0 * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + (0 * 0)) + 0)) → ((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + (0 * 0)) + 0)) → ((((((0 + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + (0 * (Nat.succ 0))) + 0)) → ((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False))) → ((((((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → ((((((0 + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → ((((((0 + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * 0)) + 0)) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0)) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0)) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0)) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0)) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False) → (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False))) → ((((((((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * 0)) + 0)) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0)) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False))) → ((((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0)) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → (((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0)) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False) → (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False))) → ((((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0)) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0)) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0)) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False)) → False))) → ((((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → ((((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0))) → False)) → False))) → ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False) → ((((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) → (((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0))) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((0 * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + (0 * 0)) + 0)) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + (0 * 0)) + 0)) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + (0 * (Nat.succ 0))) + 0)) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))))) ∧ ((((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → (((((0 + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))) → False) → (((0 + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))))) ∧ (((((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * 0)) + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = (0 + (Nat.succ 0)))))) ∧ (((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))))) ∧ (((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))))) ∧ (((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))))) ∧ (((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))) → False) → ((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))))) ∧ ((((((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * 0)) + 0)) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0)) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))))) ∧ ((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0)) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → (((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))))) ∧ (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = (0 + (Nat.succ 0)))))) ∧ (((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))))) ∧ (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0)) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))))) ∧ (((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0)) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))))) ∧ (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0)) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))) → False) → ((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))))) ∧ ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0)) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0)) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))))) ∧ ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0)) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))))) ∧ ((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ (((Nat.succ (Nat.succ n1)) + (Nat.succ 0)) = (0 + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ 0)))))) ∧ (((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0)) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) ∧ ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n1)) + 0))) → False) → (((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((0 + 0) = ((Nat.succ (Nat.succ n1)) + (Nat.succ 0)))))))))))))))))))))))))))))))) :=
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
