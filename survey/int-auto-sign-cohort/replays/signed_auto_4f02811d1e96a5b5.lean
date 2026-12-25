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
v n0
+ 3 4
= 5 3
bot
imp 6 7
all 8
imp 9 7
+ 0 0
+ 11 4
= 12 11
imp 13 7
all 14
imp 15 7
imp 16 7
imp 16 17
imp 18 7
imp 19 7
imp 20 19
imp 10 21
imp 21 10
imp 23 7
imp 22 24
imp 25 7
s 0
* 0 27
+ 28 1
+ 29 0
+ 30 4
= 31 30
imp 32 7
all 33
imp 34 7
+ 27 0
+ 36 4
= 37 11
imp 38 7
all 39
imp 40 7
imp 41 7
imp 16 42
imp 43 7
imp 44 7
+ 0 27
= 12 46
imp 47 7
all 48
imp 49 7
imp 50 7
imp 16 51
imp 52 7
imp 45 53
imp 35 54
imp 54 35
imp 56 7
imp 55 57
imp 58 7
+ 1 28
+ 60 0
+ 61 4
= 62 61
imp 63 7
all 64
imp 65 7
= 12 36
imp 67 7
all 68
imp 69 7
imp 70 7
imp 16 71
imp 72 7
imp 73 7
+ 46 4
= 75 11
imp 76 7
all 77
imp 78 7
imp 79 7
imp 16 80
imp 81 7
imp 74 82
imp 66 83
imp 83 66
imp 85 7
imp 84 86
imp 87 7
v n1
s 89
s 90
* 0 91
+ 92 1
+ 93 0
+ 94 4
= 95 94
imp 96 7
all 97
imp 98 7
+ 91 0
+ 100 4
= 101 11
imp 102 7
all 103
imp 104 7
imp 105 7
imp 16 106
imp 107 7
imp 108 7
+ 0 91
= 12 110
imp 111 7
all 112
imp 113 7
imp 114 7
imp 16 115
imp 116 7
imp 109 117
imp 99 118
imp 118 99
imp 120 7
imp 119 121
imp 122 7
+ 1 92
+ 124 0
+ 125 4
= 126 125
imp 127 7
all 128
imp 129 7
= 12 100
imp 131 7
all 132
imp 133 7
imp 134 7
imp 16 135
imp 136 7
imp 137 7
+ 110 4
= 139 11
imp 140 7
all 141
imp 142 7
imp 143 7
imp 16 144
imp 145 7
imp 138 146
imp 130 147
imp 147 130
imp 149 7
imp 148 150
imp 151 7
* 27 0
+ 153 1
+ 154 0
+ 155 4
+ 1 153
+ 157 0
= 156 158
imp 159 7
all 160
imp 161 7
imp 50 17
imp 163 7
imp 164 7
imp 41 17
imp 166 7
imp 165 167
imp 162 168
imp 168 162
imp 170 7
imp 169 171
imp 172 7
* 27 27
+ 174 1
+ 175 0
+ 176 4
+ 28 153
+ 178 0
= 177 179
imp 180 7
all 181
imp 182 7
imp 50 42
imp 184 7
imp 185 7
imp 41 51
imp 187 7
imp 186 188
imp 183 189
imp 189 183
imp 191 7
imp 190 192
imp 193 7
+ 153 28
+ 195 0
+ 196 4
+ 1 174
+ 198 0
= 197 199
imp 200 7
all 201
imp 202 7
imp 50 71
imp 204 7
imp 205 7
imp 41 80
imp 207 7
imp 206 208
imp 203 209
imp 209 203
imp 211 7
imp 210 212
imp 213 7
* 27 91
+ 215 1
+ 216 0
+ 217 4
+ 92 153
+ 219 0
= 218 220
imp 221 7
all 222
imp 223 7
imp 50 106
imp 225 7
imp 226 7
imp 41 115
imp 228 7
imp 227 229
imp 224 230
imp 230 224
imp 232 7
imp 231 233
imp 234 7
+ 153 92
+ 236 0
+ 237 4
+ 1 215
+ 239 0
= 238 240
imp 241 7
all 242
imp 243 7
imp 50 135
imp 245 7
imp 246 7
imp 41 144
imp 248 7
imp 247 249
imp 244 250
imp 250 244
imp 252 7
imp 251 253
imp 254 7
+ 158 4
= 256 155
imp 257 7
all 258
imp 259 7
imp 79 17
imp 261 7
imp 262 7
imp 70 17
imp 264 7
imp 263 265
imp 260 266
imp 266 260
imp 268 7
imp 267 269
imp 270 7
+ 179 4
= 272 176
imp 273 7
all 274
imp 275 7
imp 79 42
imp 277 7
imp 278 7
imp 70 51
imp 280 7
imp 279 281
imp 276 282
imp 282 276
imp 284 7
imp 283 285
imp 286 7
+ 199 4
= 288 196
imp 289 7
all 290
imp 291 7
imp 79 71
imp 293 7
imp 294 7
imp 70 80
imp 296 7
imp 295 297
imp 292 298
imp 298 292
imp 300 7
imp 299 301
imp 302 7
+ 220 4
= 304 217
imp 305 7
all 306
imp 307 7
imp 79 106
imp 309 7
imp 310 7
imp 70 115
imp 312 7
imp 311 313
imp 308 314
imp 314 308
imp 316 7
imp 315 317
imp 318 7
+ 240 4
= 320 237
imp 321 7
all 322
imp 323 7
imp 79 135
imp 325 7
imp 326 7
imp 70 144
imp 328 7
imp 327 329
imp 324 330
imp 330 324
imp 332 7
imp 331 333
imp 334 7
v n2
s 336
s 337
* 338 0
+ 339 1
+ 340 0
+ 341 4
+ 1 339
+ 343 0
= 342 344
imp 345 7
all 346
imp 347 7
+ 0 338
= 12 349
imp 350 7
all 351
imp 352 7
imp 353 17
imp 354 7
imp 355 7
+ 338 0
+ 357 4
= 358 11
imp 359 7
all 360
imp 361 7
imp 362 17
imp 363 7
imp 356 364
imp 348 365
imp 365 348
imp 367 7
imp 366 368
imp 369 7
* 338 27
+ 371 1
+ 372 0
+ 373 4
+ 28 339
+ 375 0
= 374 376
imp 377 7
all 378
imp 379 7
imp 353 42
imp 381 7
imp 382 7
imp 362 51
imp 384 7
imp 383 385
imp 380 386
imp 386 380
imp 388 7
imp 387 389
imp 390 7
+ 339 28
+ 392 0
+ 393 4
+ 1 371
+ 395 0
= 394 396
imp 397 7
all 398
imp 399 7
imp 353 71
imp 401 7
imp 402 7
imp 362 80
imp 404 7
imp 403 405
imp 400 406
imp 406 400
imp 408 7
imp 407 409
imp 410 7
* 338 91
+ 412 1
+ 413 0
+ 414 4
+ 92 339
+ 416 0
= 415 417
imp 418 7
all 419
imp 420 7
imp 353 106
imp 422 7
imp 423 7
imp 362 115
imp 425 7
imp 424 426
imp 421 427
imp 427 421
imp 429 7
imp 428 430
imp 431 7
+ 339 92
+ 433 0
+ 434 4
+ 1 412
+ 436 0
= 435 437
imp 438 7
all 439
imp 440 7
imp 353 135
imp 442 7
imp 443 7
imp 362 144
imp 445 7
imp 444 446
imp 441 447
imp 447 441
imp 449 7
imp 448 450
imp 451 7
+ 344 4
= 453 341
imp 454 7
all 455
imp 456 7
+ 349 4
= 458 11
imp 459 7
all 460
imp 461 7
imp 462 17
imp 463 7
imp 464 7
= 12 357
imp 466 7
all 467
imp 468 7
imp 469 17
imp 470 7
imp 465 471
imp 457 472
imp 472 457
imp 474 7
imp 473 475
imp 476 7
+ 376 4
= 478 373
imp 479 7
all 480
imp 481 7
imp 462 42
imp 483 7
imp 484 7
imp 469 51
imp 486 7
imp 485 487
imp 482 488
imp 488 482
imp 490 7
imp 489 491
imp 492 7
+ 396 4
= 494 393
imp 495 7
all 496
imp 497 7
imp 462 71
imp 499 7
imp 500 7
imp 469 80
imp 502 7
imp 501 503
imp 498 504
imp 504 498
imp 506 7
imp 505 507
imp 508 7
+ 417 4
= 510 414
imp 511 7
all 512
imp 513 7
imp 462 106
imp 515 7
imp 516 7
imp 469 115
imp 518 7
imp 517 519
imp 514 520
imp 520 514
imp 522 7
imp 521 523
imp 524 7
+ 437 4
= 526 434
imp 527 7
all 528
imp 529 7
imp 462 135
imp 531 7
imp 532 7
imp 469 144
imp 534 7
imp 533 535
imp 530 536
imp 536 530
imp 538 7
imp 537 539
imp 540 7
imp 541 7
imp 525 542
imp 543 7
imp 544 7
imp 509 545
imp 546 7
imp 547 7
imp 493 548
imp 549 7
imp 550 7
imp 477 551
imp 552 7
imp 553 7
imp 452 554
imp 555 7
imp 556 7
imp 432 557
imp 558 7
imp 559 7
imp 411 560
imp 561 7
imp 562 7
imp 391 563
imp 564 7
imp 565 7
imp 370 566
imp 567 7
imp 568 7
imp 335 569
imp 570 7
imp 571 7
imp 319 572
imp 573 7
imp 574 7
imp 303 575
imp 576 7
imp 577 7
imp 287 578
imp 579 7
imp 580 7
imp 271 581
imp 582 7
imp 583 7
imp 255 584
imp 585 7
imp 586 7
imp 235 587
imp 588 7
imp 589 7
imp 214 590
imp 591 7
imp 592 7
imp 194 593
imp 594 7
imp 595 7
imp 173 596
imp 597 7
imp 598 7
imp 152 599
imp 600 7
imp 601 7
imp 123 602
imp 603 7
imp 604 7
imp 88 605
imp 606 7
imp 607 7
imp 59 608
imp 609 7
imp 610 7
imp 26 611
imp 612 7
all 613
all 614"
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
+ 151 1
= 152 151
imp 153 83
all 154
imp 155 83
+ 0 0
+ 157 1
= 158 157
imp 159 83
all 160
imp 161 83
+ 51 0
+ 163 1
= 164 157
imp 165 83
all 166
imp 167 83
imp 168 83
imp 162 169
imp 170 83
imp 171 83
+ 0 51
= 158 173
imp 174 83
all 175
imp 176 83
imp 177 83
imp 162 178
imp 179 83
imp 172 180
imp 156 181
imp 181 156
imp 183 83
imp 182 184
imp 185 83
+ 149 148
+ 187 0
+ 188 1
= 189 188
imp 190 83
all 191
imp 192 83
= 158 163
imp 194 83
all 195
imp 196 83
imp 197 83
imp 162 198
imp 199 83
imp 200 83
+ 173 1
= 202 157
imp 203 83
all 204
imp 205 83
imp 206 83
imp 162 207
imp 208 83
imp 201 209
imp 193 210
imp 210 193
imp 212 83
imp 211 213
imp 214 83
s 6
* 0 216
+ 217 149
+ 218 0
+ 219 1
= 220 219
imp 221 83
all 222
imp 223 83
+ 216 0
+ 225 1
= 226 157
imp 227 83
all 228
imp 229 83
imp 230 83
imp 162 231
imp 232 83
imp 233 83
+ 0 216
= 158 235
imp 236 83
all 237
imp 238 83
imp 239 83
imp 162 240
imp 241 83
imp 234 242
imp 224 243
imp 243 224
imp 245 83
imp 244 246
imp 247 83
+ 149 217
+ 249 0
+ 250 1
= 251 250
imp 252 83
all 253
imp 254 83
= 158 225
imp 256 83
all 257
imp 258 83
imp 259 83
imp 162 260
imp 261 83
imp 262 83
+ 235 1
= 264 157
imp 265 83
all 266
imp 267 83
imp 268 83
imp 162 269
imp 270 83
imp 263 271
imp 255 272
imp 272 255
imp 274 83
imp 273 275
imp 276 83
* 51 0
+ 278 149
+ 279 0
+ 280 1
+ 149 278
+ 282 0
= 281 283
imp 284 83
all 285
imp 286 83
imp 162 83
imp 177 288
imp 289 83
imp 290 83
imp 168 288
imp 292 83
imp 291 293
imp 287 294
imp 294 287
imp 296 83
imp 295 297
imp 298 83
* 51 51
+ 300 149
+ 301 0
+ 302 1
+ 148 278
+ 304 0
= 303 305
imp 306 83
all 307
imp 308 83
imp 177 169
imp 310 83
imp 311 83
imp 168 178
imp 313 83
imp 312 314
imp 309 315
imp 315 309
imp 317 83
imp 316 318
imp 319 83
+ 278 148
+ 321 0
+ 322 1
+ 149 300
+ 324 0
= 323 325
imp 326 83
all 327
imp 328 83
imp 177 198
imp 330 83
imp 331 83
imp 168 207
imp 333 83
imp 332 334
imp 329 335
imp 335 329
imp 337 83
imp 336 338
imp 339 83
* 51 216
+ 341 149
+ 342 0
+ 343 1
+ 217 278
+ 345 0
= 344 346
imp 347 83
all 348
imp 349 83
imp 177 231
imp 351 83
imp 352 83
imp 168 240
imp 354 83
imp 353 355
imp 350 356
imp 356 350
imp 358 83
imp 357 359
imp 360 83
+ 278 217
+ 362 0
+ 363 1
+ 149 341
+ 365 0
= 364 366
imp 367 83
all 368
imp 369 83
imp 177 260
imp 371 83
imp 372 83
imp 168 269
imp 374 83
imp 373 375
imp 370 376
imp 376 370
imp 378 83
imp 377 379
imp 380 83
+ 283 1
= 382 280
imp 383 83
all 384
imp 385 83
imp 206 288
imp 387 83
imp 388 83
imp 197 288
imp 390 83
imp 389 391
imp 386 392
imp 392 386
imp 394 83
imp 393 395
imp 396 83
+ 305 1
= 398 302
imp 399 83
all 400
imp 401 83
imp 206 169
imp 403 83
imp 404 83
imp 197 178
imp 406 83
imp 405 407
imp 402 408
imp 408 402
imp 410 83
imp 409 411
imp 412 83
+ 325 1
= 414 322
imp 415 83
all 416
imp 417 83
imp 206 198
imp 419 83
imp 420 83
imp 197 207
imp 422 83
imp 421 423
imp 418 424
imp 424 418
imp 426 83
imp 425 427
imp 428 83
+ 346 1
= 430 343
imp 431 83
all 432
imp 433 83
imp 206 231
imp 435 83
imp 436 83
imp 197 240
imp 438 83
imp 437 439
imp 434 440
imp 440 434
imp 442 83
imp 441 443
imp 444 83
+ 366 1
= 446 363
imp 447 83
all 448
imp 449 83
imp 206 260
imp 451 83
imp 452 83
imp 197 269
imp 454 83
imp 453 455
imp 450 456
imp 456 450
imp 458 83
imp 457 459
imp 460 83
s 117
* 462 0
+ 463 149
+ 464 0
+ 465 1
+ 149 463
+ 467 0
= 466 468
imp 469 83
all 470
imp 471 83
+ 0 462
= 158 473
imp 474 83
all 475
imp 476 83
imp 477 288
imp 478 83
imp 479 83
+ 462 0
+ 481 1
= 482 157
imp 483 83
all 484
imp 485 83
imp 486 288
imp 487 83
imp 480 488
imp 472 489
imp 489 472
imp 491 83
imp 490 492
imp 493 83
* 462 51
+ 495 149
+ 496 0
+ 497 1
+ 148 463
+ 499 0
= 498 500
imp 501 83
all 502
imp 503 83
imp 477 169
imp 505 83
imp 506 83
imp 486 178
imp 508 83
imp 507 509
imp 504 510
imp 510 504
imp 512 83
imp 511 513
imp 514 83
+ 463 148
+ 516 0
+ 517 1
+ 149 495
+ 519 0
= 518 520
imp 521 83
all 522
imp 523 83
imp 477 198
imp 525 83
imp 526 83
imp 486 207
imp 528 83
imp 527 529
imp 524 530
imp 530 524
imp 532 83
imp 531 533
imp 534 83
* 462 216
+ 536 149
+ 537 0
+ 538 1
+ 217 463
+ 540 0
= 539 541
imp 542 83
all 543
imp 544 83
imp 477 231
imp 546 83
imp 547 83
imp 486 240
imp 549 83
imp 548 550
imp 545 551
imp 551 545
imp 553 83
imp 552 554
imp 555 83
+ 463 217
+ 557 0
+ 558 1
+ 149 536
+ 560 0
= 559 561
imp 562 83
all 563
imp 564 83
imp 477 260
imp 566 83
imp 567 83
imp 486 269
imp 569 83
imp 568 570
imp 565 571
imp 571 565
imp 573 83
imp 572 574
imp 575 83
+ 468 1
= 577 465
imp 578 83
all 579
imp 580 83
+ 473 1
= 582 157
imp 583 83
all 584
imp 585 83
imp 586 288
imp 587 83
imp 588 83
= 158 481
imp 590 83
all 591
imp 592 83
imp 593 288
imp 594 83
imp 589 595
imp 581 596
imp 596 581
imp 598 83
imp 597 599
imp 600 83
+ 500 1
= 602 497
imp 603 83
all 604
imp 605 83
imp 586 169
imp 607 83
imp 608 83
imp 593 178
imp 610 83
imp 609 611
imp 606 612
imp 612 606
imp 614 83
imp 613 615
imp 616 83
+ 520 1
= 618 517
imp 619 83
all 620
imp 621 83
imp 586 198
imp 623 83
imp 624 83
imp 593 207
imp 626 83
imp 625 627
imp 622 628
imp 628 622
imp 630 83
imp 629 631
imp 632 83
+ 541 1
= 634 538
imp 635 83
all 636
imp 637 83
imp 586 231
imp 639 83
imp 640 83
imp 593 240
imp 642 83
imp 641 643
imp 638 644
imp 644 638
imp 646 83
imp 645 647
imp 648 83
+ 561 1
= 650 558
imp 651 83
all 652
imp 653 83
imp 586 260
imp 655 83
imp 656 83
imp 593 269
imp 658 83
imp 657 659
imp 654 660
imp 660 654
imp 662 83
imp 661 663
imp 664 83
imp 665 83
imp 649 666
imp 667 83
imp 668 83
imp 633 669
imp 670 83
imp 671 83
imp 617 672
imp 673 83
imp 674 83
imp 601 675
imp 676 83
imp 677 83
imp 576 678
imp 679 83
imp 680 83
imp 556 681
imp 682 83
imp 683 83
imp 535 684
imp 685 83
imp 686 83
imp 515 687
imp 688 83
imp 689 83
imp 494 690
imp 691 83
imp 692 83
imp 461 693
imp 694 83
imp 695 83
imp 445 696
imp 697 83
imp 698 83
imp 429 699
imp 700 83
imp 701 83
imp 413 702
imp 703 83
imp 704 83
imp 397 705
imp 706 83
imp 707 83
imp 381 708
imp 709 83
imp 710 83
imp 361 711
imp 712 83
imp 713 83
imp 340 714
imp 715 83
imp 716 83
imp 320 717
imp 718 83
imp 719 83
imp 299 720
imp 721 83
imp 722 83
imp 277 723
imp 724 83
imp 725 83
imp 248 726
imp 727 83
imp 728 83
imp 215 729
imp 730 83
imp 731 83
imp 186 732
imp 733 83
+ 149 149
+ 735 0
+ 736 1
= 737 736
imp 738 83
all 739
imp 740 83
imp 162 288
imp 742 83
imp 743 83
imp 744 743
imp 741 745
imp 745 741
imp 747 83
imp 746 748
imp 749 83
hyp
+ 157 0
= 752 157
spec 160 0 751
= 752 1
= 1 157
add0 0
law 757
refl 157
law 759
subst 756 157 0 758 760
+ 1 0
= 752 762
refl 752
law 764
subst 763 157 0 758 765
subst 755 157 0 758 766
subst 755 0 157 761 767
mp 753 754 768
intro 769
mp 162 751 770
mp 162 771 770
intro 772
intro 773
intro 774
mp 746 751 775
+ 736 0
= 777 736
spec 739 0 751
= 777 1
= 1 736
= 736 1
= 736 762
= 735 1
+ 0 149
= 785 2
mul0 0
law 787
refl 785
law 789
subst 786 149 0 788 790
+ 1 149
= 735 792
refl 735
law 794
subst 793 149 0 788 795
subst 784 785 157 791 796
subst 784 157 0 758 797
refl 736
law 799
subst 783 735 0 798 800
subst 782 157 0 758 801
subst 781 736 0 802 800
= 777 762
refl 777
law 805
subst 804 736 0 802 806
subst 780 157 0 758 807
subst 780 0 736 803 808
mp 778 779 809
intro 810
intro 811
mp 747 776 812
intro 813
mp 750 751 814
+ 157 51
= 816 173
spec 175 51 751
= 816 1
= 1 173
spec 3 51 751
refl 173
law 822
subst 820 173 51 821 823
+ 1 51
= 816 825
refl 816
law 827
subst 826 157 0 758 828
subst 819 173 51 821 829
subst 819 51 173 824 830
mp 817 818 831
intro 832
mp 177 771 833
intro 834
intro 835
intro 836
mp 182 751 837
+ 151 0
= 839 151
spec 154 0 751
= 839 1
= 1 151
= 151 1
= 151 762
= 150 1
= 150 792
spec 49 51 751
refl 150
law 849
subst 847 148 0 848 850
subst 846 785 157 791 851
subst 846 157 0 758 852
refl 151
law 854
subst 845 150 0 853 855
subst 844 157 0 758 856
subst 843 151 0 857 855
= 839 762
refl 839
law 860
subst 859 151 0 857 861
subst 842 157 0 758 862
subst 842 0 151 858 863
mp 840 841 864
intro 865
intro 866
mp 183 838 867
intro 868
mp 186 751 869
intro 751
= 816 163
spec 195 51 751
= 1 163
add0 51
law 875
refl 163
law 877
subst 874 163 51 876 878
subst 819 51 163 879 830
mp 872 873 880
intro 881
mp 197 771 882
intro 883
mp 200 751 884
mp 83 871 885
intro 886
mp 201 887 751
intro 888
dne 889
intro 890
intro 891
mp 211 751 892
+ 188 0
= 894 188
spec 191 0 751
= 894 1
= 1 188
= 188 1
= 188 762
= 187 1
+ 0 148
= 902 2
refl 902
law 904
subst 903 148 0 848 905
+ 1 148
= 187 907
refl 187
law 909
subst 908 149 0 788 910
subst 901 902 157 906 911
subst 901 157 0 758 912
refl 188
law 914
subst 900 187 0 913 915
subst 899 157 0 758 916
subst 898 188 0 917 915
= 894 762
refl 894
law 920
subst 919 188 0 917 921
subst 897 157 0 758 922
subst 897 0 188 918 923
mp 895 896 924
intro 925
intro 926
mp 212 893 927
intro 928
mp 215 751 929
s 51
+ 931 1
+ 157 932
s 129
+ 0 934
= 933 935
spec 237 932 751
+ 931 5
+ 157 938
= 939 1
+ 51 1
+ 51 941
= 1 235
= 235 1
+ 0 942
spec 3 942 751
= 235 2
= 216 1
+ 941 51
+ 51 5
+ 950 51
= 951 1
+ 51 825
+ 5 51
+ 51 954
= 955 941
spec 15 1 751
spec 14 51 957
refl 953
law 959
subst 956 825 941 958 960
+ 950 1
+ 51 8
= 962 963
all 964
spec 23 51 751
spec 965 1 966
spec 964 51 967
subst 952 953 942 961 968
s 941
= 1 951
+ 941 0
s 972
+ 950 0
s 974
= 975 129
add0 941
law 977
refl 973
law 979
subst 976 972 941 978 980
addS 941 0
law 982
subst 952 973 970 981 983
refl 949
law 985
subst 971 949 970 984 986
= 216 129
= 6 1
= 1 954
= 954 1
s 762
+ 5 0
s 993
= 994 129
add0 1
law 996
refl 992
law 998
subst 995 762 1 997 999
addS 1 0
law 1001
subst 991 992 129 1000 1002
refl 825
law 1004
subst 990 825 129 1003 1005
subst 989 825 941 958 1006
refl 934
law 1008
subst 988 129 941 1007 1009
subst 948 970 949 987 1010
subst 948 949 942 969 1011
refl 935
law 1013
subst 947 934 942 1012 1014
subst 944 945 942 946 1015
subst 943 935 942 1016 1014
+ 0 932
+ 0 938
= 1019 2
= 938 1
+ 51 51
+ 1022 1
= 1023 942
spec 965 51 966
spec 1024 1 1025
= 938 13
= 1 1022
= 1022 1
s 163
= 1030 129
refl 1030
law 1032
subst 1031 163 51 876 1033
addS 51 0
law 1035
subst 1029 1030 931 1034 1036
refl 1022
law 1038
subst 1028 1022 931 1037 1039
refl 932
law 1041
subst 1027 931 1022 1040 1042
subst 1021 1023 942 1026 1043
refl 1018
law 1045
subst 1020 932 942 1044 1046
+ 1 938
= 939 1048
refl 933
law 1050
subst 1049 157 0 758 1051
subst 940 1018 945 1047 1052
subst 940 945 942 946 1053
subst 940 942 935 1017 1054
mp 936 937 1055
intro 1056
mp 239 771 1057
intro 1058
intro 1059
intro 1060
mp 244 751 1061
* 0 934
+ 1063 149
+ 1064 0
+ 1065 0
= 1066 1065
spec 222 0 751
+ 219 0
= 1069 1
= 1 219
= 219 1
= 219 762
= 218 1
= 218 792
= 217 1
* 0 942
spec 49 942 751
= 217 48
refl 1063
law 1080
subst 1079 934 942 1012 1081
subst 1076 1077 0 1078 1082
refl 1064
law 1084
subst 1075 1063 0 1083 1085
subst 1074 785 157 791 1086
subst 1074 157 0 758 1087
refl 1065
law 1089
subst 1073 1064 0 1088 1090
subst 1072 157 0 758 1091
subst 1071 1065 0 1092 1090
= 1069 762
refl 1066
law 1095
subst 1094 1065 0 1092 1096
subst 1070 157 0 758 1097
subst 1070 0 1065 1093 1098
mp 1067 1068 1099
intro 1100
intro 1101
mp 245 1062 1102
intro 1103
mp 248 751 1104
+ 934 0
= 933 1106
spec 257 932 751
= 1 225
= 225 1
+ 942 0
add0 942
law 1112
= 225 762
refl 1106
law 1115
subst 1114 934 942 1012 1116
subst 1110 1111 942 1113 1117
subst 1109 1106 942 1118 1116
subst 940 942 1106 1119 1054
mp 1107 1108 1120
intro 1121
mp 259 771 1122
intro 1123
mp 262 751 1124
mp 83 871 1125
intro 1126
mp 263 1127 751
intro 1128
dne 1129
intro 1130
intro 1131
mp 273 751 1132
+ 149 1063
+ 1134 0
+ 1135 0
= 1136 1135
spec 253 0 751
+ 250 0
= 1139 1
= 1 250
= 250 1
= 250 762
= 249 1
+ 0 1063
+ 0 217
= 1146 2
refl 1145
law 1148
subst 1147 1063 0 1083 1149
+ 1 217
= 249 1151
refl 1134
law 1153
subst 1152 149 0 788 1154
subst 1144 1145 157 1150 1155
subst 1144 157 0 758 1156
refl 1135
law 1158
subst 1143 1134 0 1157 1159
subst 1142 157 0 758 1160
subst 1141 1135 0 1161 1159
= 1139 762
refl 1136
law 1164
subst 1163 1135 0 1161 1165
subst 1140 157 0 758 1166
subst 1140 0 1135 1162 1167
mp 1137 1138 1168
intro 1169
intro 1170
mp 274 1133 1171
intro 1172
mp 277 751 1173
mp 177 751 833
mp 162 1175 770
intro 1176
mp 290 751 1177
mp 83 871 1178
intro 1179
mp 291 1180 751
intro 1181
dne 1182
intro 1183
intro 1184
mp 295 751 1185
+ 280 0
= 1187 283
spec 285 0 751
= 1187 1
= 1 283
= 283 1
= 283 762
= 282 1
+ 0 278
= 1195 2
mul0 51
law 1197
refl 1195
law 1199
subst 1196 278 0 1198 1200
+ 1 278
= 282 1202
refl 282
law 1204
subst 1203 149 0 788 1205
subst 1194 1195 157 1201 1206
subst 1194 157 0 758 1207
refl 283
law 1209
subst 1193 282 0 1208 1210
subst 1192 157 0 758 1211
subst 1191 283 0 1212 1210
= 1187 762
= 280 1
= 280 762
= 279 1
= 279 792
refl 279
law 1219
subst 1218 278 0 1198 1220
subst 1217 785 157 791 1221
subst 1217 157 0 758 1222
refl 280
law 1224
subst 1216 279 0 1223 1225
subst 1215 157 0 758 1226
refl 1187
law 1228
subst 1214 280 0 1227 1229
subst 1190 157 0 758 1230
subst 1190 0 283 1213 1231
mp 1188 1189 1232
intro 1233
intro 1234
mp 296 1186 1235
intro 1236
mp 299 751 1237
= 305 302
s 305
+ 1240 1
= 1241 302
imp 1242 83
all 1243
imp 1244 83
= 1241 5
imp 1246 83
all 1247
imp 1248 83
= 305 1
imp 1250 83
imp 1249 1251
spec 125 305 751
spec 1252 302 1253
+ 1240 0
= 1255 302
spec 1243 0 751
= 1255 1
= 1 302
= 302 1
= 302 762
= 301 1
+ 51 149
= 1263 941
refl 1263
law 1265
subst 1264 149 0 788 1266
= 301 792
spec 56 51 751
refl 301
law 1270
subst 1268 300 51 1269 1271
subst 1262 1263 163 1267 1272
subst 1262 163 51 876 1273
refl 302
law 1275
subst 1261 301 51 1274 1276
subst 1260 163 51 876 1277
subst 1259 302 51 1278 1276
= 1255 762
= 1240 129
= 305 762
= 304 1
= 304 1202
refl 304
law 1285
subst 1284 148 0 848 1286
subst 1283 1195 157 1201 1287
subst 1283 157 0 758 1288
refl 305
law 1290
subst 1282 304 0 1289 1291
subst 1250 157 0 758 1292
refl 1240
law 1294
subst 1281 305 0 1293 1295
refl 1255
law 1297
subst 1280 1240 51 1296 1298
subst 1258 163 51 876 1299
subst 1258 51 302 1279 1300
mp 1256 1257 1301
intro 1302
mp 1245 1254 1303
= 398 5
imp 1305 83
all 1306
imp 1307 83
= 8 305
imp 1309 83
all 1310
imp 1311 83
imp 1312 1250
imp 1308 1313
spec 146 305 751
spec 1314 302 1315
= 398 1240
imp 1317 83
all 1318
imp 1319 83
imp 1249 1308
imp 1320 1321
= 398 17
imp 1323 83
all 1324
imp 1325 83
imp 92 1308
imp 1326 1327
all 1328
spec 109 305 751
spec 1329 1240 1330
spec 1322 302 1331
spec 86 305 751
mp 1320 1332 1333
mp 1245 1334 1303
mp 402 1316 1335
mp 309 1336 751
mp 1239 1304 1337
intro 1338
mp 309 1339 751
intro 1340
dne 1341
intro 1342
mp 316 751 1343
= 157 163
s 157
+ 1346 1
= 1347 163
imp 1348 83
all 1349
imp 1350 83
= 1347 5
imp 1352 83
all 1353
imp 1354 83
= 157 1
imp 1356 83
imp 1355 1357
spec 125 157 751
spec 1358 163 1359
+ 1346 0
= 1361 163
spec 1349 0 751
= 1361 1
= 1361 762
= 1346 129
refl 1346
law 1367
subst 1366 157 0 758 1368
refl 1361
law 1370
subst 1365 1346 51 1369 1371
subst 1364 163 51 876 1372
subst 1364 51 163 879 1373
mp 1362 1363 1374
intro 1375
mp 1351 1360 1376
= 158 5
imp 1378 83
all 1379
imp 1380 83
= 8 157
imp 1382 83
all 1383
imp 1384 83
imp 1385 1356
imp 1381 1386
spec 146 157 751
spec 1387 163 1388
= 158 1346
imp 1390 83
all 1391
imp 1392 83
imp 1355 1381
imp 1393 1394
= 158 17
imp 1396 83
all 1397
imp 1398 83
imp 92 1381
imp 1399 1400
all 1401
spec 109 157 751
spec 1402 1346 1403
spec 1395 163 1404
spec 86 157 751
mp 1393 1405 1406
mp 1351 1407 1376
mp 197 1389 1408
mp 168 1409 751
mp 1345 1377 1410
intro 1411
mp 168 751 751
intro 1413
intro 1414
mp 313 751 1415
intro 1416
dne 1417
mp 168 1412 1418
intro 1419
mp 310 751 1415
intro 1421
dne 1422
mp 168 1412 1423
intro 1424
mp 311 1425 751
intro 1426
dne 1427
intro 1428
mp 312 751 1429
mp 314 1420 1430
intro 1431
mp 315 1432 751
intro 1433
dne 1434
intro 1435
mp 317 1344 1436
intro 1437
mp 320 751 1438
mp 197 1175 882
intro 1440
mp 331 751 1441
mp 83 871 1442
intro 1443
mp 332 1444 751
intro 1445
dne 1446
intro 1447
intro 1448
mp 336 751 1449
+ 322 51
= 1451 325
spec 327 51 751
= 1451 1
= 1 325
= 325 1
= 325 762
= 324 1
+ 0 300
= 1459 2
refl 1459
law 1461
subst 1460 300 51 1269 1462
+ 1 300
= 324 1464
refl 324
law 1466
subst 1465 149 0 788 1467
subst 1458 1459 173 1463 1468
subst 1458 173 51 821 1469
refl 325
law 1471
subst 1457 324 51 1470 1472
subst 1456 163 51 876 1473
subst 1455 325 51 1474 1472
= 1451 825
= 322 1
= 322 762
= 321 1
= 321 907
refl 321
law 1481
subst 1480 278 0 1198 1482
subst 1479 902 157 906 1483
subst 1479 157 0 758 1484
refl 322
law 1486
subst 1478 321 0 1485 1487
subst 1477 157 0 758 1488
refl 1451
law 1490
subst 1476 322 0 1489 1491
subst 1454 173 51 821 1492
subst 1454 51 325 1475 1493
mp 1452 1453 1494
intro 1495
intro 1496
mp 337 1450 1497
intro 1498
mp 340 751 1499
+ 1063 278
+ 1501 0
* 51 934
+ 1503 149
+ 1504 0
= 1502 1505
s 346
+ 1507 1
= 1508 343
imp 1509 83
all 1510
imp 1511 83
* 0 462
+ 1513 278
+ 1514 0
s 1515
+ 1516 1
= 1517 5
imp 1518 83
all 1519
imp 1520 83
= 346 1
imp 1522 83
imp 1521 1523
spec 125 1502 751
spec 1524 1505 1525
s 1502
+ 1527 941
= 1528 1505
spec 1510 941 751
+ 1507 950
= 1531 1
= 1 343
= 343 1
= 343 762
= 342 1
+ 942 149
+ 51 950
+ 1538 149
+ 1538 1
= 1539 1540
refl 1537
law 1542
subst 1541 149 0 788 1543
= 342 792
= 341 1
* 51 942
* 51 1538
= 1548 1
* 51 941
+ 300 1550
* 51 950
+ 300 1552
= 1553 1
+ 51 1550
+ 51 1552
= 1556 941
= 1552 1
+ 300 55
* 51 5
+ 300 1560
= 1561 1
+ 51 55
+ 51 1560
= 1564 941
spec 56 1 751
refl 1563
law 1567
subst 1565 55 1 1566 1568
+ 1 1560
= 1561 1570
refl 1559
law 1572
subst 1571 300 51 1269 1573
subst 1562 1563 941 1569 1574
= 1550 1559
* 51 8
+ 1560 55
= 1577 1578
all 1579
spec 74 51 751
spec 1580 51 1581
spec 1576 1 1582
subst 1558 1559 941 1575 1583
refl 1555
law 1585
subst 1557 1550 941 1584 1586
+ 1 1552
= 1553 1588
refl 1551
law 1590
subst 1589 300 51 1269 1591
subst 1554 1555 942 1587 1592
spec 1576 941 1582
subst 1549 1551 942 1593 1594
= 341 55
refl 1503
law 1597
subst 1596 934 942 1012 1598
subst 1546 1547 942 1595 1599
refl 1504
law 1601
subst 1545 1503 942 1600 1602
subst 1536 1537 1111 1544 1603
subst 1536 1111 942 1113 1604
refl 1505
law 1606
subst 1535 1504 942 1605 1607
subst 1534 1111 942 1113 1608
subst 1533 1505 942 1609 1607
+ 1 950
= 1531 1611
= 1507 129
= 346 762
= 345 1
= 345 1202
refl 1501
law 1617
subst 1616 1063 0 1083 1618
subst 1615 1195 157 1201 1619
subst 1615 157 0 758 1620
refl 1502
law 1622
subst 1614 1501 0 1621 1623
subst 1522 157 0 758 1624
refl 1527
law 1626
subst 1613 1502 0 1625 1627
refl 1528
law 1629
subst 1612 1527 51 1628 1630
subst 1532 942 1505 1610 1631
mp 1529 1530 1632
intro 1633
mp 1512 1526 1634
+ 1515 1
= 1636 5
imp 1637 83
all 1638
imp 1639 83
= 8 1515
imp 1641 83
all 1642
imp 1643 83
imp 1644 1522
imp 1640 1645
spec 146 1502 751
spec 1646 1505 1647
= 430 1507
imp 1649 83
all 1650
imp 1651 83
= 1636 1516
imp 1653 83
all 1654
imp 1655 83
imp 1521 1640
imp 1656 1657
s 96
s 1659
* 0 1660
+ 1661 278
+ 1662 0
+ 1663 1
= 1664 17
imp 1665 83
all 1666
imp 1667 83
= 1664 5
imp 1669 83
all 1670
imp 1671 83
imp 92 1672
imp 1668 1673
all 1674
spec 109 1502 751
spec 1675 1527 1676
spec 1658 1505 1677
spec 86 1502 751
mp 1652 1678 1679
mp 1512 1680 1634
mp 434 1648 1681
mp 350 1682 751
mp 1506 1635 1683
intro 1684
mp 350 1685 751
intro 1686
dne 1687
intro 1688
mp 357 751 1689
mp 354 751 1415
intro 1691
dne 1692
mp 168 1412 1693
intro 1694
= 157 1106
= 1347 225
imp 1697 83
all 1698
imp 1699 83
spec 1358 1106 1359
+ 1346 941
= 1702 1106
spec 1698 941 751
+ 1346 950
= 1705 1
= 1705 1611
refl 1702
law 1708
subst 1707 1346 51 1369 1709
subst 1706 942 1106 1119 1710
mp 1703 1704 1711
intro 1712
mp 1700 1701 1713
spec 1387 1106 1388
spec 1395 1106 1404
mp 1393 1716 1406
mp 1700 1717 1713
mp 259 1715 1718
mp 230 1719 751
mp 1696 1714 1720
intro 1721
mp 230 751 751
intro 1723
intro 1724
mp 351 751 1725
intro 1726
dne 1727
mp 230 1722 1728
intro 1729
mp 352 1730 751
intro 1731
dne 1732
intro 1733
mp 353 751 1734
mp 355 1695 1735
intro 1736
mp 356 1737 751
intro 1738
dne 1739
intro 1740
mp 358 1690 1741
intro 1742
mp 361 751 1743
mp 259 1175 1122
intro 1745
mp 372 751 1746
mp 83 871 1747
intro 1748
mp 373 1749 751
intro 1750
dne 1751
intro 1752
intro 1753
mp 377 751 1754
+ 278 1063
+ 1756 0
+ 1757 932
+ 149 1503
+ 1759 0
= 1758 1760
spec 368 932 751
+ 363 938
= 1763 1
= 1 366
= 366 1
= 366 762
= 365 1
+ 0 1503
+ 0 341
= 1770 2
refl 1769
law 1772
subst 1771 1503 942 1600 1773
+ 1 341
= 365 1775
refl 1759
law 1777
subst 1776 149 0 788 1778
subst 1768 1769 945 1774 1779
subst 1768 945 942 946 1780
refl 1760
law 1782
subst 1767 1759 942 1781 1783
subst 1766 1111 942 1113 1784
subst 1765 1760 942 1785 1783
= 1763 1048
= 363 1
= 363 762
= 362 1
= 362 1151
refl 1756
law 1792
subst 1791 278 0 1198 1793
subst 1790 1145 157 1150 1794
subst 1790 157 0 758 1795
refl 1757
law 1797
subst 1789 1756 0 1796 1798
subst 1788 157 0 758 1799
refl 1758
law 1801
subst 1787 1757 0 1800 1802
subst 1764 1018 945 1047 1803
subst 1764 945 942 946 1804
subst 1764 942 1760 1786 1805
mp 1761 1762 1806
intro 1807
intro 1808
mp 378 1755 1809
intro 1810
mp 381 751 1811
mp 197 751 882
mp 162 1813 770
intro 1814
intro 1815
intro 1816
mp 393 751 1817
+ 283 0
= 1819 280
spec 384 0 751
= 1819 1
= 1 280
subst 1823 280 0 1227 1225
= 1819 762
refl 1819
law 1826
subst 1825 283 0 1212 1827
subst 1822 157 0 758 1828
subst 1822 0 280 1824 1829
mp 1820 1821 1830
intro 1831
intro 1832
mp 394 1818 1833
intro 1834
mp 397 751 1835
mp 177 1813 833
intro 1837
intro 1838
intro 1839
mp 409 751 1840
+ 305 51
= 1842 302
spec 400 51 751
= 1842 1
= 1842 825
refl 1842
law 1847
subst 1846 305 0 1293 1848
subst 1845 173 51 821 1849
subst 1845 51 302 1279 1850
mp 1843 1844 1851
intro 1852
intro 1853
mp 410 1841 1854
intro 1855
mp 413 751 1856
= 322 325
s 322
+ 1859 1
= 1860 325
imp 1861 83
all 1862
imp 1863 83
= 1860 5
imp 1865 83
all 1866
imp 1867 83
imp 1477 83
imp 1868 1869
spec 125 322 751
spec 1870 325 1871
+ 1859 0
= 1873 325
spec 1862 0 751
= 1873 1
= 1873 762
= 1859 129
refl 1859
law 1879
subst 1878 322 0 1489 1880
refl 1873
law 1882
subst 1877 1859 51 1881 1883
subst 1876 163 51 876 1884
subst 1876 51 325 1475 1885
mp 1874 1875 1886
intro 1887
mp 1864 1872 1888
= 323 5
imp 1890 83
all 1891
imp 1892 83
= 8 322
imp 1894 83
all 1895
imp 1896 83
imp 1897 1477
imp 1893 1898
spec 146 322 751
spec 1899 325 1900
= 323 1859
imp 1902 83
all 1903
imp 1904 83
imp 1868 1893
imp 1905 1906
= 323 17
imp 1908 83
all 1909
imp 1910 83
imp 92 1893
imp 1911 1912
all 1913
spec 109 322 751
spec 1914 1859 1915
spec 1907 325 1916
spec 86 322 751
mp 1905 1917 1918
mp 1864 1919 1888
mp 329 1901 1920
mp 418 1921 751
mp 1858 1889 1922
intro 1923
mp 418 1924 751
intro 1925
dne 1926
intro 1927
mp 425 751 1928
= 157 173
= 1347 173
imp 1931 83
all 1932
imp 1933 83
spec 1358 173 1359
= 1361 173
spec 1932 0 751
subst 1364 51 173 824 1373
mp 1936 1937 1938
intro 1939
mp 1934 1935 1940
spec 1387 173 1388
spec 1395 173 1404
mp 1393 1943 1406
mp 1934 1944 1940
mp 177 1942 1945
mp 206 1946 751
mp 1930 1941 1947
intro 1948
mp 206 751 751
intro 1950
intro 1951
mp 422 751 1952
intro 1953
dne 1954
mp 206 1949 1955
intro 1956
mp 419 751 1952
intro 1958
dne 1959
mp 206 1949 1960
intro 1961
mp 420 1962 751
intro 1963
dne 1964
intro 1965
mp 421 751 1966
mp 423 1957 1967
intro 1968
mp 424 1969 751
intro 1970
dne 1971
intro 1972
mp 426 1929 1973
intro 1974
mp 429 751 1975
mp 239 1813 1057
intro 1977
intro 1978
intro 1979
mp 441 751 1980
+ 1502 932
= 1982 1505
spec 432 932 751
+ 346 938
= 1985 1
= 1985 1048
refl 1982
law 1988
subst 1987 1502 0 1625 1989
subst 1986 1018 945 1047 1990
subst 1986 945 942 946 1991
subst 1986 942 1505 1610 1992
mp 1983 1984 1993
intro 1994
intro 1995
mp 442 1981 1996
intro 1997
mp 445 751 1998
= 1757 1760
s 363
+ 2001 1
= 2002 366
imp 2003 83
all 2004
imp 2005 83
+ 278 1513
+ 2007 0
s 2008
+ 2009 1
= 2010 5
imp 2011 83
all 2012
imp 2013 83
imp 1788 83
imp 2014 2015
spec 125 1757 751
spec 2016 1760 2017
s 1757
+ 2019 941
= 2020 1760
spec 2004 941 751
+ 2001 950
= 2023 1
= 2023 1611
= 2001 129
refl 2019
law 2027
subst 2026 1757 0 1800 2028
refl 2020
law 2030
subst 2025 2019 51 2029 2031
subst 2024 942 1760 1786 2032
mp 2021 2022 2033
intro 2034
mp 2006 2018 2035
+ 2008 1
= 2037 5
imp 2038 83
all 2039
imp 2040 83
= 8 2008
imp 2042 83
all 2043
imp 2044 83
imp 2045 1788
imp 2041 2046
spec 146 1757 751
spec 2047 1760 2048
= 364 2001
imp 2050 83
all 2051
imp 2052 83
= 2037 2009
imp 2054 83
all 2055
imp 2056 83
imp 2014 2041
imp 2057 2058
+ 278 1661
+ 2060 0
+ 2061 1
= 2062 17
imp 2063 83
all 2064
imp 2065 83
= 2062 5
imp 2067 83
all 2068
imp 2069 83
imp 92 2070
imp 2066 2071
all 2072
spec 109 1757 751
spec 2073 2019 2074
spec 2059 1760 2075
spec 86 1757 751
mp 2053 2076 2077
mp 2006 2078 2035
mp 370 2049 2079
mp 450 2080 751
mp 2000 2036 2081
intro 2082
mp 450 2083 751
intro 2084
dne 2085
intro 2086
mp 457 751 2087
= 157 935
= 1347 235
imp 2090 83
all 2091
imp 2092 83
spec 1358 935 1359
= 1702 935
spec 2091 941 751
subst 1706 942 935 1017 1710
mp 2095 2096 2097
intro 2098
mp 2093 2094 2099
spec 1387 935 1388
spec 1395 935 1404
mp 1393 2102 1406
mp 2093 2103 2099
mp 239 2101 2104
mp 268 2105 751
mp 2089 2100 2106
intro 2107
mp 268 751 751
intro 2109
intro 2110
mp 454 751 2111
intro 2112
dne 2113
mp 268 2108 2114
intro 2115
mp 451 751 1952
intro 2117
dne 2118
mp 206 1949 2119
intro 2120
mp 452 2121 751
intro 2122
dne 2123
intro 2124
mp 453 751 2125
mp 455 2116 2126
intro 2127
mp 456 2128 751
intro 2129
dne 2130
intro 2131
mp 458 2088 2132
intro 2133
mp 461 751 2134
= 939 235
spec 475 938 751
+ 931 17
+ 157 2138
= 2139 1
= 1 473
= 473 1
+ 0 1538
spec 3 1538 751
= 473 2
= 462 1
+ 51 17
+ 2147 51
= 2148 1
+ 17 51
+ 51 2150
= 2151 941
= 25 42
spec 15 5 751
spec 2153 51 2154
refl 955
law 2156
subst 2152 954 950 2155 2157
+ 2147 1
+ 51 25
= 2159 2160
spec 965 5 966
spec 2161 51 2162
subst 2149 955 1538 2158 2163
s 950
= 1 2148
+ 2147 0
s 2167
= 2168 129
add0 950
law 2170
refl 975
law 2172
subst 2169 974 950 2171 2173
addS 950 0
law 2175
subst 2149 975 2165 2174 2176
refl 951
law 2178
subst 2166 951 2165 2177 2179
= 462 129
= 117 1
= 1 2150
= 2150 1
+ 17 0
s 2185
= 2186 129
add0 5
law 2188
refl 994
law 2190
subst 2187 993 5 2189 2191
addS 5 0
law 2193
subst 2184 994 6 2192 2194
refl 954
law 2196
subst 2183 954 6 2195 2197
subst 2182 954 950 2155 2198
refl 216
law 2200
subst 2181 6 950 2199 2201
subst 2146 2165 951 2180 2202
subst 2146 951 1538 2164 2203
refl 235
law 2205
subst 2145 216 1538 2204 2206
subst 2142 2143 1538 2144 2207
subst 2141 235 1538 2208 2206
+ 0 2138
= 2210 2
= 2138 1
+ 1022 5
spec 1024 5 1025
= 2138 42
refl 938
law 2216
subst 2215 931 1022 1040 2217
subst 2212 2213 1538 2214 2218
refl 1019
law 2220
subst 2211 938 1538 2219 2221
+ 1 2138
= 2139 2223
refl 939
law 2225
subst 2224 157 0 758 2226
subst 2140 1019 2143 2222 2227
subst 2140 2143 1538 2144 2228
subst 2140 1538 235 2209 2229
mp 2136 2137 2230
intro 2231
mp 477 751 2232
mp 162 2233 770
intro 2234
mp 479 751 2235
mp 83 871 2236
intro 2237
mp 480 2238 751
intro 2239
dne 2240
intro 2241
intro 2242
mp 490 751 2243
* 216 0
+ 2245 149
+ 2246 0
+ 2247 0
+ 149 2245
+ 2249 0
= 2248 2250
spec 470 0 751
+ 465 0
= 2253 1
= 1 468
= 468 1
= 468 762
= 467 1
+ 0 2245
+ 0 463
= 2260 2
= 463 1
* 1538 0
mul0 1538
law 2264
* 1 0
= 463 2266
refl 2245
law 2268
subst 2267 216 1538 2204 2269
subst 2262 2263 0 2265 2270
refl 2259
law 2272
subst 2261 2245 0 2271 2273
+ 1 463
= 467 2275
refl 2249
law 2277
subst 2276 149 0 788 2278
subst 2258 2259 157 2274 2279
subst 2258 157 0 758 2280
refl 2250
law 2282
subst 2257 2249 0 2281 2283
subst 2256 157 0 758 2284
subst 2255 2250 0 2285 2283
= 2253 762
= 465 1
= 465 762
= 464 1
= 464 792
refl 2246
law 2292
subst 2291 2245 0 2271 2293
subst 2290 785 157 791 2294
subst 2290 157 0 758 2295
refl 2247
law 2297
subst 2289 2246 0 2296 2298
subst 2288 157 0 758 2299
refl 2248
law 2301
subst 2287 2247 0 2300 2302
subst 2254 157 0 758 2303
subst 2254 0 2250 2286 2304
mp 2251 2252 2305
intro 2306
intro 2307
mp 491 2244 2308
intro 2309
mp 494 751 2310
+ 148 2245
+ 2312 0
* 216 51
+ 2314 149
+ 2315 0
= 2313 2316
s 500
+ 2318 1
= 2319 497
imp 2320 83
all 2321
imp 2322 83
* 1660 0
+ 148 2324
+ 2325 0
s 2326
+ 2327 1
= 2328 5
imp 2329 83
all 2330
imp 2331 83
= 500 1
imp 2333 83
imp 2332 2334
spec 125 2313 751
spec 2335 2316 2336
s 2313
+ 2338 950
= 2339 2316
spec 2321 950 751
+ 2318 2147
= 2342 1
= 1 497
= 497 1
+ 1538 0
add0 1538
law 2347
= 497 762
= 496 1
+ 51 2147
+ 2351 149
+ 2351 1
= 2352 2353
refl 1539
law 2355
subst 2354 149 0 788 2356
= 496 792
= 495 1
* 1538 51
* 2351 51
= 2361 1
* 950 51
+ 300 2363
* 2147 51
+ 300 2365
= 2366 1
+ 51 2363
+ 51 2365
= 2369 941
= 2365 1
* 5 51
+ 300 2372
* 17 51
+ 300 2374
= 2375 1
+ 51 2372
+ 51 2374
= 2378 941
spec 53 5 751
refl 2377
law 2381
subst 2379 2372 5 2380 2382
+ 1 2374
= 2375 2384
refl 2373
law 2386
subst 2385 300 51 1269 2387
subst 2376 2377 950 2383 2388
* 2147 1
+ 55 70
= 2390 2391
* 950 1
+ 55 59
= 2393 2394
all 2395
spec 80 51 751
spec 2396 5 2397
spec 2392 51 2398
subst 2371 2373 950 2389 2399
refl 2368
law 2401
subst 2370 2363 950 2400 2402
+ 1 2365
= 2366 2404
refl 2364
law 2406
subst 2405 300 51 1269 2407
subst 2367 2368 1538 2403 2408
* 2351 1
+ 55 2390
= 2410 2411
spec 2396 950 2397
spec 2412 51 2413
subst 2362 2364 1538 2409 2414
= 495 52
refl 2314
law 2417
subst 2416 216 1538 2204 2418
subst 2359 2360 1538 2415 2419
refl 2315
law 2421
subst 2358 2314 1538 2420 2422
subst 2350 1539 2346 2357 2423
subst 2350 2346 1538 2348 2424
refl 2316
law 2426
subst 2349 2315 1538 2425 2427
subst 2345 2346 1538 2348 2428
subst 2344 2316 1538 2429 2427
+ 1 2147
= 2342 2431
= 2318 129
= 500 762
= 499 1
= 499 2275
refl 2312
law 2437
subst 2436 148 0 848 2438
subst 2435 2259 157 2274 2439
subst 2435 157 0 758 2440
refl 2313
law 2442
subst 2434 2312 0 2441 2443
subst 2333 157 0 758 2444
refl 2338
law 2446
subst 2433 2313 0 2445 2447
refl 2339
law 2449
subst 2432 2338 51 2448 2450
subst 2343 1538 2316 2430 2451
mp 2340 2341 2452
intro 2453
mp 2323 2337 2454
+ 2326 1
= 2456 5
imp 2457 83
all 2458
imp 2459 83
= 8 2326
imp 2461 83
all 2462
imp 2463 83
imp 2464 2333
imp 2460 2465
spec 146 2313 751
spec 2466 2316 2467
= 602 2318
imp 2469 83
all 2470
imp 2471 83
= 2456 2327
imp 2473 83
all 2474
imp 2475 83
imp 2332 2460
imp 2476 2477
v n4
s 2479
s 2480
* 2481 0
+ 148 2482
+ 2483 0
+ 2484 1
= 2485 17
imp 2486 83
all 2487
imp 2488 83
= 2485 5
imp 2490 83
all 2491
imp 2492 83
imp 92 2493
imp 2489 2494
all 2495
spec 109 2313 751
spec 2496 2338 2497
spec 2478 2316 2498
spec 86 2313 751
mp 2472 2499 2500
mp 2323 2501 2454
mp 606 2468 2502
mp 504 2503 751
mp 2317 2455 2504
intro 2505
mp 504 2506 751
intro 2507
dne 2508
intro 2509
mp 511 751 2510
= 157 225
= 1347 481
imp 2513 83
all 2514
imp 2515 83
spec 1358 225 1359
= 1705 225
spec 2514 950 751
+ 1346 2147
= 2520 1
= 1 481
= 481 1
= 481 762
refl 225
law 2525
subst 2524 216 1538 2204 2526
subst 2523 2346 1538 2348 2527
subst 2522 225 1538 2528 2526
= 2520 2431
refl 1705
law 2531
subst 2530 1346 51 1369 2532
subst 2521 1538 225 2529 2533
mp 2518 2519 2534
intro 2535
mp 2516 2517 2536
spec 1387 225 1388
spec 1395 225 1404
mp 1393 2539 1406
mp 2516 2540 2536
mp 593 2538 2541
mp 486 2542 751
mp 2512 2537 2543
intro 2544
mp 486 751 751
intro 2546
intro 2547
mp 508 751 2548
intro 2549
dne 2550
mp 486 2545 2551
intro 2552
mp 505 751 1415
intro 2554
dne 2555
mp 168 1412 2556
intro 2557
mp 506 2558 751
intro 2559
dne 2560
intro 2561
mp 507 751 2562
mp 509 2553 2563
intro 2564
mp 510 2565 751
intro 2566
dne 2567
intro 2568
mp 512 2511 2569
intro 2570
mp 515 751 2571
mp 197 2233 882
intro 2573
mp 526 751 2574
mp 83 871 2575
intro 2576
mp 527 2577 751
intro 2578
dne 2579
intro 2580
intro 2581
mp 531 751 2582
+ 2245 148
+ 2584 0
+ 2585 938
+ 149 2314
+ 2587 0
= 2586 2588
spec 522 938 751
+ 517 2138
= 2591 1
= 1 520
= 520 1
= 520 762
= 519 1
+ 0 2314
+ 0 495
= 2598 2
refl 2597
law 2600
subst 2599 2314 1538 2420 2601
+ 1 495
= 519 2603
refl 2587
law 2605
subst 2604 149 0 788 2606
subst 2596 2597 2143 2602 2607
subst 2596 2143 1538 2144 2608
refl 2588
law 2610
subst 2595 2587 1538 2609 2611
subst 2594 2346 1538 2348 2612
subst 2593 2588 1538 2613 2611
= 2591 2223
= 517 1
= 517 762
= 516 1
= 516 907
refl 2584
law 2620
subst 2619 2245 0 2271 2621
subst 2618 902 157 906 2622
subst 2618 157 0 758 2623
refl 2585
law 2625
subst 2617 2584 0 2624 2626
subst 2616 157 0 758 2627
refl 2586
law 2629
subst 2615 2585 0 2628 2630
subst 2592 1019 2143 2222 2631
subst 2592 2143 1538 2144 2632
subst 2592 1538 2588 2614 2633
mp 2589 2590 2634
intro 2635
intro 2636
mp 532 2583 2637
intro 2638
mp 535 751 2639
+ 1063 2245
+ 2641 0
* 216 934
+ 2643 149
+ 2644 0
= 2642 2645
s 541
+ 2647 1
= 2648 538
imp 2649 83
all 2650
imp 2651 83
+ 1513 2324
+ 2653 0
s 2654
+ 2655 1
= 2656 5
imp 2657 83
all 2658
imp 2659 83
= 541 1
imp 2661 83
imp 2660 2662
spec 125 2642 751
spec 2663 2645 2664
s 2642
s 931
* 931 5
+ 2667 2668
+ 2669 59
* 931 1
+ 2670 2671
+ 2666 2672
= 2673 2645
spec 2650 2672 751
* 931 17
+ 2667 2676
+ 2677 69
+ 2678 2668
+ 2647 2679
= 2680 1
+ 5 5
+ 64 2682
+ 1 2683
+ 1 2684
+ 51 2685
+ 51 2686
+ 51 2687
+ 51 2688
= 1 538
= 538 1
+ 2689 0
add0 2689
law 2693
= 538 762
= 537 1
+ 2689 149
* 5 17
+ 17 17
+ 2698 2699
+ 5 2700
+ 5 2701
+ 51 2702
+ 51 2703
+ 51 2704
+ 51 2705
+ 2706 149
+ 2706 1
= 2707 2708
refl 2697
law 2710
subst 2709 149 0 788 2711
= 537 792
= 536 1
* 1538 942
* 2351 1538
= 2716 1
+ 51 2684
+ 51 2718
+ 942 2719
+ 51 2701
+ 51 2721
+ 1538 2722
= 2723 1
+ 941 2719
+ 51 2725
+ 950 2722
+ 51 2727
= 2728 941
= 2727 1
+ 1 2719
+ 51 2731
+ 5 2722
+ 51 2733
= 2734 941
= 2733 1
+ 1 2718
+ 51 2737
+ 5 2721
+ 51 2739
= 2740 941
+ 5 941
= 2742 963
spec 34 1 751
spec 33 51 2744
spec 2743 2684 2745
refl 2738
law 2747
subst 2741 2737 2686 2746 2748
spec 2743 2718 2745
subst 2736 2738 2687 2749 2750
refl 2732
law 2752
subst 2735 2731 2687 2751 2753
spec 964 2719 967
subst 2730 2732 2688 2754 2755
refl 2726
law 2757
subst 2729 2725 2688 2756 2758
+ 51 962
= 1540 2760
spec 965 941 966
spec 2761 2719 2762
subst 2724 2726 2689 2759 2763
* 950 942
+ 1547 2765
* 2147 1538
+ 1548 2767
= 2768 1
+ 942 2765
+ 1538 2767
= 2771 1540
= 2767 1
+ 942 2683
+ 1538 2700
= 2775 1
+ 941 2683
+ 51 2777
+ 950 2700
+ 51 2779
= 2780 941
spec 964 2683 967
refl 2778
law 2783
subst 2781 2777 2718 2782 2784
spec 2761 2683 2762
subst 2776 2778 2719 2785 2786
* 5 942
+ 1547 2788
* 17 1538
+ 1548 2790
= 2791 1
+ 942 2788
+ 1538 2790
= 2794 1540
= 2790 1
+ 64 5
+ 5 2797
+ 2698 1
+ 17 2799
+ 2698 25
= 2800 2801
+ 96 8
+ 5 97
= 2803 2804
all 2805
spec 34 5 751
spec 2806 64 2807
spec 2802 5 2808
* 5 941
+ 2372 2810
* 17 950
+ 2374 2812
= 2813 1
+ 5 2810
+ 17 2812
= 2816 25
= 2812 1
+ 5 64
spec 2153 64 2154
+ 2372 59
+ 2374 69
= 2822 1
+ 5 59
+ 17 69
= 2825 25
* 1 17
= 70 2827
spec 66 5 751
spec 2828 1 2829
refl 2824
law 2831
subst 2826 59 64 2830 2832
+ 1 69
= 2822 2834
refl 2821
law 2836
subst 2835 2372 5 2380 2837
subst 2823 2824 2819 2833 2838
* 17 941
+ 2374 70
= 2840 2841
* 96 8
* 96 5
* 96 1
+ 2844 2845
= 2843 2846
all 2847
spec 74 5 751
spec 2848 51 2849
spec 2842 1 2850
subst 2818 2821 2819 2839 2851
subst 2818 2819 2797 2820 2852
refl 2815
law 2854
subst 2817 2810 2797 2853 2855
+ 1 2812
= 2813 2857
refl 2811
law 2859
subst 2858 2372 5 2380 2860
subst 2814 2815 2798 2856 2861
spec 2842 941 2850
subst 2796 2811 2798 2862 2863
subst 2796 2798 2683 2809 2864
refl 2793
law 2866
subst 2795 2788 2683 2865 2867
+ 1 2790
= 2791 2869
refl 2789
law 2871
subst 2870 1547 942 1595 2872
subst 2792 2793 2774 2868 2873
spec 2392 942 2398
subst 2773 2789 2774 2874 2875
subst 2773 2774 2719 2787 2876
refl 2770
law 2878
subst 2772 2765 2719 2877 2879
+ 1 2767
= 2768 2881
refl 2766
law 2883
subst 2882 1547 942 1595 2884
subst 2769 2770 2720 2880 2885
spec 2412 942 2413
subst 2717 2766 2720 2886 2887
subst 2717 2720 2689 2764 2888
* 1538 934
* 2351 216
= 2891 2410
refl 2890
law 2893
subst 2892 934 942 1012 2894
* 1 216
= 536 2896
refl 2643
law 2898
subst 2897 216 1538 2204 2899
subst 2714 2890 2715 2895 2900
subst 2714 2715 2689 2889 2901
refl 2644
law 2903
subst 2713 2643 2689 2902 2904
subst 2696 2697 2692 2712 2905
subst 2696 2692 2689 2694 2906
refl 2645
law 2908
subst 2695 2644 2689 2907 2909
subst 2691 2692 2689 2694 2910
subst 2690 2645 2689 2911 2909
+ 51 2672
+ 51 2679
= 2914 941
= 2679 1
+ 51 2683
+ 51 2917
+ 51 2918
+ 1 1
+ 2919 2920
+ 51 2700
+ 51 2922
+ 51 2923
+ 2924 2682
= 2925 1
+ 2918 2920
+ 51 2927
+ 2923 2682
+ 51 2929
= 2930 941
= 2929 1
+ 2917 2920
+ 51 2933
+ 2922 2682
+ 51 2935
= 2936 941
= 2935 1
+ 2683 2920
+ 51 2939
+ 2700 2682
+ 51 2941
= 2942 941
= 2941 1
+ 1 2682
+ 1 2945
+ 64 2946
+ 5 2699
+ 5 2948
+ 2698 2949
= 2950 1
+ 64 2945
+ 1 2952
+ 2698 2948
+ 5 2954
= 2955 8
+ 2698 8
+ 5 2799
= 2957 2958
* 17 96
+ 2960 8
+ 2960 1
+ 5 2962
= 2961 2963
all 2964
spec 34 64 751
spec 2965 1 2966
spec 2959 2682 2967
refl 2953
law 2969
subst 2956 2952 2684 2968 2970
spec 2959 2945 2967
subst 2951 2953 2685 2971 2972
+ 2682 2920
+ 64 2974
+ 2699 2682
+ 2698 2976
= 2977 2799
= 2976 1
+ 1 13
+ 5 2980
+ 5 17
+ 5 2982
+ 17 2983
= 2984 1
+ 5 13
+ 1 2986
+ 17 2982
+ 5 2988
= 2989 8
spec 2806 1 2807
spec 32 5 2991
refl 2987
law 2993
subst 2990 2986 2945 2992 2994
spec 32 13 2991
subst 2985 2987 2946 2995 2996
+ 5 2920
+ 5 2998
+ 17 2682
+ 17 3000
= 3001 25
= 3000 1
+ 1 8
+ 5 18
= 3005 8
spec 2153 1 2154
refl 3004
law 3008
subst 3006 8 13 3007 3009
spec 32 1 2991
subst 3003 3004 2980 3010 3011
refl 2999
law 3013
subst 3002 2998 2980 3012 3014
+ 2699 1
+ 17 25
= 3016 3017
+ 96 5
+ 3019 1
= 3020 2803
all 3021
spec 23 5 751
spec 3022 5 3023
spec 3018 2920 3024
subst 2979 2999 2981 3015 3025
subst 2979 2981 2946 2997 3026
refl 2975
law 3028
subst 2978 2974 2946 3027 3029
+ 2700 1
+ 2698 3016
= 3031 3032
+ 2960 5
+ 3034 1
= 3035 2961
all 3036
spec 23 64 751
spec 3037 2682 3038
spec 3033 2920 3039
subst 2944 2975 2947 3030 3040
subst 2944 2947 2685 2973 3041
refl 2940
law 3043
subst 2943 2939 2685 3042 3044
+ 2922 1
+ 51 3031
= 3046 3047
spec 965 2683 966
spec 3048 2920 3049
subst 2938 2940 2686 3045 3050
refl 2934
law 3052
subst 2937 2933 2686 3051 3053
+ 2923 1
+ 51 3046
= 3055 3056
spec 965 2917 966
spec 3057 2920 3058
subst 2932 2934 2687 3054 3059
refl 2928
law 3061
subst 2931 2927 2687 3060 3062
+ 2924 1
+ 51 3055
= 3064 3065
spec 965 2918 966
spec 3066 2920 3067
subst 2926 2928 2688 3063 3068
+ 2919 2671
+ 2924 2668
= 3071 3064
= 2668 1
* 1022 1
* 1022 5
= 3075 1
+ 55 55
+ 1560 1560
= 3078 1
+ 1 55
+ 5 1560
= 3081 8
refl 3080
law 3083
subst 3082 55 1 1566 3084
= 3078 1570
refl 3077
law 3087
subst 3086 55 1 1566 3088
subst 3079 3080 2920 3085 3089
= 3074 3077
spec 2396 51 2397
spec 3091 1 3092
subst 3076 3077 2920 3090 3093
= 2668 64
refl 2671
law 3096
subst 3095 931 1022 1040 3097
subst 3073 3074 2920 3094 3098
refl 3070
law 3100
subst 3072 2671 2920 3099 3101
+ 1 2668
= 2679 3103
= 2678 1
+ 51 2682
+ 51 3106
+ 51 3107
+ 3108 64
+ 51 2699
+ 51 3110
+ 51 3111
+ 3112 2698
= 3113 1
+ 3107 64
+ 51 3115
+ 3111 2698
+ 51 3117
= 3118 941
= 3117 1
+ 3106 64
+ 51 3121
+ 3110 2698
+ 51 3123
= 3124 941
= 3123 1
+ 2682 64
+ 51 3127
+ 2699 2698
+ 51 3129
= 3130 941
= 3129 1
+ 5 2819
+ 17 2698
+ 17 3134
= 3135 25
refl 3133
law 3137
subst 3136 2819 2797 2820 3138
spec 3018 64 3024
subst 3132 3133 2798 3139 3140
subst 3132 2798 2683 2809 3141
refl 3128
law 3143
subst 3131 3127 2683 3142 3144
+ 3110 1
+ 51 3016
= 3146 3147
spec 965 2682 966
spec 3148 64 3149
subst 3126 3128 2917 3145 3150
refl 3122
law 3152
subst 3125 3121 2917 3151 3153
+ 3111 1
+ 51 3146
= 3155 3156
spec 965 3106 966
spec 3157 64 3158
subst 3120 3122 2918 3154 3159
refl 3116
law 3161
subst 3119 3115 2918 3160 3162
+ 3112 1
+ 51 3155
= 3164 3165
spec 965 3107 966
spec 3166 64 3167
subst 3114 3116 2919 3163 3168
+ 3108 59
+ 3112 69
= 3171 3164
refl 3170
law 3173
subst 3172 59 64 2830 3174
= 2678 2834
= 2677 1
+ 51 1022
+ 3178 2682
+ 3178 2699
= 3180 1
+ 1022 2682
+ 51 3182
+ 1022 2699
+ 51 3184
= 3185 941
spec 1024 2682 1025
refl 3183
law 3188
subst 3186 3182 3107 3187 3189
+ 3178 1
+ 51 1023
= 3191 3192
spec 965 1022 966
spec 3193 2682 3194
subst 3181 3183 3108 3190 3195
+ 3178 2668
+ 3178 2676
= 3198 3191
= 2676 1
* 1022 17
= 3201 1
* 51 17
+ 3203 3203
= 3204 1
+ 17 3203
= 3206 25
spec 56 5 751
refl 3081
law 3209
subst 3207 1560 5 3208 3210
+ 1 3203
= 3204 3212
refl 3078
law 3214
subst 3213 1560 5 3208 3215
subst 3205 3081 2682 3211 3216
spec 3091 5 3092
subst 3202 3078 2682 3217 3218
= 2676 2827
refl 2668
law 3221
subst 3220 931 1022 1040 3222
subst 3200 3075 2682 3219 3223
refl 3197
law 3225
subst 3199 2668 2682 3224 3226
+ 1 2676
= 2677 3228
= 2667 1
+ 1022 51
spec 1024 51 1025
s 1022
= 1 3231
= 3231 1
+ 1022 0
s 3236
= 3237 129
add0 1022
law 3239
refl 3237
law 3241
subst 3238 3236 1022 3240 3242
addS 1022 0
law 3244
subst 3235 3237 3233 3243 3245
refl 3231
law 3247
subst 3234 3231 3233 3246 3248
= 2667 129
refl 2667
law 3251
subst 3250 931 1022 1040 3252
subst 3230 3233 3231 3249 3253
subst 3230 3231 3178 3232 3254
refl 2669
law 3256
subst 3229 2667 3178 3255 3257
subst 3177 3197 3179 3227 3258
subst 3177 3179 3108 3196 3259
refl 2670
law 3261
subst 3176 2669 3108 3260 3262
subst 3105 3170 3109 3175 3263
subst 3105 3109 2919 3169 3264
refl 2672
law 3266
subst 3104 2670 2919 3265 3267
subst 2916 3070 2921 3102 3268
subst 2916 2921 2688 3069 3269
refl 2913
law 3271
subst 2915 2672 2688 3270 3272
+ 1 2679
= 2680 3274
= 2647 129
= 541 762
= 540 1
= 540 2275
refl 2641
law 3280
subst 3279 1063 0 1083 3281
subst 3278 2259 157 2274 3282
subst 3278 157 0 758 3283
refl 2642
law 3285
subst 3277 2641 0 3284 3286
subst 2661 157 0 758 3287
refl 2666
law 3289
subst 3276 2642 0 3288 3290
refl 2673
law 3292
subst 3275 2666 51 3291 3293
subst 2681 2913 2689 3273 3294
subst 2681 2689 2645 2912 3295
mp 2674 2675 3296
intro 3297
mp 2652 2665 3298
+ 2654 1
= 3300 5
imp 3301 83
all 3302
imp 3303 83
= 8 2654
imp 3305 83
all 3306
imp 3307 83
imp 3308 2661
imp 3304 3309
spec 146 2642 751
spec 3310 2645 3311
= 634 2647
imp 3313 83
all 3314
imp 3315 83
= 3300 2655
imp 3317 83
all 3318
imp 3319 83
imp 2660 3304
imp 3320 3321
+ 1661 2482
+ 3323 0
+ 3324 1
= 3325 17
imp 3326 83
all 3327
imp 3328 83
= 3325 5
imp 3330 83
all 3331
imp 3332 83
imp 92 3333
imp 3329 3334
all 3335
spec 109 2642 751
spec 3336 2666 3337
spec 3322 2645 3338
spec 86 2642 751
mp 3316 3339 3340
mp 2652 3341 3298
mp 638 3312 3342
mp 545 3343 751
mp 2646 3299 3344
intro 3345
mp 545 3346 751
intro 3347
dne 3348
intro 3349
mp 552 751 3350
mp 549 751 2548
intro 3352
dne 3353
mp 486 2545 3354
intro 3355
mp 546 751 1725
intro 3357
dne 3358
mp 230 1722 3359
intro 3360
mp 547 3361 751
intro 3362
dne 3363
intro 3364
mp 548 751 3365
mp 550 3356 3366
intro 3367
mp 551 3368 751
intro 3369
dne 3370
intro 3371
mp 553 3351 3372
intro 3373
mp 556 751 3374
mp 259 2233 1122
intro 3376
mp 567 751 3377
mp 83 871 3378
intro 3379
mp 568 3380 751
intro 3381
dne 3382
intro 3383
intro 3384
mp 572 751 3385
+ 2245 1063
+ 3387 0
s 2667
+ 3389 2668
+ 3390 59
+ 3391 2671
+ 3388 3392
+ 149 2643
+ 3394 0
= 3393 3395
spec 563 3392 751
+ 3389 2676
+ 3398 69
+ 3399 2668
+ 558 3400
= 3401 1
= 1 561
= 561 1
= 561 762
= 560 1
+ 0 2689
spec 3 2689 751
+ 0 2643
+ 0 536
= 3410 2
refl 3409
law 3412
subst 3411 2643 2689 2902 3413
+ 1 536
= 560 3415
refl 3394
law 3417
subst 3416 149 0 788 3418
subst 3406 3409 3407 3414 3419
subst 3406 3407 2689 3408 3420
refl 3395
law 3422
subst 3405 3394 2689 3421 3423
subst 3404 2692 2689 2694 3424
subst 3403 3395 2689 3425 3423
+ 0 3392
+ 0 3400
= 3428 2
= 3400 1
+ 51 2919
+ 3431 2920
+ 51 2924
+ 3433 2682
= 3434 1
+ 51 2921
+ 51 2925
= 3437 941
refl 3436
law 3439
subst 3438 2921 2688 3069 3440
+ 3433 1
+ 51 3064
= 3442 3443
spec 965 2919 966
spec 3444 2920 3445
subst 3435 3436 2689 3441 3446
+ 3431 2671
+ 3433 2668
= 3449 3442
refl 3448
law 3451
subst 3450 2671 2920 3099 3452
= 3400 3103
= 3399 1
+ 51 3108
+ 3456 64
+ 51 3112
+ 3458 2698
= 3459 1
+ 51 3109
+ 51 3113
= 3462 941
refl 3461
law 3464
subst 3463 3109 2919 3169 3465
+ 3458 1
+ 51 3164
= 3467 3468
spec 965 3108 966
spec 3469 64 3470
subst 3460 3461 3431 3466 3471
+ 3456 59
+ 3458 69
= 3474 3467
refl 3473
law 3476
subst 3475 59 64 2830 3477
= 3399 2834
= 3398 1
+ 51 3178
+ 3481 2682
+ 3481 2699
= 3483 1
+ 51 3179
+ 51 3180
= 3486 941
refl 3485
law 3488
subst 3487 3179 3108 3196 3489
+ 3481 1
+ 51 3191
= 3491 3492
spec 965 3178 966
spec 3493 2682 3494
subst 3484 3485 3456 3490 3495
+ 3481 2668
+ 3481 2676
= 3498 3491
refl 3497
law 3500
subst 3499 2668 2682 3224 3501
= 3398 3228
= 3389 1
+ 3178 51
= 3505 1
+ 51 3231
= 3507 941
refl 3507
law 3509
subst 3508 3231 3178 3232 3510
spec 3193 51 3194
subst 3506 3507 3481 3511 3512
s 3178
= 1 3505
+ 3178 0
s 3516
= 3517 129
add0 3178
law 3519
refl 3517
law 3521
subst 3518 3516 3178 3520 3522
addS 3178 0
law 3524
subst 3506 3517 3514 3523 3525
refl 3505
law 3527
subst 3515 3505 3514 3526 3528
= 3389 129
refl 3389
law 3531
subst 3530 2667 3178 3255 3532
subst 3504 3514 3505 3529 3533
subst 3504 3505 3481 3513 3534
refl 3390
law 3536
subst 3503 3389 3481 3535 3537
subst 3480 3497 3482 3502 3538
subst 3480 3482 3456 3496 3539
refl 3391
law 3541
subst 3479 3390 3456 3540 3542
subst 3455 3473 3457 3478 3543
subst 3455 3457 3431 3472 3544
refl 3392
law 3546
subst 3454 3391 3431 3545 3547
subst 3430 3448 3432 3453 3548
subst 3430 3432 2689 3447 3549
refl 3427
law 3551
subst 3429 3392 2689 3550 3552
+ 1 3400
= 3401 3554
= 558 1
= 558 762
= 557 1
= 557 1151
refl 3387
law 3560
subst 3559 2245 0 2271 3561
subst 3558 1145 157 1150 3562
subst 3558 157 0 758 3563
refl 3388
law 3565
subst 3557 3387 0 3564 3566
subst 3556 157 0 758 3567
refl 3393
law 3569
subst 3555 3388 0 3568 3570
subst 3402 3427 3407 3553 3571
subst 3402 3407 2689 3408 3572
subst 3402 2689 3395 3426 3573
mp 3396 3397 3574
intro 3575
intro 3576
mp 573 3386 3577
intro 3578
mp 576 751 3579
= 939 225
spec 591 938 751
subst 2140 1538 225 2529 2229
mp 3581 3582 3583
intro 3584
mp 593 751 3585
mp 162 3586 770
intro 3587
intro 3588
intro 3589
mp 597 751 3590
+ 2250 0
= 3592 2247
spec 579 0 751
+ 468 0
= 3595 1
= 1 465
subst 3597 2247 0 2300 2298
= 3595 762
refl 3592
law 3600
subst 3599 2250 0 2285 3601
subst 3596 157 0 758 3602
subst 3596 0 2247 3598 3603
mp 3593 3594 3604
intro 3605
intro 3606
mp 598 3591 3607
intro 3608
mp 601 751 3609
mp 177 3586 833
intro 3611
intro 3612
intro 3613
mp 613 751 3614
+ 2313 938
= 3616 2316
spec 604 938 751
+ 500 2138
= 3619 1
= 3619 2223
refl 3616
law 3622
subst 3621 2313 0 2445 3623
subst 3620 1019 2143 2222 3624
subst 3620 2143 1538 2144 3625
subst 3620 1538 2316 2430 3626
mp 3617 3618 3627
intro 3628
intro 3629
mp 614 3615 3630
intro 3631
mp 617 751 3632
= 2585 2588
s 517
+ 3635 1
= 3636 520
imp 3637 83
all 3638
imp 3639 83
+ 2324 148
+ 3641 0
s 3642
+ 3643 1
= 3644 5
imp 3645 83
all 3646
imp 3647 83
imp 2616 83
imp 3648 3649
spec 125 2585 751
spec 3650 2588 3651
s 2585
+ 3653 950
= 3654 2588
spec 3638 950 751
+ 3635 2147
= 3657 1
= 3657 2431
= 3635 129
refl 3653
law 3661
subst 3660 2585 0 2628 3662
refl 3654
law 3664
subst 3659 3653 51 3663 3665
subst 3658 1538 2588 2614 3666
mp 3655 3656 3667
intro 3668
mp 3640 3652 3669
+ 3642 1
= 3671 5
imp 3672 83
all 3673
imp 3674 83
= 8 3642
imp 3676 83
all 3677
imp 3678 83
imp 3679 2616
imp 3675 3680
spec 146 2585 751
spec 3681 2588 3682
= 518 3635
imp 3684 83
all 3685
imp 3686 83
= 3671 3643
imp 3688 83
all 3689
imp 3690 83
imp 3648 3675
imp 3691 3692
+ 2482 148
+ 3694 0
+ 3695 1
= 3696 17
imp 3697 83
all 3698
imp 3699 83
= 3696 5
imp 3701 83
all 3702
imp 3703 83
imp 92 3704
imp 3700 3705
all 3706
spec 109 2585 751
spec 3707 3653 3708
spec 3693 2588 3709
spec 86 2585 751
mp 3687 3710 3711
mp 3640 3712 3669
mp 524 3683 3713
mp 622 3714 751
mp 3634 3670 3715
intro 3716
mp 622 3717 751
intro 3718
dne 3719
intro 3720
mp 629 751 3721
mp 626 751 1952
intro 3723
dne 3724
mp 206 1949 3725
intro 3726
= 157 235
= 1347 473
imp 3729 83
all 3730
imp 3731 83
spec 1358 235 1359
= 1705 235
spec 3730 950 751
subst 2521 1538 235 2209 2533
mp 3734 3735 3736
intro 3737
mp 3732 3733 3738
spec 1387 235 1388
spec 1395 235 1404
mp 1393 3741 1406
mp 3732 3742 3738
mp 477 3740 3743
mp 586 3744 751
mp 3728 3739 3745
intro 3746
mp 586 751 751
intro 3748
intro 3749
mp 623 751 3750
intro 3751
dne 3752
mp 586 3747 3753
intro 3754
mp 624 3755 751
intro 3756
dne 3757
intro 3758
mp 625 751 3759
mp 627 3727 3760
intro 3761
mp 628 3762 751
intro 3763
dne 3764
intro 3765
mp 630 3722 3766
intro 3767
mp 633 751 3768
mp 239 3586 1057
intro 3770
intro 3771
intro 3772
mp 645 751 3773
+ 2642 3392
= 3775 2645
spec 636 3392 751
+ 541 3400
= 3778 1
= 3778 3554
refl 3775
law 3781
subst 3780 2642 0 3288 3782
subst 3779 3427 3407 3553 3783
subst 3779 3407 2689 3408 3784
subst 3779 2689 2645 2912 3785
mp 3776 3777 3786
intro 3787
intro 3788
mp 646 3774 3789
intro 3790
mp 649 751 3791
= 3388 3395
s 558
+ 3794 1
= 3795 561
imp 3796 83
all 3797
imp 3798 83
+ 2324 1513
+ 3800 0
s 3801
+ 3802 1
= 3803 5
imp 3804 83
all 3805
imp 3806 83
imp 3556 83
imp 3807 3808
spec 125 3388 751
spec 3809 3395 3810
s 3388
+ 3812 2672
= 3813 3395
spec 3797 2672 751
+ 3794 2679
= 3816 1
= 3816 3274
= 3794 129
refl 3812
law 3820
subst 3819 3388 0 3568 3821
refl 3813
law 3823
subst 3818 3812 51 3822 3824
subst 3817 2913 2689 3273 3825
subst 3817 2689 3395 3426 3826
mp 3814 3815 3827
intro 3828
mp 3799 3811 3829
+ 3801 1
= 3831 5
imp 3832 83
all 3833
imp 3834 83
= 8 3801
imp 3836 83
all 3837
imp 3838 83
imp 3839 3556
imp 3835 3840
spec 146 3388 751
spec 3841 3395 3842
= 559 3794
imp 3844 83
all 3845
imp 3846 83
= 3831 3802
imp 3848 83
all 3849
imp 3850 83
imp 3807 3835
imp 3851 3852
+ 2482 1661
+ 3854 0
+ 3855 1
= 3856 17
imp 3857 83
all 3858
imp 3859 83
= 3856 5
imp 3861 83
all 3862
imp 3863 83
imp 92 3864
imp 3860 3865
all 3866
spec 109 3388 751
spec 3867 3812 3868
spec 3853 3395 3869
spec 86 3388 751
mp 3847 3870 3871
mp 3799 3872 3829
mp 565 3843 3873
mp 654 3874 751
mp 3793 3830 3875
intro 3876
mp 654 3877 751
intro 3878
dne 3879
intro 3880
mp 661 751 3881
mp 658 751 2111
intro 3883
dne 3884
mp 268 2108 3885
intro 3886
mp 655 751 3750
intro 3888
dne 3889
mp 586 3747 3890
intro 3891
mp 656 3892 751
intro 3893
dne 3894
intro 3895
mp 657 751 3896
mp 659 3887 3897
intro 3898
mp 660 3899 751
intro 3900
dne 3901
intro 3902
mp 662 3882 3903
intro 3904
mp 665 3792 3905
intro 3906
mp 668 3769 3907
intro 3908
mp 671 3633 3909
intro 3910
mp 674 3610 3911
intro 3912
mp 677 3580 3913
intro 3914
mp 680 3375 3915
intro 3916
mp 683 2640 3917
intro 3918
mp 686 2572 3919
intro 3920
mp 689 2311 3921
intro 3922
mp 692 2135 3923
intro 3924
mp 695 1999 3925
intro 3926
mp 698 1976 3927
intro 3928
mp 701 1857 3929
intro 3930
mp 704 1836 3931
intro 3932
mp 707 1812 3933
intro 3934
mp 710 1744 3935
intro 3936
mp 713 1500 3937
intro 3938
mp 716 1439 3939
intro 3940
mp 719 1238 3941
intro 3942
mp 722 1174 3943
intro 3944
mp 725 1105 3945
intro 3946
mp 728 930 3947
intro 3948
mp 731 870 3949
intro 3950
mp 734 815 3951
intro 3952
gen 3953
gen 3954
intro 3955
= 118 17
imp 3957 83
all 3958
imp 3959 83
spec 115 5 751
+ 1659 1
= 3962 17
imp 3963 83
all 3964
imp 3965 83
= 3962 5
imp 3967 83
all 3968
imp 3969 83
imp 92 3970
imp 3966 3971
+ 2480 1
= 3973 17
imp 3974 83
all 3975
imp 3976 83
= 3973 5
imp 3978 83
all 3979
imp 3980 83
imp 92 3981
imp 3977 3982
all 3983
spec 109 6 751
spec 3984 1 3985
spec 3972 5 3986
= 17 1
imp 3988 83
imp 3989 3970
imp 105 3990
spec 138 5 751
spec 3991 1 3992
mp 92 3993 751
mp 123 3994 751
mp 122 3987 3995
mp 143 3996 751
mp 3960 3961 3997
intro 3998
dne 3999
intro 4000
intro 4001
gen 4002
gen 4003
mp 147 3956 4004
intro 4005
spec 134 1 751
mp 128 4007 751
= 3973 96
imp 4009 83
all 4010
imp 4011 83
spec 4010 1 751
+ 2480 5
= 4014 1
= 1 96
+ 2479 17
= 1 4017
refl 3019
law 4019
subst 4018 3019 17 751 4020
refl 17
law 4022
subst 4016 17 3019 4021 4023
+ 2479 1
= 4014 4025
= 1 17
refl 5
law 4028
subst 4027 5 129 751 4029
+ 1 96
+ 51 4031
+ 96 129
+ 2479 6
= 1 4034
= 4034 1
+ 96 941
+ 2479 950
= 4038 1
+ 51 97
+ 2479 5
+ 51 4041
= 4042 941
+ 1 2479
= 4025 4044
spec 15 96 751
spec 4045 1 4046
refl 4040
law 4048
subst 4043 97 4031 4047 4049
+ 2479 941
+ 51 4025
= 4051 4052
v n5
+ 4054 8
+ 4054 1
+ 5 4056
= 4055 4057
all 4058
spec 34 96 751
spec 4059 51 4060
spec 4053 1 4061
subst 4039 4040 4032 4050 4062
= 4034 4025
refl 4033
law 4065
subst 4064 129 941 1007 4066
subst 4036 4037 4032 4063 4067
subst 4035 4033 4032 4068 4066
+ 51 96
+ 4070 1
+ 51 2479
+ 4072 5
= 4073 1
+ 4072 1
= 4075 4052
spec 965 96 966
spec 4076 1 4077
subst 4074 4040 4032 4050 4078
= 4014 13
= 2480 1
+ 96 51
spec 4045 51 4046
+ 2479 51
= 1 4084
= 4084 1
+ 96 0
s 4087
+ 2479 0
s 4089
= 4090 129
add0 96
law 4092
refl 4088
law 4094
subst 4091 4087 96 4093 4095
addS 96 0
law 4097
subst 4086 4088 1659 4096 4098
refl 4082
law 4100
subst 4085 4082 1659 4099 4101
subst 4081 4082 4070 4083 4102
refl 3962
law 4104
subst 4080 1659 4070 4103 4105
subst 4015 4071 4032 4079 4106
subst 4015 4032 4033 4069 4107
subst 4026 129 5 4030 4108
subst 4015 3019 17 4024 4109
mp 3963 4013 4110
intro 4111
mp 4012 751 4112
intro 4113
gen 4114
mp 132 4008 4115
intro 4116
dne 4117
mp 3966 751 4118
intro 4119
= 96 1
= 96 97
= 1 5
refl 1
law 4124
subst 4123 1 0 751 4125
= 1 4087
add0 17
law 4128
refl 2185
law 4130
subst 4127 2185 17 4129 4131
subst 4122 0 1 4126 4132
subst 4121 25 5 751 4133
mp 37 751 4134
intro 4135
dne 4136
mp 3966 751 4137
intro 4138
mp 128 4120 4139
intro 4140
dne 4141
mp 3966 751 4142
intro 4143
gen 4144
mp 91 751 4145
intro 4146
dne 4147
intro 4148
intro 4149
gen 4150
gen 4151
mp 139 4006 4152
intro 4153
= 129 0
imp 4155 83
= 6 129
imp 4157 83
all 4158
imp 4159 83
imp 4156 4160
imp 134 4161
all 4162
= 0 0
imp 4164 83
= 0 129
imp 4166 83
all 4167
imp 4168 83
imp 4165 4169
ind 134
refl 0
law 4172
mp 4164 751 4173
intro 4174
dne 4175
intro 4176
mp 4170 4171 4177
= 129 129
spec 4158 1 751
refl 129
law 4181
mp 4179 4180 4182
intro 4183
intro 4184
intro 4185
gen 4186
mp 4163 4178 4187
mp 135 4154 4188
intro 4189
mp 122 3987 751
spec 94 1 751
spec 93 5 4192
subst 4027 5 1 751 4029
mp 4123 4193 4194
mp 143 4191 4195
mp 3960 3961 4196
intro 4197
intro 4198
gen 4199
gen 4200
mp 126 4190 4201
intro 4202
nz 1
law 4204
+ 5 129
= 4206 993
+ 1 6
= 4208 762
= 6 0
imp 4209 4210
+ 1 117
= 4212 13
= 117 5
imp 4213 4214
all 4215
spec 46 129 751
spec 4216 0 4217
spec 4211 5 4218
+ 17 6
= 4220 1
+ 117 5
= 4222 1
= 1 2185
refl 993
law 4225
subst 4224 993 5 2189 4226
subst 4223 5 993 4227 751
+ 51 13
= 1 4222
+ 2147 5
= 4231 1
+ 51 18
= 4233 941
refl 963
law 4235
subst 4234 8 13 3007 4236
spec 2161 1 2162
subst 4232 963 4229 4237 4238
= 4222 13
refl 7
law 4241
subst 4240 6 950 2199 4242
subst 4223 962 4229 4239 4243
subst 4230 7 4229 4244 4242
+ 17 950
= 4246 1
+ 17 941
= 4248 2160
spec 2806 51 2807
spec 4249 1 4250
subst 4247 963 4229 4237 4251
= 4220 25
refl 4206
law 4254
subst 4253 129 941 1007 4255
subst 4221 2742 4229 4252 4256
subst 4221 4229 7 4245 4257
subst 4221 7 993 4228 4258
mp 4207 4219 4259
mp 4155 4205 4260
mp 83 751 4261
intro 4262
gen 4263
mp 113 751 4264
intro 4265
dne 4266
intro 4267
gen 4268
mp 116 4203 4269
intro 4270
= 4025 17
imp 4272 83
all 4273
imp 4274 83
= 4056 96
imp 4276 83
all 4277
imp 4278 83
+ 2479 8
= 4280 17
spec 4277 8 751
+ 4054 18
= 4283 1
= 1 4041
refl 97
law 4286
subst 4285 97 17 751 4287
subst 4016 17 97 4288 4023
= 4283 13
= 1 2479
+ 4054 17
= 1 4292
refl 4041
law 4294
subst 4293 4041 96 751 4295
refl 96
law 4297
subst 4291 96 4041 4296 4298
+ 5 2479
+ 1 4300
+ 4041 1
+ 4292 5
= 1 4303
= 4303 1
+ 4300 1
+ 17 4054
+ 4307 5
= 4308 1
+ 5 4044
spec 32 2479 2991
+ 5 4025
+ 4054 5
+ 17 4313
= 4314 25
+ 1 4054
= 4056 4316
spec 15 2479 751
spec 4317 1 4318
refl 4312
law 4320
subst 4315 4025 4044 4319 4321
+ 4307 1
+ 17 4056
= 4323 4324
spec 3022 2479 3023
spec 4325 1 4326
subst 4309 4312 4310 4322 4327
subst 4309 4310 4301 4311 4328
= 4303 13
spec 4317 5 4318
refl 4302
law 4332
subst 4330 4041 4300 4331 4333
subst 4305 4306 4301 4329 4334
subst 4304 4302 4301 4335 4333
+ 2479 13
+ 4054 2982
= 4338 1
+ 1 4041
+ 5 4292
= 4341 8
refl 4340
law 4343
subst 4342 4041 4300 4331 4344
v n6
+ 4346 8
+ 4346 1
+ 5 4348
= 4347 4349
all 4350
spec 34 2479 751
spec 4351 1 4352
spec 4058 5 4353
subst 4339 4340 4301 4345 4354
= 4283 4056
refl 4280
law 4357
subst 4356 8 13 3007 4358
subst 4284 4337 4301 4355 4359
subst 4284 4301 4302 4336 4360
subst 4290 4041 96 4299 4361
subst 4284 97 17 4289 4362
mp 4281 4282 4363
intro 4364
mp 4279 751 4365
intro 4366
gen 4367
mp 100 751 4368
intro 4369
dne 4370
mp 4275 751 4371
intro 4372
gen 4373
mp 100 751 4374
intro 4375
dne 4376
intro 4377
intro 4378
gen 4379
gen 4380
gen 4381
mp 110 4271 4382
intro 4383
= 993 1
spec 90 0 751
= 2185 1
subst 4387 5 1 751 2189
mp 4385 4386 4388
intro 4389
intro 4390
gen 4391
gen 4392
mp 95 4384 4393
intro 4394
= 825 129
spec 84 51 751
= 1 6
subst 4398 129 941 1007 4182
subst 991 941 129 4399 958
mp 4396 4397 4400
intro 4401
gen 4402
mp 87 4395 4403
intro 4404
+ 96 17
* 4406 5
= 4407 1
* 1 18
* 5 4406
= 4410 1
+ 2827 64
* 5 96
+ 4413 2698
= 4414 1
+ 70 64
+ 2844 2698
+ 2844 1
= 4417 4418
spec 66 1 751
spec 65 5 4420
refl 4416
law 4422
subst 4419 64 59 4421 4423
+ 1 2698
= 4414 4425
spec 65 17 4420
refl 4412
law 4428
subst 4426 2827 70 4427 4429
subst 4415 4416 77 4424 4430
* 5 97
+ 4413 59
= 4432 4433
spec 74 1 751
spec 73 17 4435
spec 4434 5 4436
subst 4411 4412 77 4431 4437
* 4406 1
* 1 4406
= 4439 4440
spec 66 18 751
spec 4441 1 4442
subst 4408 4409 77 4438 4443
gen 4444
gen 4445
gen 4446
mp 81 4405 4447
intro 4448
* 17 4206
* 17 129
+ 69 4451
= 4450 4452
imp 72 4453
all 4454
* 5 762
* 5 0
+ 59 4457
= 4456 4458
ind 72
* 17 993
= 4461 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 4465 4466
* 17 0
= 1 4468
mul0 5
law 4470
refl 4457
law 4472
subst 4469 4457 0 4471 4473
refl 4464
law 4475
subst 4467 0 4457 4474 4476
= 1 4465
add0 59
law 4479
subst 4478 4464 59 4480 4476
subst 4463 4464 4458 4477 4481
= 4461 70
refl 4456
law 4484
subst 4483 762 1 997 4485
subst 4462 59 4458 4482 4486
mp 4459 4460 4487
* 96 4220
= 4489 1
* 17 9
s 18
* 96 4492
= 4493 1
+ 68 17
* 96 18
+ 4496 96
= 4497 1
+ 71 17
* 96 17
+ 4500 2844
+ 4501 96
= 4502 1
+ 70 17
+ 69 4504
+ 2844 96
+ 4500 4506
+ 4500 1
= 4507 4508
* 96 6
= 1 4510
mulS 17 1
law 4512
refl 4451
law 4514
subst 4511 4451 4504 4513 4515
refl 4505
law 4517
subst 4509 4504 4451 4516 4518
+ 4501 1
+ 4500 4418
= 4520 4521
* 2479 96
+ 4523 5
+ 4524 1
+ 4523 8
= 4525 4526
all 4527
spec 23 69 751
spec 4528 70 4529
spec 4522 17 4530
subst 4503 4505 4452 4519 4531
= 4497 4031
refl 4495
law 4534
subst 4533 68 71 751 4535
subst 4498 4499 4452 4532 4536
mulS 17 8
law 4538
subst 4494 4495 4452 4537 4539
= 4489 2845
addS 5 1
law 4542
refl 4450
law 4544
subst 4541 4206 9 4543 4545
subst 4490 4491 4452 4540 4546
intro 4547
gen 4548
mp 4455 4488 4549
gen 4550
gen 4551
mp 75 4449 4552
intro 4553
* 5 129
* 129 5
= 4555 4556
imp 65 4557
all 4558
= 2266 48
ind 65
= 4457 1
* 0 5
= 1 4563
spec 49 1 751
refl 48
law 4566
subst 4564 48 0 4565 4567
mul0 1
law 4569
subst 4562 0 48 4568 4570
mp 4560 4561 4571
* 17 6
= 4573 1
+ 59 5
+ 69 17
= 4576 1
* 6 17
= 1 4578
spec 62 1 751
spec 61 5 4580
refl 4556
law 4582
subst 4579 4556 2797 4581 4583
= 4576 42
refl 4575
law 4586
subst 4585 59 64 751 4587
subst 4577 2797 4556 4584 4588
mulS 5 1
law 4590
subst 4574 4575 4556 4589 4591
intro 4592
gen 4593
mp 4559 4572 4594
gen 4595
mp 67 4554 4596
intro 4597
* 6 129
+ 4555 129
= 4599 4600
imp 61 4601
all 4602
* 129 0
+ 2266 0
= 4604 4605
ind 61
* 6 0
= 4608 1
= 0 1
+ 4457 0
= 1 4611
add0 2266
law 4613
refl 4605
law 4615
subst 4612 4605 2266 4614 4616
= 1 4457
refl 2266
law 4619
subst 4618 2266 0 4570 4620
subst 4610 2266 4605 4617 4621
mul0 129
law 4623
subst 4609 0 4605 4622 4624
mp 4606 4607 4625
* 117 6
= 4627 1
+ 58 6
* 117 5
+ 4630 117
= 4631 1
+ 60 6
+ 69 5
+ 4634 117
= 4635 1
+ 60 5
s 4637
+ 4634 17
s 4639
= 4640 1
+ 4575 1
s 4642
+ 4576 5
s 4644
= 4645 1
+ 4575 129
+ 4576 6
= 4648 4208
= 1 4573
refl 4555
law 4651
subst 4650 4555 4575 4591 4652
refl 4647
law 4654
subst 4649 4575 4555 4653 4655
= 1 4648
addS 4575 1
law 4658
subst 4657 4647 4643 4659 4655
subst 4646 4647 4600 4656 4660
= 4640 129
+ 4634 1
+ 4466 5
= 4663 4664
+ 4500 5
+ 4666 1
+ 4508 5
= 4667 4668
all 4669
spec 29 59 751
spec 4670 1 4671
spec 4665 5 4672
refl 4638
law 4674
subst 4662 4637 4642 4673 4675
subst 4641 4643 4600 4661 4676
addS 60 5
law 4678
subst 4636 4638 4600 4677 4679
= 4631 4212
refl 4629
law 4682
subst 4681 58 60 751 4683
subst 4632 4633 4600 4680 4684
mulS 6 1
law 4686
subst 4628 4629 4600 4685 4687
intro 4688
gen 4689
mp 4603 4626 4690
gen 4691
mp 63 4598 4692
intro 4693
* 51 129
= 4695 129
imp 56 4696
all 4697
= 278 0
ind 56
mp 4699 4700 1198
* 51 6
= 4702 1
+ 55 51
+ 1560 51
= 4705 1
+ 55 0
s 4707
+ 1560 0
s 4709
= 4710 1
s 55
s 1560
= 4713 129
refl 4712
law 4715
subst 4714 55 1 751 4716
= 4710 129
add0 55
law 4719
refl 4708
law 4721
subst 4718 4707 55 4720 4722
subst 4711 4712 129 4717 4723
addS 55 0
law 4725
subst 4706 4708 129 4724 4726
mulS 51 1
law 4728
subst 4703 4704 129 4727 4729
intro 4730
gen 4731
mp 4698 4701 4732
mp 57 4694 4733
intro 4734
= 2372 1
+ 2266 1
+ 4457 5
= 4738 1
spec 3 1 751
= 4738 13
refl 4737
law 4742
subst 4741 2266 0 4570 4743
subst 4739 2 1 4740 4744
mulS 1 0
law 4746
subst 4736 4737 1 4745 4747
gen 4748
mp 54 4735 4749
intro 4750
* 0 129
= 4752 0
imp 49 4753
all 4754
= 149 0
ind 49
mp 4756 4757 788
* 0 6
= 4759 1
+ 48 0
+ 4563 0
= 4762 1
add0 48
law 4764
subst 4763 48 0 751 4765
mulS 0 1
law 4767
subst 4760 4761 0 4766 4768
intro 4769
gen 4770
mp 4755 4758 4771
mp 50 4751 4772
intro 4773
= 97 25
= 96 17
imp 4775 4776
= 4025 8
= 2479 5
imp 4778 4779
all 4780
spec 40 17 751
spec 4781 5 4782
spec 4777 1 4783
= 3019 1
+ 5 96
= 4786 1
spec 14 5 957
subst 4787 13 8 4788 751
= 97 4031
spec 15 17 751
spec 4790 1 4791
subst 4785 42 8 4789 4792
mp 36 4784 4793
intro 4794
gen 4795
gen 4796
gen 4797
mp 47 4774 4798
intro 4799
+ 17 129
= 4801 4206
imp 4802 37
imp 38 4803
all 4804
= 993 762
imp 4806 88
ind 38
subst 4387 762 1 997 751
subst 3988 993 1 4809 4227
intro 4810
mp 4807 4808 4811
s 25
= 4813 9
inj 25 8
law 4815
s 3019
= 4817 1
+ 96 6
= 4819 1
subst 4820 4206 9 4543 751
= 1 4819
addS 17 1
law 4823
refl 4801
law 4825
subst 4822 4801 4813 4824 4826
subst 4818 4801 9 4821 4827
mp 4814 4816 4828
mp 36 751 4829
intro 4830
intro 4831
gen 4832
mp 4805 4812 4833
gen 4834
gen 4835
mp 41 4800 4836
intro 4837
+ 96 18
= 4839 1
+ 4406 5
= 4841 1
+ 2982 1
+ 17 96
+ 4844 1
+ 17 97
= 4845 4846
spec 3022 17 3023
spec 4847 1 4848
= 4841 13
spec 4790 5 4791
refl 19
law 4852
subst 4850 18 2982 4851 4853
subst 4842 4843 31 4849 4854
= 1 4841
+ 4406 1
+ 96 25
= 4857 4858
= 4302 4280
all 4860
spec 23 17 751
spec 4861 5 4862
spec 4859 1 4863
subst 4856 19 20 4864 4853
subst 4840 19 31 4855 4865
gen 4866
gen 4867
gen 4868
mp 35 4838 4869
intro 4870
+ 17 13
+ 3019 17
= 1 4873
spec 4861 1 4862
spec 3021 5 4875
refl 26
law 4877
subst 4874 26 4872 4876 4878
= 4839 97
refl 20
law 4881
subst 4880 8 13 3007 4882
subst 4840 4872 26 4879 4883
subst 4842 20 26 4884 4864
gen 4885
gen 4886
gen 4887
mp 30 4871 4888
intro 4889
+ 18 129
+ 17 4206
= 4891 4892
imp 21 4893
all 4894
+ 8 0
+ 5 762
= 4896 4897
ind 21
+ 18 0
= 4900 1
= 18 25
= 1 993
refl 762
law 4904
subst 4903 762 1 997 4905
refl 8
law 4907
subst 4902 1 762 4906 4908
add0 8
law 4910
subst 4901 8 4897 4909 4911
mp 4898 4899 4912
+ 4406 6
= 4914 1
s 19
s 4841
= 4917 1
s 20
s 4839
= 4920 1
+ 17 9
+ 96 4492
= 4923 97
= 1 4220
subst 4925 4206 9 4543 4255
refl 4922
law 4927
subst 4924 9 4206 4926 4928
= 1 4923
addS 17 8
law 4931
subst 4930 4922 4919 4932 4928
subst 4921 4922 4892 4929 4933
= 4917 129
refl 4916
law 4936
subst 4935 19 20 751 4937
subst 4918 4919 4892 4934 4938
addS 18 1
law 4940
subst 4915 4916 4892 4939 4941
intro 4942
gen 4943
mp 4895 4913 4944
gen 4945
gen 4946
mp 24 4890 4947
intro 4948
+ 129 5
= 4206 4950
imp 14 4951
all 4952
= 762 2
ind 14
+ 0 5
= 1 4956
refl 2
law 4958
subst 4957 2 1 4740 4959
subst 4385 1 2 4960 997
mp 4954 4955 4961
= 4492 1
s 13
+ 6 17
= 1 4965
spec 11 1 751
spec 10 5 4967
refl 4950
law 4969
subst 4966 4950 4964 4968 4970
= 4492 129
refl 9
law 4973
subst 4972 8 13 751 4974
subst 4963 4964 4950 4971 4975
subst 4221 9 4950 4976 4543
intro 4977
gen 4978
mp 4953 4962 4979
gen 4980
mp 16 4949 4981
intro 4982
+ 6 129
s 4206
= 4984 4985
imp 10 4986
all 4987
+ 129 0
= 4989 992
ind 10
+ 6 0
= 4992 1
subst 4157 1 762 4906 4182
add0 129
law 4995
subst 4993 129 992 4994 4996
mp 4990 4991 4997
+ 117 6
= 4999 1
s 7
s 4222
= 5002 1
s 9
s 4492
= 5005 129
refl 5004
law 5007
subst 5006 9 4206 4926 5008
= 5002 129
refl 5001
law 5011
subst 5010 7 9 751 5012
subst 5003 5004 4985 5009 5013
addS 6 1
law 5015
subst 5000 5001 4985 5014 5016
intro 5017
gen 5018
mp 4988 4998 5019
gen 5020
mp 12 4983 5021
intro 5022
+ 0 129
= 5024 129
imp 3 5025
all 5026
= 157 0
ind 3
mp 5028 5029 758
+ 0 6
= 5031 1
s 2
s 4956
= 5034 129
refl 5033
law 5036
subst 5035 2 1 751 5037
addS 0 1
law 5039
subst 5032 5033 129 5038 5040
intro 5041
gen 5042
mp 5027 5030 5043
mp 4 5023 5044"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((∀ n2 : Nat, ((((((0 * 0) + (0 * 0)) + 0) + n2) = (((0 * 0) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((((0 * 0) + (0 * 0)) + 0) + n2) = (((0 * 0) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((((0 * (Nat.succ 0)) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ 0)) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((((0 * (Nat.succ 0)) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ 0)) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((((0 * 0) + (0 * (Nat.succ 0))) + 0) + n2) = (((0 * 0) + (0 * (Nat.succ 0))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((((0 * 0) + (0 * (Nat.succ 0))) + 0) + n2) = (((0 * 0) + (0 * (Nat.succ 0))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) + n2) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) + n2) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, (((((((Nat.succ 0) * 0) + (0 * 0)) + 0) + n2) = (((0 * 0) + ((Nat.succ 0) * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, (((((((Nat.succ 0) * 0) + (0 * 0)) + 0) + n2) = (((0 * 0) + ((Nat.succ 0) * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, (((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, (((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, (((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0) + n2) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, (((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0) + n2) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, (((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, (((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, (((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) + n2) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, (((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) + n2) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((((0 * 0) + ((Nat.succ 0) * 0)) + 0) + n2) = ((((Nat.succ 0) * 0) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((((0 * 0) + ((Nat.succ 0) * 0)) + 0) + n2) = ((((Nat.succ 0) * 0) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0) + n2) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0) + n2) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0) + n2) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0) + n2) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0) + n2) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0) + n2) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0) + n2) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0) + n2) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, (((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, (((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, (((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, (((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0)) → False)) → False)) → False)) → False) → ((((((((∀ n2 : Nat, ((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0)) → False)) → False)) → False)) → False) → ((((((∀ n2 : Nat, ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0)) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((((0 * 0) + (0 * 0)) + 0) + n2) = (((0 * 0) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((((0 * 0) + (0 * 0)) + 0) + n2) = (((0 * 0) + (0 * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((((0 * (Nat.succ 0)) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ 0)) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))))) → (∃ n2 : Nat, (((((0 * (Nat.succ 0)) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ 0)) + (0 * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((((0 * 0) + (0 * (Nat.succ 0))) + 0) + n2) = (((0 * 0) + (0 * (Nat.succ 0))) + 0))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((((0 * 0) + (0 * (Nat.succ 0))) + 0) + n2) = (((0 * 0) + (0 * (Nat.succ 0))) + 0))))) ∧ ((((∃ n2 : Nat, (((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1))))))) → (∃ n2 : Nat, (((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) + n2) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) + n2) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0))))) ∧ ((((∃ n2 : Nat, ((((((Nat.succ 0) * 0) + (0 * 0)) + 0) + n2) = (((0 * 0) + ((Nat.succ 0) * 0)) + 0))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, ((((((Nat.succ 0) * 0) + (0 * 0)) + 0) + n2) = (((0 * 0) + ((Nat.succ 0) * 0)) + 0))))) ∧ ((((∃ n2 : Nat, ((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))))) → (∃ n2 : Nat, ((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0))))) ∧ ((((∃ n2 : Nat, ((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0) + n2) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, ((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0) + n2) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0))))) ∧ ((((∃ n2 : Nat, ((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1))))))) → (∃ n2 : Nat, ((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0))))) ∧ ((((∃ n2 : Nat, ((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) + n2) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0))))) → (∃ n2 : Nat, ((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) + n2) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0))))) ∧ ((((∃ n2 : Nat, (((((0 * 0) + ((Nat.succ 0) * 0)) + 0) + n2) = ((((Nat.succ 0) * 0) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((((0 * 0) + ((Nat.succ 0) * 0)) + 0) + n2) = ((((Nat.succ 0) * 0) + (0 * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0) + n2) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))))) → (∃ n2 : Nat, (((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0) + n2) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0) + n2) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0))) → ((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0) + n2) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0))))) ∧ ((((∃ n2 : Nat, (((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0) + n2) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1))))))) → (∃ n2 : Nat, (((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0) + n2) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0) + n2) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0))) → ((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0) + n2) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0))))) ∧ ((((∃ n2 : Nat, ((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, ((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0))))) ∧ ((((∃ n2 : Nat, ((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))))) → (∃ n2 : Nat, ((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0))))) ∧ ((((∃ n2 : Nat, ((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, ((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0))))) ∧ ((((∃ n2 : Nat, ((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1))))))) → (∃ n2 : Nat, ((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) + n2) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0))))) ∧ ((((∃ n2 : Nat, ((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0))))) → (∃ n2 : Nat, ((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) + n2) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0))))) ∧ ((((∃ n2 : Nat, (((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))))) → (∃ n2 : Nat, (((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0))))) ∧ ((((∃ n2 : Nat, (((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0))) → ((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0))))) ∧ ((((∃ n2 : Nat, (((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0))) → ((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1))))))) → (∃ n2 : Nat, (((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0))))) ∧ (((∃ n2 : Nat, (((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0))) → ((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0) + n2) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0))))))))))))))))))))))))))))))) :=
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
