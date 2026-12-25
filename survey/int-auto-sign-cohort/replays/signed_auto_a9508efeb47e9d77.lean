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
s 0
+ 2 4
= 3 5
+ 0 0
+ 0 4
= 7 8
bot
imp 9 10
= 8 7
imp 11 12
imp 6 13
* 0 4
+ 15 1
+ 16 0
+ 16 4
= 17 18
imp 19 13
+ 1 15
+ 21 0
+ 21 4
= 22 23
imp 24 13
v n0
s 26
s 27
* 0 28
+ 29 1
+ 30 0
+ 30 4
= 31 32
imp 33 13
+ 1 29
+ 35 0
+ 35 4
= 36 37
imp 38 13
* 4 0
+ 40 1
+ 41 0
+ 1 40
+ 43 4
= 42 44
+ 4 0
= 46 8
imp 47 10
+ 4 4
= 49 7
imp 48 50
imp 45 51
* 4 4
+ 53 1
+ 54 0
+ 15 40
+ 56 4
= 55 57
imp 58 51
+ 40 15
+ 60 0
+ 1 53
+ 62 4
= 61 63
imp 64 51
* 4 28
+ 66 1
+ 67 0
+ 29 40
+ 69 4
= 68 70
imp 71 51
+ 40 29
+ 73 0
+ 1 66
+ 75 4
= 74 76
imp 77 51
+ 43 0
+ 41 4
= 79 80
= 7 49
imp 82 10
= 8 46
imp 83 84
imp 81 85
+ 56 0
+ 54 4
= 87 88
imp 89 85
+ 62 0
+ 60 4
= 91 92
imp 93 85
+ 69 0
+ 67 4
= 95 96
imp 97 85
+ 75 0
+ 73 4
= 99 100
imp 101 85
v n1
s 103
s 104
* 105 0
+ 106 1
+ 107 0
+ 1 106
+ 109 4
= 108 110
+ 105 0
= 112 8
imp 113 10
+ 105 4
= 115 7
imp 114 116
imp 111 117
* 105 4
+ 119 1
+ 120 0
+ 15 106
+ 122 4
= 121 123
imp 124 117
+ 106 15
+ 126 0
+ 1 119
+ 128 4
= 127 129
imp 130 117
* 105 28
+ 132 1
+ 133 0
+ 29 106
+ 135 4
= 134 136
imp 137 117
+ 106 29
+ 139 0
+ 1 132
+ 141 4
= 140 142
imp 143 117
+ 109 0
+ 107 4
= 145 146
= 7 115
imp 148 10
= 8 112
imp 149 150
imp 147 151
+ 122 0
+ 120 4
= 153 154
imp 155 151
+ 128 0
+ 126 4
= 157 158
imp 159 151
+ 135 0
+ 133 4
= 161 162
imp 163 151
+ 141 0
+ 139 4
= 165 166
imp 167 151
imp 168 10
imp 164 169
imp 170 10
imp 171 10
imp 160 172
imp 173 10
imp 174 10
imp 156 175
imp 176 10
imp 177 10
imp 152 178
imp 179 10
imp 180 10
imp 144 181
imp 182 10
imp 183 10
imp 138 184
imp 185 10
imp 186 10
imp 131 187
imp 188 10
imp 189 10
imp 125 190
imp 191 10
imp 192 10
imp 118 193
imp 194 10
imp 195 10
imp 102 196
imp 197 10
imp 198 10
imp 98 199
imp 200 10
imp 201 10
imp 94 202
imp 203 10
imp 204 10
imp 90 205
imp 206 10
imp 207 10
imp 86 208
imp 209 10
imp 210 10
imp 78 211
imp 212 10
imp 213 10
imp 72 214
imp 215 10
imp 216 10
imp 65 217
imp 218 10
imp 219 10
imp 59 220
imp 221 10
imp 222 10
imp 52 223
imp 224 10
imp 225 10
imp 39 226
imp 227 10
imp 228 10
imp 34 229
imp 230 10
imp 231 10
imp 25 232
imp 233 10
imp 234 10
imp 20 235
imp 236 10
imp 237 10
imp 14 238
imp 239 10
all 240
all 241"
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
+ 124 0
+ 124 51
= 125 126
+ 0 0
+ 0 51
= 128 129
imp 130 84
= 129 128
imp 131 132
imp 127 133
+ 123 122
+ 135 0
+ 135 51
= 136 137
imp 138 133
s 1
s 140
* 0 141
+ 142 123
+ 143 0
+ 143 51
= 144 145
imp 146 133
+ 123 142
+ 148 0
+ 148 51
= 149 150
imp 151 133
* 51 0
+ 153 123
+ 154 0
+ 123 153
+ 156 51
= 155 157
+ 51 0
= 159 129
imp 160 84
+ 51 51
= 162 128
imp 161 163
imp 158 164
* 51 51
+ 166 123
+ 167 0
+ 122 153
+ 169 51
= 168 170
imp 171 164
+ 153 122
+ 173 0
+ 123 166
+ 175 51
= 174 176
imp 177 164
* 51 141
+ 179 123
+ 180 0
+ 142 153
+ 182 51
= 181 183
imp 184 164
+ 153 142
+ 186 0
+ 123 179
+ 188 51
= 187 189
imp 190 164
+ 156 0
+ 154 51
= 192 193
= 128 162
imp 195 84
= 129 159
imp 196 197
imp 194 198
+ 169 0
+ 167 51
= 200 201
imp 202 198
+ 175 0
+ 173 51
= 204 205
imp 206 198
+ 182 0
+ 180 51
= 208 209
imp 210 198
+ 188 0
+ 186 51
= 212 213
imp 214 198
s 6
* 216 0
+ 217 123
+ 218 0
+ 123 217
+ 220 51
= 219 221
+ 216 0
= 223 129
imp 224 84
+ 216 51
= 226 128
imp 225 227
imp 222 228
* 216 51
+ 230 123
+ 231 0
+ 122 217
+ 233 51
= 232 234
imp 235 228
+ 217 122
+ 237 0
+ 123 230
+ 239 51
= 238 240
imp 241 228
* 216 141
+ 243 123
+ 244 0
+ 142 217
+ 246 51
= 245 247
imp 248 228
+ 217 142
+ 250 0
+ 123 243
+ 252 51
= 251 253
imp 254 228
+ 220 0
+ 218 51
= 256 257
= 128 226
imp 259 84
= 129 223
imp 260 261
imp 258 262
+ 233 0
+ 231 51
= 264 265
imp 266 262
+ 239 0
+ 237 51
= 268 269
imp 270 262
+ 246 0
+ 244 51
= 272 273
imp 274 262
+ 252 0
+ 250 51
= 276 277
imp 278 262
imp 279 84
imp 275 280
imp 281 84
imp 282 84
imp 271 283
imp 284 84
imp 285 84
imp 267 286
imp 287 84
imp 288 84
imp 263 289
imp 290 84
imp 291 84
imp 255 292
imp 293 84
imp 294 84
imp 249 295
imp 296 84
imp 297 84
imp 242 298
imp 299 84
imp 300 84
imp 236 301
imp 302 84
imp 303 84
imp 229 304
imp 305 84
imp 306 84
imp 215 307
imp 308 84
imp 309 84
imp 211 310
imp 311 84
imp 312 84
imp 207 313
imp 314 84
imp 315 84
imp 203 316
imp 317 84
imp 318 84
imp 199 319
imp 320 84
imp 321 84
imp 191 322
imp 323 84
imp 324 84
imp 185 325
imp 326 84
imp 327 84
imp 178 328
imp 329 84
imp 330 84
imp 172 331
imp 332 84
imp 333 84
imp 165 334
imp 335 84
imp 336 84
imp 152 337
imp 338 84
imp 339 84
imp 147 340
imp 341 84
imp 342 84
imp 139 343
imp 344 84
imp 345 84
imp 134 346
imp 347 84
+ 123 123
+ 349 0
+ 349 51
= 350 351
imp 352 133
hyp
s 350
+ 355 1
= 356 351
imp 357 84
all 358
imp 359 84
= 356 5
imp 361 84
all 362
imp 363 84
= 350 1
imp 365 84
imp 364 366
spec 120 350 354
spec 367 351 368
+ 355 0
= 370 351
spec 358 0 354
= 370 1
= 1 351
= 351 1
spec 3 51 354
+ 1 51
= 351 377
= 349 1
add0 0
law 380
+ 0 123
= 382 2
mul0 0
law 384
refl 382
law 386
subst 383 123 0 385 387
+ 1 123
= 349 389
refl 349
law 391
subst 390 123 0 385 392
subst 379 382 128 388 393
subst 379 128 0 381 394
refl 351
law 396
subst 378 349 0 395 397
subst 375 129 51 376 398
subst 374 351 51 399 397
add0 51
law 401
+ 1 0
= 370 403
= 355 140
= 350 403
refl 350
law 407
subst 406 349 0 395 408
subst 365 128 0 381 409
refl 355
law 411
subst 405 350 0 410 412
refl 370
law 414
subst 404 355 51 413 415
subst 373 159 51 402 416
subst 373 51 351 400 417
mp 371 372 418
intro 419
mp 360 369 420
mp 352 421 354
intro 422
dne 423
intro 424
mp 353 354 425
s 125
+ 427 1
= 428 126
imp 429 84
all 430
imp 431 84
= 428 5
imp 433 84
all 434
imp 435 84
= 125 1
imp 437 84
imp 436 438
spec 120 125 354
spec 439 126 440
+ 427 0
= 442 126
spec 430 0 354
= 442 1
= 1 126
= 126 1
= 126 377
= 124 1
= 124 389
spec 49 51 354
refl 124
law 452
subst 450 122 0 451 453
subst 449 382 128 388 454
subst 449 128 0 381 455
refl 126
law 457
subst 448 124 0 456 458
subst 447 129 51 376 459
subst 446 126 51 460 458
= 442 403
= 427 140
= 125 403
refl 125
law 465
subst 464 124 0 456 466
subst 437 128 0 381 467
refl 427
law 469
subst 463 125 0 468 470
refl 442
law 472
subst 462 427 51 471 473
subst 445 159 51 402 474
subst 445 51 126 461 475
mp 443 444 476
intro 477
mp 432 441 478
mp 127 479 354
intro 480
dne 481
intro 482
mp 134 354 483
s 136
+ 485 1
= 486 137
imp 487 84
all 488
imp 489 84
= 486 5
imp 491 84
all 492
imp 493 84
= 136 1
imp 495 84
imp 494 496
spec 120 136 354
spec 497 137 498
+ 485 0
= 500 137
spec 488 0 354
= 500 1
= 1 137
= 137 1
= 137 377
= 135 1
+ 0 122
= 508 2
refl 508
law 510
subst 509 122 0 451 511
+ 1 122
= 135 513
refl 135
law 515
subst 514 123 0 385 516
subst 507 508 128 512 517
subst 507 128 0 381 518
refl 137
law 520
subst 506 135 0 519 521
subst 505 129 51 376 522
subst 504 137 51 523 521
= 500 403
= 485 140
= 136 403
refl 136
law 528
subst 527 135 0 519 529
subst 495 128 0 381 530
refl 485
law 532
subst 526 136 0 531 533
refl 500
law 535
subst 525 485 51 534 536
subst 503 159 51 402 537
subst 503 51 137 524 538
mp 501 502 539
intro 540
mp 490 499 541
mp 138 542 354
intro 543
dne 544
intro 545
mp 139 354 546
* 0 216
+ 548 123
+ 549 0
s 550
+ 551 1
+ 549 51
= 552 553
imp 554 84
all 555
imp 556 84
s 112
* 0 558
+ 559 123
+ 560 0
s 561
+ 562 1
= 563 5
imp 564 84
all 565
imp 566 84
= 550 1
imp 568 84
imp 567 569
spec 120 144 354
spec 570 145 571
s 144
+ 573 0
= 574 145
spec 555 0 354
+ 551 0
= 577 1
= 1 553
= 553 1
= 553 377
= 549 1
= 549 389
= 548 1
+ 51 1
+ 51 585
* 0 586
spec 49 586 354
= 548 48
= 216 1
+ 585 51
+ 51 5
+ 592 51
= 593 1
+ 51 377
+ 5 51
+ 51 596
= 597 585
spec 15 1 354
spec 14 51 599
refl 595
law 601
subst 598 377 585 600 602
+ 592 1
+ 51 8
= 604 605
all 606
spec 23 51 354
spec 607 1 608
spec 606 51 609
subst 594 595 586 603 610
s 585
= 1 593
+ 585 0
s 614
+ 592 0
s 616
= 617 140
add0 585
law 619
refl 615
law 621
subst 618 614 585 620 622
addS 585 0
law 624
subst 594 615 612 623 625
refl 591
law 627
subst 613 591 612 626 628
= 216 140
= 6 1
= 1 596
= 596 1
s 403
+ 5 0
s 635
= 636 140
add0 1
law 638
refl 634
law 640
subst 637 403 1 639 641
addS 1 0
law 643
subst 633 634 140 642 644
refl 377
law 646
subst 632 377 140 645 647
subst 631 377 585 600 648
refl 141
law 650
subst 630 140 585 649 651
subst 590 612 591 629 652
subst 590 591 586 611 653
refl 142
law 655
subst 589 141 586 654 656
subst 584 587 0 588 657
refl 143
law 659
subst 583 142 0 658 660
subst 582 382 128 388 661
subst 582 128 0 381 662
refl 145
law 664
subst 581 143 0 663 665
subst 580 129 51 376 666
subst 579 145 51 667 665
= 577 403
= 551 140
= 550 403
refl 144
law 672
subst 671 143 0 663 673
subst 568 128 0 381 674
refl 573
law 676
subst 670 144 0 675 677
refl 574
law 679
subst 669 573 51 678 680
subst 578 159 51 402 681
subst 578 51 145 668 682
mp 575 576 683
intro 684
mp 557 572 685
mp 146 686 354
intro 687
dne 688
intro 689
mp 147 354 690
+ 123 548
+ 692 0
s 693
+ 694 1
+ 692 51
= 695 696
imp 697 84
all 698
imp 699 84
+ 123 559
+ 701 0
s 702
+ 703 1
= 704 5
imp 705 84
all 706
imp 707 84
= 693 1
imp 709 84
imp 708 710
spec 120 149 354
spec 711 150 712
s 149
+ 714 0
= 715 150
spec 698 0 354
+ 694 0
= 718 1
= 1 696
= 696 1
= 696 377
= 692 1
+ 0 142
+ 0 548
= 725 2
refl 724
law 727
subst 726 142 0 658 728
+ 1 548
= 692 730
refl 148
law 732
subst 731 123 0 385 733
subst 723 724 128 729 734
subst 723 128 0 381 735
refl 150
law 737
subst 722 148 0 736 738
subst 721 129 51 376 739
subst 720 150 51 740 738
= 718 403
= 694 140
= 693 403
refl 149
law 745
subst 744 148 0 736 746
subst 709 128 0 381 747
refl 714
law 749
subst 743 149 0 748 750
refl 715
law 752
subst 742 714 51 751 753
subst 719 159 51 402 754
subst 719 51 150 741 755
mp 716 717 756
intro 757
mp 700 713 758
mp 151 759 354
intro 760
dne 761
intro 762
mp 152 354 763
intro 354
= 159 1
= 1 129
refl 129
law 768
subst 767 129 51 376 769
subst 766 51 129 770 402
mp 160 354 771
mp 84 765 772
intro 773
mp 161 774 354
intro 775
dne 776
intro 777
intro 778
mp 165 354 779
mp 172 354 779
mp 178 354 779
mp 185 354 779
mp 191 354 779
= 129 1
= 1 159
refl 159
law 787
subst 786 159 51 402 788
subst 785 51 159 789 376
intro 790
intro 791
mp 199 354 792
mp 203 354 792
mp 207 354 792
mp 211 354 792
mp 215 354 792
* 558 0
+ 798 123
+ 799 0
s 800
+ 801 1
+ 123 798
+ 803 51
= 802 804
imp 805 84
all 806
imp 807 84
s 91
s 809
* 810 0
+ 811 123
+ 812 0
s 813
+ 814 1
= 815 5
imp 816 84
all 817
imp 818 84
= 800 1
imp 820 84
imp 819 821
spec 120 219 354
spec 822 221 823
s 219
+ 825 0
= 826 221
spec 806 0 354
+ 801 0
= 829 1
= 1 804
= 804 1
= 804 377
= 803 1
+ 0 217
+ 0 798
= 836 2
= 798 1
+ 51 592
* 839 0
mul0 839
law 841
* 1 0
= 798 843
= 558 1
+ 51 17
+ 846 51
= 847 1
+ 17 51
+ 51 849
= 850 585
= 25 42
spec 15 5 354
spec 852 51 853
refl 597
law 855
subst 851 596 592 854 856
+ 846 1
+ 51 25
= 858 859
spec 607 5 608
spec 860 51 861
subst 848 597 839 857 862
s 592
= 1 847
+ 846 0
s 866
= 867 140
add0 592
law 869
refl 617
law 871
subst 868 616 592 870 872
addS 592 0
law 874
subst 848 617 864 873 875
refl 593
law 877
subst 865 593 864 876 878
= 558 140
= 112 1
= 1 849
= 849 1
+ 17 0
s 884
= 885 140
add0 5
law 887
refl 636
law 889
subst 886 635 5 888 890
addS 5 0
law 892
subst 883 636 6 891 893
refl 596
law 895
subst 882 596 6 894 896
subst 881 596 592 854 897
refl 216
law 899
subst 880 6 592 898 900
subst 845 864 593 879 901
subst 845 593 839 863 902
refl 217
law 904
subst 844 216 839 903 905
subst 838 840 0 842 906
refl 835
law 908
subst 837 217 0 907 909
+ 1 798
= 803 911
refl 220
law 913
subst 912 123 0 385 914
subst 834 835 128 910 915
subst 834 128 0 381 916
refl 221
law 918
subst 833 220 0 917 919
subst 832 129 51 376 920
subst 831 221 51 921 919
= 829 403
= 801 140
= 800 403
= 799 1
= 799 389
refl 218
law 928
subst 927 217 0 907 929
subst 926 382 128 388 930
subst 926 128 0 381 931
refl 219
law 933
subst 925 218 0 932 934
subst 820 128 0 381 935
refl 825
law 937
subst 924 219 0 936 938
refl 826
law 940
subst 923 825 51 939 941
subst 830 159 51 402 942
subst 830 51 221 922 943
mp 827 828 944
intro 945
mp 808 824 946
mp 222 947 354
intro 948
dne 949
intro 950
mp 229 354 951
= 234 232
+ 122 798
+ 954 51
s 955
+ 956 1
* 558 51
+ 958 123
+ 959 0
= 957 960
imp 961 84
all 962
imp 963 84
+ 122 811
+ 965 51
s 966
+ 967 1
= 968 5
imp 969 84
all 970
imp 971 84
= 955 1
imp 973 84
imp 972 974
spec 120 234 354
spec 975 232 976
s 234
+ 978 5
= 979 232
spec 962 5 354
+ 956 17
= 982 1
= 1 960
= 960 1
+ 839 0
add0 839
law 987
= 960 403
= 959 1
+ 839 123
+ 51 846
+ 992 123
+ 992 1
= 993 994
refl 991
law 996
subst 995 123 0 385 997
= 959 389
= 958 1
* 839 51
* 992 51
= 1002 1
* 592 51
+ 166 1004
* 846 51
+ 166 1006
= 1007 1
+ 51 1004
+ 51 1006
= 1010 585
= 1006 1
* 5 51
+ 166 1013
* 17 51
+ 166 1015
= 1016 1
+ 51 1013
+ 51 1015
= 1019 585
spec 53 5 354
refl 1018
law 1022
subst 1020 1013 5 1021 1023
+ 1 1015
= 1016 1025
spec 56 51 354
refl 1014
law 1028
subst 1026 166 51 1027 1029
subst 1017 1018 592 1024 1030
* 846 1
+ 55 70
= 1032 1033
* 592 1
+ 55 59
= 1035 1036
all 1037
spec 80 51 354
spec 1038 5 1039
spec 1034 51 1040
subst 1012 1014 592 1031 1041
refl 1009
law 1043
subst 1011 1004 592 1042 1044
+ 1 1006
= 1007 1046
refl 1005
law 1048
subst 1047 166 51 1027 1049
subst 1008 1009 839 1045 1050
* 992 1
+ 55 1032
= 1052 1053
spec 1038 592 1039
spec 1054 51 1055
subst 1003 1005 839 1051 1056
= 958 52
refl 230
law 1059
subst 1058 216 839 903 1060
subst 1000 1001 839 1057 1061
refl 231
law 1063
subst 999 230 839 1062 1064
subst 990 991 986 998 1065
subst 990 986 839 988 1066
refl 232
law 1068
subst 989 231 839 1067 1069
subst 985 986 839 988 1070
subst 984 232 839 1071 1069
+ 162 5
+ 162 1
= 1074 586
spec 607 51 608
spec 1075 5 1076
= 982 42
= 956 1
s 51
= 1 162
= 162 1
s 159
= 1083 140
refl 1083
law 1085
subst 1084 159 51 402 1086
addS 51 0
law 1088
subst 1082 1083 1080 1087 1089
refl 162
law 1091
subst 1081 162 1080 1090 1092
= 956 140
= 955 377
= 954 1
= 954 911
refl 233
law 1098
subst 1097 122 0 451 1099
subst 1096 835 128 910 1100
subst 1096 128 0 381 1101
refl 234
law 1103
subst 1095 233 0 1102 1104
subst 973 129 51 376 1105
refl 978
law 1107
subst 1094 234 51 1106 1108
subst 1079 1080 162 1093 1109
refl 979
law 1111
subst 1078 978 162 1110 1112
subst 983 1073 839 1077 1113
subst 983 839 232 1072 1114
mp 980 981 1115
intro 1116
mp 964 977 1117
subst 984 232 234 354 1069
mp 953 1118 1119
intro 1120
mp 235 1121 354
intro 1122
dne 1123
intro 1124
mp 236 354 1125
+ 798 122
+ 1127 0
s 1128
+ 1129 1
+ 123 958
+ 1131 51
= 1130 1132
imp 1133 84
all 1134
imp 1135 84
+ 811 122
+ 1137 0
s 1138
+ 1139 1
= 1140 5
imp 1141 84
all 1142
imp 1143 84
= 1128 1
imp 1145 84
imp 1144 1146
spec 120 238 354
spec 1147 240 1148
s 238
+ 1080 5
+ 1150 1151
= 1152 240
spec 1134 1151 354
+ 1080 17
+ 1129 1155
= 1156 1
+ 51 839
= 1 1132
= 1132 1
+ 839 51
+ 992 51
= 1162 1
+ 51 593
+ 51 847
= 1165 585
refl 1164
law 1167
subst 1166 593 839 863 1168
+ 51 858
= 994 1170
spec 607 592 608
spec 1171 51 1172
subst 1163 1164 1158 1169 1173
= 1132 377
= 1131 1
+ 0 839
spec 3 839 354
+ 0 230
+ 0 958
= 1180 2
refl 1179
law 1182
subst 1181 230 839 1062 1183
+ 1 958
= 1131 1185
refl 239
law 1187
subst 1186 123 0 385 1188
subst 1176 1179 1177 1184 1189
subst 1176 1177 839 1178 1190
refl 240
law 1192
subst 1175 239 839 1191 1193
subst 1160 1161 1158 1174 1194
subst 1159 240 1158 1195 1193
+ 51 1151
+ 51 1155
= 1198 585
= 1155 1
= 1155 42
refl 1151
law 1202
subst 1201 1080 162 1093 1203
subst 1200 1073 839 1077 1204
refl 1197
law 1206
subst 1199 1151 839 1205 1207
+ 1 1155
= 1156 1209
= 1129 140
= 1128 403
= 1127 1
= 1127 513
refl 237
law 1215
subst 1214 217 0 907 1216
subst 1213 508 128 512 1217
subst 1213 128 0 381 1218
refl 238
law 1220
subst 1212 237 0 1219 1221
subst 1145 128 0 381 1222
refl 1150
law 1224
subst 1211 238 0 1223 1225
refl 1152
law 1227
subst 1210 1150 51 1226 1228
subst 1157 1197 1158 1208 1229
subst 1157 1158 240 1196 1230
mp 1153 1154 1231
intro 1232
mp 1136 1149 1233
mp 241 1234 354
intro 1235
dne 1236
intro 1237
mp 242 354 1238
= 247 245
+ 548 798
+ 1241 51
s 1242
+ 1243 1
* 558 216
+ 1245 123
+ 1246 0
= 1244 1247
imp 1248 84
all 1249
imp 1250 84
+ 559 811
+ 1252 51
s 1253
+ 1254 1
= 1255 5
imp 1256 84
all 1257
imp 1258 84
= 1242 1
imp 1260 84
imp 1259 1261
spec 120 247 354
spec 1262 245 1263
s 247
* 1080 5
+ 1080 1266
+ 1267 59
* 1080 1
+ 1268 1269
+ 1265 1270
= 1271 245
spec 1249 1270 354
* 1080 17
+ 1080 1274
+ 1275 69
+ 1276 1266
+ 1243 1277
= 1278 1
+ 5 5
+ 64 1280
+ 1 1281
+ 1 1282
+ 51 1283
+ 51 1284
+ 51 1285
+ 51 1286
= 1 1247
= 1247 1
+ 1287 0
add0 1287
law 1291
= 1247 403
= 1246 1
+ 1287 123
* 5 17
+ 17 17
+ 1296 1297
+ 5 1298
+ 5 1299
+ 51 1300
+ 51 1301
+ 51 1302
+ 51 1303
+ 1304 123
+ 1304 1
= 1305 1306
refl 1295
law 1308
subst 1307 123 0 385 1309
= 1246 389
= 1245 1
* 839 586
* 992 839
= 1314 1
+ 51 1282
+ 51 1316
+ 586 1317
+ 51 1299
+ 51 1319
+ 839 1320
= 1321 1
+ 585 1317
+ 51 1323
+ 592 1320
+ 51 1325
= 1326 585
= 1325 1
+ 1 1317
+ 51 1329
+ 5 1320
+ 51 1331
= 1332 585
= 1331 1
+ 1 1316
+ 51 1335
+ 5 1319
+ 51 1337
= 1338 585
+ 5 585
= 1340 605
spec 34 1 354
spec 33 51 1342
spec 1341 1282 1343
refl 1336
law 1345
subst 1339 1335 1284 1344 1346
spec 1341 1316 1343
subst 1334 1336 1285 1347 1348
refl 1330
law 1350
subst 1333 1329 1285 1349 1351
spec 606 1317 609
subst 1328 1330 1286 1352 1353
refl 1324
law 1355
subst 1327 1323 1286 1354 1356
+ 839 1
+ 51 604
= 1358 1359
spec 607 585 608
spec 1360 1317 1361
subst 1322 1324 1287 1357 1362
* 51 586
* 592 586
+ 1364 1365
* 51 839
* 846 839
+ 1367 1368
= 1369 1
+ 586 1365
+ 839 1368
= 1372 1358
= 1368 1
+ 586 1281
+ 839 1298
= 1376 1
+ 585 1281
+ 51 1378
+ 592 1298
+ 51 1380
= 1381 585
spec 606 1281 609
refl 1379
law 1384
subst 1382 1378 1316 1383 1385
spec 1360 1281 1361
subst 1377 1379 1317 1386 1387
* 5 586
+ 1364 1389
* 17 839
+ 1367 1391
= 1392 1
+ 586 1389
+ 839 1391
= 1395 1358
= 1391 1
+ 64 5
+ 5 1398
+ 1296 1
+ 17 1400
+ 1296 25
= 1401 1402
+ 91 8
+ 5 92
= 1404 1405
all 1406
spec 34 5 354
spec 1407 64 1408
spec 1403 5 1409
* 5 585
+ 1013 1411
* 17 592
+ 1015 1413
= 1414 1
+ 5 1411
+ 17 1413
= 1417 25
= 1413 1
+ 5 64
spec 852 64 853
+ 1013 59
+ 1015 69
= 1423 1
+ 5 59
+ 17 69
= 1426 25
* 1 17
= 70 1428
spec 66 5 354
spec 1429 1 1430
refl 1425
law 1432
subst 1427 59 64 1431 1433
+ 1 69
= 1423 1435
refl 1422
law 1437
subst 1436 1013 5 1021 1438
subst 1424 1425 1420 1434 1439
* 17 585
+ 1015 70
= 1441 1442
* 91 8
* 91 5
* 91 1
+ 1445 1446
= 1444 1447
all 1448
spec 74 5 354
spec 1449 51 1450
spec 1443 1 1451
subst 1419 1422 1420 1440 1452
subst 1419 1420 1398 1421 1453
refl 1416
law 1455
subst 1418 1411 1398 1454 1456
+ 1 1413
= 1414 1458
refl 1412
law 1460
subst 1459 1013 5 1021 1461
subst 1415 1416 1399 1457 1462
spec 1443 585 1451
subst 1397 1412 1399 1463 1464
subst 1397 1399 1281 1410 1465
refl 1394
law 1467
subst 1396 1389 1281 1466 1468
+ 1 1391
= 1392 1470
= 1367 1
* 51 585
+ 166 1473
* 51 592
+ 166 1475
= 1476 1
+ 51 1473
+ 51 1475
= 1479 585
= 1475 1
+ 166 55
* 51 5
+ 166 1483
= 1484 1
+ 51 55
+ 51 1483
= 1487 585
spec 56 1 354
refl 1486
law 1490
subst 1488 55 1 1489 1491
+ 1 1483
= 1484 1493
refl 1482
law 1495
subst 1494 166 51 1027 1496
subst 1485 1486 585 1492 1497
= 1473 1482
* 51 8
+ 1483 55
= 1500 1501
all 1502
spec 74 51 354
spec 1503 51 1504
spec 1499 1 1505
subst 1481 1482 585 1498 1506
refl 1478
law 1508
subst 1480 1473 585 1507 1509
+ 1 1475
= 1476 1511
refl 1474
law 1513
subst 1512 166 51 1027 1514
subst 1477 1478 586 1510 1515
spec 1499 585 1505
subst 1472 1474 586 1516 1517
refl 1390
law 1519
subst 1471 1364 586 1518 1520
subst 1393 1394 1375 1469 1521
spec 1034 586 1040
subst 1374 1390 1375 1522 1523
subst 1374 1375 1317 1388 1524
refl 1371
law 1526
subst 1373 1365 1317 1525 1527
+ 1 1368
= 1369 1529
refl 1366
law 1531
subst 1530 1364 586 1518 1532
subst 1370 1371 1318 1528 1533
spec 1054 586 1055
subst 1315 1366 1318 1534 1535
subst 1315 1318 1287 1363 1536
* 839 141
* 992 216
= 1539 1052
refl 1538
law 1541
subst 1540 141 586 654 1542
* 1 216
= 1245 1544
refl 243
law 1546
subst 1545 216 839 903 1547
subst 1312 1538 1313 1543 1548
subst 1312 1313 1287 1537 1549
refl 244
law 1551
subst 1311 243 1287 1550 1552
subst 1294 1295 1290 1310 1553
subst 1294 1290 1287 1292 1554
refl 245
law 1556
subst 1293 244 1287 1555 1557
subst 1289 1290 1287 1292 1558
subst 1288 245 1287 1559 1557
+ 162 1285
spec 1075 1285 1076
+ 162 1270
+ 162 1277
= 1564 1074
= 1277 1
+ 51 1281
+ 51 1567
+ 1 1
+ 1568 1569
+ 51 1298
+ 51 1571
+ 1572 1280
= 1573 1
+ 1567 1569
+ 51 1575
+ 1571 1280
+ 51 1577
= 1578 585
= 1577 1
+ 1281 1569
+ 51 1581
+ 1298 1280
+ 51 1583
= 1584 585
= 1583 1
+ 1 1280
+ 1 1587
+ 64 1588
+ 5 1297
+ 5 1590
+ 1296 1591
= 1592 1
+ 64 1587
+ 1 1594
+ 1296 1590
+ 5 1596
= 1597 8
+ 1296 8
+ 5 1400
= 1599 1600
* 17 91
+ 1602 8
+ 1602 1
+ 5 1604
= 1603 1605
all 1606
spec 34 64 354
spec 1607 1 1608
spec 1601 1280 1609
refl 1595
law 1611
subst 1598 1594 1282 1610 1612
spec 1601 1587 1609
subst 1593 1595 1283 1613 1614
+ 1280 1569
+ 64 1616
+ 1297 1280
+ 1296 1618
= 1619 1400
= 1618 1
+ 1 13
+ 5 1622
+ 5 17
+ 5 1624
+ 17 1625
= 1626 1
+ 5 13
+ 1 1628
+ 17 1624
+ 5 1630
= 1631 8
spec 1407 1 1408
spec 32 5 1633
refl 1629
law 1635
subst 1632 1628 1587 1634 1636
spec 32 13 1633
subst 1627 1629 1588 1637 1638
+ 5 1569
+ 5 1640
+ 17 1280
+ 17 1642
= 1643 25
= 1642 1
+ 1 8
+ 5 18
= 1647 8
spec 852 1 853
refl 1646
law 1650
subst 1648 8 13 1649 1651
spec 32 1 1633
subst 1645 1646 1622 1652 1653
refl 1641
law 1655
subst 1644 1640 1622 1654 1656
+ 1297 1
+ 17 25
= 1658 1659
+ 91 5
+ 1661 1
= 1662 1404
all 1663
spec 23 5 354
spec 1664 5 1665
spec 1660 1569 1666
subst 1621 1641 1623 1657 1667
subst 1621 1623 1588 1639 1668
refl 1617
law 1670
subst 1620 1616 1588 1669 1671
+ 1298 1
+ 1296 1658
= 1673 1674
+ 1602 5
+ 1676 1
= 1677 1603
all 1678
spec 23 64 354
spec 1679 1280 1680
spec 1675 1569 1681
subst 1586 1617 1589 1672 1682
subst 1586 1589 1283 1615 1683
refl 1582
law 1685
subst 1585 1581 1283 1684 1686
+ 1571 1
+ 51 1673
= 1688 1689
spec 607 1281 608
spec 1690 1569 1691
subst 1580 1582 1284 1687 1692
refl 1576
law 1694
subst 1579 1575 1284 1693 1695
+ 1572 1
+ 51 1688
= 1697 1698
spec 607 1567 608
spec 1699 1569 1700
subst 1574 1576 1285 1696 1701
+ 1568 1269
+ 1572 1266
= 1704 1697
= 1266 1
* 162 1
* 162 5
= 1708 1
+ 55 55
+ 1483 1483
= 1711 1
+ 1 55
+ 5 1483
= 1714 8
refl 1713
law 1716
subst 1715 55 1 1489 1717
= 1711 1493
refl 1710
law 1720
subst 1719 55 1 1489 1721
subst 1712 1713 1569 1718 1722
= 1707 1710
spec 1038 51 1039
spec 1724 1 1725
subst 1709 1710 1569 1723 1726
= 1266 64
refl 1269
law 1729
subst 1728 1080 162 1093 1730
subst 1706 1707 1569 1727 1731
refl 1703
law 1733
subst 1705 1269 1569 1732 1734
+ 1 1266
= 1277 1736
= 1276 1
+ 51 1280
+ 51 1739
+ 1740 64
+ 51 1297
+ 51 1742
+ 1743 1296
= 1744 1
+ 1739 64
+ 51 1746
+ 1742 1296
+ 51 1748
= 1749 585
= 1748 1
+ 1280 64
+ 51 1752
+ 1297 1296
+ 51 1754
= 1755 585
= 1754 1
+ 5 1420
+ 17 1296
+ 17 1759
= 1760 25
refl 1758
law 1762
subst 1761 1420 1398 1421 1763
spec 1660 64 1666
subst 1757 1758 1399 1764 1765
subst 1757 1399 1281 1410 1766
refl 1753
law 1768
subst 1756 1752 1281 1767 1769
+ 1742 1
+ 51 1658
= 1771 1772
spec 607 1280 608
spec 1773 64 1774
subst 1751 1753 1567 1770 1775
refl 1747
law 1777
subst 1750 1746 1567 1776 1778
+ 1743 1
+ 51 1771
= 1780 1781
spec 607 1739 608
spec 1782 64 1783
subst 1745 1747 1568 1779 1784
+ 1740 59
+ 1743 69
= 1787 1780
refl 1786
law 1789
subst 1788 59 64 1431 1790
= 1276 1435
= 1275 1
+ 162 1280
spec 1075 1280 1076
+ 162 1266
+ 162 1274
= 1797 1074
= 1274 1
* 162 17
= 1800 1
* 51 17
+ 1802 1802
= 1803 1
+ 17 1802
= 1805 25
spec 56 5 354
refl 1714
law 1808
subst 1806 1483 5 1807 1809
+ 1 1802
= 1803 1811
refl 1711
law 1813
subst 1812 1483 5 1807 1814
subst 1804 1714 1280 1810 1815
spec 1724 5 1725
subst 1801 1711 1280 1816 1817
= 1274 1428
refl 1266
law 1820
subst 1819 1080 162 1093 1821
subst 1799 1708 1280 1818 1822
refl 1796
law 1824
subst 1798 1266 1280 1823 1825
+ 1 1274
= 1275 1827
refl 1267
law 1829
subst 1828 1080 162 1093 1830
subst 1793 1796 1794 1826 1831
subst 1793 1794 1740 1795 1832
refl 1268
law 1834
subst 1792 1267 1740 1833 1835
subst 1738 1786 1741 1791 1836
subst 1738 1741 1568 1785 1837
refl 1270
law 1839
subst 1737 1268 1568 1838 1840
subst 1566 1703 1570 1735 1841
subst 1566 1570 1285 1702 1842
refl 1563
law 1844
subst 1565 1270 1285 1843 1845
+ 1 1277
= 1278 1847
= 1243 1
= 1243 140
= 1242 377
= 1241 1
= 1241 911
refl 246
law 1854
subst 1853 142 0 658 1855
subst 1852 835 128 910 1856
subst 1852 128 0 381 1857
refl 247
law 1859
subst 1851 246 0 1858 1860
subst 1260 129 51 376 1861
refl 1265
law 1863
subst 1850 247 51 1862 1864
subst 1849 1080 162 1093 1865
refl 1271
law 1867
subst 1848 1265 162 1866 1868
subst 1279 1563 1561 1846 1869
subst 1279 1561 1287 1562 1870
subst 1279 1287 245 1560 1871
mp 1272 1273 1872
intro 1873
mp 1251 1264 1874
subst 1288 245 247 354 1557
mp 1240 1875 1876
intro 1877
mp 248 1878 354
intro 1879
dne 1880
intro 1881
mp 249 354 1882
+ 798 548
+ 1884 0
s 1885
+ 1886 1
+ 123 1245
+ 1888 51
= 1887 1889
imp 1890 84
all 1891
imp 1892 84
+ 811 559
+ 1894 0
s 1895
+ 1896 1
= 1897 5
imp 1898 84
all 1899
imp 1900 84
= 1885 1
imp 1902 84
imp 1901 1903
spec 120 251 354
spec 1904 253 1905
s 251
s 1080
s 1908
+ 1909 1266
+ 1910 59
+ 1911 1269
+ 1907 1912
= 1913 253
spec 1891 1912 354
+ 1909 1274
+ 1916 69
+ 1917 1266
+ 1886 1918
= 1919 1
+ 51 1287
= 1 1889
= 1889 1
+ 1287 51
+ 1304 51
= 1925 1
+ 1286 51
+ 51 1927
+ 1303 51
+ 51 1929
= 1930 585
= 1929 1
+ 1285 51
+ 51 1933
+ 1302 51
+ 51 1935
= 1936 585
= 1935 1
+ 1284 51
+ 51 1939
+ 1301 51
+ 51 1941
= 1942 585
= 1941 1
+ 1283 51
+ 51 1945
+ 1300 51
+ 51 1947
= 1948 585
= 1947 1
+ 1282 51
+ 1 1951
+ 1299 51
+ 5 1953
= 1954 8
= 1953 1
+ 1 1567
spec 1341 1281 1343
+ 1281 51
+ 1 1959
+ 1298 51
+ 5 1961
= 1962 8
= 1961 1
+ 64 1739
+ 1296 585
+ 51 1400
= 1966 1967
spec 1607 51 1608
spec 1968 1280 1969
+ 1280 51
+ 64 1971
+ 1297 51
+ 1296 1973
= 1974 1400
= 1973 1
+ 5 592
+ 17 585
= 1978 859
spec 1407 51 1408
spec 1979 5 1980
+ 5 596
+ 17 849
= 1983 25
refl 1982
law 1985
subst 1984 596 592 854 1986
spec 1660 51 1666
subst 1976 1982 1977 1987 1988
subst 1976 1977 1739 1981 1989
refl 1972
law 1991
subst 1975 1971 1739 1990 1992
spec 1675 51 1681
subst 1964 1972 1965 1993 1994
subst 1964 1965 1567 1970 1995
refl 1960
law 1997
subst 1963 1959 1567 1996 1998
+ 1299 1
+ 5 1673
= 2000 2001
spec 23 1 354
spec 22 1281 2003
spec 2002 51 2004
subst 1956 1960 1957 1999 2005
subst 1956 1957 1316 1958 2006
refl 1952
law 2008
subst 1955 1951 1316 2007 2009
+ 1300 1
+ 5 2000
= 2011 2012
spec 22 1282 2003
spec 2013 51 2014
subst 1950 1952 1335 2010 2015
subst 1950 1335 1284 1344 2016
refl 1946
law 2018
subst 1949 1945 1284 2017 2019
+ 1301 1
+ 51 2011
= 2021 2022
spec 607 1283 608
spec 2023 51 2024
subst 1944 1946 1285 2020 2025
refl 1940
law 2027
subst 1943 1939 1285 2026 2028
+ 1302 1
+ 51 2021
= 2030 2031
spec 607 1284 608
spec 2032 51 2033
subst 1938 1940 1286 2029 2034
refl 1934
law 2036
subst 1937 1933 1286 2035 2037
+ 1303 1
+ 51 2030
= 2039 2040
spec 607 1285 608
spec 2041 51 2042
subst 1932 1934 1287 2038 2043
refl 1928
law 2045
subst 1931 1927 1287 2044 2046
+ 51 2039
= 1306 2048
spec 607 1286 608
spec 2049 51 2050
subst 1926 1928 1921 2047 2051
= 1889 377
= 1888 1
+ 0 1287
spec 3 1287 354
+ 0 243
+ 0 1245
= 2058 2
refl 2057
law 2060
subst 2059 243 1287 1550 2061
+ 1 1245
= 1888 2063
refl 252
law 2065
subst 2064 123 0 385 2066
subst 2054 2057 2055 2062 2067
subst 2054 2055 1287 2056 2068
refl 253
law 2070
subst 2053 252 1287 2069 2071
subst 1923 1924 1921 2052 2072
subst 1922 253 1921 2073 2071
+ 51 1912
+ 51 1918
= 2076 585
= 1918 1
+ 51 1568
+ 51 2079
+ 2080 1569
+ 51 1572
+ 51 2082
+ 2083 1280
= 2084 1
+ 2079 1569
+ 51 2086
+ 2082 1280
+ 51 2088
= 2089 585
= 2088 1
+ 51 1570
+ 51 1573
= 2093 585
refl 2092
law 2095
subst 2094 1570 1285 1702 2096
+ 2082 1
+ 51 1697
= 2098 2099
spec 607 1568 608
spec 2100 1569 2101
subst 2091 2092 1286 2097 2102
refl 2087
law 2104
subst 2090 2086 1286 2103 2105
+ 2083 1
+ 51 2098
= 2107 2108
spec 607 2079 608
spec 2109 1569 2110
subst 2085 2087 1287 2106 2111
+ 2080 1269
+ 2083 1266
= 2114 2107
refl 2113
law 2116
subst 2115 1269 1569 1732 2117
= 1918 1736
= 1917 1
+ 51 1740
+ 51 2121
+ 2122 64
+ 51 1743
+ 51 2124
+ 2125 1296
= 2126 1
+ 2121 64
+ 51 2128
+ 2124 1296
+ 51 2130
= 2131 585
= 2130 1
+ 51 1741
+ 51 1744
= 2135 585
refl 2134
law 2137
subst 2136 1741 1568 1785 2138
+ 2124 1
+ 51 1780
= 2140 2141
spec 607 1740 608
spec 2142 64 2143
subst 2133 2134 2079 2139 2144
refl 2129
law 2146
subst 2132 2128 2079 2145 2147
+ 2125 1
+ 51 2140
= 2149 2150
spec 607 2121 608
spec 2151 64 2152
subst 2127 2129 2080 2148 2153
+ 2122 59
+ 2125 69
= 2156 2149
refl 2155
law 2158
subst 2157 59 64 1431 2159
= 1917 1435
= 1916 1
+ 51 162
+ 51 2163
+ 2164 1280
+ 2164 1297
= 2166 1
+ 2163 1280
+ 51 2168
+ 2163 1297
+ 51 2170
= 2171 585
= 2170 1
+ 51 1794
+ 162 1297
+ 51 2175
= 2176 585
refl 2174
law 2178
subst 2177 1794 1740 1795 2179
+ 2163 1
+ 51 1074
= 2181 2182
spec 607 162 608
spec 2183 1280 2184
subst 2173 2174 2121 2180 2185
refl 2169
law 2187
subst 2172 2168 2121 2186 2188
+ 2164 1
+ 51 2181
= 2190 2191
spec 607 2163 608
spec 2192 1280 2193
subst 2167 2169 2122 2189 2194
+ 2164 1266
+ 2164 1274
= 2197 2190
refl 2196
law 2199
subst 2198 1266 1280 1823 2200
= 1916 1827
= 1909 1
+ 2163 51
= 2204 1
+ 162 51
+ 51 2206
= 2207 585
spec 1075 51 1076
refl 2207
law 2210
subst 2208 2206 2163 2209 2211
spec 2183 51 2184
subst 2205 2207 2164 2212 2213
s 2163
= 1 2204
+ 2163 0
s 2217
= 2218 140
add0 2163
law 2220
refl 2218
law 2222
subst 2219 2217 2163 2221 2223
addS 2163 0
law 2225
subst 2205 2218 2215 2224 2226
refl 2204
law 2228
subst 2216 2204 2215 2227 2229
= 1909 140
= 1908 1
s 162
= 1 2206
= 2206 1
+ 162 0
s 2236
= 2237 140
add0 162
law 2239
refl 2237
law 2241
subst 2238 2236 162 2240 2242
addS 162 0
law 2244
subst 2235 2237 2233 2243 2245
refl 2206
law 2247
subst 2234 2206 2233 2246 2248
= 1908 140
refl 1908
law 2251
subst 2250 1080 162 1093 2252
subst 2232 2233 2206 2249 2253
subst 2232 2206 2163 2209 2254
refl 1909
law 2256
subst 2231 1908 2163 2255 2257
subst 2203 2215 2204 2230 2258
subst 2203 2204 2164 2214 2259
refl 1910
law 2261
subst 2202 1909 2164 2260 2262
subst 2162 2196 2165 2201 2263
subst 2162 2165 2122 2195 2264
refl 1911
law 2266
subst 2161 1910 2122 2265 2267
subst 2120 2155 2123 2160 2268
subst 2120 2123 2080 2154 2269
refl 1912
law 2271
subst 2119 1911 2080 2270 2272
subst 2078 2113 2081 2118 2273
subst 2078 2081 1287 2112 2274
refl 2075
law 2276
subst 2077 1912 1287 2275 2277
+ 1 1918
= 1919 2279
= 1886 140
= 1885 403
= 1884 1
= 1884 730
refl 250
law 2285
subst 2284 217 0 907 2286
subst 2283 724 128 729 2287
subst 2283 128 0 381 2288
refl 251
law 2290
subst 2282 250 0 2289 2291
subst 1902 128 0 381 2292
refl 1907
law 2294
subst 2281 251 0 2293 2295
refl 1913
law 2297
subst 2280 1907 51 2296 2298
subst 1920 2075 1921 2278 2299
subst 1920 1921 253 2074 2300
mp 1914 1915 2301
intro 2302
mp 1893 1906 2303
mp 254 2304 354
intro 2305
dne 2306
intro 2307
mp 255 354 2308
+ 803 0
s 2310
+ 2311 1
+ 799 51
= 2312 2313
imp 2314 84
all 2315
imp 2316 84
+ 123 811
+ 2318 0
s 2319
+ 2320 1
= 2321 5
imp 2322 84
all 2323
imp 2324 84
= 2310 1
imp 2326 84
imp 2325 2327
spec 120 256 354
spec 2328 257 2329
s 256
+ 2331 0
= 2332 257
spec 2315 0 354
+ 2311 0
= 2335 1
= 1 2313
= 2313 1
= 2313 377
refl 257
law 2340
subst 2339 218 0 932 2341
subst 2338 129 51 376 2342
subst 2337 257 51 2343 2341
= 2335 403
= 2311 140
= 2310 403
refl 256
law 2348
subst 2347 220 0 917 2349
subst 2326 128 0 381 2350
refl 2331
law 2352
subst 2346 256 0 2351 2353
refl 2332
law 2355
subst 2345 2331 51 2354 2356
subst 2336 159 51 402 2357
subst 2336 51 257 2344 2358
mp 2333 2334 2359
intro 2360
mp 2317 2330 2361
mp 258 2362 354
intro 2363
dne 2364
intro 2365
mp 263 354 2366
+ 954 0
s 2368
+ 2369 1
+ 959 51
= 2370 2371
imp 2372 84
all 2373
imp 2374 84
+ 965 0
s 2376
+ 2377 1
= 2378 5
imp 2379 84
all 2380
imp 2381 84
= 2368 1
imp 2383 84
imp 2382 2384
spec 120 264 354
spec 2385 265 2386
s 264
+ 2388 1151
= 2389 265
spec 2373 1151 354
+ 2369 1155
= 2392 1
= 1 2371
= 2371 1
= 2371 377
refl 265
law 2397
subst 2396 231 839 1067 2398
subst 2395 1161 1158 1174 2399
subst 2394 265 1158 2400 2398
= 2392 1209
= 2369 140
= 2368 403
refl 264
law 2405
subst 2404 233 0 1102 2406
subst 2383 128 0 381 2407
refl 2388
law 2409
subst 2403 264 0 2408 2410
refl 2389
law 2412
subst 2402 2388 51 2411 2413
subst 2393 1197 1158 1208 2414
subst 2393 1158 265 2401 2415
mp 2390 2391 2416
intro 2417
mp 2375 2387 2418
mp 266 2419 354
intro 2420
dne 2421
intro 2422
mp 267 354 2423
= 269 268
+ 1127 51
s 2426
+ 2427 1
+ 1131 0
= 2428 2429
imp 2430 84
all 2431
imp 2432 84
+ 1137 51
s 2434
+ 2435 1
= 2436 5
imp 2437 84
all 2438
imp 2439 84
= 2426 1
imp 2441 84
imp 2440 2442
spec 120 269 354
spec 2443 268 2444
s 269
+ 2446 5
= 2447 268
spec 2431 5 354
+ 2427 17
= 2450 1
= 1 2429
= 2429 1
= 2429 403
refl 268
law 2455
subst 2454 239 839 1191 2456
subst 2453 986 839 988 2457
subst 2452 268 839 2458 2456
= 2450 42
= 2427 1
= 2427 140
= 2426 377
refl 269
law 2464
subst 2463 237 0 1219 2465
subst 2441 129 51 376 2466
refl 2446
law 2468
subst 2462 269 51 2467 2469
subst 2461 1080 162 1093 2470
refl 2447
law 2472
subst 2460 2446 162 2471 2473
subst 2451 1073 839 1077 2474
subst 2451 839 268 2459 2475
mp 2448 2449 2476
intro 2477
mp 2433 2445 2478
subst 2452 268 269 354 2456
mp 2425 2479 2480
intro 2481
mp 270 2482 354
intro 2483
dne 2484
intro 2485
mp 271 354 2486
+ 1241 0
s 2488
+ 2489 1
+ 1246 51
= 2490 2491
imp 2492 84
all 2493
imp 2494 84
+ 1252 0
s 2496
+ 2497 1
= 2498 5
imp 2499 84
all 2500
imp 2501 84
= 2488 1
imp 2503 84
imp 2502 2504
spec 120 272 354
spec 2505 273 2506
s 272
+ 2508 1912
= 2509 273
spec 2493 1912 354
+ 2489 1918
= 2512 1
= 1 2491
= 2491 1
= 2491 377
refl 273
law 2517
subst 2516 244 1287 1555 2518
subst 2515 1924 1921 2052 2519
subst 2514 273 1921 2520 2518
= 2512 2279
= 2489 140
= 2488 403
refl 272
law 2525
subst 2524 246 0 1858 2526
subst 2503 128 0 381 2527
refl 2508
law 2529
subst 2523 272 0 2528 2530
refl 2509
law 2532
subst 2522 2508 51 2531 2533
subst 2513 2075 1921 2278 2534
subst 2513 1921 273 2521 2535
mp 2510 2511 2536
intro 2537
mp 2495 2507 2538
mp 274 2539 354
intro 2540
dne 2541
intro 2542
mp 275 354 2543
= 277 276
+ 1884 51
s 2546
+ 2547 1
+ 1888 0
= 2548 2549
imp 2550 84
all 2551
imp 2552 84
+ 1894 51
s 2554
+ 2555 1
= 2556 5
imp 2557 84
all 2558
imp 2559 84
= 2546 1
imp 2561 84
imp 2560 2562
spec 120 277 354
spec 2563 276 2564
s 277
+ 2566 1270
= 2567 276
spec 2551 1270 354
+ 2547 1277
= 2570 1
= 1 2549
= 2549 1
= 2549 403
refl 276
law 2575
subst 2574 252 1287 2069 2576
subst 2573 1290 1287 1292 2577
subst 2572 276 1287 2578 2576
= 2570 1847
= 2547 1
= 2547 140
= 2546 377
refl 277
law 2584
subst 2583 250 0 2289 2585
subst 2561 129 51 376 2586
refl 2566
law 2588
subst 2582 277 51 2587 2589
subst 2581 1080 162 1093 2590
refl 2567
law 2592
subst 2580 2566 162 2591 2593
subst 2571 1563 1561 1846 2594
subst 2571 1561 1287 1562 2595
subst 2571 1287 276 2579 2596
mp 2568 2569 2597
intro 2598
mp 2553 2565 2599
subst 2572 276 277 354 2576
mp 2545 2600 2601
intro 2602
mp 278 2603 354
intro 2604
dne 2605
intro 2606
mp 279 2544 2607
intro 2608
mp 282 2487 2609
intro 2610
mp 285 2424 2611
intro 2612
mp 288 2367 2613
intro 2614
mp 291 2309 2615
intro 2616
mp 294 1883 2617
intro 2618
mp 297 1239 2619
intro 2620
mp 300 1126 2621
intro 2622
mp 303 952 2623
intro 2624
mp 306 797 2625
intro 2626
mp 309 796 2627
intro 2628
mp 312 795 2629
intro 2630
mp 315 794 2631
intro 2632
mp 318 793 2633
intro 2634
mp 321 784 2635
intro 2636
mp 324 783 2637
intro 2638
mp 327 782 2639
intro 2640
mp 330 781 2641
intro 2642
mp 333 780 2643
intro 2644
mp 336 764 2645
intro 2646
mp 339 691 2647
intro 2648
mp 342 547 2649
intro 2650
mp 345 484 2651
intro 2652
mp 348 426 2653
intro 2654
gen 2655
gen 2656
intro 2657
= 113 17
imp 2659 84
all 2660
imp 2661 84
spec 110 5 354
= 8 17
imp 2664 84
all 2665
imp 2666 84
+ 809 1
= 2668 17
imp 2669 84
all 2670
imp 2671 84
= 2668 5
imp 2673 84
all 2674
imp 2675 84
imp 87 2676
imp 2672 2677
v n4
s 2679
+ 2680 1
= 2681 17
imp 2682 84
all 2683
imp 2684 84
= 2681 5
imp 2686 84
all 2687
imp 2688 84
imp 87 2689
imp 2685 2690
all 2691
spec 104 6 354
spec 2692 1 2693
spec 2678 5 2694
mp 117 2695 354
= 1 5
spec 89 1 354
spec 88 5 2698
= 1 17
refl 5
law 2701
subst 2700 5 1 354 2702
mp 2697 2699 2703
mp 2667 2696 2704
mp 2662 2663 2705
intro 2706
intro 2707
gen 2708
gen 2709
mp 121 2658 2710
intro 2711
= 140 0
nz 1
law 2714
+ 5 140
= 2716 635
+ 1 6
= 2718 403
= 6 0
imp 2719 2720
+ 1 112
= 2722 13
= 112 5
imp 2723 2724
all 2725
spec 46 140 354
spec 2726 0 2727
spec 2721 5 2728
+ 17 6
= 2730 1
+ 112 5
= 2732 1
= 1 884
refl 635
law 2735
subst 2734 635 5 888 2736
subst 2733 5 635 2737 354
+ 51 13
= 1 2732
+ 846 5
= 2741 1
+ 51 18
= 2743 585
refl 605
law 2745
subst 2744 8 13 1649 2746
spec 860 1 861
subst 2742 605 2739 2747 2748
= 2732 13
refl 7
law 2751
subst 2750 6 592 898 2752
subst 2733 604 2739 2749 2753
subst 2740 7 2739 2754 2752
+ 17 592
= 2756 1
spec 1979 1 1980
subst 2757 605 2739 2747 2758
= 2730 25
refl 2716
law 2761
subst 2760 140 585 649 2762
subst 2731 1340 2739 2759 2763
subst 2731 2739 7 2755 2764
subst 2731 7 635 2738 2765
mp 2717 2729 2766
mp 2713 2715 2767
mp 84 354 2768
intro 2769
gen 2770
mp 108 354 2771
intro 2772
dne 2773
intro 2774
gen 2775
mp 111 2712 2776
intro 2777
+ 2679 1
= 2779 17
imp 2780 84
all 2781
imp 2782 84
v n5
+ 2784 1
= 2785 91
imp 2786 84
all 2787
imp 2788 84
+ 2679 8
= 2790 17
spec 2787 8 354
+ 2784 18
= 2793 1
= 1 91
+ 2679 5
= 1 2796
refl 92
law 2798
subst 2797 92 17 354 2799
refl 17
law 2801
subst 2795 17 92 2800 2802
= 2793 13
= 1 2679
+ 2784 17
= 1 2806
refl 2796
law 2808
subst 2807 2796 91 354 2809
refl 91
law 2811
subst 2805 91 2796 2810 2812
+ 5 2679
+ 1 2814
+ 2796 1
+ 2806 5
= 1 2817
= 2817 1
+ 2814 1
+ 17 2784
+ 2821 5
= 2822 1
+ 1 2679
+ 5 2824
spec 32 2679 1633
+ 5 2779
+ 2784 5
+ 17 2828
= 2829 25
+ 1 2784
= 2785 2831
spec 15 2679 354
spec 2832 1 2833
refl 2827
law 2835
subst 2830 2779 2824 2834 2836
+ 2821 1
+ 17 2785
= 2838 2839
spec 1664 2679 1665
spec 2840 1 2841
subst 2823 2827 2825 2837 2842
subst 2823 2825 2815 2826 2843
= 2817 13
spec 2832 5 2833
refl 2816
law 2847
subst 2845 2796 2814 2846 2848
subst 2819 2820 2815 2844 2849
subst 2818 2816 2815 2850 2848
+ 2679 13
+ 2784 1624
= 2853 1
+ 1 2796
+ 5 2806
= 2856 8
refl 2855
law 2858
subst 2857 2796 2814 2846 2859
+ 2784 8
+ 5 2785
= 2861 2862
v n6
+ 2864 8
+ 2864 1
+ 5 2866
= 2865 2867
all 2868
spec 34 2679 354
spec 2869 1 2870
spec 2863 5 2871
subst 2854 2855 2815 2860 2872
= 2793 2785
refl 2790
law 2875
subst 2874 8 13 1649 2876
subst 2794 2852 2815 2873 2877
subst 2794 2815 2816 2851 2878
subst 2804 2796 91 2813 2879
subst 2794 92 17 2803 2880
mp 2791 2792 2881
intro 2882
mp 2789 354 2883
intro 2884
gen 2885
mp 95 354 2886
intro 2887
dne 2888
mp 2783 354 2889
intro 2890
gen 2891
mp 95 354 2892
intro 2893
dne 2894
intro 2895
intro 2896
gen 2897
gen 2898
gen 2899
mp 105 2778 2900
intro 2901
= 635 1
spec 85 0 354
= 884 1
subst 2905 5 1 354 888
mp 2903 2904 2906
intro 2907
intro 2908
gen 2909
gen 2910
mp 90 2902 2911
intro 2912
+ 91 17
* 2914 5
= 2915 1
* 1 18
* 5 2914
= 2918 1
+ 1428 64
* 5 91
+ 2921 1296
= 2922 1
+ 70 64
+ 1445 1296
+ 1445 1
= 2925 2926
spec 66 1 354
spec 65 5 2928
refl 2924
law 2930
subst 2927 64 59 2929 2931
+ 1 1296
= 2922 2933
spec 65 17 2928
refl 2920
law 2936
subst 2934 1428 70 2935 2937
subst 2923 2924 77 2932 2938
* 5 92
+ 2921 59
= 2940 2941
spec 74 1 354
spec 73 17 2943
spec 2942 5 2944
subst 2919 2920 77 2939 2945
* 2914 1
* 1 2914
= 2947 2948
spec 66 18 354
spec 2949 1 2950
subst 2916 2917 77 2946 2951
gen 2952
gen 2953
gen 2954
mp 81 2913 2955
intro 2956
* 17 2716
* 17 140
+ 69 2959
= 2958 2960
imp 72 2961
all 2962
* 5 403
* 5 0
+ 59 2965
= 2964 2966
ind 72
* 17 635
= 2969 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2973 2974
* 17 0
= 1 2976
mul0 5
law 2978
refl 2965
law 2980
subst 2977 2965 0 2979 2981
refl 2972
law 2983
subst 2975 0 2965 2982 2984
= 1 2973
add0 59
law 2987
subst 2986 2972 59 2988 2984
subst 2971 2972 2966 2985 2989
= 2969 70
refl 2964
law 2992
subst 2991 403 1 639 2993
subst 2970 59 2966 2990 2994
mp 2967 2968 2995
* 91 2730
= 2997 1
* 17 9
s 18
* 91 3000
= 3001 1
+ 68 17
* 91 18
+ 3004 91
= 3005 1
+ 71 17
* 91 17
+ 3008 1445
+ 3009 91
= 3010 1
+ 70 17
+ 69 3012
+ 1445 91
+ 3008 3014
+ 3008 1
= 3015 3016
* 91 6
= 1 3018
mulS 17 1
law 3020
refl 2959
law 3022
subst 3019 2959 3012 3021 3023
refl 3013
law 3025
subst 3017 3012 2959 3024 3026
+ 3009 1
+ 3008 2926
= 3028 3029
* 2679 91
+ 3031 5
+ 3032 1
+ 3031 8
= 3033 3034
all 3035
spec 23 69 354
spec 3036 70 3037
spec 3030 17 3038
subst 3011 3013 2960 3027 3039
+ 1 91
= 3005 3041
refl 3003
law 3043
subst 3042 68 71 354 3044
subst 3006 3007 2960 3040 3045
mulS 17 8
law 3047
subst 3002 3003 2960 3046 3048
= 2997 1446
addS 5 1
law 3051
refl 2958
law 3053
subst 3050 2716 9 3052 3054
subst 2998 2999 2960 3049 3055
intro 3056
gen 3057
mp 2963 2996 3058
gen 3059
gen 3060
mp 75 2957 3061
intro 3062
* 5 140
* 140 5
= 3064 3065
imp 65 3066
all 3067
= 843 48
ind 65
= 2965 1
* 0 5
= 1 3072
spec 49 1 354
refl 48
law 3075
subst 3073 48 0 3074 3076
mul0 1
law 3078
subst 3071 0 48 3077 3079
mp 3069 3070 3080
* 17 6
= 3082 1
+ 59 5
+ 69 17
= 3085 1
* 6 17
= 1 3087
spec 62 1 354
spec 61 5 3089
refl 3065
law 3091
subst 3088 3065 1398 3090 3092
= 3085 42
refl 3084
law 3095
subst 3094 59 64 354 3096
subst 3086 1398 3065 3093 3097
mulS 5 1
law 3099
subst 3083 3084 3065 3098 3100
intro 3101
gen 3102
mp 3068 3081 3103
gen 3104
mp 67 3063 3105
intro 3106
* 6 140
+ 3064 140
= 3108 3109
imp 61 3110
all 3111
* 140 0
+ 843 0
= 3113 3114
ind 61
* 6 0
= 3117 1
= 0 1
+ 2965 0
= 1 3120
add0 843
law 3122
refl 3114
law 3124
subst 3121 3114 843 3123 3125
= 1 2965
refl 843
law 3128
subst 3127 843 0 3079 3129
subst 3119 843 3114 3126 3130
mul0 140
law 3132
subst 3118 0 3114 3131 3133
mp 3115 3116 3134
* 112 6
= 3136 1
+ 58 6
* 112 5
+ 3139 112
= 3140 1
+ 60 6
+ 69 5
+ 3143 112
= 3144 1
+ 60 5
s 3146
+ 3143 17
s 3148
= 3149 1
+ 3084 1
s 3151
+ 3085 5
s 3153
= 3154 1
+ 3084 140
+ 3085 6
= 3157 2718
= 1 3082
refl 3064
law 3160
subst 3159 3064 3084 3100 3161
refl 3156
law 3163
subst 3158 3084 3064 3162 3164
= 1 3157
addS 3084 1
law 3167
subst 3166 3156 3152 3168 3164
subst 3155 3156 3109 3165 3169
= 3149 140
+ 3143 1
+ 2974 5
= 3172 3173
+ 3008 5
+ 3175 1
+ 3016 5
= 3176 3177
all 3178
spec 29 59 354
spec 3179 1 3180
spec 3174 5 3181
refl 3147
law 3183
subst 3171 3146 3151 3182 3184
subst 3150 3152 3109 3170 3185
addS 60 5
law 3187
subst 3145 3147 3109 3186 3188
= 3140 2722
refl 3138
law 3191
subst 3190 58 60 354 3192
subst 3141 3142 3109 3189 3193
mulS 6 1
law 3195
subst 3137 3138 3109 3194 3196
intro 3197
gen 3198
mp 3112 3135 3199
gen 3200
mp 63 3107 3201
intro 3202
* 51 140
= 3204 140
imp 56 3205
all 3206
= 153 0
ind 56
mul0 51
law 3210
mp 3208 3209 3211
* 51 6
= 3213 1
+ 55 51
+ 1483 51
= 3216 1
+ 55 0
s 3218
+ 1483 0
s 3220
= 3221 1
s 55
s 1483
= 3224 140
refl 3223
law 3226
subst 3225 55 1 354 3227
= 3221 140
add0 55
law 3230
refl 3219
law 3232
subst 3229 3218 55 3231 3233
subst 3222 3223 140 3228 3234
addS 55 0
law 3236
subst 3217 3219 140 3235 3237
mulS 51 1
law 3239
subst 3214 3215 140 3238 3240
intro 3241
gen 3242
mp 3207 3212 3243
mp 57 3203 3244
intro 3245
= 1013 1
+ 843 1
+ 2965 5
= 3249 1
spec 3 1 354
= 3249 13
refl 3248
law 3253
subst 3252 843 0 3079 3254
subst 3250 2 1 3251 3255
mulS 1 0
law 3257
subst 3247 3248 1 3256 3258
gen 3259
mp 54 3246 3260
intro 3261
* 0 140
= 3263 0
imp 49 3264
all 3265
= 123 0
ind 49
mp 3267 3268 385
* 0 6
= 3270 1
+ 48 0
+ 3072 0
= 3273 1
add0 48
law 3275
subst 3274 48 0 354 3276
mulS 0 1
law 3278
subst 3271 3272 0 3277 3279
intro 3280
gen 3281
mp 3266 3269 3282
mp 50 3262 3283
intro 3284
= 92 25
= 91 17
imp 3286 3287
= 2779 8
= 2679 5
imp 3289 3290
all 3291
spec 40 17 354
spec 3292 5 3293
spec 3288 1 3294
= 1661 1
+ 5 91
= 3297 1
spec 14 5 599
subst 3298 13 8 3299 354
= 92 3041
spec 15 17 354
spec 3301 1 3302
subst 3296 42 8 3300 3303
mp 36 3295 3304
intro 3305
gen 3306
gen 3307
gen 3308
mp 47 3285 3309
intro 3310
+ 17 140
= 3312 2716
imp 3313 37
imp 38 3314
all 3315
= 635 403
imp 3317 82
ind 38
= 17 1
subst 2905 403 1 639 354
subst 3320 635 1 3321 2737
intro 3322
mp 3318 3319 3323
s 25
= 3325 9
inj 25 8
law 3327
s 1661
= 3329 1
+ 91 6
= 3331 1
subst 3332 2716 9 3052 354
= 1 3331
addS 17 1
law 3335
refl 3312
law 3337
subst 3334 3312 3325 3336 3338
subst 3330 3312 9 3333 3339
mp 3326 3328 3340
mp 36 354 3341
intro 3342
intro 3343
gen 3344
mp 3316 3324 3345
gen 3346
gen 3347
mp 41 3311 3348
intro 3349
+ 91 18
= 3351 1
+ 2914 5
= 3353 1
+ 1624 1
+ 17 91
+ 3356 1
+ 17 92
= 3357 3358
spec 1664 17 1665
spec 3359 1 3360
= 3353 13
spec 3301 5 3302
refl 19
law 3364
subst 3362 18 1624 3363 3365
subst 3354 3355 31 3361 3366
= 1 3353
+ 2914 1
+ 91 25
= 3369 3370
= 2816 2790
all 3372
spec 23 17 354
spec 3373 5 3374
spec 3371 1 3375
subst 3368 19 20 3376 3365
subst 3352 19 31 3367 3377
gen 3378
gen 3379
gen 3380
mp 35 3350 3381
intro 3382
+ 17 13
+ 1661 17
= 1 3385
spec 3373 1 3374
spec 1663 5 3387
refl 26
law 3389
subst 3386 26 3384 3388 3390
= 3351 92
refl 20
law 3393
subst 3392 8 13 1649 3394
subst 3352 3384 26 3391 3395
subst 3354 20 26 3396 3376
gen 3397
gen 3398
gen 3399
mp 30 3383 3400
intro 3401
+ 18 140
+ 17 2716
= 3403 3404
imp 21 3405
all 3406
+ 8 0
+ 5 403
= 3408 3409
ind 21
+ 18 0
= 3412 1
= 18 25
= 1 635
refl 403
law 3416
subst 3415 403 1 639 3417
refl 8
law 3419
subst 3414 1 403 3418 3420
add0 8
law 3422
subst 3413 8 3409 3421 3423
mp 3410 3411 3424
+ 2914 6
= 3426 1
s 19
s 3353
= 3429 1
s 20
s 3351
= 3432 1
+ 17 9
+ 91 3000
= 3435 92
= 1 2730
subst 3437 2716 9 3052 2762
refl 3434
law 3439
subst 3436 9 2716 3438 3440
= 1 3435
addS 17 8
law 3443
subst 3442 3434 3431 3444 3440
subst 3433 3434 3404 3441 3445
= 3429 140
refl 3428
law 3448
subst 3447 19 20 354 3449
subst 3430 3431 3404 3446 3450
addS 18 1
law 3452
subst 3427 3428 3404 3451 3453
intro 3454
gen 3455
mp 3407 3425 3456
gen 3457
gen 3458
mp 24 3402 3459
intro 3460
+ 140 5
= 2716 3462
imp 14 3463
all 3464
= 403 2
ind 14
+ 0 5
= 1 3468
refl 2
law 3470
subst 3469 2 1 3251 3471
subst 2903 1 2 3472 639
mp 3466 3467 3473
= 3000 1
s 13
+ 6 17
= 1 3477
spec 11 1 354
spec 10 5 3479
refl 3462
law 3481
subst 3478 3462 3476 3480 3482
= 3000 140
refl 9
law 3485
subst 3484 8 13 354 3486
subst 3475 3476 3462 3483 3487
subst 2731 9 3462 3488 3052
intro 3489
gen 3490
mp 3465 3474 3491
gen 3492
mp 16 3461 3493
intro 3494
+ 6 140
s 2716
= 3496 3497
imp 10 3498
all 3499
+ 140 0
= 3501 634
ind 10
+ 6 0
= 3504 1
= 6 140
refl 140
law 3507
subst 3506 1 403 3418 3508
add0 140
law 3510
subst 3505 140 634 3509 3511
mp 3502 3503 3512
+ 112 6
= 3514 1
s 7
s 2732
= 3517 1
s 9
s 3000
= 3520 140
refl 3519
law 3522
subst 3521 9 2716 3438 3523
= 3517 140
refl 3516
law 3526
subst 3525 7 9 354 3527
subst 3518 3519 3497 3524 3528
addS 6 1
law 3530
subst 3515 3516 3497 3529 3531
intro 3532
gen 3533
mp 3500 3513 3534
gen 3535
mp 12 3495 3536
intro 3537
+ 0 140
= 3539 140
imp 3 3540
all 3541
= 128 0
ind 3
mp 3543 3544 381
+ 0 6
= 3546 1
s 2
s 3468
= 3549 140
refl 3548
law 3551
subst 3550 2 1 354 3552
addS 0 1
law 3554
subst 3547 3548 140 3553 3555
intro 3556
gen 3557
mp 3542 3545 3558
mp 4 3538 3559"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((0 * 0) + (0 * 0)) + 0) = (((0 * 0) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) → ((((((((0 * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) → ((((((((0 * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) → ((((((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) → ((((((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ 0) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0))) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → ((((((((0 * 0) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → ((((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → ((((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → ((((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → ((((((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → (((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0))) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) → (((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) → ((((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) → ((((((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) → ((((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) → ((((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) → ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((0 * 0) + (0 * 0)) + 0) = (((0 * 0) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) ∧ ((((((0 * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) ∧ ((((((0 * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) ∧ ((((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) ∧ ((((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ 0) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0))) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) ∧ ((((((0 * 0) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) ∧ ((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) ∧ ((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) ∧ ((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) ∧ ((((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) ∧ (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0))) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) ∧ (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) ∧ ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) ∧ ((((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) ∧ ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) ∧ ((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) ∧ (((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))))))))))))))))))))))))))))) :=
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
