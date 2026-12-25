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
+ 0 2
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
s 0
* 0 23
+ 24 1
+ 0 25
+ 26 4
= 27 26
imp 28 7
all 29
imp 30 7
+ 0 23
= 12 32
imp 33 7
all 34
imp 35 7
imp 36 7
imp 16 37
imp 38 7
imp 39 7
+ 23 0
+ 41 4
= 42 11
imp 43 7
all 44
imp 45 7
imp 46 7
imp 16 47
imp 48 7
imp 40 49
imp 31 50
+ 1 24
+ 0 52
+ 53 4
= 54 53
imp 55 7
all 56
imp 57 7
+ 32 4
= 59 11
imp 60 7
all 61
imp 62 7
imp 63 7
imp 16 64
imp 65 7
imp 66 7
= 12 41
imp 68 7
all 69
imp 70 7
imp 71 7
imp 16 72
imp 73 7
imp 67 74
imp 58 75
v n1
s 77
s 78
* 0 79
+ 80 1
+ 0 81
+ 82 4
= 83 82
imp 84 7
all 85
imp 86 7
+ 0 79
= 12 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 16 93
imp 94 7
imp 95 7
+ 79 0
+ 97 4
= 98 11
imp 99 7
all 100
imp 101 7
imp 102 7
imp 16 103
imp 104 7
imp 96 105
imp 87 106
+ 1 80
+ 0 108
+ 109 4
= 110 109
imp 111 7
all 112
imp 113 7
+ 88 4
= 115 11
imp 116 7
all 117
imp 118 7
imp 119 7
imp 16 120
imp 121 7
imp 122 7
= 12 97
imp 124 7
all 125
imp 126 7
imp 127 7
imp 16 128
imp 129 7
imp 123 130
imp 114 131
* 23 0
+ 1 133
+ 0 134
+ 135 4
+ 133 1
+ 0 137
= 136 138
imp 139 7
all 140
imp 141 7
imp 36 17
imp 143 7
imp 144 7
imp 46 17
imp 146 7
imp 145 147
imp 142 148
+ 24 133
+ 0 150
+ 151 4
* 23 23
+ 153 1
+ 0 154
= 152 155
imp 156 7
all 157
imp 158 7
imp 36 37
imp 160 7
imp 161 7
imp 46 47
imp 163 7
imp 162 164
imp 159 165
+ 1 153
+ 0 167
+ 168 4
+ 133 24
+ 0 170
= 169 171
imp 172 7
all 173
imp 174 7
imp 36 64
imp 176 7
imp 177 7
imp 46 72
imp 179 7
imp 178 180
imp 175 181
+ 80 133
+ 0 183
+ 184 4
* 23 79
+ 186 1
+ 0 187
= 185 188
imp 189 7
all 190
imp 191 7
imp 36 93
imp 193 7
imp 194 7
imp 46 103
imp 196 7
imp 195 197
imp 192 198
+ 1 186
+ 0 200
+ 201 4
+ 133 80
+ 0 203
= 202 204
imp 205 7
all 206
imp 207 7
imp 36 120
imp 209 7
imp 210 7
imp 46 128
imp 212 7
imp 211 213
imp 208 214
+ 138 4
= 216 135
imp 217 7
all 218
imp 219 7
imp 63 17
imp 221 7
imp 222 7
imp 71 17
imp 224 7
imp 223 225
imp 220 226
+ 155 4
= 228 151
imp 229 7
all 230
imp 231 7
imp 63 37
imp 233 7
imp 234 7
imp 71 47
imp 236 7
imp 235 237
imp 232 238
+ 171 4
= 240 168
imp 241 7
all 242
imp 243 7
imp 63 64
imp 245 7
imp 246 7
imp 71 72
imp 248 7
imp 247 249
imp 244 250
+ 188 4
= 252 184
imp 253 7
all 254
imp 255 7
imp 63 93
imp 257 7
imp 258 7
imp 71 103
imp 260 7
imp 259 261
imp 256 262
+ 204 4
= 264 201
imp 265 7
all 266
imp 267 7
imp 63 120
imp 269 7
imp 270 7
imp 71 128
imp 272 7
imp 271 273
imp 268 274
v n2
s 276
s 277
* 278 0
+ 1 279
+ 0 280
+ 281 4
+ 279 1
+ 0 283
= 282 284
imp 285 7
all 286
imp 287 7
+ 0 278
= 12 289
imp 290 7
all 291
imp 292 7
imp 293 17
imp 294 7
imp 295 7
+ 278 0
+ 297 4
= 298 11
imp 299 7
all 300
imp 301 7
imp 302 17
imp 303 7
imp 296 304
imp 288 305
+ 24 279
+ 0 307
+ 308 4
* 278 23
+ 310 1
+ 0 311
= 309 312
imp 313 7
all 314
imp 315 7
imp 293 37
imp 317 7
imp 318 7
imp 302 47
imp 320 7
imp 319 321
imp 316 322
+ 1 310
+ 0 324
+ 325 4
+ 279 24
+ 0 327
= 326 328
imp 329 7
all 330
imp 331 7
imp 293 64
imp 333 7
imp 334 7
imp 302 72
imp 336 7
imp 335 337
imp 332 338
+ 80 279
+ 0 340
+ 341 4
* 278 79
+ 343 1
+ 0 344
= 342 345
imp 346 7
all 347
imp 348 7
imp 293 93
imp 350 7
imp 351 7
imp 302 103
imp 353 7
imp 352 354
imp 349 355
+ 1 343
+ 0 357
+ 358 4
+ 279 80
+ 0 360
= 359 361
imp 362 7
all 363
imp 364 7
imp 293 120
imp 366 7
imp 367 7
imp 302 128
imp 369 7
imp 368 370
imp 365 371
+ 284 4
= 373 281
imp 374 7
all 375
imp 376 7
+ 289 4
= 378 11
imp 379 7
all 380
imp 381 7
imp 382 17
imp 383 7
imp 384 7
= 12 297
imp 386 7
all 387
imp 388 7
imp 389 17
imp 390 7
imp 385 391
imp 377 392
+ 312 4
= 394 308
imp 395 7
all 396
imp 397 7
imp 382 37
imp 399 7
imp 400 7
imp 389 47
imp 402 7
imp 401 403
imp 398 404
+ 328 4
= 406 325
imp 407 7
all 408
imp 409 7
imp 382 64
imp 411 7
imp 412 7
imp 389 72
imp 414 7
imp 413 415
imp 410 416
+ 345 4
= 418 341
imp 419 7
all 420
imp 421 7
imp 382 93
imp 423 7
imp 424 7
imp 389 103
imp 426 7
imp 425 427
imp 422 428
+ 361 4
= 430 358
imp 431 7
all 432
imp 433 7
imp 382 120
imp 435 7
imp 436 7
imp 389 128
imp 438 7
imp 437 439
imp 434 440
imp 441 7
imp 429 442
imp 443 7
imp 444 7
imp 417 445
imp 446 7
imp 447 7
imp 405 448
imp 449 7
imp 450 7
imp 393 451
imp 452 7
imp 453 7
imp 372 454
imp 455 7
imp 456 7
imp 356 457
imp 458 7
imp 459 7
imp 339 460
imp 461 7
imp 462 7
imp 323 463
imp 464 7
imp 465 7
imp 306 466
imp 467 7
imp 468 7
imp 275 469
imp 470 7
imp 471 7
imp 263 472
imp 473 7
imp 474 7
imp 251 475
imp 476 7
imp 477 7
imp 239 478
imp 479 7
imp 480 7
imp 227 481
imp 482 7
imp 483 7
imp 215 484
imp 485 7
imp 486 7
imp 199 487
imp 488 7
imp 489 7
imp 182 490
imp 491 7
imp 492 7
imp 166 493
imp 494 7
imp 495 7
imp 149 496
imp 497 7
imp 498 7
imp 132 499
imp 500 7
imp 501 7
imp 107 502
imp 503 7
imp 504 7
imp 76 505
imp 506 7
imp 507 7
imp 51 508
imp 509 7
imp 510 7
imp 22 511
imp 512 7
all 513
all 514"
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
+ 0 150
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
+ 0 51
= 158 163
imp 164 83
all 165
imp 166 83
imp 167 83
imp 162 168
imp 169 83
imp 170 83
+ 51 0
+ 172 1
= 173 157
imp 174 83
all 175
imp 176 83
imp 177 83
imp 162 178
imp 179 83
imp 171 180
imp 156 181
+ 149 148
+ 0 183
+ 184 1
= 185 184
imp 186 83
all 187
imp 188 83
+ 163 1
= 190 157
imp 191 83
all 192
imp 193 83
imp 194 83
imp 162 195
imp 196 83
imp 197 83
= 158 172
imp 199 83
all 200
imp 201 83
imp 202 83
imp 162 203
imp 204 83
imp 198 205
imp 189 206
s 6
* 0 208
+ 209 149
+ 0 210
+ 211 1
= 212 211
imp 213 83
all 214
imp 215 83
+ 0 208
= 158 217
imp 218 83
all 219
imp 220 83
imp 221 83
imp 162 222
imp 223 83
imp 224 83
+ 208 0
+ 226 1
= 227 157
imp 228 83
all 229
imp 230 83
imp 231 83
imp 162 232
imp 233 83
imp 225 234
imp 216 235
+ 149 209
+ 0 237
+ 238 1
= 239 238
imp 240 83
all 241
imp 242 83
+ 217 1
= 244 157
imp 245 83
all 246
imp 247 83
imp 248 83
imp 162 249
imp 250 83
imp 251 83
= 158 226
imp 253 83
all 254
imp 255 83
imp 256 83
imp 162 257
imp 258 83
imp 252 259
imp 243 260
* 51 0
+ 149 262
+ 0 263
+ 264 1
+ 262 149
+ 0 266
= 265 267
imp 268 83
all 269
imp 270 83
imp 162 83
imp 167 272
imp 273 83
imp 274 83
imp 177 272
imp 276 83
imp 275 277
imp 271 278
+ 148 262
+ 0 280
+ 281 1
* 51 51
+ 283 149
+ 0 284
= 282 285
imp 286 83
all 287
imp 288 83
imp 167 168
imp 290 83
imp 291 83
imp 177 178
imp 293 83
imp 292 294
imp 289 295
+ 149 283
+ 0 297
+ 298 1
+ 262 148
+ 0 300
= 299 301
imp 302 83
all 303
imp 304 83
imp 167 195
imp 306 83
imp 307 83
imp 177 203
imp 309 83
imp 308 310
imp 305 311
+ 209 262
+ 0 313
+ 314 1
* 51 208
+ 316 149
+ 0 317
= 315 318
imp 319 83
all 320
imp 321 83
imp 167 222
imp 323 83
imp 324 83
imp 177 232
imp 326 83
imp 325 327
imp 322 328
+ 149 316
+ 0 330
+ 331 1
+ 262 209
+ 0 333
= 332 334
imp 335 83
all 336
imp 337 83
imp 167 249
imp 339 83
imp 340 83
imp 177 257
imp 342 83
imp 341 343
imp 338 344
+ 267 1
= 346 264
imp 347 83
all 348
imp 349 83
imp 194 272
imp 351 83
imp 352 83
imp 202 272
imp 354 83
imp 353 355
imp 350 356
+ 285 1
= 358 281
imp 359 83
all 360
imp 361 83
imp 194 168
imp 363 83
imp 364 83
imp 202 178
imp 366 83
imp 365 367
imp 362 368
+ 301 1
= 370 298
imp 371 83
all 372
imp 373 83
imp 194 195
imp 375 83
imp 376 83
imp 202 203
imp 378 83
imp 377 379
imp 374 380
+ 318 1
= 382 314
imp 383 83
all 384
imp 385 83
imp 194 222
imp 387 83
imp 388 83
imp 202 232
imp 390 83
imp 389 391
imp 386 392
+ 334 1
= 394 331
imp 395 83
all 396
imp 397 83
imp 194 249
imp 399 83
imp 400 83
imp 202 257
imp 402 83
imp 401 403
imp 398 404
s 117
* 406 0
+ 149 407
+ 0 408
+ 409 1
+ 407 149
+ 0 411
= 410 412
imp 413 83
all 414
imp 415 83
+ 0 406
= 158 417
imp 418 83
all 419
imp 420 83
imp 421 272
imp 422 83
imp 423 83
+ 406 0
+ 425 1
= 426 157
imp 427 83
all 428
imp 429 83
imp 430 272
imp 431 83
imp 424 432
imp 416 433
+ 148 407
+ 0 435
+ 436 1
* 406 51
+ 438 149
+ 0 439
= 437 440
imp 441 83
all 442
imp 443 83
imp 421 168
imp 445 83
imp 446 83
imp 430 178
imp 448 83
imp 447 449
imp 444 450
+ 149 438
+ 0 452
+ 453 1
+ 407 148
+ 0 455
= 454 456
imp 457 83
all 458
imp 459 83
imp 421 195
imp 461 83
imp 462 83
imp 430 203
imp 464 83
imp 463 465
imp 460 466
+ 209 407
+ 0 468
+ 469 1
* 406 208
+ 471 149
+ 0 472
= 470 473
imp 474 83
all 475
imp 476 83
imp 421 222
imp 478 83
imp 479 83
imp 430 232
imp 481 83
imp 480 482
imp 477 483
+ 149 471
+ 0 485
+ 486 1
+ 407 209
+ 0 488
= 487 489
imp 490 83
all 491
imp 492 83
imp 421 249
imp 494 83
imp 495 83
imp 430 257
imp 497 83
imp 496 498
imp 493 499
+ 412 1
= 501 409
imp 502 83
all 503
imp 504 83
+ 417 1
= 506 157
imp 507 83
all 508
imp 509 83
imp 510 272
imp 511 83
imp 512 83
= 158 425
imp 514 83
all 515
imp 516 83
imp 517 272
imp 518 83
imp 513 519
imp 505 520
+ 440 1
= 522 436
imp 523 83
all 524
imp 525 83
imp 510 168
imp 527 83
imp 528 83
imp 517 178
imp 530 83
imp 529 531
imp 526 532
+ 456 1
= 534 453
imp 535 83
all 536
imp 537 83
imp 510 195
imp 539 83
imp 540 83
imp 517 203
imp 542 83
imp 541 543
imp 538 544
+ 473 1
= 546 469
imp 547 83
all 548
imp 549 83
imp 510 222
imp 551 83
imp 552 83
imp 517 232
imp 554 83
imp 553 555
imp 550 556
+ 489 1
= 558 486
imp 559 83
all 560
imp 561 83
imp 510 249
imp 563 83
imp 564 83
imp 517 257
imp 566 83
imp 565 567
imp 562 568
imp 569 83
imp 557 570
imp 571 83
imp 572 83
imp 545 573
imp 574 83
imp 575 83
imp 533 576
imp 577 83
imp 578 83
imp 521 579
imp 580 83
imp 581 83
imp 500 582
imp 583 83
imp 584 83
imp 484 585
imp 586 83
imp 587 83
imp 467 588
imp 589 83
imp 590 83
imp 451 591
imp 592 83
imp 593 83
imp 434 594
imp 595 83
imp 596 83
imp 405 597
imp 598 83
imp 599 83
imp 393 600
imp 601 83
imp 602 83
imp 381 603
imp 604 83
imp 605 83
imp 369 606
imp 607 83
imp 608 83
imp 357 609
imp 610 83
imp 611 83
imp 345 612
imp 613 83
imp 614 83
imp 329 615
imp 616 83
imp 617 83
imp 312 618
imp 619 83
imp 620 83
imp 296 621
imp 622 83
imp 623 83
imp 279 624
imp 625 83
imp 626 83
imp 261 627
imp 628 83
imp 629 83
imp 236 630
imp 631 83
imp 632 83
imp 207 633
imp 634 83
imp 635 83
imp 182 636
imp 637 83
+ 149 149
+ 0 639
+ 640 1
= 641 640
imp 642 83
all 643
imp 644 83
imp 162 272
imp 646 83
imp 647 83
imp 648 647
imp 645 649
hyp
+ 157 0
= 652 157
spec 160 0 651
= 652 1
= 1 157
add0 0
law 657
refl 157
law 659
subst 656 157 0 658 660
+ 1 0
= 652 662
refl 652
law 664
subst 663 157 0 658 665
subst 655 157 0 658 666
subst 655 0 157 661 667
mp 653 654 668
intro 669
mp 162 651 670
mp 162 671 670
intro 672
intro 673
intro 674
mp 650 651 675
intro 651
+ 157 51
= 678 163
spec 165 51 651
= 678 1
= 1 163
spec 3 51 651
refl 163
law 684
subst 682 163 51 683 685
+ 1 51
= 678 687
refl 678
law 689
subst 688 157 0 658 690
subst 681 163 51 683 691
subst 681 51 163 686 692
mp 679 680 693
intro 694
mp 167 671 695
intro 696
mp 170 651 697
mp 83 677 698
intro 699
mp 171 700 651
intro 701
dne 702
intro 703
intro 704
mp 182 651 705
= 678 172
spec 200 51 651
= 1 172
add0 51
law 710
refl 172
law 712
subst 709 172 51 711 713
subst 681 51 172 714 692
mp 707 708 715
intro 716
mp 202 671 717
intro 718
intro 719
intro 720
mp 207 651 721
s 51
+ 723 1
+ 157 724
s 129
+ 0 726
= 725 727
spec 219 724 651
+ 723 5
+ 157 730
= 731 1
+ 51 1
+ 51 733
= 1 217
= 217 1
+ 0 734
spec 3 734 651
= 217 2
= 208 1
+ 733 51
+ 51 5
+ 742 51
= 743 1
+ 51 687
+ 5 51
+ 51 746
= 747 733
spec 15 1 651
spec 14 51 749
refl 745
law 751
subst 748 687 733 750 752
+ 742 1
+ 51 8
= 754 755
all 756
spec 23 51 651
spec 757 1 758
spec 756 51 759
subst 744 745 734 753 760
s 733
= 1 743
+ 733 0
s 764
+ 742 0
s 766
= 767 129
add0 733
law 769
refl 765
law 771
subst 768 764 733 770 772
addS 733 0
law 774
subst 744 765 762 773 775
refl 741
law 777
subst 763 741 762 776 778
= 208 129
= 6 1
= 1 746
= 746 1
s 662
+ 5 0
s 785
= 786 129
add0 1
law 788
refl 784
law 790
subst 787 662 1 789 791
addS 1 0
law 793
subst 783 784 129 792 794
refl 687
law 796
subst 782 687 129 795 797
subst 781 687 733 750 798
refl 726
law 800
subst 780 129 733 799 801
subst 740 762 741 779 802
subst 740 741 734 761 803
refl 727
law 805
subst 739 726 734 804 806
subst 736 737 734 738 807
subst 735 727 734 808 806
+ 0 724
+ 0 730
= 811 2
= 730 1
+ 51 51
+ 814 1
= 815 734
spec 757 51 758
spec 816 1 817
= 730 13
= 1 814
= 814 1
s 172
= 822 129
refl 822
law 824
subst 823 172 51 711 825
addS 51 0
law 827
subst 821 822 723 826 828
refl 814
law 830
subst 820 814 723 829 831
refl 724
law 833
subst 819 723 814 832 834
subst 813 815 734 818 835
refl 810
law 837
subst 812 724 734 836 838
+ 1 730
= 731 840
refl 725
law 842
subst 841 157 0 658 843
subst 732 810 737 839 844
subst 732 737 734 738 845
subst 732 734 727 809 846
mp 728 729 847
intro 848
mp 221 671 849
intro 850
mp 224 651 851
mp 83 677 852
intro 853
mp 225 854 651
intro 855
dne 856
intro 857
intro 858
mp 236 651 859
+ 726 0
= 725 861
spec 254 724 651
= 1 226
= 226 1
+ 734 0
add0 734
law 867
= 226 662
refl 861
law 870
subst 869 726 734 804 871
subst 865 866 734 868 872
subst 864 861 734 873 871
subst 732 734 861 874 846
mp 862 863 875
intro 876
mp 256 671 877
intro 878
intro 879
intro 880
mp 261 651 881
mp 167 651 695
mp 162 883 670
intro 884
mp 274 651 885
mp 83 677 886
intro 887
mp 275 888 651
intro 889
dne 890
intro 891
intro 892
mp 279 651 893
mp 167 883 695
intro 895
mp 291 651 896
mp 83 677 897
intro 898
mp 292 899 651
intro 900
dne 901
intro 902
intro 903
mp 296 651 904
= 301 298
s 301
+ 907 1
= 908 298
imp 909 83
all 910
imp 911 83
= 908 5
imp 913 83
all 914
imp 915 83
= 301 1
imp 917 83
imp 916 918
spec 125 301 651
spec 919 298 920
+ 907 0
= 922 298
spec 910 0 651
= 922 1
= 1 298
= 298 1
= 298 2
= 297 1
+ 0 283
= 930 2
spec 56 51 651
refl 930
law 933
subst 931 283 51 932 934
+ 1 283
= 297 936
mul0 0
law 938
refl 297
law 940
subst 937 149 0 939 941
subst 929 930 163 935 942
subst 929 163 51 683 943
refl 298
law 945
subst 928 297 51 944 946
subst 927 163 51 683 947
subst 926 298 51 948 946
= 922 662
= 907 129
= 301 2
= 300 1
+ 0 148
= 954 2
spec 49 51 651
refl 954
law 957
subst 955 148 0 956 958
+ 1 148
= 300 960
mul0 51
law 962
refl 300
law 964
subst 961 262 0 963 965
subst 953 954 157 959 966
subst 953 157 0 658 967
refl 301
law 969
subst 952 300 0 968 970
subst 917 157 0 658 971
refl 907
law 973
subst 951 301 0 972 974
refl 922
law 976
subst 950 907 51 975 977
subst 925 172 51 711 978
subst 925 51 298 949 979
mp 923 924 980
intro 981
mp 912 921 982
= 370 5
imp 984 83
all 985
imp 986 83
= 8 301
imp 988 83
all 989
imp 990 83
imp 991 917
imp 987 992
spec 146 301 651
spec 993 298 994
= 370 907
imp 996 83
all 997
imp 998 83
imp 916 987
imp 999 1000
= 370 17
imp 1002 83
all 1003
imp 1004 83
imp 92 987
imp 1005 1006
all 1007
spec 109 301 651
spec 1008 907 1009
spec 1001 298 1010
spec 86 301 651
mp 999 1011 1012
mp 912 1013 982
mp 374 995 1014
mp 305 1015 651
mp 906 983 1016
intro 1017
mp 305 1018 651
intro 1019
dne 1020
intro 1021
mp 312 651 1022
mp 221 883 849
intro 1024
mp 324 651 1025
mp 83 677 1026
intro 1027
mp 325 1028 651
intro 1029
dne 1030
intro 1031
intro 1032
mp 329 651 1033
* 0 726
+ 262 1035
+ 0 1036
* 51 726
+ 149 1038
+ 0 1039
= 1037 1040
s 334
+ 1042 1
= 1043 331
imp 1044 83
all 1045
imp 1046 83
* 0 406
+ 262 1048
+ 0 1049
s 1050
+ 1051 1
= 1052 5
imp 1053 83
all 1054
imp 1055 83
= 334 1
imp 1057 83
imp 1056 1058
spec 125 1037 651
spec 1059 1040 1060
s 1037
+ 1062 733
= 1063 1040
spec 1045 733 651
+ 1042 742
= 1066 1
= 1 331
= 331 1
= 331 2
= 330 1
+ 0 1038
+ 0 316
= 1073 2
= 316 1
* 51 734
+ 51 742
* 51 1077
= 1078 1
* 51 733
+ 283 1080
* 51 742
+ 283 1082
= 1083 1
+ 51 1080
+ 51 1082
= 1086 733
= 1082 1
+ 283 55
* 51 5
+ 283 1090
= 1091 1
+ 51 55
+ 51 1090
= 1094 733
spec 56 1 651
refl 1093
law 1097
subst 1095 55 1 1096 1098
+ 1 1090
= 1091 1100
refl 1089
law 1102
subst 1101 283 51 932 1103
subst 1092 1093 733 1099 1104
= 1080 1089
* 51 8
+ 1090 55
= 1107 1108
all 1109
spec 74 51 651
spec 1110 51 1111
spec 1106 1 1112
subst 1088 1089 733 1105 1113
refl 1085
law 1115
subst 1087 1080 733 1114 1116
+ 1 1082
= 1083 1118
refl 1081
law 1120
subst 1119 283 51 932 1121
subst 1084 1085 734 1117 1122
spec 1106 733 1112
subst 1079 1081 734 1123 1124
= 316 55
refl 1038
law 1127
subst 1126 726 734 804 1128
subst 1075 1076 734 1125 1129
refl 1072
law 1131
subst 1074 1038 734 1130 1132
+ 1 316
= 330 1134
refl 1039
law 1136
subst 1135 149 0 939 1137
subst 1071 1072 737 1133 1138
subst 1071 737 734 738 1139
refl 1040
law 1141
subst 1070 1039 734 1140 1142
subst 1069 737 734 738 1143
subst 1068 1040 734 1144 1142
+ 1 742
= 1066 1146
= 1042 129
= 334 2
= 333 1
+ 0 1035
+ 0 209
= 1152 2
= 209 1
* 0 734
spec 49 734 651
= 209 48
refl 1035
law 1158
subst 1157 726 734 804 1159
subst 1154 1155 0 1156 1160
refl 1151
law 1162
subst 1153 1035 0 1161 1163
+ 1 209
= 333 1165
refl 1036
law 1167
subst 1166 262 0 963 1168
subst 1150 1151 157 1164 1169
subst 1150 157 0 658 1170
refl 1037
law 1172
subst 1149 1036 0 1171 1173
subst 1057 157 0 658 1174
refl 1062
law 1176
subst 1148 1037 0 1175 1177
refl 1063
law 1179
subst 1147 1062 51 1178 1180
subst 1067 734 1040 1145 1181
mp 1064 1065 1182
intro 1183
mp 1047 1061 1184
+ 1050 1
= 1186 5
imp 1187 83
all 1188
imp 1189 83
= 8 1050
imp 1191 83
all 1192
imp 1193 83
imp 1194 1057
imp 1190 1195
spec 146 1037 651
spec 1196 1040 1197
= 394 1042
imp 1199 83
all 1200
imp 1201 83
= 1186 1051
imp 1203 83
all 1204
imp 1205 83
imp 1056 1190
imp 1206 1207
s 96
s 1209
* 0 1210
+ 262 1211
+ 0 1212
+ 1213 1
= 1214 17
imp 1215 83
all 1216
imp 1217 83
= 1214 5
imp 1219 83
all 1220
imp 1221 83
imp 92 1222
imp 1218 1223
all 1224
spec 109 1037 651
spec 1225 1062 1226
spec 1208 1040 1227
spec 86 1037 651
mp 1202 1228 1229
mp 1047 1230 1184
mp 398 1198 1231
mp 338 1232 651
mp 1041 1185 1233
intro 1234
mp 338 1235 651
intro 1236
dne 1237
intro 1238
mp 345 651 1239
mp 202 651 717
mp 162 1241 670
intro 1242
intro 1243
intro 1244
mp 357 651 1245
= 281 285
s 281
+ 1248 1
= 1249 285
imp 1250 83
all 1251
imp 1252 83
= 1249 5
imp 1254 83
all 1255
imp 1256 83
= 281 1
imp 1258 83
imp 1257 1259
spec 125 281 651
spec 1260 285 1261
+ 1248 0
= 1263 285
spec 1251 0 651
= 1263 1
= 1 285
= 285 1
= 285 2
= 284 1
+ 51 149
= 1271 733
refl 1271
law 1273
subst 1272 149 0 939 1274
+ 1 149
= 284 1276
refl 284
law 1278
subst 1277 283 51 932 1279
subst 1270 1271 172 1275 1280
subst 1270 172 51 711 1281
refl 285
law 1283
subst 1269 284 51 1282 1284
subst 1268 163 51 683 1285
subst 1267 285 51 1286 1284
= 1263 662
= 1248 129
= 281 2
= 280 1
+ 0 262
= 1292 2
refl 1292
law 1294
subst 1293 262 0 963 1295
+ 1 262
= 280 1297
refl 280
law 1299
subst 1298 148 0 956 1300
subst 1291 1292 157 1296 1301
subst 1291 157 0 658 1302
refl 281
law 1304
subst 1290 280 0 1303 1305
subst 1258 157 0 658 1306
refl 1248
law 1308
subst 1289 281 0 1307 1309
refl 1263
law 1311
subst 1288 1248 51 1310 1312
subst 1266 172 51 711 1313
subst 1266 51 285 1287 1314
mp 1264 1265 1315
intro 1316
mp 1253 1262 1317
= 282 5
imp 1319 83
all 1320
imp 1321 83
= 8 281
imp 1323 83
all 1324
imp 1325 83
imp 1326 1258
imp 1322 1327
spec 146 281 651
spec 1328 285 1329
= 282 1248
imp 1331 83
all 1332
imp 1333 83
imp 1257 1322
imp 1334 1335
= 282 17
imp 1337 83
all 1338
imp 1339 83
imp 92 1322
imp 1340 1341
all 1342
spec 109 281 651
spec 1343 1248 1344
spec 1336 285 1345
spec 86 281 651
mp 1334 1346 1347
mp 1253 1348 1317
mp 289 1330 1349
mp 362 1350 651
mp 1247 1318 1351
intro 1352
mp 362 1353 651
intro 1354
dne 1355
intro 1356
mp 369 651 1357
mp 202 1241 717
intro 1359
intro 1360
intro 1361
mp 381 651 1362
+ 1035 262
+ 0 1364
+ 1038 149
+ 0 1366
= 1365 1367
s 314
+ 1369 1
= 1370 318
imp 1371 83
all 1372
imp 1373 83
+ 1048 262
+ 0 1375
s 1376
+ 1377 1
= 1378 5
imp 1379 83
all 1380
imp 1381 83
= 314 1
imp 1383 83
imp 1382 1384
spec 125 1365 651
spec 1385 1367 1386
s 1365
+ 1388 733
= 1389 1367
spec 1372 733 651
+ 1369 742
= 1392 1
= 1 318
= 318 1
= 318 2
= 317 1
+ 734 149
+ 1077 149
+ 1077 1
= 1399 1400
refl 1398
law 1402
subst 1401 149 0 939 1403
= 317 1276
refl 1366
law 1406
subst 1405 1038 734 1130 1407
subst 1397 1398 866 1404 1408
subst 1397 866 734 868 1409
refl 1367
law 1411
subst 1396 1366 734 1410 1412
subst 1395 737 734 738 1413
subst 1394 1367 734 1414 1412
= 1392 1146
= 1369 129
= 314 2
= 313 1
= 313 1297
refl 1364
law 1421
subst 1420 1035 0 1161 1422
subst 1419 1292 157 1296 1423
subst 1419 157 0 658 1424
refl 1365
law 1426
subst 1418 1364 0 1425 1427
subst 1383 157 0 658 1428
refl 1388
law 1430
subst 1417 1365 0 1429 1431
refl 1389
law 1433
subst 1416 1388 51 1432 1434
subst 1393 734 1367 1415 1435
mp 1390 1391 1436
intro 1437
mp 1374 1387 1438
+ 1376 1
= 1440 5
imp 1441 83
all 1442
imp 1443 83
= 8 1376
imp 1445 83
all 1446
imp 1447 83
imp 1448 1383
imp 1444 1449
spec 146 1365 651
spec 1450 1367 1451
= 315 1369
imp 1453 83
all 1454
imp 1455 83
= 1440 1377
imp 1457 83
all 1458
imp 1459 83
imp 1382 1444
imp 1460 1461
+ 1211 262
+ 0 1463
+ 1464 1
= 1465 17
imp 1466 83
all 1467
imp 1468 83
= 1465 5
imp 1470 83
all 1471
imp 1472 83
imp 92 1473
imp 1469 1474
all 1475
spec 109 1365 651
spec 1476 1388 1477
spec 1462 1367 1478
spec 86 1365 651
mp 1456 1479 1480
mp 1374 1481 1438
mp 322 1452 1482
mp 386 1483 651
mp 1368 1439 1484
intro 1485
mp 386 1486 651
intro 1487
dne 1488
intro 1489
mp 393 651 1490
mp 256 1241 877
intro 1492
intro 1493
intro 1494
mp 405 651 1495
= 731 217
spec 419 730 651
+ 723 17
+ 157 1499
= 1500 1
= 1 417
= 417 1
+ 0 1077
spec 3 1077 651
= 417 2
= 406 1
+ 51 17
+ 1508 51
= 1509 1
+ 17 51
+ 51 1511
= 1512 733
= 25 42
spec 15 5 651
spec 1514 51 1515
refl 747
law 1517
subst 1513 746 742 1516 1518
+ 1508 1
+ 51 25
= 1520 1521
spec 757 5 758
spec 1522 51 1523
subst 1510 747 1077 1519 1524
s 742
= 1 1509
+ 1508 0
s 1528
= 1529 129
add0 742
law 1531
refl 767
law 1533
subst 1530 766 742 1532 1534
addS 742 0
law 1536
subst 1510 767 1526 1535 1537
refl 743
law 1539
subst 1527 743 1526 1538 1540
= 406 129
= 117 1
= 1 1511
= 1511 1
+ 17 0
s 1546
= 1547 129
add0 5
law 1549
refl 786
law 1551
subst 1548 785 5 1550 1552
addS 5 0
law 1554
subst 1545 786 6 1553 1555
refl 746
law 1557
subst 1544 746 6 1556 1558
subst 1543 746 742 1516 1559
refl 208
law 1561
subst 1542 6 742 1560 1562
subst 1507 1526 743 1541 1563
subst 1507 743 1077 1525 1564
refl 217
law 1566
subst 1506 208 1077 1565 1567
subst 1503 1504 1077 1505 1568
subst 1502 217 1077 1569 1567
+ 0 1499
= 1571 2
= 1499 1
+ 814 5
spec 816 5 817
= 1499 42
refl 730
law 1577
subst 1576 723 814 832 1578
subst 1573 1574 1077 1575 1579
refl 811
law 1581
subst 1572 730 1077 1580 1582
+ 1 1499
= 1500 1584
refl 731
law 1586
subst 1585 157 0 658 1587
subst 1501 811 1504 1583 1588
subst 1501 1504 1077 1505 1589
subst 1501 1077 217 1570 1590
mp 1497 1498 1591
intro 1592
mp 421 651 1593
mp 162 1594 670
intro 1595
mp 423 651 1596
mp 83 677 1597
intro 1598
mp 424 1599 651
intro 1600
dne 1601
intro 1602
intro 1603
mp 434 651 1604
mp 167 1594 695
intro 1606
mp 446 651 1607
mp 83 677 1608
intro 1609
mp 447 1610 651
intro 1611
dne 1612
intro 1613
intro 1614
mp 451 651 1615
* 208 0
+ 1617 148
+ 0 1618
* 208 51
+ 149 1620
+ 0 1621
= 1619 1622
s 456
+ 1624 1
= 1625 453
imp 1626 83
all 1627
imp 1628 83
* 1210 0
+ 1630 148
+ 0 1631
s 1632
+ 1633 1
= 1634 5
imp 1635 83
all 1636
imp 1637 83
= 456 1
imp 1639 83
imp 1638 1640
spec 125 1619 651
spec 1641 1622 1642
s 1619
+ 1644 742
= 1645 1622
spec 1627 742 651
+ 1624 1508
= 1648 1
= 1 453
= 453 1
= 453 2
= 452 1
+ 0 1620
+ 0 438
= 1655 2
= 438 1
* 1077 51
+ 51 1508
* 1659 51
= 1660 1
* 742 51
+ 283 1662
* 1508 51
+ 283 1664
= 1665 1
+ 51 1662
+ 51 1664
= 1668 733
= 1664 1
* 5 51
+ 283 1671
* 17 51
+ 283 1673
= 1674 1
+ 51 1671
+ 51 1673
= 1677 733
spec 53 5 651
refl 1676
law 1680
subst 1678 1671 5 1679 1681
+ 1 1673
= 1674 1683
refl 1672
law 1685
subst 1684 283 51 932 1686
subst 1675 1676 742 1682 1687
* 1508 1
+ 55 70
= 1689 1690
* 742 1
+ 55 59
= 1692 1693
all 1694
spec 80 51 651
spec 1695 5 1696
spec 1691 51 1697
subst 1670 1672 742 1688 1698
refl 1667
law 1700
subst 1669 1662 742 1699 1701
+ 1 1664
= 1665 1703
refl 1663
law 1705
subst 1704 283 51 932 1706
subst 1666 1667 1077 1702 1707
* 1659 1
+ 55 1689
= 1709 1710
spec 1695 742 1696
spec 1711 51 1712
subst 1661 1663 1077 1708 1713
= 438 52
refl 1620
law 1716
subst 1715 208 1077 1565 1717
subst 1657 1658 1077 1714 1718
refl 1654
law 1720
subst 1656 1620 1077 1719 1721
+ 1 438
= 452 1723
refl 1621
law 1725
subst 1724 149 0 939 1726
subst 1653 1654 1504 1722 1727
subst 1653 1504 1077 1505 1728
refl 1622
law 1730
subst 1652 1621 1077 1729 1731
subst 1651 1504 1077 1505 1732
subst 1650 1622 1077 1733 1731
+ 1 1508
= 1648 1735
= 1624 129
= 456 2
= 455 1
= 455 960
= 407 1
* 1077 0
mul0 1077
law 1743
* 1 0
= 407 1745
refl 1617
law 1747
subst 1746 208 1077 1565 1748
subst 1741 1742 0 1744 1749
refl 1618
law 1751
subst 1740 1617 0 1750 1752
subst 1739 954 157 959 1753
subst 1739 157 0 658 1754
refl 1619
law 1756
subst 1738 1618 0 1755 1757
subst 1639 157 0 658 1758
refl 1644
law 1760
subst 1737 1619 0 1759 1761
refl 1645
law 1763
subst 1736 1644 51 1762 1764
subst 1649 1077 1622 1734 1765
mp 1646 1647 1766
intro 1767
mp 1629 1643 1768
+ 1632 1
= 1770 5
imp 1771 83
all 1772
imp 1773 83
= 8 1632
imp 1775 83
all 1776
imp 1777 83
imp 1778 1639
imp 1774 1779
spec 146 1619 651
spec 1780 1622 1781
= 534 1624
imp 1783 83
all 1784
imp 1785 83
= 1770 1633
imp 1787 83
all 1788
imp 1789 83
imp 1638 1774
imp 1790 1791
v n4
s 1793
s 1794
* 1795 0
+ 1796 148
+ 0 1797
+ 1798 1
= 1799 17
imp 1800 83
all 1801
imp 1802 83
= 1799 5
imp 1804 83
all 1805
imp 1806 83
imp 92 1807
imp 1803 1808
all 1809
spec 109 1619 651
spec 1810 1644 1811
spec 1792 1622 1812
spec 86 1619 651
mp 1786 1813 1814
mp 1629 1815 1768
mp 538 1782 1816
mp 460 1817 651
mp 1623 1769 1818
intro 1819
mp 460 1820 651
intro 1821
dne 1822
intro 1823
mp 467 651 1824
mp 221 1594 849
intro 1826
mp 479 651 1827
mp 83 677 1828
intro 1829
mp 480 1830 651
intro 1831
dne 1832
intro 1833
intro 1834
mp 484 651 1835
+ 1617 1035
+ 0 1837
* 208 726
+ 149 1839
+ 0 1840
= 1838 1841
s 489
+ 1843 1
= 1844 486
imp 1845 83
all 1846
imp 1847 83
+ 1630 1048
+ 0 1849
s 1850
+ 1851 1
= 1852 5
imp 1853 83
all 1854
imp 1855 83
= 489 1
imp 1857 83
imp 1856 1858
spec 125 1838 651
spec 1859 1841 1860
s 1838
s 723
* 723 5
+ 1863 1864
+ 1865 59
* 723 1
+ 1866 1867
+ 1862 1868
= 1869 1841
spec 1846 1868 651
* 723 17
+ 1863 1872
+ 1873 69
+ 1874 1864
+ 1843 1875
= 1876 1
+ 5 5
+ 64 1878
+ 1 1879
+ 1 1880
+ 51 1881
+ 51 1882
+ 51 1883
+ 51 1884
= 1 486
= 486 1
+ 0 1885
spec 3 1885 651
= 486 2
= 485 1
+ 0 1839
+ 0 471
= 1893 2
= 471 1
* 1077 734
* 1659 1077
= 1897 1
+ 51 1880
+ 51 1899
+ 734 1900
* 5 17
+ 17 17
+ 1902 1903
+ 5 1904
+ 51 1905
+ 51 1906
+ 1077 1907
= 1908 1
+ 733 1900
+ 51 1910
+ 742 1907
+ 51 1912
= 1913 733
= 1912 1
+ 1 1900
+ 51 1916
+ 5 1907
+ 51 1918
= 1919 733
= 1918 1
+ 1 1899
+ 51 1922
+ 5 1906
+ 51 1924
= 1925 733
+ 5 733
= 1927 755
spec 34 1 651
spec 33 51 1929
spec 1928 1880 1930
refl 1923
law 1932
subst 1926 1922 1882 1931 1933
spec 1928 1899 1930
subst 1921 1923 1883 1934 1935
refl 1917
law 1937
subst 1920 1916 1883 1936 1938
spec 756 1900 759
subst 1915 1917 1884 1939 1940
refl 1911
law 1942
subst 1914 1910 1884 1941 1943
+ 51 754
= 1400 1945
spec 757 733 758
spec 1946 1900 1947
subst 1909 1911 1885 1944 1948
* 742 734
+ 1076 1950
* 1508 1077
+ 1078 1952
= 1953 1
+ 734 1950
+ 1077 1952
= 1956 1400
= 1952 1
+ 734 1879
+ 1077 1904
= 1960 1
+ 733 1879
+ 51 1962
+ 742 1904
+ 51 1964
= 1965 733
spec 756 1879 759
refl 1963
law 1968
subst 1966 1962 1899 1967 1969
spec 1946 1879 1947
subst 1961 1963 1900 1970 1971
* 5 734
+ 1076 1973
* 17 1077
+ 1078 1975
= 1976 1
+ 734 1973
+ 1077 1975
= 1979 1400
= 1975 1
+ 64 5
+ 5 1982
+ 1902 1
+ 17 1984
+ 1902 25
= 1985 1986
+ 96 8
+ 5 97
= 1988 1989
all 1990
spec 34 5 651
spec 1991 64 1992
spec 1987 5 1993
* 5 733
+ 1671 1995
* 17 742
+ 1673 1997
= 1998 1
+ 5 1995
+ 17 1997
= 2001 25
= 1997 1
+ 5 64
spec 1514 64 1515
+ 1671 59
+ 1673 69
= 2007 1
+ 5 59
+ 17 69
= 2010 25
* 1 17
= 70 2012
spec 66 5 651
spec 2013 1 2014
refl 2009
law 2016
subst 2011 59 64 2015 2017
+ 1 69
= 2007 2019
refl 2006
law 2021
subst 2020 1671 5 1679 2022
subst 2008 2009 2004 2018 2023
* 17 733
+ 1673 70
= 2025 2026
* 96 8
* 96 5
* 96 1
+ 2029 2030
= 2028 2031
all 2032
spec 74 5 651
spec 2033 51 2034
spec 2027 1 2035
subst 2003 2006 2004 2024 2036
subst 2003 2004 1982 2005 2037
refl 2000
law 2039
subst 2002 1995 1982 2038 2040
+ 1 1997
= 1998 2042
refl 1996
law 2044
subst 2043 1671 5 1679 2045
subst 1999 2000 1983 2041 2046
spec 2027 733 2035
subst 1981 1996 1983 2047 2048
subst 1981 1983 1879 1994 2049
refl 1978
law 2051
subst 1980 1973 1879 2050 2052
+ 1 1975
= 1976 2054
refl 1974
law 2056
subst 2055 1076 734 1125 2057
subst 1977 1978 1959 2053 2058
spec 1691 734 1697
subst 1958 1974 1959 2059 2060
subst 1958 1959 1900 1972 2061
refl 1955
law 2063
subst 1957 1950 1900 2062 2064
+ 1 1952
= 1953 2066
refl 1951
law 2068
subst 2067 1076 734 1125 2069
subst 1954 1955 1901 2065 2070
spec 1711 734 1712
subst 1898 1951 1901 2071 2072
subst 1898 1901 1885 1949 2073
* 1077 726
* 1659 208
= 2076 1709
refl 2075
law 2078
subst 2077 726 734 804 2079
* 1 208
= 471 2081
refl 1839
law 2083
subst 2082 208 1077 1565 2084
subst 1895 2075 1896 2080 2085
subst 1895 1896 1885 2074 2086
refl 1892
law 2088
subst 1894 1839 1885 2087 2089
+ 1 471
= 485 2091
refl 1840
law 2093
subst 2092 149 0 939 2094
subst 1891 1892 1888 2090 2095
subst 1891 1888 1885 1889 2096
refl 1841
law 2098
subst 1890 1840 1885 2097 2099
subst 1887 1888 1885 1889 2100
subst 1886 1841 1885 2101 2099
+ 51 1868
+ 51 1875
= 2104 733
= 1875 1
+ 51 1879
+ 51 2107
+ 51 2108
+ 1 1
+ 2109 2110
+ 51 1904
+ 51 2112
+ 51 2113
+ 2114 1878
= 2115 1
+ 2108 2110
+ 51 2117
+ 2113 1878
+ 51 2119
= 2120 733
= 2119 1
+ 2107 2110
+ 51 2123
+ 2112 1878
+ 51 2125
= 2126 733
= 2125 1
+ 1879 2110
+ 51 2129
+ 1904 1878
+ 51 2131
= 2132 733
= 2131 1
+ 1 1878
+ 1 2135
+ 64 2136
+ 5 1903
+ 5 2138
+ 1902 2139
= 2140 1
+ 64 2135
+ 1 2142
+ 1902 2138
+ 5 2144
= 2145 8
+ 1902 8
+ 5 1984
= 2147 2148
* 17 96
+ 2150 8
+ 2150 1
+ 5 2152
= 2151 2153
all 2154
spec 34 64 651
spec 2155 1 2156
spec 2149 1878 2157
refl 2143
law 2159
subst 2146 2142 1880 2158 2160
spec 2149 2135 2157
subst 2141 2143 1881 2161 2162
+ 1878 2110
+ 64 2164
+ 1903 1878
+ 1902 2166
= 2167 1984
= 2166 1
+ 1 13
+ 5 2170
+ 5 17
+ 5 2172
+ 17 2173
= 2174 1
+ 5 13
+ 1 2176
+ 17 2172
+ 5 2178
= 2179 8
spec 1991 1 1992
spec 32 5 2181
refl 2177
law 2183
subst 2180 2176 2135 2182 2184
spec 32 13 2181
subst 2175 2177 2136 2185 2186
+ 5 2110
+ 5 2188
+ 17 1878
+ 17 2190
= 2191 25
= 2190 1
+ 1 8
+ 5 18
= 2195 8
spec 1514 1 1515
refl 2194
law 2198
subst 2196 8 13 2197 2199
spec 32 1 2181
subst 2193 2194 2170 2200 2201
refl 2189
law 2203
subst 2192 2188 2170 2202 2204
+ 1903 1
+ 17 25
= 2206 2207
+ 96 5
+ 2209 1
= 2210 1988
all 2211
spec 23 5 651
spec 2212 5 2213
spec 2208 2110 2214
subst 2169 2189 2171 2205 2215
subst 2169 2171 2136 2187 2216
refl 2165
law 2218
subst 2168 2164 2136 2217 2219
+ 1904 1
+ 1902 2206
= 2221 2222
+ 2150 5
+ 2224 1
= 2225 2151
all 2226
spec 23 64 651
spec 2227 1878 2228
spec 2223 2110 2229
subst 2134 2165 2137 2220 2230
subst 2134 2137 1881 2163 2231
refl 2130
law 2233
subst 2133 2129 1881 2232 2234
+ 2112 1
+ 51 2221
= 2236 2237
spec 757 1879 758
spec 2238 2110 2239
subst 2128 2130 1882 2235 2240
refl 2124
law 2242
subst 2127 2123 1882 2241 2243
+ 2113 1
+ 51 2236
= 2245 2246
spec 757 2107 758
spec 2247 2110 2248
subst 2122 2124 1883 2244 2249
refl 2118
law 2251
subst 2121 2117 1883 2250 2252
+ 2114 1
+ 51 2245
= 2254 2255
spec 757 2108 758
spec 2256 2110 2257
subst 2116 2118 1884 2253 2258
+ 2109 1867
+ 2114 1864
= 2261 2254
= 1864 1
* 814 1
* 814 5
= 2265 1
+ 55 55
+ 1090 1090
= 2268 1
+ 1 55
+ 5 1090
= 2271 8
refl 2270
law 2273
subst 2272 55 1 1096 2274
= 2268 1100
refl 2267
law 2277
subst 2276 55 1 1096 2278
subst 2269 2270 2110 2275 2279
= 2264 2267
spec 1695 51 1696
spec 2281 1 2282
subst 2266 2267 2110 2280 2283
= 1864 64
refl 1867
law 2286
subst 2285 723 814 832 2287
subst 2263 2264 2110 2284 2288
refl 2260
law 2290
subst 2262 1867 2110 2289 2291
+ 1 1864
= 1875 2293
= 1874 1
+ 51 1878
+ 51 2296
+ 51 2297
+ 2298 64
+ 51 1903
+ 51 2300
+ 51 2301
+ 2302 1902
= 2303 1
+ 2297 64
+ 51 2305
+ 2301 1902
+ 51 2307
= 2308 733
= 2307 1
+ 2296 64
+ 51 2311
+ 2300 1902
+ 51 2313
= 2314 733
= 2313 1
+ 1878 64
+ 51 2317
+ 1903 1902
+ 51 2319
= 2320 733
= 2319 1
+ 5 2004
+ 17 1902
+ 17 2324
= 2325 25
refl 2323
law 2327
subst 2326 2004 1982 2005 2328
spec 2208 64 2214
subst 2322 2323 1983 2329 2330
subst 2322 1983 1879 1994 2331
refl 2318
law 2333
subst 2321 2317 1879 2332 2334
+ 2300 1
+ 51 2206
= 2336 2337
spec 757 1878 758
spec 2338 64 2339
subst 2316 2318 2107 2335 2340
refl 2312
law 2342
subst 2315 2311 2107 2341 2343
+ 2301 1
+ 51 2336
= 2345 2346
spec 757 2296 758
spec 2347 64 2348
subst 2310 2312 2108 2344 2349
refl 2306
law 2351
subst 2309 2305 2108 2350 2352
+ 2302 1
+ 51 2345
= 2354 2355
spec 757 2297 758
spec 2356 64 2357
subst 2304 2306 2109 2353 2358
+ 2298 59
+ 2302 69
= 2361 2354
refl 2360
law 2363
subst 2362 59 64 2015 2364
= 1874 2019
= 1873 1
+ 51 814
+ 2368 1878
+ 2368 1903
= 2370 1
+ 814 1878
+ 51 2372
+ 814 1903
+ 51 2374
= 2375 733
spec 816 1878 817
refl 2373
law 2378
subst 2376 2372 2297 2377 2379
+ 2368 1
+ 51 815
= 2381 2382
spec 757 814 758
spec 2383 1878 2384
subst 2371 2373 2298 2380 2385
+ 2368 1864
+ 2368 1872
= 2388 2381
= 1872 1
* 814 17
= 2391 1
* 51 17
+ 2393 2393
= 2394 1
+ 17 2393
= 2396 25
spec 56 5 651
refl 2271
law 2399
subst 2397 1090 5 2398 2400
+ 1 2393
= 2394 2402
refl 2268
law 2404
subst 2403 1090 5 2398 2405
subst 2395 2271 1878 2401 2406
spec 2281 5 2282
subst 2392 2268 1878 2407 2408
= 1872 2012
refl 1864
law 2411
subst 2410 723 814 832 2412
subst 2390 2265 1878 2409 2413
refl 2387
law 2415
subst 2389 1864 1878 2414 2416
+ 1 1872
= 1873 2418
= 1863 1
+ 814 51
spec 816 51 817
s 814
= 1 2421
= 2421 1
+ 814 0
s 2426
= 2427 129
add0 814
law 2429
refl 2427
law 2431
subst 2428 2426 814 2430 2432
addS 814 0
law 2434
subst 2425 2427 2423 2433 2435
refl 2421
law 2437
subst 2424 2421 2423 2436 2438
= 1863 129
refl 1863
law 2441
subst 2440 723 814 832 2442
subst 2420 2423 2421 2439 2443
subst 2420 2421 2368 2422 2444
refl 1865
law 2446
subst 2419 1863 2368 2445 2447
subst 2367 2387 2369 2417 2448
subst 2367 2369 2298 2386 2449
refl 1866
law 2451
subst 2366 1865 2298 2450 2452
subst 2295 2360 2299 2365 2453
subst 2295 2299 2109 2359 2454
refl 1868
law 2456
subst 2294 1866 2109 2455 2457
subst 2106 2260 2111 2292 2458
subst 2106 2111 1884 2259 2459
refl 2103
law 2461
subst 2105 1868 1884 2460 2462
+ 1 1875
= 1876 2464
= 1843 129
= 489 2
= 488 1
= 488 1165
refl 1837
law 2470
subst 2469 1617 0 1750 2471
subst 2468 1151 157 1164 2472
subst 2468 157 0 658 2473
refl 1838
law 2475
subst 2467 1837 0 2474 2476
subst 1857 157 0 658 2477
refl 1862
law 2479
subst 2466 1838 0 2478 2480
refl 1869
law 2482
subst 2465 1862 51 2481 2483
subst 1877 2103 1885 2463 2484
subst 1877 1885 1841 2102 2485
mp 1870 1871 2486
intro 2487
mp 1848 1861 2488
+ 1850 1
= 2490 5
imp 2491 83
all 2492
imp 2493 83
= 8 1850
imp 2495 83
all 2496
imp 2497 83
imp 2498 1857
imp 2494 2499
spec 146 1838 651
spec 2500 1841 2501
= 558 1843
imp 2503 83
all 2504
imp 2505 83
= 2490 1851
imp 2507 83
all 2508
imp 2509 83
imp 1856 2494
imp 2510 2511
+ 1796 1211
+ 0 2513
+ 2514 1
= 2515 17
imp 2516 83
all 2517
imp 2518 83
= 2515 5
imp 2520 83
all 2521
imp 2522 83
imp 92 2523
imp 2519 2524
all 2525
spec 109 1838 651
spec 2526 1862 2527
spec 2512 1841 2528
spec 86 1838 651
mp 2506 2529 2530
mp 1848 2531 2488
mp 562 2502 2532
mp 493 2533 651
mp 1842 2489 2534
intro 2535
mp 493 2536 651
intro 2537
dne 2538
intro 2539
mp 500 651 2540
= 731 226
spec 515 730 651
= 1 425
= 425 1
+ 1077 0
add0 1077
law 2547
= 425 662
refl 226
law 2550
subst 2549 208 1077 1565 2551
subst 2545 2546 1077 2548 2552
subst 2544 226 1077 2553 2551
subst 1501 1077 226 2554 1590
mp 2542 2543 2555
intro 2556
mp 517 651 2557
mp 162 2558 670
intro 2559
intro 2560
intro 2561
mp 521 651 2562
+ 148 1617
+ 0 2564
+ 1620 149
+ 0 2566
= 2565 2567
s 436
+ 2569 1
= 2570 440
imp 2571 83
all 2572
imp 2573 83
+ 148 1630
+ 0 2575
s 2576
+ 2577 1
= 2578 5
imp 2579 83
all 2580
imp 2581 83
= 436 1
imp 2583 83
imp 2582 2584
spec 125 2565 651
spec 2585 2567 2586
s 2565
+ 2588 742
= 2589 2567
spec 2572 742 651
+ 2569 1508
= 2592 1
= 1 440
= 440 1
= 440 2
= 439 1
+ 1659 149
+ 1659 1
= 2598 2599
refl 1399
law 2601
subst 2600 149 0 939 2602
= 439 1276
refl 2566
law 2605
subst 2604 1620 1077 1719 2606
subst 2597 1399 2546 2603 2607
subst 2597 2546 1077 2548 2608
refl 2567
law 2610
subst 2596 2566 1077 2609 2611
subst 2595 1504 1077 1505 2612
subst 2594 2567 1077 2613 2611
= 2592 1735
= 2569 129
= 436 2
= 435 1
+ 0 1617
+ 0 407
= 2620 2
refl 2619
law 2622
subst 2621 1617 0 1750 2623
+ 1 407
= 435 2625
refl 2564
law 2627
subst 2626 148 0 956 2628
subst 2618 2619 157 2624 2629
subst 2618 157 0 658 2630
refl 2565
law 2632
subst 2617 2564 0 2631 2633
subst 2583 157 0 658 2634
refl 2588
law 2636
subst 2616 2565 0 2635 2637
refl 2589
law 2639
subst 2615 2588 51 2638 2640
subst 2593 1077 2567 2614 2641
mp 2590 2591 2642
intro 2643
mp 2574 2587 2644
+ 2576 1
= 2646 5
imp 2647 83
all 2648
imp 2649 83
= 8 2576
imp 2651 83
all 2652
imp 2653 83
imp 2654 2583
imp 2650 2655
spec 146 2565 651
spec 2656 2567 2657
= 437 2569
imp 2659 83
all 2660
imp 2661 83
= 2646 2577
imp 2663 83
all 2664
imp 2665 83
imp 2582 2650
imp 2666 2667
+ 148 1796
+ 0 2669
+ 2670 1
= 2671 17
imp 2672 83
all 2673
imp 2674 83
= 2671 5
imp 2676 83
all 2677
imp 2678 83
imp 92 2679
imp 2675 2680
all 2681
spec 109 2565 651
spec 2682 2588 2683
spec 2668 2567 2684
spec 86 2565 651
mp 2662 2685 2686
mp 2574 2687 2644
mp 444 2658 2688
mp 526 2689 651
mp 2568 2645 2690
intro 2691
mp 526 2692 651
intro 2693
dne 2694
intro 2695
mp 533 651 2696
mp 202 2558 717
intro 2698
intro 2699
intro 2700
mp 545 651 2701
+ 1035 1617
+ 0 2703
+ 1839 149
+ 0 2705
= 2704 2706
s 469
+ 2708 1
= 2709 473
imp 2710 83
all 2711
imp 2712 83
+ 1048 1630
+ 0 2714
s 2715
+ 2716 1
= 2717 5
imp 2718 83
all 2719
imp 2720 83
= 469 1
imp 2722 83
imp 2721 2723
spec 125 2704 651
spec 2724 2706 2725
s 2704
+ 2727 1868
= 2728 2706
spec 2711 1868 651
+ 2708 1875
= 2731 1
= 1 473
= 473 1
= 473 2
= 472 1
+ 1885 0
add0 1885
law 2738
+ 1885 149
+ 5 1905
+ 51 2741
+ 51 2742
+ 51 2743
+ 51 2744
+ 2745 149
+ 2745 1
= 2746 2747
refl 2740
law 2749
subst 2748 149 0 939 2750
= 472 1276
refl 2705
law 2753
subst 2752 1839 1885 2087 2754
subst 2736 2740 2737 2751 2755
subst 2736 2737 1885 2739 2756
refl 2706
law 2758
subst 2735 2705 1885 2757 2759
subst 2734 1888 1885 1889 2760
subst 2733 2706 1885 2761 2759
= 2731 2464
= 2708 129
= 469 2
= 468 1
= 468 2625
refl 2703
law 2768
subst 2767 1035 0 1161 2769
subst 2766 2619 157 2624 2770
subst 2766 157 0 658 2771
refl 2704
law 2773
subst 2765 2703 0 2772 2774
subst 2722 157 0 658 2775
refl 2727
law 2777
subst 2764 2704 0 2776 2778
refl 2728
law 2780
subst 2763 2727 51 2779 2781
subst 2732 2103 1885 2463 2782
subst 2732 1885 2706 2762 2783
mp 2729 2730 2784
intro 2785
mp 2713 2726 2786
+ 2715 1
= 2788 5
imp 2789 83
all 2790
imp 2791 83
= 8 2715
imp 2793 83
all 2794
imp 2795 83
imp 2796 2722
imp 2792 2797
spec 146 2704 651
spec 2798 2706 2799
= 470 2708
imp 2801 83
all 2802
imp 2803 83
= 2788 2716
imp 2805 83
all 2806
imp 2807 83
imp 2721 2792
imp 2808 2809
+ 1211 1796
+ 0 2811
+ 2812 1
= 2813 17
imp 2814 83
all 2815
imp 2816 83
= 2813 5
imp 2818 83
all 2819
imp 2820 83
imp 92 2821
imp 2817 2822
all 2823
spec 109 2704 651
spec 2824 2727 2825
spec 2810 2706 2826
spec 86 2704 651
mp 2804 2827 2828
mp 2713 2829 2786
mp 477 2800 2830
mp 550 2831 651
mp 2707 2787 2832
intro 2833
mp 550 2834 651
intro 2835
dne 2836
intro 2837
mp 557 651 2838
mp 256 2558 877
intro 2840
intro 2841
intro 2842
mp 569 2839 2843
intro 2844
mp 572 2702 2845
intro 2846
mp 575 2697 2847
intro 2848
mp 578 2563 2849
intro 2850
mp 581 2541 2851
intro 2852
mp 584 1836 2853
intro 2854
mp 587 1825 2855
intro 2856
mp 590 1616 2857
intro 2858
mp 593 1605 2859
intro 2860
mp 596 1496 2861
intro 2862
mp 599 1491 2863
intro 2864
mp 602 1363 2865
intro 2866
mp 605 1358 2867
intro 2868
mp 608 1246 2869
intro 2870
mp 611 1240 2871
intro 2872
mp 614 1034 2873
intro 2874
mp 617 1023 2875
intro 2876
mp 620 905 2877
intro 2878
mp 623 894 2879
intro 2880
mp 626 882 2881
intro 2882
mp 629 860 2883
intro 2884
mp 632 722 2885
intro 2886
mp 635 706 2887
intro 2888
mp 638 676 2889
intro 2890
gen 2891
gen 2892
intro 2893
= 118 17
imp 2895 83
all 2896
imp 2897 83
spec 115 5 651
+ 1209 1
= 2900 17
imp 2901 83
all 2902
imp 2903 83
= 2900 5
imp 2905 83
all 2906
imp 2907 83
imp 92 2908
imp 2904 2909
+ 1794 1
= 2911 17
imp 2912 83
all 2913
imp 2914 83
= 2911 5
imp 2916 83
all 2917
imp 2918 83
imp 92 2919
imp 2915 2920
all 2921
spec 109 6 651
spec 2922 1 2923
spec 2910 5 2924
= 17 1
imp 2926 83
imp 2927 2908
imp 105 2928
spec 138 5 651
spec 2929 1 2930
mp 92 2931 651
mp 123 2932 651
mp 122 2925 2933
mp 143 2934 651
mp 2898 2899 2935
intro 2936
dne 2937
intro 2938
intro 2939
gen 2940
gen 2941
mp 147 2894 2942
intro 2943
spec 134 1 651
mp 128 2945 651
= 2911 96
imp 2947 83
all 2948
imp 2949 83
spec 2948 1 651
+ 1794 5
= 2952 1
= 1 96
+ 1793 17
= 1 2955
refl 2209
law 2957
subst 2956 2209 17 651 2958
refl 17
law 2960
subst 2954 17 2209 2959 2961
+ 1793 1
= 2952 2963
= 1 17
refl 5
law 2966
subst 2965 5 129 651 2967
+ 1 96
+ 51 2969
+ 96 129
+ 1793 6
= 1 2972
= 2972 1
+ 96 733
+ 1793 742
= 2976 1
+ 51 97
+ 1793 5
+ 51 2979
= 2980 733
+ 1 1793
= 2963 2982
spec 15 96 651
spec 2983 1 2984
refl 2978
law 2986
subst 2981 97 2969 2985 2987
+ 1793 733
+ 51 2963
= 2989 2990
v n5
+ 2992 8
+ 2992 1
+ 5 2994
= 2993 2995
all 2996
spec 34 96 651
spec 2997 51 2998
spec 2991 1 2999
subst 2977 2978 2970 2988 3000
= 2972 2963
refl 2971
law 3003
subst 3002 129 733 799 3004
subst 2974 2975 2970 3001 3005
subst 2973 2971 2970 3006 3004
+ 51 96
+ 3008 1
+ 51 1793
+ 3010 5
= 3011 1
+ 3010 1
= 3013 2990
spec 757 96 758
spec 3014 1 3015
subst 3012 2978 2970 2988 3016
= 2952 13
= 1794 1
+ 96 51
spec 2983 51 2984
+ 1793 51
= 1 3022
= 3022 1
+ 96 0
s 3025
+ 1793 0
s 3027
= 3028 129
add0 96
law 3030
refl 3026
law 3032
subst 3029 3025 96 3031 3033
addS 96 0
law 3035
subst 3024 3026 1209 3034 3036
refl 3020
law 3038
subst 3023 3020 1209 3037 3039
subst 3019 3020 3008 3021 3040
refl 2900
law 3042
subst 3018 1209 3008 3041 3043
subst 2953 3009 2970 3017 3044
subst 2953 2970 2971 3007 3045
subst 2964 129 5 2968 3046
subst 2953 2209 17 2962 3047
mp 2901 2951 3048
intro 3049
mp 2950 651 3050
intro 3051
gen 3052
mp 132 2946 3053
intro 3054
dne 3055
mp 2904 651 3056
intro 3057
= 96 1
= 96 97
= 1 5
refl 1
law 3062
subst 3061 1 0 651 3063
= 1 3025
add0 17
law 3066
refl 1546
law 3068
subst 3065 1546 17 3067 3069
subst 3060 0 1 3064 3070
subst 3059 25 5 651 3071
mp 37 651 3072
intro 3073
dne 3074
mp 2904 651 3075
intro 3076
mp 128 3058 3077
intro 3078
dne 3079
mp 2904 651 3080
intro 3081
gen 3082
mp 91 651 3083
intro 3084
dne 3085
intro 3086
intro 3087
gen 3088
gen 3089
mp 139 2944 3090
intro 3091
= 129 0
imp 3093 83
= 6 129
imp 3095 83
all 3096
imp 3097 83
imp 3094 3098
imp 134 3099
all 3100
= 0 0
imp 3102 83
= 0 129
imp 3104 83
all 3105
imp 3106 83
imp 3103 3107
ind 134
refl 0
law 3110
mp 3102 651 3111
intro 3112
dne 3113
intro 3114
mp 3108 3109 3115
= 129 129
spec 3096 1 651
refl 129
law 3119
mp 3117 3118 3120
intro 3121
intro 3122
intro 3123
gen 3124
mp 3101 3116 3125
mp 135 3092 3126
intro 3127
mp 122 2925 651
spec 94 1 651
spec 93 5 3130
subst 2965 5 1 651 2967
mp 3061 3131 3132
mp 143 3129 3133
mp 2898 2899 3134
intro 3135
intro 3136
gen 3137
gen 3138
mp 126 3128 3139
intro 3140
nz 1
law 3142
+ 5 129
= 3144 785
+ 1 6
= 3146 662
= 6 0
imp 3147 3148
+ 1 117
= 3150 13
= 117 5
imp 3151 3152
all 3153
spec 46 129 651
spec 3154 0 3155
spec 3149 5 3156
+ 17 6
= 3158 1
+ 117 5
= 3160 1
= 1 1546
refl 785
law 3163
subst 3162 785 5 1550 3164
subst 3161 5 785 3165 651
+ 51 13
= 1 3160
+ 1508 5
= 3169 1
+ 51 18
= 3171 733
refl 755
law 3173
subst 3172 8 13 2197 3174
spec 1522 1 1523
subst 3170 755 3167 3175 3176
= 3160 13
refl 7
law 3179
subst 3178 6 742 1560 3180
subst 3161 754 3167 3177 3181
subst 3168 7 3167 3182 3180
+ 17 742
= 3184 1
+ 17 733
= 3186 1521
spec 1991 51 1992
spec 3187 1 3188
subst 3185 755 3167 3175 3189
= 3158 25
refl 3144
law 3192
subst 3191 129 733 799 3193
subst 3159 1927 3167 3190 3194
subst 3159 3167 7 3183 3195
subst 3159 7 785 3166 3196
mp 3145 3157 3197
mp 3093 3143 3198
mp 83 651 3199
intro 3200
gen 3201
mp 113 651 3202
intro 3203
dne 3204
intro 3205
gen 3206
mp 116 3141 3207
intro 3208
= 2963 17
imp 3210 83
all 3211
imp 3212 83
= 2994 96
imp 3214 83
all 3215
imp 3216 83
+ 1793 8
= 3218 17
spec 3215 8 651
+ 2992 18
= 3221 1
= 1 2979
refl 97
law 3224
subst 3223 97 17 651 3225
subst 2954 17 97 3226 2961
= 3221 13
= 1 1793
+ 2992 17
= 1 3230
refl 2979
law 3232
subst 3231 2979 96 651 3233
refl 96
law 3235
subst 3229 96 2979 3234 3236
+ 5 1793
+ 1 3238
+ 2979 1
+ 3230 5
= 1 3241
= 3241 1
+ 3238 1
+ 17 2992
+ 3245 5
= 3246 1
+ 5 2982
spec 32 1793 2181
+ 5 2963
+ 2992 5
+ 17 3251
= 3252 25
+ 1 2992
= 2994 3254
spec 15 1793 651
spec 3255 1 3256
refl 3250
law 3258
subst 3253 2963 2982 3257 3259
+ 3245 1
+ 17 2994
= 3261 3262
spec 2212 1793 2213
spec 3263 1 3264
subst 3247 3250 3248 3260 3265
subst 3247 3248 3239 3249 3266
= 3241 13
spec 3255 5 3256
refl 3240
law 3270
subst 3268 2979 3238 3269 3271
subst 3243 3244 3239 3267 3272
subst 3242 3240 3239 3273 3271
+ 1793 13
+ 2992 2172
= 3276 1
+ 1 2979
+ 5 3230
= 3279 8
refl 3278
law 3281
subst 3280 2979 3238 3269 3282
v n6
+ 3284 8
+ 3284 1
+ 5 3286
= 3285 3287
all 3288
spec 34 1793 651
spec 3289 1 3290
spec 2996 5 3291
subst 3277 3278 3239 3283 3292
= 3221 2994
refl 3218
law 3295
subst 3294 8 13 2197 3296
subst 3222 3275 3239 3293 3297
subst 3222 3239 3240 3274 3298
subst 3228 2979 96 3237 3299
subst 3222 97 17 3227 3300
mp 3219 3220 3301
intro 3302
mp 3217 651 3303
intro 3304
gen 3305
mp 100 651 3306
intro 3307
dne 3308
mp 3213 651 3309
intro 3310
gen 3311
mp 100 651 3312
intro 3313
dne 3314
intro 3315
intro 3316
gen 3317
gen 3318
gen 3319
mp 110 3209 3320
intro 3321
= 785 1
spec 90 0 651
= 1546 1
subst 3325 5 1 651 1550
mp 3323 3324 3326
intro 3327
intro 3328
gen 3329
gen 3330
mp 95 3322 3331
intro 3332
= 687 129
spec 84 51 651
= 1 6
subst 3336 129 733 799 3120
subst 783 733 129 3337 750
mp 3334 3335 3338
intro 3339
gen 3340
mp 87 3333 3341
intro 3342
+ 96 17
* 3344 5
= 3345 1
* 1 18
* 5 3344
= 3348 1
+ 2012 64
* 5 96
+ 3351 1902
= 3352 1
+ 70 64
+ 2029 1902
+ 2029 1
= 3355 3356
spec 66 1 651
spec 65 5 3358
refl 3354
law 3360
subst 3357 64 59 3359 3361
+ 1 1902
= 3352 3363
spec 65 17 3358
refl 3350
law 3366
subst 3364 2012 70 3365 3367
subst 3353 3354 77 3362 3368
* 5 97
+ 3351 59
= 3370 3371
spec 74 1 651
spec 73 17 3373
spec 3372 5 3374
subst 3349 3350 77 3369 3375
* 3344 1
* 1 3344
= 3377 3378
spec 66 18 651
spec 3379 1 3380
subst 3346 3347 77 3376 3381
gen 3382
gen 3383
gen 3384
mp 81 3343 3385
intro 3386
* 17 3144
* 17 129
+ 69 3389
= 3388 3390
imp 72 3391
all 3392
* 5 662
* 5 0
+ 59 3395
= 3394 3396
ind 72
* 17 785
= 3399 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 3403 3404
* 17 0
= 1 3406
mul0 5
law 3408
refl 3395
law 3410
subst 3407 3395 0 3409 3411
refl 3402
law 3413
subst 3405 0 3395 3412 3414
= 1 3403
add0 59
law 3417
subst 3416 3402 59 3418 3414
subst 3401 3402 3396 3415 3419
= 3399 70
refl 3394
law 3422
subst 3421 662 1 789 3423
subst 3400 59 3396 3420 3424
mp 3397 3398 3425
* 96 3158
= 3427 1
* 17 9
s 18
* 96 3430
= 3431 1
+ 68 17
* 96 18
+ 3434 96
= 3435 1
+ 71 17
* 96 17
+ 3438 2029
+ 3439 96
= 3440 1
+ 70 17
+ 69 3442
+ 2029 96
+ 3438 3444
+ 3438 1
= 3445 3446
* 96 6
= 1 3448
mulS 17 1
law 3450
refl 3389
law 3452
subst 3449 3389 3442 3451 3453
refl 3443
law 3455
subst 3447 3442 3389 3454 3456
+ 3439 1
+ 3438 3356
= 3458 3459
* 1793 96
+ 3461 5
+ 3462 1
+ 3461 8
= 3463 3464
all 3465
spec 23 69 651
spec 3466 70 3467
spec 3460 17 3468
subst 3441 3443 3390 3457 3469
= 3435 2969
refl 3433
law 3472
subst 3471 68 71 651 3473
subst 3436 3437 3390 3470 3474
mulS 17 8
law 3476
subst 3432 3433 3390 3475 3477
= 3427 2030
addS 5 1
law 3480
refl 3388
law 3482
subst 3479 3144 9 3481 3483
subst 3428 3429 3390 3478 3484
intro 3485
gen 3486
mp 3393 3426 3487
gen 3488
gen 3489
mp 75 3387 3490
intro 3491
* 5 129
* 129 5
= 3493 3494
imp 65 3495
all 3496
= 1745 48
ind 65
= 3395 1
* 0 5
= 1 3501
spec 49 1 651
refl 48
law 3504
subst 3502 48 0 3503 3505
mul0 1
law 3507
subst 3500 0 48 3506 3508
mp 3498 3499 3509
* 17 6
= 3511 1
+ 59 5
+ 69 17
= 3514 1
* 6 17
= 1 3516
spec 62 1 651
spec 61 5 3518
refl 3494
law 3520
subst 3517 3494 1982 3519 3521
= 3514 42
refl 3513
law 3524
subst 3523 59 64 651 3525
subst 3515 1982 3494 3522 3526
mulS 5 1
law 3528
subst 3512 3513 3494 3527 3529
intro 3530
gen 3531
mp 3497 3510 3532
gen 3533
mp 67 3492 3534
intro 3535
* 6 129
+ 3493 129
= 3537 3538
imp 61 3539
all 3540
* 129 0
+ 1745 0
= 3542 3543
ind 61
* 6 0
= 3546 1
= 0 1
+ 3395 0
= 1 3549
add0 1745
law 3551
refl 3543
law 3553
subst 3550 3543 1745 3552 3554
= 1 3395
refl 1745
law 3557
subst 3556 1745 0 3508 3558
subst 3548 1745 3543 3555 3559
mul0 129
law 3561
subst 3547 0 3543 3560 3562
mp 3544 3545 3563
* 117 6
= 3565 1
+ 58 6
* 117 5
+ 3568 117
= 3569 1
+ 60 6
+ 69 5
+ 3572 117
= 3573 1
+ 60 5
s 3575
+ 3572 17
s 3577
= 3578 1
+ 3513 1
s 3580
+ 3514 5
s 3582
= 3583 1
+ 3513 129
+ 3514 6
= 3586 3146
= 1 3511
refl 3493
law 3589
subst 3588 3493 3513 3529 3590
refl 3585
law 3592
subst 3587 3513 3493 3591 3593
= 1 3586
addS 3513 1
law 3596
subst 3595 3585 3581 3597 3593
subst 3584 3585 3538 3594 3598
= 3578 129
+ 3572 1
+ 3404 5
= 3601 3602
+ 3438 5
+ 3604 1
+ 3446 5
= 3605 3606
all 3607
spec 29 59 651
spec 3608 1 3609
spec 3603 5 3610
refl 3576
law 3612
subst 3600 3575 3580 3611 3613
subst 3579 3581 3538 3599 3614
addS 60 5
law 3616
subst 3574 3576 3538 3615 3617
= 3569 3150
refl 3567
law 3620
subst 3619 58 60 651 3621
subst 3570 3571 3538 3618 3622
mulS 6 1
law 3624
subst 3566 3567 3538 3623 3625
intro 3626
gen 3627
mp 3541 3564 3628
gen 3629
mp 63 3536 3630
intro 3631
* 51 129
= 3633 129
imp 56 3634
all 3635
= 262 0
ind 56
mp 3637 3638 963
* 51 6
= 3640 1
+ 55 51
+ 1090 51
= 3643 1
+ 55 0
s 3645
+ 1090 0
s 3647
= 3648 1
s 55
s 1090
= 3651 129
refl 3650
law 3653
subst 3652 55 1 651 3654
= 3648 129
add0 55
law 3657
refl 3646
law 3659
subst 3656 3645 55 3658 3660
subst 3649 3650 129 3655 3661
addS 55 0
law 3663
subst 3644 3646 129 3662 3664
mulS 51 1
law 3666
subst 3641 3642 129 3665 3667
intro 3668
gen 3669
mp 3636 3639 3670
mp 57 3632 3671
intro 3672
= 1671 1
+ 1745 1
+ 3395 5
= 3676 1
spec 3 1 651
= 3676 13
refl 3675
law 3680
subst 3679 1745 0 3508 3681
subst 3677 2 1 3678 3682
mulS 1 0
law 3684
subst 3674 3675 1 3683 3685
gen 3686
mp 54 3673 3687
intro 3688
* 0 129
= 3690 0
imp 49 3691
all 3692
= 149 0
ind 49
mp 3694 3695 939
* 0 6
= 3697 1
+ 48 0
+ 3501 0
= 3700 1
add0 48
law 3702
subst 3701 48 0 651 3703
mulS 0 1
law 3705
subst 3698 3699 0 3704 3706
intro 3707
gen 3708
mp 3693 3696 3709
mp 50 3689 3710
intro 3711
= 97 25
= 96 17
imp 3713 3714
= 2963 8
= 1793 5
imp 3716 3717
all 3718
spec 40 17 651
spec 3719 5 3720
spec 3715 1 3721
= 2209 1
+ 5 96
= 3724 1
spec 14 5 749
subst 3725 13 8 3726 651
= 97 2969
spec 15 17 651
spec 3728 1 3729
subst 3723 42 8 3727 3730
mp 36 3722 3731
intro 3732
gen 3733
gen 3734
gen 3735
mp 47 3712 3736
intro 3737
+ 17 129
= 3739 3144
imp 3740 37
imp 38 3741
all 3742
= 785 662
imp 3744 88
ind 38
subst 3325 662 1 789 651
subst 2926 785 1 3747 3165
intro 3748
mp 3745 3746 3749
s 25
= 3751 9
inj 25 8
law 3753
s 2209
= 3755 1
+ 96 6
= 3757 1
subst 3758 3144 9 3481 651
= 1 3757
addS 17 1
law 3761
refl 3739
law 3763
subst 3760 3739 3751 3762 3764
subst 3756 3739 9 3759 3765
mp 3752 3754 3766
mp 36 651 3767
intro 3768
intro 3769
gen 3770
mp 3743 3750 3771
gen 3772
gen 3773
mp 41 3738 3774
intro 3775
+ 96 18
= 3777 1
+ 3344 5
= 3779 1
+ 2172 1
+ 17 96
+ 3782 1
+ 17 97
= 3783 3784
spec 2212 17 2213
spec 3785 1 3786
= 3779 13
spec 3728 5 3729
refl 19
law 3790
subst 3788 18 2172 3789 3791
subst 3780 3781 31 3787 3792
= 1 3779
+ 3344 1
+ 96 25
= 3795 3796
= 3240 3218
all 3798
spec 23 17 651
spec 3799 5 3800
spec 3797 1 3801
subst 3794 19 20 3802 3791
subst 3778 19 31 3793 3803
gen 3804
gen 3805
gen 3806
mp 35 3776 3807
intro 3808
+ 17 13
+ 2209 17
= 1 3811
spec 3799 1 3800
spec 2211 5 3813
refl 26
law 3815
subst 3812 26 3810 3814 3816
= 3777 97
refl 20
law 3819
subst 3818 8 13 2197 3820
subst 3778 3810 26 3817 3821
subst 3780 20 26 3822 3802
gen 3823
gen 3824
gen 3825
mp 30 3809 3826
intro 3827
+ 18 129
+ 17 3144
= 3829 3830
imp 21 3831
all 3832
+ 8 0
+ 5 662
= 3834 3835
ind 21
+ 18 0
= 3838 1
= 18 25
= 1 785
refl 662
law 3842
subst 3841 662 1 789 3843
refl 8
law 3845
subst 3840 1 662 3844 3846
add0 8
law 3848
subst 3839 8 3835 3847 3849
mp 3836 3837 3850
+ 3344 6
= 3852 1
s 19
s 3779
= 3855 1
s 20
s 3777
= 3858 1
+ 17 9
+ 96 3430
= 3861 97
= 1 3158
subst 3863 3144 9 3481 3193
refl 3860
law 3865
subst 3862 9 3144 3864 3866
= 1 3861
addS 17 8
law 3869
subst 3868 3860 3857 3870 3866
subst 3859 3860 3830 3867 3871
= 3855 129
refl 3854
law 3874
subst 3873 19 20 651 3875
subst 3856 3857 3830 3872 3876
addS 18 1
law 3878
subst 3853 3854 3830 3877 3879
intro 3880
gen 3881
mp 3833 3851 3882
gen 3883
gen 3884
mp 24 3828 3885
intro 3886
+ 129 5
= 3144 3888
imp 14 3889
all 3890
= 662 2
ind 14
+ 0 5
= 1 3894
refl 2
law 3896
subst 3895 2 1 3678 3897
subst 3323 1 2 3898 789
mp 3892 3893 3899
= 3430 1
s 13
+ 6 17
= 1 3903
spec 11 1 651
spec 10 5 3905
refl 3888
law 3907
subst 3904 3888 3902 3906 3908
= 3430 129
refl 9
law 3911
subst 3910 8 13 651 3912
subst 3901 3902 3888 3909 3913
subst 3159 9 3888 3914 3481
intro 3915
gen 3916
mp 3891 3900 3917
gen 3918
mp 16 3887 3919
intro 3920
+ 6 129
s 3144
= 3922 3923
imp 10 3924
all 3925
+ 129 0
= 3927 784
ind 10
+ 6 0
= 3930 1
subst 3095 1 662 3844 3120
add0 129
law 3933
subst 3931 129 784 3932 3934
mp 3928 3929 3935
+ 117 6
= 3937 1
s 7
s 3160
= 3940 1
s 9
s 3430
= 3943 129
refl 3942
law 3945
subst 3944 9 3144 3864 3946
= 3940 129
refl 3939
law 3949
subst 3948 7 9 651 3950
subst 3941 3942 3923 3947 3951
addS 6 1
law 3953
subst 3938 3939 3923 3952 3954
intro 3955
gen 3956
mp 3926 3936 3957
gen 3958
mp 12 3921 3959
intro 3960
+ 0 129
= 3962 129
imp 3 3963
all 3964
= 157 0
ind 3
mp 3966 3967 658
+ 0 6
= 3969 1
s 2
s 3894
= 3972 129
refl 3971
law 3974
subst 3973 2 1 651 3975
addS 0 1
law 3977
subst 3970 3971 129 3976 3978
intro 3979
gen 3980
mp 3965 3968 3981
mp 4 3961 3982"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((0 + ((0 * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + ((0 * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ 0))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0)))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1))))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False))) → ((((((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False))) → ((((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))))) → False)) → False) → ((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((0 + ((0 * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))))) ∧ (((∃ n2 : Nat, (((0 + ((0 * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))))) ∧ (((∃ n2 : Nat, (((0 + ((0 * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ 0)))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))))) ∧ (((∃ n2 : Nat, (((0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))))) ∧ (((∃ n2 : Nat, (((0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1))))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))))) ∧ (((∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))))) ∧ (((∃ n2 : Nat, (((0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))))) ∧ (((∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0)))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0)))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))))) ∧ (((∃ n2 : Nat, (((0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))))) ∧ (((∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1))))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1))))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))))) ∧ (((∃ n2 : Nat, (((0 + (((Nat.succ 0) * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * 0))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))))) ∧ (((∃ n2 : Nat, (((0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))))) ∧ (((∃ n2 : Nat, (((0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0)))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))))) ∧ (((∃ n2 : Nat, (((0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))))) ∧ (((∃ n2 : Nat, (((0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1))))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))))) ∧ (((∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))))) ∧ (((∃ n2 : Nat, (((0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))))) ∧ (((∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0)))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))))) ∧ (((∃ n2 : Nat, (((0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))))) ∧ (((∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1))))))) → ((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))))) ∧ (((∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))))) ∧ (((∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0)))))) ∧ (((∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0)))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0)))))) ∧ (((∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)))))) ∧ ((∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))))))) → ((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)))))))))))))))))))))))))))))))) :=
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
