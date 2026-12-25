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
= 7 7
imp 6 8
* 0 4
+ 10 1
+ 11 0
+ 11 4
= 12 13
+ 0 4
= 7 15
imp 14 16
+ 1 10
+ 18 0
+ 18 4
= 19 20
= 15 7
imp 21 22
v n0
s 24
s 25
* 0 26
+ 27 1
+ 28 0
+ 28 4
= 29 30
+ 0 26
= 7 32
imp 31 33
+ 1 27
+ 35 0
+ 35 4
= 36 37
= 32 7
imp 38 39
* 4 0
+ 41 1
+ 42 0
+ 1 41
+ 44 4
= 43 45
+ 4 0
= 47 7
imp 46 48
* 4 4
+ 50 1
+ 51 0
+ 10 41
+ 53 4
= 52 54
= 47 15
imp 55 56
+ 41 10
+ 58 0
+ 1 50
+ 60 4
= 59 61
+ 4 4
= 63 7
imp 62 64
* 4 26
+ 66 1
+ 67 0
+ 27 41
+ 69 4
= 68 70
= 47 32
imp 71 72
+ 41 27
+ 74 0
+ 1 66
+ 76 4
= 75 77
+ 4 26
= 79 7
imp 78 80
+ 44 0
+ 42 4
= 82 83
= 7 47
imp 84 85
+ 53 0
+ 51 4
= 87 88
= 7 63
imp 89 90
+ 60 0
+ 58 4
= 92 93
= 15 47
imp 94 95
+ 69 0
+ 67 4
= 97 98
= 7 79
imp 99 100
+ 76 0
+ 74 4
= 102 103
= 32 47
imp 104 105
v n1
s 107
s 108
* 109 0
+ 110 1
+ 111 0
+ 1 110
+ 113 4
= 112 114
+ 109 0
= 116 7
imp 115 117
* 109 4
+ 119 1
+ 120 0
+ 10 110
+ 122 4
= 121 123
= 116 15
imp 124 125
+ 110 10
+ 127 0
+ 1 119
+ 129 4
= 128 130
+ 109 4
= 132 7
imp 131 133
* 109 26
+ 135 1
+ 136 0
+ 27 110
+ 138 4
= 137 139
= 116 32
imp 140 141
+ 110 27
+ 143 0
+ 1 135
+ 145 4
= 144 146
+ 109 26
= 148 7
imp 147 149
+ 113 0
+ 111 4
= 151 152
= 7 116
imp 153 154
+ 122 0
+ 120 4
= 156 157
= 7 132
imp 158 159
+ 129 0
+ 127 4
= 161 162
= 15 116
imp 163 164
+ 138 0
+ 136 4
= 166 167
= 7 148
imp 168 169
+ 145 0
+ 143 4
= 171 172
= 32 116
imp 173 174
bot
imp 175 176
imp 170 177
imp 178 176
imp 179 176
imp 165 180
imp 181 176
imp 182 176
imp 160 183
imp 184 176
imp 185 176
imp 155 186
imp 187 176
imp 188 176
imp 150 189
imp 190 176
imp 191 176
imp 142 192
imp 193 176
imp 194 176
imp 134 195
imp 196 176
imp 197 176
imp 126 198
imp 199 176
imp 200 176
imp 118 201
imp 202 176
imp 203 176
imp 106 204
imp 205 176
imp 206 176
imp 101 207
imp 208 176
imp 209 176
imp 96 210
imp 211 176
imp 212 176
imp 91 213
imp 214 176
imp 215 176
imp 86 216
imp 217 176
imp 218 176
imp 81 219
imp 220 176
imp 221 176
imp 73 222
imp 223 176
imp 224 176
imp 65 225
imp 226 176
imp 227 176
imp 57 228
imp 229 176
imp 230 176
imp 49 231
imp 232 176
imp 233 176
imp 40 234
imp 235 176
imp 236 176
imp 34 237
imp 238 176
imp 239 176
imp 23 240
imp 241 176
imp 242 176
imp 17 243
imp 244 176
imp 245 176
imp 9 246
imp 247 176
all 248
all 249"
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
imp 127 130
+ 123 122
+ 132 0
+ 132 51
= 133 134
= 129 128
imp 135 136
s 1
s 138
* 0 139
+ 140 123
+ 141 0
+ 141 51
= 142 143
+ 0 139
= 128 145
imp 144 146
+ 123 140
+ 148 0
+ 148 51
= 149 150
= 145 128
imp 151 152
* 51 0
+ 154 123
+ 155 0
+ 123 154
+ 157 51
= 156 158
+ 51 0
= 160 128
imp 159 161
* 51 51
+ 163 123
+ 164 0
+ 122 154
+ 166 51
= 165 167
= 160 129
imp 168 169
+ 154 122
+ 171 0
+ 123 163
+ 173 51
= 172 174
+ 51 51
= 176 128
imp 175 177
* 51 139
+ 179 123
+ 180 0
+ 140 154
+ 182 51
= 181 183
= 160 145
imp 184 185
+ 154 140
+ 187 0
+ 123 179
+ 189 51
= 188 190
+ 51 139
= 192 128
imp 191 193
+ 157 0
+ 155 51
= 195 196
= 128 160
imp 197 198
+ 166 0
+ 164 51
= 200 201
= 128 176
imp 202 203
+ 173 0
+ 171 51
= 205 206
= 129 160
imp 207 208
+ 182 0
+ 180 51
= 210 211
= 128 192
imp 212 213
+ 189 0
+ 187 51
= 215 216
= 145 160
imp 217 218
s 6
* 220 0
+ 221 123
+ 222 0
+ 123 221
+ 224 51
= 223 225
+ 220 0
= 227 128
imp 226 228
* 220 51
+ 230 123
+ 231 0
+ 122 221
+ 233 51
= 232 234
= 227 129
imp 235 236
+ 221 122
+ 238 0
+ 123 230
+ 240 51
= 239 241
+ 220 51
= 243 128
imp 242 244
* 220 139
+ 246 123
+ 247 0
+ 140 221
+ 249 51
= 248 250
= 227 145
imp 251 252
+ 221 140
+ 254 0
+ 123 246
+ 256 51
= 255 257
+ 220 139
= 259 128
imp 258 260
+ 224 0
+ 222 51
= 262 263
= 128 227
imp 264 265
+ 233 0
+ 231 51
= 267 268
= 128 243
imp 269 270
+ 240 0
+ 238 51
= 272 273
= 129 227
imp 274 275
+ 249 0
+ 247 51
= 277 278
= 128 259
imp 279 280
+ 256 0
+ 254 51
= 282 283
= 145 227
imp 284 285
imp 286 84
imp 281 287
imp 288 84
imp 289 84
imp 276 290
imp 291 84
imp 292 84
imp 271 293
imp 294 84
imp 295 84
imp 266 296
imp 297 84
imp 298 84
imp 261 299
imp 300 84
imp 301 84
imp 253 302
imp 303 84
imp 304 84
imp 245 305
imp 306 84
imp 307 84
imp 237 308
imp 309 84
imp 310 84
imp 229 311
imp 312 84
imp 313 84
imp 219 314
imp 315 84
imp 316 84
imp 214 317
imp 318 84
imp 319 84
imp 209 320
imp 321 84
imp 322 84
imp 204 323
imp 324 84
imp 325 84
imp 199 326
imp 327 84
imp 328 84
imp 194 329
imp 330 84
imp 331 84
imp 186 332
imp 333 84
imp 334 84
imp 178 335
imp 336 84
imp 337 84
imp 170 338
imp 339 84
imp 340 84
imp 162 341
imp 342 84
imp 343 84
imp 153 344
imp 345 84
imp 346 84
imp 147 347
imp 348 84
imp 349 84
imp 137 350
imp 351 84
imp 352 84
imp 131 353
imp 354 84
+ 123 123
+ 356 0
+ 356 51
= 357 358
= 128 128
imp 359 360
hyp
refl 128
law 363
intro 364
mp 361 362 365
s 125
+ 367 1
= 368 126
imp 369 84
all 370
imp 371 84
= 368 5
imp 373 84
all 374
imp 375 84
= 125 1
imp 377 84
imp 376 378
spec 120 125 362
spec 379 126 380
+ 367 0
= 382 126
spec 370 0 362
= 382 1
= 1 126
= 126 1
spec 3 51 362
+ 1 51
= 126 389
= 124 1
add0 0
law 392
+ 0 123
= 394 2
mul0 0
law 396
refl 394
law 398
subst 395 123 0 397 399
+ 1 123
= 124 401
spec 49 51 362
refl 124
law 404
subst 402 122 0 403 405
subst 391 394 128 400 406
subst 391 128 0 393 407
refl 126
law 409
subst 390 124 0 408 410
subst 387 129 51 388 411
subst 386 126 51 412 410
add0 51
law 414
+ 1 0
= 382 416
= 367 138
= 125 416
refl 125
law 420
subst 419 124 0 408 421
subst 377 128 0 393 422
refl 367
law 424
subst 418 125 0 423 425
refl 382
law 427
subst 417 367 51 426 428
subst 385 160 51 415 429
subst 385 51 126 413 430
mp 383 384 431
intro 432
mp 372 381 433
mp 127 434 362
intro 435
dne 436
intro 437
mp 131 362 438
s 133
+ 440 1
= 441 134
imp 442 84
all 443
imp 444 84
= 441 5
imp 446 84
all 447
imp 448 84
= 133 1
imp 450 84
imp 449 451
spec 120 133 362
spec 452 134 453
+ 440 0
= 455 134
spec 443 0 362
= 455 1
= 1 134
= 134 1
= 134 389
= 132 1
+ 0 122
= 463 2
refl 463
law 465
subst 464 122 0 403 466
+ 1 122
= 132 468
refl 132
law 470
subst 469 123 0 397 471
subst 462 463 128 467 472
subst 462 128 0 393 473
refl 134
law 475
subst 461 132 0 474 476
subst 460 129 51 388 477
subst 459 134 51 478 476
= 455 416
= 440 138
= 133 416
refl 133
law 483
subst 482 132 0 474 484
subst 450 128 0 393 485
refl 440
law 487
subst 481 133 0 486 488
refl 455
law 490
subst 480 440 51 489 491
subst 458 160 51 415 492
subst 458 51 134 479 493
mp 456 457 494
intro 495
mp 445 454 496
mp 135 497 362
intro 498
dne 499
intro 500
mp 137 362 501
* 0 220
+ 503 123
+ 504 0
s 505
+ 506 1
+ 504 51
= 507 508
imp 509 84
all 510
imp 511 84
s 112
* 0 513
+ 514 123
+ 515 0
s 516
+ 517 1
= 518 5
imp 519 84
all 520
imp 521 84
= 505 1
imp 523 84
imp 522 524
spec 120 142 362
spec 525 143 526
s 142
+ 528 0
= 529 143
spec 510 0 362
+ 506 0
= 532 1
= 1 508
= 508 1
= 508 389
= 504 1
= 504 401
= 503 1
+ 51 1
+ 51 540
* 0 541
spec 49 541 362
= 503 48
= 220 1
+ 540 51
+ 51 5
+ 547 51
= 548 1
+ 51 389
+ 5 51
+ 51 551
= 552 540
spec 15 1 362
spec 14 51 554
refl 550
law 556
subst 553 389 540 555 557
+ 547 1
+ 51 8
= 559 560
all 561
spec 23 51 362
spec 562 1 563
spec 561 51 564
subst 549 550 541 558 565
s 540
= 1 548
+ 540 0
s 569
+ 547 0
s 571
= 572 138
add0 540
law 574
refl 570
law 576
subst 573 569 540 575 577
addS 540 0
law 579
subst 549 570 567 578 580
refl 546
law 582
subst 568 546 567 581 583
= 220 138
= 6 1
= 1 551
= 551 1
s 416
+ 5 0
s 590
= 591 138
add0 1
law 593
refl 589
law 595
subst 592 416 1 594 596
addS 1 0
law 598
subst 588 589 138 597 599
refl 389
law 601
subst 587 389 138 600 602
subst 586 389 540 555 603
refl 139
law 605
subst 585 138 540 604 606
subst 545 567 546 584 607
subst 545 546 541 566 608
refl 140
law 610
subst 544 139 541 609 611
subst 539 542 0 543 612
refl 141
law 614
subst 538 140 0 613 615
subst 537 394 128 400 616
subst 537 128 0 393 617
refl 143
law 619
subst 536 141 0 618 620
subst 535 129 51 388 621
subst 534 143 51 622 620
= 532 416
= 506 138
= 505 416
refl 142
law 627
subst 626 141 0 618 628
subst 523 128 0 393 629
refl 528
law 631
subst 625 142 0 630 632
refl 529
law 634
subst 624 528 51 633 635
subst 533 160 51 415 636
subst 533 51 143 623 637
mp 530 531 638
intro 639
mp 512 527 640
mp 144 641 362
intro 642
dne 643
intro 644
mp 147 362 645
+ 123 503
+ 647 0
s 648
+ 649 1
+ 647 51
= 650 651
imp 652 84
all 653
imp 654 84
+ 123 514
+ 656 0
s 657
+ 658 1
= 659 5
imp 660 84
all 661
imp 662 84
= 648 1
imp 664 84
imp 663 665
spec 120 149 362
spec 666 150 667
s 149
+ 669 0
= 670 150
spec 653 0 362
+ 649 0
= 673 1
= 1 651
= 651 1
= 651 389
= 647 1
+ 0 140
+ 0 503
= 680 2
refl 679
law 682
subst 681 140 0 613 683
+ 1 503
= 647 685
refl 148
law 687
subst 686 123 0 397 688
subst 678 679 128 684 689
subst 678 128 0 393 690
refl 150
law 692
subst 677 148 0 691 693
subst 676 129 51 388 694
subst 675 150 51 695 693
= 673 416
= 649 138
= 648 416
refl 149
law 700
subst 699 148 0 691 701
subst 664 128 0 393 702
refl 669
law 704
subst 698 149 0 703 705
refl 670
law 707
subst 697 669 51 706 708
subst 674 160 51 415 709
subst 674 51 150 696 710
mp 671 672 711
intro 712
mp 655 668 713
mp 151 714 362
intro 715
dne 716
intro 717
mp 153 362 718
s 156
+ 720 1
= 721 158
imp 722 84
all 723
imp 724 84
= 721 5
imp 726 84
all 727
imp 728 84
= 156 1
imp 730 84
imp 729 731
spec 120 156 362
spec 732 158 733
+ 720 0
= 735 158
spec 723 0 362
= 735 1
= 1 158
= 158 1
= 158 389
= 157 1
+ 0 154
= 743 2
mul0 51
law 745
refl 743
law 747
subst 744 154 0 746 748
+ 1 154
= 157 750
refl 157
law 752
subst 751 123 0 397 753
subst 742 743 128 749 754
subst 742 128 0 393 755
refl 158
law 757
subst 741 157 0 756 758
subst 740 129 51 388 759
subst 739 158 51 760 758
= 735 416
= 720 138
= 156 416
= 155 1
= 155 401
refl 155
law 767
subst 766 154 0 746 768
subst 765 394 128 400 769
subst 765 128 0 393 770
refl 156
law 772
subst 764 155 0 771 773
subst 730 128 0 393 774
refl 720
law 776
subst 763 156 0 775 777
refl 735
law 779
subst 762 720 51 778 780
subst 738 160 51 415 781
subst 738 51 158 761 782
mp 736 737 783
intro 784
mp 725 734 785
mp 159 786 362
intro 787
dne 788
intro 789
mp 162 362 790
= 160 1
= 1 129
refl 129
law 794
subst 793 129 51 388 795
subst 792 51 129 796 415
intro 797
mp 170 362 798
s 172
+ 800 1
= 801 174
imp 802 84
all 803
imp 804 84
= 801 5
imp 806 84
all 807
imp 808 84
= 172 1
imp 810 84
imp 809 811
spec 120 172 362
spec 812 174 813
+ 800 51
= 815 174
spec 803 51 362
= 815 1
= 1 174
= 174 389
= 173 1
+ 0 163
= 822 2
spec 56 51 362
refl 822
law 825
subst 823 163 51 824 826
+ 1 163
= 173 828
refl 173
law 830
subst 829 123 0 397 831
subst 821 822 129 827 832
subst 821 129 51 388 833
refl 174
law 835
subst 820 173 51 834 836
subst 819 174 176 837 836
= 815 389
= 800 138
= 172 416
= 171 1
= 171 468
refl 171
law 844
subst 843 154 0 746 845
subst 842 463 128 467 846
subst 842 128 0 393 847
refl 172
law 849
subst 841 171 0 848 850
subst 810 128 0 393 851
refl 800
law 853
subst 840 172 0 852 854
refl 815
law 856
subst 839 800 51 855 857
subst 818 176 174 838 858
mp 816 817 859
intro 860
mp 805 814 861
mp 175 862 362
intro 863
dne 864
intro 865
mp 178 362 866
= 183 181
+ 503 154
+ 869 51
s 870
+ 871 1
* 51 220
+ 873 123
+ 874 0
= 872 875
imp 876 84
all 877
imp 878 84
+ 514 154
+ 880 51
s 881
+ 882 1
= 883 5
imp 884 84
all 885
imp 886 84
= 870 1
imp 888 84
imp 887 889
spec 120 183 362
spec 890 181 891
s 183
+ 893 1
= 894 181
spec 877 1 362
+ 871 5
= 897 1
= 1 875
= 875 1
+ 541 0
add0 541
law 902
= 875 416
= 874 1
+ 541 123
+ 51 547
+ 907 123
+ 907 1
= 908 909
refl 906
law 911
subst 910 123 0 397 912
= 874 401
= 873 1
* 51 541
* 51 907
= 917 1
* 51 540
+ 163 919
* 51 547
+ 163 921
= 922 1
+ 51 919
+ 51 921
= 925 540
= 921 1
+ 163 55
* 51 5
+ 163 929
= 930 1
+ 51 55
+ 51 929
= 933 540
spec 56 1 362
refl 932
law 936
subst 934 55 1 935 937
+ 1 929
= 930 939
refl 928
law 941
subst 940 163 51 824 942
subst 931 932 540 938 943
= 919 928
* 51 8
+ 929 55
= 946 947
all 948
spec 74 51 362
spec 949 51 950
spec 945 1 951
subst 927 928 540 944 952
refl 924
law 954
subst 926 919 540 953 955
+ 1 921
= 922 957
refl 920
law 959
subst 958 163 51 824 960
subst 923 924 541 956 961
spec 945 540 951
subst 918 920 541 962 963
= 873 55
refl 179
law 966
subst 965 139 541 609 967
subst 915 916 541 964 968
refl 180
law 970
subst 914 179 541 969 971
subst 905 906 901 913 972
subst 905 901 541 903 973
refl 181
law 975
subst 904 180 541 974 976
subst 900 901 541 903 977
subst 899 181 541 978 976
+ 176 1
= 980 541
spec 562 51 563
spec 981 1 982
= 897 13
= 871 1
s 51
= 1 176
= 176 1
s 160
= 989 138
refl 989
law 991
subst 990 160 51 415 992
addS 51 0
law 994
subst 988 989 986 993 995
refl 176
law 997
subst 987 176 986 996 998
= 871 138
= 870 389
= 869 1
= 869 750
refl 182
law 1004
subst 1003 140 0 613 1005
subst 1002 743 128 749 1006
subst 1002 128 0 393 1007
refl 183
law 1009
subst 1001 182 0 1008 1010
subst 888 129 51 388 1011
refl 893
law 1013
subst 1000 183 51 1012 1014
subst 985 986 176 999 1015
refl 894
law 1017
subst 984 893 176 1016 1018
subst 898 980 541 983 1019
subst 898 541 181 979 1020
mp 895 896 1021
intro 1022
mp 879 892 1023
subst 899 181 183 362 976
mp 868 1024 1025
intro 1026
mp 184 1027 362
intro 1028
dne 1029
intro 1030
mp 186 362 1031
+ 154 503
+ 1033 0
s 1034
+ 1035 1
+ 123 873
+ 1037 51
= 1036 1038
imp 1039 84
all 1040
imp 1041 84
+ 154 514
+ 1043 0
s 1044
+ 1045 1
= 1046 5
imp 1047 84
all 1048
imp 1049 84
= 1034 1
imp 1051 84
imp 1050 1052
spec 120 188 362
spec 1053 190 1054
s 188
+ 986 1
+ 1056 1057
= 1058 190
spec 1040 1057 362
+ 986 5
+ 1035 1061
= 1062 1
+ 51 541
= 1 1038
= 1038 1
+ 541 51
+ 907 51
= 1068 1
+ 51 546
+ 51 548
= 1071 540
refl 1070
law 1073
subst 1072 546 541 566 1074
+ 51 559
= 909 1076
spec 562 540 563
spec 1077 51 1078
subst 1069 1070 1064 1075 1079
= 1038 389
= 1037 1
+ 0 541
spec 3 541 362
+ 0 179
+ 0 873
= 1086 2
refl 1085
law 1088
subst 1087 179 541 969 1089
+ 1 873
= 1037 1091
refl 189
law 1093
subst 1092 123 0 397 1094
subst 1082 1085 1083 1090 1095
subst 1082 1083 541 1084 1096
refl 190
law 1098
subst 1081 189 541 1097 1099
subst 1066 1067 1064 1080 1100
subst 1065 190 1064 1101 1099
+ 51 1057
+ 51 1061
= 1104 540
= 1061 1
= 1061 13
refl 1057
law 1108
subst 1107 986 176 999 1109
subst 1106 980 541 983 1110
refl 1103
law 1112
subst 1105 1057 541 1111 1113
+ 1 1061
= 1062 1115
= 1035 138
= 1034 416
= 1033 1
= 1033 685
refl 187
law 1121
subst 1120 154 0 746 1122
subst 1119 679 128 684 1123
subst 1119 128 0 393 1124
refl 188
law 1126
subst 1118 187 0 1125 1127
subst 1051 128 0 393 1128
refl 1056
law 1130
subst 1117 188 0 1129 1131
refl 1058
law 1133
subst 1116 1056 51 1132 1134
subst 1063 1103 1064 1114 1135
subst 1063 1064 190 1102 1136
mp 1059 1060 1137
intro 1138
mp 1042 1055 1139
mp 191 1140 362
intro 1141
dne 1142
intro 1143
mp 194 362 1144
s 195
+ 1146 1
= 1147 196
imp 1148 84
all 1149
imp 1150 84
= 1147 5
imp 1152 84
all 1153
imp 1154 84
= 195 1
imp 1156 84
imp 1155 1157
spec 120 195 362
spec 1158 196 1159
+ 1146 0
= 1161 196
spec 1149 0 362
= 1161 1
= 1 196
= 196 1
= 196 389
refl 196
law 1168
subst 1167 155 0 771 1169
subst 1166 129 51 388 1170
subst 1165 196 51 1171 1169
= 1161 416
= 1146 138
= 195 416
refl 195
law 1176
subst 1175 157 0 756 1177
subst 1156 128 0 393 1178
refl 1146
law 1180
subst 1174 195 0 1179 1181
refl 1161
law 1183
subst 1173 1146 51 1182 1184
subst 1164 160 51 415 1185
subst 1164 51 196 1172 1186
mp 1162 1163 1187
intro 1188
mp 1151 1160 1189
mp 197 1190 362
intro 1191
dne 1192
intro 1193
mp 199 362 1194
s 200
+ 1196 1
= 1197 201
imp 1198 84
all 1199
imp 1200 84
= 1197 5
imp 1202 84
all 1203
imp 1204 84
= 200 1
imp 1206 84
imp 1205 1207
spec 120 200 362
spec 1208 201 1209
+ 1196 51
= 1211 201
spec 1199 51 362
= 1211 1
= 1 201
= 201 389
= 164 1
+ 51 123
= 1218 540
refl 1218
law 1220
subst 1219 123 0 397 1221
= 164 401
refl 164
law 1224
subst 1223 163 51 824 1225
subst 1217 1218 160 1222 1226
subst 1217 160 51 415 1227
refl 201
law 1229
subst 1216 164 51 1228 1230
subst 1215 201 176 1231 1230
= 1211 389
= 1196 138
= 200 416
= 166 1
= 166 750
refl 166
law 1238
subst 1237 122 0 403 1239
subst 1236 743 128 749 1240
subst 1236 128 0 393 1241
refl 200
law 1243
subst 1235 166 0 1242 1244
subst 1206 128 0 393 1245
refl 1196
law 1247
subst 1234 200 0 1246 1248
refl 1211
law 1250
subst 1233 1196 51 1249 1251
subst 1214 176 201 1232 1252
mp 1212 1213 1253
intro 1254
mp 1201 1210 1255
mp 202 1256 362
intro 1257
dne 1258
intro 1259
mp 204 362 1260
= 129 1
= 1 160
refl 160
law 1264
subst 1263 160 51 415 1265
subst 1262 51 160 1266 388
intro 1267
mp 209 362 1268
+ 869 0
s 1270
+ 1271 1
+ 874 51
= 1272 1273
imp 1274 84
all 1275
imp 1276 84
+ 880 0
s 1278
+ 1279 1
= 1280 5
imp 1281 84
all 1282
imp 1283 84
= 1270 1
imp 1285 84
imp 1284 1286
spec 120 210 362
spec 1287 211 1288
s 210
+ 1290 1057
= 1291 211
spec 1275 1057 362
+ 1271 1061
= 1294 1
= 1 1273
= 1273 1
= 1273 389
refl 211
law 1299
subst 1298 180 541 974 1300
subst 1297 1067 1064 1080 1301
subst 1296 211 1064 1302 1300
= 1294 1115
= 1271 138
= 1270 416
refl 210
law 1307
subst 1306 182 0 1008 1308
subst 1285 128 0 393 1309
refl 1290
law 1311
subst 1305 210 0 1310 1312
refl 1291
law 1314
subst 1304 1290 51 1313 1315
subst 1295 1103 1064 1114 1316
subst 1295 1064 211 1303 1317
mp 1292 1293 1318
intro 1319
mp 1277 1289 1320
mp 212 1321 362
intro 1322
dne 1323
intro 1324
mp 214 362 1325
= 216 215
+ 1033 51
s 1328
+ 1329 1
+ 1037 0
= 1330 1331
imp 1332 84
all 1333
imp 1334 84
+ 1043 51
s 1336
+ 1337 1
= 1338 5
imp 1339 84
all 1340
imp 1341 84
= 1328 1
imp 1343 84
imp 1342 1344
spec 120 216 362
spec 1345 215 1346
s 216
+ 1348 1
= 1349 215
spec 1333 1 362
+ 1329 5
= 1352 1
= 1 1331
= 1331 1
= 1331 416
refl 215
law 1357
subst 1356 189 541 1097 1358
subst 1355 901 541 903 1359
subst 1354 215 541 1360 1358
= 1352 13
= 1329 1
= 1329 138
= 1328 389
refl 216
law 1366
subst 1365 187 0 1125 1367
subst 1343 129 51 388 1368
refl 1348
law 1370
subst 1364 216 51 1369 1371
subst 1363 986 176 999 1372
refl 1349
law 1374
subst 1362 1348 176 1373 1375
subst 1353 980 541 983 1376
subst 1353 541 215 1361 1377
mp 1350 1351 1378
intro 1379
mp 1335 1347 1380
subst 1354 215 216 362 1358
mp 1327 1381 1382
intro 1383
mp 217 1384 362
intro 1385
dne 1386
intro 1387
mp 219 362 1388
* 513 0
+ 1390 123
+ 1391 0
s 1392
+ 1393 1
+ 123 1390
+ 1395 51
= 1394 1396
imp 1397 84
all 1398
imp 1399 84
s 91
s 1401
* 1402 0
+ 1403 123
+ 1404 0
s 1405
+ 1406 1
= 1407 5
imp 1408 84
all 1409
imp 1410 84
= 1392 1
imp 1412 84
imp 1411 1413
spec 120 223 362
spec 1414 225 1415
s 223
+ 1417 0
= 1418 225
spec 1398 0 362
+ 1393 0
= 1421 1
= 1 1396
= 1396 1
= 1396 389
= 1395 1
+ 0 221
+ 0 1390
= 1428 2
= 1390 1
* 907 0
mul0 907
law 1432
* 1 0
= 1390 1434
= 513 1
+ 51 17
+ 1437 51
= 1438 1
+ 17 51
+ 51 1440
= 1441 540
= 25 42
spec 15 5 362
spec 1443 51 1444
refl 552
law 1446
subst 1442 551 547 1445 1447
+ 1437 1
+ 51 25
= 1449 1450
spec 562 5 563
spec 1451 51 1452
subst 1439 552 907 1448 1453
s 547
= 1 1438
+ 1437 0
s 1457
= 1458 138
add0 547
law 1460
refl 572
law 1462
subst 1459 571 547 1461 1463
addS 547 0
law 1465
subst 1439 572 1455 1464 1466
refl 548
law 1468
subst 1456 548 1455 1467 1469
= 513 138
= 112 1
= 1 1440
= 1440 1
+ 17 0
s 1475
= 1476 138
add0 5
law 1478
refl 591
law 1480
subst 1477 590 5 1479 1481
addS 5 0
law 1483
subst 1474 591 6 1482 1484
refl 551
law 1486
subst 1473 551 6 1485 1487
subst 1472 551 547 1445 1488
refl 220
law 1490
subst 1471 6 547 1489 1491
subst 1436 1455 548 1470 1492
subst 1436 548 907 1454 1493
refl 221
law 1495
subst 1435 220 907 1494 1496
subst 1430 1431 0 1433 1497
refl 1427
law 1499
subst 1429 221 0 1498 1500
+ 1 1390
= 1395 1502
refl 224
law 1504
subst 1503 123 0 397 1505
subst 1426 1427 128 1501 1506
subst 1426 128 0 393 1507
refl 225
law 1509
subst 1425 224 0 1508 1510
subst 1424 129 51 388 1511
subst 1423 225 51 1512 1510
= 1421 416
= 1393 138
= 1392 416
= 1391 1
= 1391 401
refl 222
law 1519
subst 1518 221 0 1498 1520
subst 1517 394 128 400 1521
subst 1517 128 0 393 1522
refl 223
law 1524
subst 1516 222 0 1523 1525
subst 1412 128 0 393 1526
refl 1417
law 1528
subst 1515 223 0 1527 1529
refl 1418
law 1531
subst 1514 1417 51 1530 1532
subst 1422 160 51 415 1533
subst 1422 51 225 1513 1534
mp 1419 1420 1535
intro 1536
mp 1400 1416 1537
mp 226 1538 362
intro 1539
dne 1540
intro 1541
mp 229 362 1542
= 234 232
+ 122 1390
+ 1545 51
s 1546
+ 1547 1
* 513 51
+ 1549 123
+ 1550 0
= 1548 1551
imp 1552 84
all 1553
imp 1554 84
+ 122 1403
+ 1556 51
s 1557
+ 1558 1
= 1559 5
imp 1560 84
all 1561
imp 1562 84
= 1546 1
imp 1564 84
imp 1563 1565
spec 120 234 362
spec 1566 232 1567
s 234
+ 1569 5
= 1570 232
spec 1553 5 362
+ 1547 17
= 1573 1
= 1 1551
= 1551 1
+ 907 0
add0 907
law 1578
= 1551 416
= 1550 1
+ 51 1437
+ 1582 123
+ 1582 1
= 1583 1584
refl 908
law 1586
subst 1585 123 0 397 1587
= 1550 401
= 1549 1
* 907 51
* 1582 51
= 1592 1
* 547 51
+ 163 1594
* 1437 51
+ 163 1596
= 1597 1
+ 51 1594
+ 51 1596
= 1600 540
= 1596 1
* 5 51
+ 163 1603
* 17 51
+ 163 1605
= 1606 1
+ 51 1603
+ 51 1605
= 1609 540
spec 53 5 362
refl 1608
law 1612
subst 1610 1603 5 1611 1613
+ 1 1605
= 1606 1615
refl 1604
law 1617
subst 1616 163 51 824 1618
subst 1607 1608 547 1614 1619
* 1437 1
+ 55 70
= 1621 1622
* 547 1
+ 55 59
= 1624 1625
all 1626
spec 80 51 362
spec 1627 5 1628
spec 1623 51 1629
subst 1602 1604 547 1620 1630
refl 1599
law 1632
subst 1601 1594 547 1631 1633
+ 1 1596
= 1597 1635
refl 1595
law 1637
subst 1636 163 51 824 1638
subst 1598 1599 907 1634 1639
* 1582 1
+ 55 1621
= 1641 1642
spec 1627 547 1628
spec 1643 51 1644
subst 1593 1595 907 1640 1645
= 1549 52
refl 230
law 1648
subst 1647 220 907 1494 1649
subst 1590 1591 907 1646 1650
refl 231
law 1652
subst 1589 230 907 1651 1653
subst 1581 908 1577 1588 1654
subst 1581 1577 907 1579 1655
refl 232
law 1657
subst 1580 231 907 1656 1658
subst 1576 1577 907 1579 1659
subst 1575 232 907 1660 1658
+ 176 5
spec 981 5 982
= 1573 42
= 1547 1
= 1547 138
= 1546 389
= 1545 1
= 1545 1502
refl 233
law 1670
subst 1669 122 0 403 1671
subst 1668 1427 128 1501 1672
subst 1668 128 0 393 1673
refl 234
law 1675
subst 1667 233 0 1674 1676
subst 1564 129 51 388 1677
refl 1569
law 1679
subst 1666 234 51 1678 1680
subst 1665 986 176 999 1681
refl 1570
law 1683
subst 1664 1569 176 1682 1684
subst 1574 1662 907 1663 1685
subst 1574 907 232 1661 1686
mp 1571 1572 1687
intro 1688
mp 1555 1568 1689
subst 1575 232 234 362 1658
mp 1544 1690 1691
intro 1692
mp 235 1693 362
intro 1694
dne 1695
intro 1696
mp 237 362 1697
+ 1390 122
+ 1699 0
s 1700
+ 1701 1
+ 123 1549
+ 1703 51
= 1702 1704
imp 1705 84
all 1706
imp 1707 84
+ 1403 122
+ 1709 0
s 1710
+ 1711 1
= 1712 5
imp 1713 84
all 1714
imp 1715 84
= 1700 1
imp 1717 84
imp 1716 1718
spec 120 239 362
spec 1719 241 1720
s 239
+ 1722 1061
= 1723 241
spec 1706 1061 362
+ 986 17
+ 1701 1726
= 1727 1
+ 51 907
= 1 1704
= 1704 1
+ 1582 51
= 1732 1
+ 51 1438
= 1734 540
refl 1071
law 1736
subst 1735 548 907 1454 1737
+ 51 1449
= 1584 1739
spec 562 547 563
spec 1740 51 1741
subst 1733 1071 1729 1738 1742
= 1704 389
= 1703 1
+ 0 907
spec 3 907 362
+ 0 230
+ 0 1549
= 1749 2
refl 1748
law 1751
subst 1750 230 907 1651 1752
+ 1 1549
= 1703 1754
refl 240
law 1756
subst 1755 123 0 397 1757
subst 1745 1748 1746 1753 1758
subst 1745 1746 907 1747 1759
refl 241
law 1761
subst 1744 240 907 1760 1762
subst 1731 1068 1729 1743 1763
subst 1730 241 1729 1764 1762
+ 51 1726
= 1766 540
= 1726 1
= 1726 42
refl 1061
law 1770
subst 1769 986 176 999 1771
subst 1768 1662 907 1663 1772
refl 1104
law 1774
subst 1767 1061 907 1773 1775
+ 1 1726
= 1727 1777
= 1701 138
= 1700 416
= 1699 1
= 1699 468
refl 238
law 1783
subst 1782 221 0 1498 1784
subst 1781 463 128 467 1785
subst 1781 128 0 393 1786
refl 239
law 1788
subst 1780 238 0 1787 1789
subst 1717 128 0 393 1790
refl 1722
law 1792
subst 1779 239 0 1791 1793
refl 1723
law 1795
subst 1778 1722 51 1794 1796
subst 1728 1104 1729 1776 1797
subst 1728 1729 241 1765 1798
mp 1724 1725 1799
intro 1800
mp 1708 1721 1801
mp 242 1802 362
intro 1803
dne 1804
intro 1805
mp 245 362 1806
= 250 248
+ 503 1390
+ 1809 51
s 1810
+ 1811 1
* 513 220
+ 1813 123
+ 1814 0
= 1812 1815
imp 1816 84
all 1817
imp 1818 84
+ 514 1403
+ 1820 51
s 1821
+ 1822 1
= 1823 5
imp 1824 84
all 1825
imp 1826 84
= 1810 1
imp 1828 84
imp 1827 1829
spec 120 250 362
spec 1830 248 1831
s 250
* 986 5
+ 986 1834
+ 1835 59
* 986 1
+ 1836 1837
+ 1833 1838
= 1839 248
spec 1817 1838 362
* 986 17
+ 986 1842
+ 1843 69
+ 1844 1834
+ 1811 1845
= 1846 1
+ 5 5
+ 64 1848
+ 1 1849
+ 1 1850
+ 51 1851
+ 51 1852
+ 51 1853
+ 51 1854
= 1 1815
= 1815 1
+ 1855 0
add0 1855
law 1859
= 1815 416
= 1814 1
+ 1855 123
* 5 17
+ 17 17
+ 1864 1865
+ 5 1866
+ 5 1867
+ 51 1868
+ 51 1869
+ 51 1870
+ 51 1871
+ 1872 123
+ 1872 1
= 1873 1874
refl 1863
law 1876
subst 1875 123 0 397 1877
= 1814 401
= 1813 1
* 907 541
* 1582 907
= 1882 1
+ 51 1850
+ 51 1884
+ 541 1885
+ 51 1867
+ 51 1887
+ 907 1888
= 1889 1
+ 540 1885
+ 51 1891
+ 547 1888
+ 51 1893
= 1894 540
= 1893 1
+ 1 1885
+ 51 1897
+ 5 1888
+ 51 1899
= 1900 540
= 1899 1
+ 1 1884
+ 51 1903
+ 5 1887
+ 51 1905
= 1906 540
+ 5 540
= 1908 560
spec 34 1 362
spec 33 51 1910
spec 1909 1850 1911
refl 1904
law 1913
subst 1907 1903 1852 1912 1914
spec 1909 1884 1911
subst 1902 1904 1853 1915 1916
refl 1898
law 1918
subst 1901 1897 1853 1917 1919
spec 561 1885 564
subst 1896 1898 1854 1920 1921
refl 1892
law 1923
subst 1895 1891 1854 1922 1924
spec 1077 1885 1078
subst 1890 1892 1855 1925 1926
* 547 541
+ 916 1928
* 1437 907
+ 917 1930
= 1931 1
+ 541 1928
+ 907 1930
= 1934 909
= 1930 1
+ 541 1849
+ 907 1866
= 1938 1
+ 540 1849
+ 51 1940
+ 547 1866
+ 51 1942
= 1943 540
spec 561 1849 564
refl 1941
law 1946
subst 1944 1940 1884 1945 1947
spec 1077 1849 1078
subst 1939 1941 1885 1948 1949
* 5 541
+ 916 1951
* 17 907
+ 917 1953
= 1954 1
+ 541 1951
+ 907 1953
= 1957 909
= 1953 1
+ 64 5
+ 5 1960
+ 1864 1
+ 17 1962
+ 1864 25
= 1963 1964
+ 91 8
+ 5 92
= 1966 1967
all 1968
spec 34 5 362
spec 1969 64 1970
spec 1965 5 1971
* 5 540
+ 1603 1973
* 17 547
+ 1605 1975
= 1976 1
+ 5 1973
+ 17 1975
= 1979 25
= 1975 1
+ 5 64
spec 1443 64 1444
+ 1603 59
+ 1605 69
= 1985 1
+ 5 59
+ 17 69
= 1988 25
* 1 17
= 70 1990
spec 66 5 362
spec 1991 1 1992
refl 1987
law 1994
subst 1989 59 64 1993 1995
+ 1 69
= 1985 1997
refl 1984
law 1999
subst 1998 1603 5 1611 2000
subst 1986 1987 1982 1996 2001
* 17 540
+ 1605 70
= 2003 2004
* 91 8
* 91 5
* 91 1
+ 2007 2008
= 2006 2009
all 2010
spec 74 5 362
spec 2011 51 2012
spec 2005 1 2013
subst 1981 1984 1982 2002 2014
subst 1981 1982 1960 1983 2015
refl 1978
law 2017
subst 1980 1973 1960 2016 2018
+ 1 1975
= 1976 2020
refl 1974
law 2022
subst 2021 1603 5 1611 2023
subst 1977 1978 1961 2019 2024
spec 2005 540 2013
subst 1959 1974 1961 2025 2026
subst 1959 1961 1849 1972 2027
refl 1956
law 2029
subst 1958 1951 1849 2028 2030
+ 1 1953
= 1954 2032
refl 1952
law 2034
subst 2033 916 541 964 2035
subst 1955 1956 1937 2031 2036
spec 1623 541 1629
subst 1936 1952 1937 2037 2038
subst 1936 1937 1885 1950 2039
refl 1933
law 2041
subst 1935 1928 1885 2040 2042
+ 1 1930
= 1931 2044
refl 1929
law 2046
subst 2045 916 541 964 2047
subst 1932 1933 1886 2043 2048
spec 1643 541 1644
subst 1883 1929 1886 2049 2050
subst 1883 1886 1855 1927 2051
* 907 139
* 1582 220
= 2054 1641
refl 2053
law 2056
subst 2055 139 541 609 2057
* 1 220
= 1813 2059
refl 246
law 2061
subst 2060 220 907 1494 2062
subst 1880 2053 1881 2058 2063
subst 1880 1881 1855 2052 2064
refl 247
law 2066
subst 1879 246 1855 2065 2067
subst 1862 1863 1858 1878 2068
subst 1862 1858 1855 1860 2069
refl 248
law 2071
subst 1861 247 1855 2070 2072
subst 1857 1858 1855 1860 2073
subst 1856 248 1855 2074 2072
+ 176 1853
spec 981 1853 982
+ 176 1838
+ 176 1845
= 2079 980
= 1845 1
+ 51 1849
+ 51 2082
+ 1 1
+ 2083 2084
+ 51 1866
+ 51 2086
+ 2087 1848
= 2088 1
+ 2082 2084
+ 51 2090
+ 2086 1848
+ 51 2092
= 2093 540
= 2092 1
+ 1849 2084
+ 51 2096
+ 1866 1848
+ 51 2098
= 2099 540
= 2098 1
+ 1 1848
+ 1 2102
+ 64 2103
+ 5 1865
+ 5 2105
+ 1864 2106
= 2107 1
+ 64 2102
+ 1 2109
+ 1864 2105
+ 5 2111
= 2112 8
+ 1864 8
+ 5 1962
= 2114 2115
* 17 91
+ 2117 8
+ 2117 1
+ 5 2119
= 2118 2120
all 2121
spec 34 64 362
spec 2122 1 2123
spec 2116 1848 2124
refl 2110
law 2126
subst 2113 2109 1850 2125 2127
spec 2116 2102 2124
subst 2108 2110 1851 2128 2129
+ 1848 2084
+ 64 2131
+ 1865 1848
+ 1864 2133
= 2134 1962
= 2133 1
+ 1 13
+ 5 2137
+ 5 17
+ 5 2139
+ 17 2140
= 2141 1
+ 5 13
+ 1 2143
+ 17 2139
+ 5 2145
= 2146 8
spec 1969 1 1970
spec 32 5 2148
refl 2144
law 2150
subst 2147 2143 2102 2149 2151
spec 32 13 2148
subst 2142 2144 2103 2152 2153
+ 5 2084
+ 5 2155
+ 17 1848
+ 17 2157
= 2158 25
= 2157 1
+ 1 8
+ 5 18
= 2162 8
spec 1443 1 1444
refl 2161
law 2165
subst 2163 8 13 2164 2166
spec 32 1 2148
subst 2160 2161 2137 2167 2168
refl 2156
law 2170
subst 2159 2155 2137 2169 2171
+ 1865 1
+ 17 25
= 2173 2174
+ 91 5
+ 2176 1
= 2177 1966
all 2178
spec 23 5 362
spec 2179 5 2180
spec 2175 2084 2181
subst 2136 2156 2138 2172 2182
subst 2136 2138 2103 2154 2183
refl 2132
law 2185
subst 2135 2131 2103 2184 2186
+ 1866 1
+ 1864 2173
= 2188 2189
+ 2117 5
+ 2191 1
= 2192 2118
all 2193
spec 23 64 362
spec 2194 1848 2195
spec 2190 2084 2196
subst 2101 2132 2104 2187 2197
subst 2101 2104 1851 2130 2198
refl 2097
law 2200
subst 2100 2096 1851 2199 2201
+ 2086 1
+ 51 2188
= 2203 2204
spec 562 1849 563
spec 2205 2084 2206
subst 2095 2097 1852 2202 2207
refl 2091
law 2209
subst 2094 2090 1852 2208 2210
+ 2087 1
+ 51 2203
= 2212 2213
spec 562 2082 563
spec 2214 2084 2215
subst 2089 2091 1853 2211 2216
+ 2083 1837
+ 2087 1834
= 2219 2212
= 1834 1
* 176 1
* 176 5
= 2223 1
+ 55 55
+ 929 929
= 2226 1
+ 1 55
+ 5 929
= 2229 8
refl 2228
law 2231
subst 2230 55 1 935 2232
= 2226 939
refl 2225
law 2235
subst 2234 55 1 935 2236
subst 2227 2228 2084 2233 2237
= 2222 2225
spec 1627 51 1628
spec 2239 1 2240
subst 2224 2225 2084 2238 2241
= 1834 64
refl 1837
law 2244
subst 2243 986 176 999 2245
subst 2221 2222 2084 2242 2246
refl 2218
law 2248
subst 2220 1837 2084 2247 2249
+ 1 1834
= 1845 2251
= 1844 1
+ 51 1848
+ 51 2254
+ 2255 64
+ 51 1865
+ 51 2257
+ 2258 1864
= 2259 1
+ 2254 64
+ 51 2261
+ 2257 1864
+ 51 2263
= 2264 540
= 2263 1
+ 1848 64
+ 51 2267
+ 1865 1864
+ 51 2269
= 2270 540
= 2269 1
+ 5 1982
+ 17 1864
+ 17 2274
= 2275 25
refl 2273
law 2277
subst 2276 1982 1960 1983 2278
spec 2175 64 2181
subst 2272 2273 1961 2279 2280
subst 2272 1961 1849 1972 2281
refl 2268
law 2283
subst 2271 2267 1849 2282 2284
+ 2257 1
+ 51 2173
= 2286 2287
spec 562 1848 563
spec 2288 64 2289
subst 2266 2268 2082 2285 2290
refl 2262
law 2292
subst 2265 2261 2082 2291 2293
+ 2258 1
+ 51 2286
= 2295 2296
spec 562 2254 563
spec 2297 64 2298
subst 2260 2262 2083 2294 2299
+ 2255 59
+ 2258 69
= 2302 2295
refl 2301
law 2304
subst 2303 59 64 1993 2305
= 1844 1997
= 1843 1
+ 176 1848
spec 981 1848 982
+ 176 1834
+ 176 1842
= 2312 980
= 1842 1
* 176 17
= 2315 1
* 51 17
+ 2317 2317
= 2318 1
+ 17 2317
= 2320 25
spec 56 5 362
refl 2229
law 2323
subst 2321 929 5 2322 2324
+ 1 2317
= 2318 2326
refl 2226
law 2328
subst 2327 929 5 2322 2329
subst 2319 2229 1848 2325 2330
spec 2239 5 2240
subst 2316 2226 1848 2331 2332
= 1842 1990
refl 1834
law 2335
subst 2334 986 176 999 2336
subst 2314 2223 1848 2333 2337
refl 2311
law 2339
subst 2313 1834 1848 2338 2340
+ 1 1842
= 1843 2342
refl 1835
law 2344
subst 2343 986 176 999 2345
subst 2308 2311 2309 2341 2346
subst 2308 2309 2255 2310 2347
refl 1836
law 2349
subst 2307 1835 2255 2348 2350
subst 2253 2301 2256 2306 2351
subst 2253 2256 2083 2300 2352
refl 1838
law 2354
subst 2252 1836 2083 2353 2355
subst 2081 2218 2085 2250 2356
subst 2081 2085 1853 2217 2357
refl 2078
law 2359
subst 2080 1838 1853 2358 2360
+ 1 1845
= 1846 2362
= 1811 1
= 1811 138
= 1810 389
= 1809 1
= 1809 1502
refl 249
law 2369
subst 2368 140 0 613 2370
subst 2367 1427 128 1501 2371
subst 2367 128 0 393 2372
refl 250
law 2374
subst 2366 249 0 2373 2375
subst 1828 129 51 388 2376
refl 1833
law 2378
subst 2365 250 51 2377 2379
subst 2364 986 176 999 2380
refl 1839
law 2382
subst 2363 1833 176 2381 2383
subst 1847 2078 2076 2361 2384
subst 1847 2076 1855 2077 2385
subst 1847 1855 248 2075 2386
mp 1840 1841 2387
intro 2388
mp 1819 1832 2389
subst 1856 248 250 362 2072
mp 1808 2390 2391
intro 2392
mp 251 2393 362
intro 2394
dne 2395
intro 2396
mp 253 362 2397
+ 1390 503
+ 2399 0
s 2400
+ 2401 1
+ 123 1813
+ 2403 51
= 2402 2404
imp 2405 84
all 2406
imp 2407 84
+ 1403 514
+ 2409 0
s 2410
+ 2411 1
= 2412 5
imp 2413 84
all 2414
imp 2415 84
= 2400 1
imp 2417 84
imp 2416 2418
spec 120 255 362
spec 2419 257 2420
s 255
s 986
s 2423
+ 2424 1834
+ 2425 59
+ 2426 1837
+ 2422 2427
= 2428 257
spec 2406 2427 362
+ 2424 1842
+ 2431 69
+ 2432 1834
+ 2401 2433
= 2434 1
+ 51 1855
= 1 2404
= 2404 1
+ 1855 51
+ 1872 51
= 2440 1
+ 1854 51
+ 51 2442
+ 1871 51
+ 51 2444
= 2445 540
= 2444 1
+ 1853 51
+ 51 2448
+ 1870 51
+ 51 2450
= 2451 540
= 2450 1
+ 1852 51
+ 51 2454
+ 1869 51
+ 51 2456
= 2457 540
= 2456 1
+ 1851 51
+ 51 2460
+ 1868 51
+ 51 2462
= 2463 540
= 2462 1
+ 1850 51
+ 1 2466
+ 1867 51
+ 5 2468
= 2469 8
= 2468 1
+ 1 2082
spec 1909 1849 1911
+ 1849 51
+ 1 2474
+ 1866 51
+ 5 2476
= 2477 8
= 2476 1
+ 64 2254
+ 1864 540
+ 51 1962
= 2481 2482
spec 2122 51 2123
spec 2483 1848 2484
+ 1848 51
+ 64 2486
+ 1865 51
+ 1864 2488
= 2489 1962
= 2488 1
+ 5 547
+ 17 540
= 2493 1450
spec 1969 51 1970
spec 2494 5 2495
+ 5 551
+ 17 1440
= 2498 25
refl 2497
law 2500
subst 2499 551 547 1445 2501
spec 2175 51 2181
subst 2491 2497 2492 2502 2503
subst 2491 2492 2254 2496 2504
refl 2487
law 2506
subst 2490 2486 2254 2505 2507
spec 2190 51 2196
subst 2479 2487 2480 2508 2509
subst 2479 2480 2082 2485 2510
refl 2475
law 2512
subst 2478 2474 2082 2511 2513
+ 1867 1
+ 5 2188
= 2515 2516
spec 23 1 362
spec 22 1849 2518
spec 2517 51 2519
subst 2471 2475 2472 2514 2520
subst 2471 2472 1884 2473 2521
refl 2467
law 2523
subst 2470 2466 1884 2522 2524
+ 1868 1
+ 5 2515
= 2526 2527
spec 22 1850 2518
spec 2528 51 2529
subst 2465 2467 1903 2525 2530
subst 2465 1903 1852 1912 2531
refl 2461
law 2533
subst 2464 2460 1852 2532 2534
+ 1869 1
+ 51 2526
= 2536 2537
spec 562 1851 563
spec 2538 51 2539
subst 2459 2461 1853 2535 2540
refl 2455
law 2542
subst 2458 2454 1853 2541 2543
+ 1870 1
+ 51 2536
= 2545 2546
spec 562 1852 563
spec 2547 51 2548
subst 2453 2455 1854 2544 2549
refl 2449
law 2551
subst 2452 2448 1854 2550 2552
+ 1871 1
+ 51 2545
= 2554 2555
spec 562 1853 563
spec 2556 51 2557
subst 2447 2449 1855 2553 2558
refl 2443
law 2560
subst 2446 2442 1855 2559 2561
+ 51 2554
= 1874 2563
spec 562 1854 563
spec 2564 51 2565
subst 2441 2443 2436 2562 2566
= 2404 389
= 2403 1
+ 0 1855
spec 3 1855 362
+ 0 246
+ 0 1813
= 2573 2
refl 2572
law 2575
subst 2574 246 1855 2065 2576
+ 1 1813
= 2403 2578
refl 256
law 2580
subst 2579 123 0 397 2581
subst 2569 2572 2570 2577 2582
subst 2569 2570 1855 2571 2583
refl 257
law 2585
subst 2568 256 1855 2584 2586
subst 2438 2439 2436 2567 2587
subst 2437 257 2436 2588 2586
+ 51 2427
+ 51 2433
= 2591 540
= 2433 1
+ 51 2083
+ 51 2594
+ 2595 2084
+ 51 2087
+ 51 2597
+ 2598 1848
= 2599 1
+ 2594 2084
+ 51 2601
+ 2597 1848
+ 51 2603
= 2604 540
= 2603 1
+ 51 2085
+ 51 2088
= 2608 540
refl 2607
law 2610
subst 2609 2085 1853 2217 2611
+ 2597 1
+ 51 2212
= 2613 2614
spec 562 2083 563
spec 2615 2084 2616
subst 2606 2607 1854 2612 2617
refl 2602
law 2619
subst 2605 2601 1854 2618 2620
+ 2598 1
+ 51 2613
= 2622 2623
spec 562 2594 563
spec 2624 2084 2625
subst 2600 2602 1855 2621 2626
+ 2595 1837
+ 2598 1834
= 2629 2622
refl 2628
law 2631
subst 2630 1837 2084 2247 2632
= 2433 2251
= 2432 1
+ 51 2255
+ 51 2636
+ 2637 64
+ 51 2258
+ 51 2639
+ 2640 1864
= 2641 1
+ 2636 64
+ 51 2643
+ 2639 1864
+ 51 2645
= 2646 540
= 2645 1
+ 51 2256
+ 51 2259
= 2650 540
refl 2649
law 2652
subst 2651 2256 2083 2300 2653
+ 2639 1
+ 51 2295
= 2655 2656
spec 562 2255 563
spec 2657 64 2658
subst 2648 2649 2594 2654 2659
refl 2644
law 2661
subst 2647 2643 2594 2660 2662
+ 2640 1
+ 51 2655
= 2664 2665
spec 562 2636 563
spec 2666 64 2667
subst 2642 2644 2595 2663 2668
+ 2637 59
+ 2640 69
= 2671 2664
refl 2670
law 2673
subst 2672 59 64 1993 2674
= 2432 1997
= 2431 1
+ 51 176
+ 51 2678
+ 2679 1848
+ 2679 1865
= 2681 1
+ 2678 1848
+ 51 2683
+ 2678 1865
+ 51 2685
= 2686 540
= 2685 1
+ 51 2309
+ 176 1865
+ 51 2690
= 2691 540
refl 2689
law 2693
subst 2692 2309 2255 2310 2694
+ 2678 1
+ 51 980
= 2696 2697
spec 562 176 563
spec 2698 1848 2699
subst 2688 2689 2636 2695 2700
refl 2684
law 2702
subst 2687 2683 2636 2701 2703
+ 2679 1
+ 51 2696
= 2705 2706
spec 562 2678 563
spec 2707 1848 2708
subst 2682 2684 2637 2704 2709
+ 2679 1834
+ 2679 1842
= 2712 2705
refl 2711
law 2714
subst 2713 1834 1848 2338 2715
= 2431 2342
= 2424 1
+ 2678 51
= 2719 1
+ 176 51
+ 51 2721
= 2722 540
spec 981 51 982
refl 2722
law 2725
subst 2723 2721 2678 2724 2726
spec 2698 51 2699
subst 2720 2722 2679 2727 2728
s 2678
= 1 2719
+ 2678 0
s 2732
= 2733 138
add0 2678
law 2735
refl 2733
law 2737
subst 2734 2732 2678 2736 2738
addS 2678 0
law 2740
subst 2720 2733 2730 2739 2741
refl 2719
law 2743
subst 2731 2719 2730 2742 2744
= 2424 138
= 2423 1
s 176
= 1 2721
= 2721 1
+ 176 0
s 2751
= 2752 138
add0 176
law 2754
refl 2752
law 2756
subst 2753 2751 176 2755 2757
addS 176 0
law 2759
subst 2750 2752 2748 2758 2760
refl 2721
law 2762
subst 2749 2721 2748 2761 2763
= 2423 138
refl 2423
law 2766
subst 2765 986 176 999 2767
subst 2747 2748 2721 2764 2768
subst 2747 2721 2678 2724 2769
refl 2424
law 2771
subst 2746 2423 2678 2770 2772
subst 2718 2730 2719 2745 2773
subst 2718 2719 2679 2729 2774
refl 2425
law 2776
subst 2717 2424 2679 2775 2777
subst 2677 2711 2680 2716 2778
subst 2677 2680 2637 2710 2779
refl 2426
law 2781
subst 2676 2425 2637 2780 2782
subst 2635 2670 2638 2675 2783
subst 2635 2638 2595 2669 2784
refl 2427
law 2786
subst 2634 2426 2595 2785 2787
subst 2593 2628 2596 2633 2788
subst 2593 2596 1855 2627 2789
refl 2590
law 2791
subst 2592 2427 1855 2790 2792
+ 1 2433
= 2434 2794
= 2401 138
= 2400 416
= 2399 1
= 2399 685
refl 254
law 2800
subst 2799 221 0 1498 2801
subst 2798 679 128 684 2802
subst 2798 128 0 393 2803
refl 255
law 2805
subst 2797 254 0 2804 2806
subst 2417 128 0 393 2807
refl 2422
law 2809
subst 2796 255 0 2808 2810
refl 2428
law 2812
subst 2795 2422 51 2811 2813
subst 2435 2590 2436 2793 2814
subst 2435 2436 257 2589 2815
mp 2429 2430 2816
intro 2817
mp 2408 2421 2818
mp 258 2819 362
intro 2820
dne 2821
intro 2822
mp 261 362 2823
+ 1395 0
s 2825
+ 2826 1
+ 1391 51
= 2827 2828
imp 2829 84
all 2830
imp 2831 84
+ 123 1403
+ 2833 0
s 2834
+ 2835 1
= 2836 5
imp 2837 84
all 2838
imp 2839 84
= 2825 1
imp 2841 84
imp 2840 2842
spec 120 262 362
spec 2843 263 2844
s 262
+ 2846 0
= 2847 263
spec 2830 0 362
+ 2826 0
= 2850 1
= 1 2828
= 2828 1
= 2828 389
refl 263
law 2855
subst 2854 222 0 1523 2856
subst 2853 129 51 388 2857
subst 2852 263 51 2858 2856
= 2850 416
= 2826 138
= 2825 416
refl 262
law 2863
subst 2862 224 0 1508 2864
subst 2841 128 0 393 2865
refl 2846
law 2867
subst 2861 262 0 2866 2868
refl 2847
law 2870
subst 2860 2846 51 2869 2871
subst 2851 160 51 415 2872
subst 2851 51 263 2859 2873
mp 2848 2849 2874
intro 2875
mp 2832 2845 2876
mp 264 2877 362
intro 2878
dne 2879
intro 2880
mp 266 362 2881
+ 1545 0
s 2883
+ 2884 1
+ 1550 51
= 2885 2886
imp 2887 84
all 2888
imp 2889 84
+ 1556 0
s 2891
+ 2892 1
= 2893 5
imp 2894 84
all 2895
imp 2896 84
= 2883 1
imp 2898 84
imp 2897 2899
spec 120 267 362
spec 2900 268 2901
s 267
+ 2903 1061
= 2904 268
spec 2888 1061 362
+ 2884 1726
= 2907 1
= 1 2886
= 2886 1
= 2886 389
refl 268
law 2912
subst 2911 231 907 1656 2913
subst 2910 1068 1729 1743 2914
subst 2909 268 1729 2915 2913
= 2907 1777
= 2884 138
= 2883 416
refl 267
law 2920
subst 2919 233 0 1674 2921
subst 2898 128 0 393 2922
refl 2903
law 2924
subst 2918 267 0 2923 2925
refl 2904
law 2927
subst 2917 2903 51 2926 2928
subst 2908 1104 1729 1776 2929
subst 2908 1729 268 2916 2930
mp 2905 2906 2931
intro 2932
mp 2890 2902 2933
mp 269 2934 362
intro 2935
dne 2936
intro 2937
mp 271 362 2938
= 273 272
+ 1699 51
s 2941
+ 2942 1
+ 1703 0
= 2943 2944
imp 2945 84
all 2946
imp 2947 84
+ 1709 51
s 2949
+ 2950 1
= 2951 5
imp 2952 84
all 2953
imp 2954 84
= 2941 1
imp 2956 84
imp 2955 2957
spec 120 273 362
spec 2958 272 2959
s 273
+ 2961 5
= 2962 272
spec 2946 5 362
+ 2942 17
= 2965 1
= 1 2944
= 2944 1
= 2944 416
refl 272
law 2970
subst 2969 240 907 1760 2971
subst 2968 1577 907 1579 2972
subst 2967 272 907 2973 2971
= 2965 42
= 2942 1
= 2942 138
= 2941 389
refl 273
law 2979
subst 2978 238 0 1787 2980
subst 2956 129 51 388 2981
refl 2961
law 2983
subst 2977 273 51 2982 2984
subst 2976 986 176 999 2985
refl 2962
law 2987
subst 2975 2961 176 2986 2988
subst 2966 1662 907 1663 2989
subst 2966 907 272 2974 2990
mp 2963 2964 2991
intro 2992
mp 2948 2960 2993
subst 2967 272 273 362 2971
mp 2940 2994 2995
intro 2996
mp 274 2997 362
intro 2998
dne 2999
intro 3000
mp 276 362 3001
+ 1809 0
s 3003
+ 3004 1
+ 1814 51
= 3005 3006
imp 3007 84
all 3008
imp 3009 84
+ 1820 0
s 3011
+ 3012 1
= 3013 5
imp 3014 84
all 3015
imp 3016 84
= 3003 1
imp 3018 84
imp 3017 3019
spec 120 277 362
spec 3020 278 3021
s 277
+ 3023 2427
= 3024 278
spec 3008 2427 362
+ 3004 2433
= 3027 1
= 1 3006
= 3006 1
= 3006 389
refl 278
law 3032
subst 3031 247 1855 2070 3033
subst 3030 2439 2436 2567 3034
subst 3029 278 2436 3035 3033
= 3027 2794
= 3004 138
= 3003 416
refl 277
law 3040
subst 3039 249 0 2373 3041
subst 3018 128 0 393 3042
refl 3023
law 3044
subst 3038 277 0 3043 3045
refl 3024
law 3047
subst 3037 3023 51 3046 3048
subst 3028 2590 2436 2793 3049
subst 3028 2436 278 3036 3050
mp 3025 3026 3051
intro 3052
mp 3010 3022 3053
mp 279 3054 362
intro 3055
dne 3056
intro 3057
mp 281 362 3058
= 283 282
+ 2399 51
s 3061
+ 3062 1
+ 2403 0
= 3063 3064
imp 3065 84
all 3066
imp 3067 84
+ 2409 51
s 3069
+ 3070 1
= 3071 5
imp 3072 84
all 3073
imp 3074 84
= 3061 1
imp 3076 84
imp 3075 3077
spec 120 283 362
spec 3078 282 3079
s 283
+ 3081 1838
= 3082 282
spec 3066 1838 362
+ 3062 1845
= 3085 1
= 1 3064
= 3064 1
= 3064 416
refl 282
law 3090
subst 3089 256 1855 2584 3091
subst 3088 1858 1855 1860 3092
subst 3087 282 1855 3093 3091
= 3085 2362
= 3062 1
= 3062 138
= 3061 389
refl 283
law 3099
subst 3098 254 0 2804 3100
subst 3076 129 51 388 3101
refl 3081
law 3103
subst 3097 283 51 3102 3104
subst 3096 986 176 999 3105
refl 3082
law 3107
subst 3095 3081 176 3106 3108
subst 3086 2078 2076 2361 3109
subst 3086 2076 1855 2077 3110
subst 3086 1855 282 3094 3111
mp 3083 3084 3112
intro 3113
mp 3068 3080 3114
subst 3087 282 283 362 3091
mp 3060 3115 3116
intro 3117
mp 284 3118 362
intro 3119
dne 3120
intro 3121
mp 286 3059 3122
intro 3123
mp 289 3002 3124
intro 3125
mp 292 2939 3126
intro 3127
mp 295 2882 3128
intro 3129
mp 298 2824 3130
intro 3131
mp 301 2398 3132
intro 3133
mp 304 1807 3134
intro 3135
mp 307 1698 3136
intro 3137
mp 310 1543 3138
intro 3139
mp 313 1389 3140
intro 3141
mp 316 1326 3142
intro 3143
mp 319 1269 3144
intro 3145
mp 322 1261 3146
intro 3147
mp 325 1195 3148
intro 3149
mp 328 1145 3150
intro 3151
mp 331 1032 3152
intro 3153
mp 334 867 3154
intro 3155
mp 337 799 3156
intro 3157
mp 340 791 3158
intro 3159
mp 343 719 3160
intro 3161
mp 346 646 3162
intro 3163
mp 349 502 3164
intro 3165
mp 352 439 3166
intro 3167
mp 355 366 3168
intro 3169
gen 3170
gen 3171
intro 3172
= 113 17
imp 3174 84
all 3175
imp 3176 84
spec 110 5 362
= 8 17
imp 3179 84
all 3180
imp 3181 84
+ 1401 1
= 3183 17
imp 3184 84
all 3185
imp 3186 84
= 3183 5
imp 3188 84
all 3189
imp 3190 84
imp 87 3191
imp 3187 3192
v n4
s 3194
+ 3195 1
= 3196 17
imp 3197 84
all 3198
imp 3199 84
= 3196 5
imp 3201 84
all 3202
imp 3203 84
imp 87 3204
imp 3200 3205
all 3206
spec 104 6 362
spec 3207 1 3208
spec 3193 5 3209
mp 117 3210 362
= 1 5
spec 89 1 362
spec 88 5 3213
= 1 17
refl 5
law 3216
subst 3215 5 1 362 3217
mp 3212 3214 3218
mp 3182 3211 3219
mp 3177 3178 3220
intro 3221
intro 3222
gen 3223
gen 3224
mp 121 3173 3225
intro 3226
= 138 0
nz 1
law 3229
+ 5 138
= 3231 590
+ 1 6
= 3233 416
= 6 0
imp 3234 3235
+ 1 112
= 3237 13
= 112 5
imp 3238 3239
all 3240
spec 46 138 362
spec 3241 0 3242
spec 3236 5 3243
+ 17 6
= 3245 1
+ 112 5
= 3247 1
= 1 1475
refl 590
law 3250
subst 3249 590 5 1479 3251
subst 3248 5 590 3252 362
+ 51 13
= 1 3247
+ 1437 5
= 3256 1
+ 51 18
= 3258 540
refl 560
law 3260
subst 3259 8 13 2164 3261
spec 1451 1 1452
subst 3257 560 3254 3262 3263
= 3247 13
refl 7
law 3266
subst 3265 6 547 1489 3267
subst 3248 559 3254 3264 3268
subst 3255 7 3254 3269 3267
+ 17 547
= 3271 1
spec 2494 1 2495
subst 3272 560 3254 3262 3273
= 3245 25
refl 3231
law 3276
subst 3275 138 540 604 3277
subst 3246 1908 3254 3274 3278
subst 3246 3254 7 3270 3279
subst 3246 7 590 3253 3280
mp 3232 3244 3281
mp 3228 3230 3282
mp 84 362 3283
intro 3284
gen 3285
mp 108 362 3286
intro 3287
dne 3288
intro 3289
gen 3290
mp 111 3227 3291
intro 3292
+ 3194 1
= 3294 17
imp 3295 84
all 3296
imp 3297 84
v n5
+ 3299 1
= 3300 91
imp 3301 84
all 3302
imp 3303 84
+ 3194 8
= 3305 17
spec 3302 8 362
+ 3299 18
= 3308 1
= 1 91
+ 3194 5
= 1 3311
refl 92
law 3313
subst 3312 92 17 362 3314
refl 17
law 3316
subst 3310 17 92 3315 3317
= 3308 13
= 1 3194
+ 3299 17
= 1 3321
refl 3311
law 3323
subst 3322 3311 91 362 3324
refl 91
law 3326
subst 3320 91 3311 3325 3327
+ 5 3194
+ 1 3329
+ 3311 1
+ 3321 5
= 1 3332
= 3332 1
+ 3329 1
+ 17 3299
+ 3336 5
= 3337 1
+ 1 3194
+ 5 3339
spec 32 3194 2148
+ 5 3294
+ 3299 5
+ 17 3343
= 3344 25
+ 1 3299
= 3300 3346
spec 15 3194 362
spec 3347 1 3348
refl 3342
law 3350
subst 3345 3294 3339 3349 3351
+ 3336 1
+ 17 3300
= 3353 3354
spec 2179 3194 2180
spec 3355 1 3356
subst 3338 3342 3340 3352 3357
subst 3338 3340 3330 3341 3358
= 3332 13
spec 3347 5 3348
refl 3331
law 3362
subst 3360 3311 3329 3361 3363
subst 3334 3335 3330 3359 3364
subst 3333 3331 3330 3365 3363
+ 3194 13
+ 3299 2139
= 3368 1
+ 1 3311
+ 5 3321
= 3371 8
refl 3370
law 3373
subst 3372 3311 3329 3361 3374
+ 3299 8
+ 5 3300
= 3376 3377
v n6
+ 3379 8
+ 3379 1
+ 5 3381
= 3380 3382
all 3383
spec 34 3194 362
spec 3384 1 3385
spec 3378 5 3386
subst 3369 3370 3330 3375 3387
= 3308 3300
refl 3305
law 3390
subst 3389 8 13 2164 3391
subst 3309 3367 3330 3388 3392
subst 3309 3330 3331 3366 3393
subst 3319 3311 91 3328 3394
subst 3309 92 17 3318 3395
mp 3306 3307 3396
intro 3397
mp 3304 362 3398
intro 3399
gen 3400
mp 95 362 3401
intro 3402
dne 3403
mp 3298 362 3404
intro 3405
gen 3406
mp 95 362 3407
intro 3408
dne 3409
intro 3410
intro 3411
gen 3412
gen 3413
gen 3414
mp 105 3293 3415
intro 3416
= 590 1
spec 85 0 362
= 1475 1
subst 3420 5 1 362 1479
mp 3418 3419 3421
intro 3422
intro 3423
gen 3424
gen 3425
mp 90 3417 3426
intro 3427
+ 91 17
* 3429 5
= 3430 1
* 1 18
* 5 3429
= 3433 1
+ 1990 64
* 5 91
+ 3436 1864
= 3437 1
+ 70 64
+ 2007 1864
+ 2007 1
= 3440 3441
spec 66 1 362
spec 65 5 3443
refl 3439
law 3445
subst 3442 64 59 3444 3446
+ 1 1864
= 3437 3448
spec 65 17 3443
refl 3435
law 3451
subst 3449 1990 70 3450 3452
subst 3438 3439 77 3447 3453
* 5 92
+ 3436 59
= 3455 3456
spec 74 1 362
spec 73 17 3458
spec 3457 5 3459
subst 3434 3435 77 3454 3460
* 3429 1
* 1 3429
= 3462 3463
spec 66 18 362
spec 3464 1 3465
subst 3431 3432 77 3461 3466
gen 3467
gen 3468
gen 3469
mp 81 3428 3470
intro 3471
* 17 3231
* 17 138
+ 69 3474
= 3473 3475
imp 72 3476
all 3477
* 5 416
* 5 0
+ 59 3480
= 3479 3481
ind 72
* 17 590
= 3484 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 3488 3489
* 17 0
= 1 3491
mul0 5
law 3493
refl 3480
law 3495
subst 3492 3480 0 3494 3496
refl 3487
law 3498
subst 3490 0 3480 3497 3499
= 1 3488
add0 59
law 3502
subst 3501 3487 59 3503 3499
subst 3486 3487 3481 3500 3504
= 3484 70
refl 3479
law 3507
subst 3506 416 1 594 3508
subst 3485 59 3481 3505 3509
mp 3482 3483 3510
* 91 3245
= 3512 1
* 17 9
s 18
* 91 3515
= 3516 1
+ 68 17
* 91 18
+ 3519 91
= 3520 1
+ 71 17
* 91 17
+ 3523 2007
+ 3524 91
= 3525 1
+ 70 17
+ 69 3527
+ 2007 91
+ 3523 3529
+ 3523 1
= 3530 3531
* 91 6
= 1 3533
mulS 17 1
law 3535
refl 3474
law 3537
subst 3534 3474 3527 3536 3538
refl 3528
law 3540
subst 3532 3527 3474 3539 3541
+ 3524 1
+ 3523 3441
= 3543 3544
* 3194 91
+ 3546 5
+ 3547 1
+ 3546 8
= 3548 3549
all 3550
spec 23 69 362
spec 3551 70 3552
spec 3545 17 3553
subst 3526 3528 3475 3542 3554
+ 1 91
= 3520 3556
refl 3518
law 3558
subst 3557 68 71 362 3559
subst 3521 3522 3475 3555 3560
mulS 17 8
law 3562
subst 3517 3518 3475 3561 3563
= 3512 2008
addS 5 1
law 3566
refl 3473
law 3568
subst 3565 3231 9 3567 3569
subst 3513 3514 3475 3564 3570
intro 3571
gen 3572
mp 3478 3511 3573
gen 3574
gen 3575
mp 75 3472 3576
intro 3577
* 5 138
* 138 5
= 3579 3580
imp 65 3581
all 3582
= 1434 48
ind 65
= 3480 1
* 0 5
= 1 3587
spec 49 1 362
refl 48
law 3590
subst 3588 48 0 3589 3591
mul0 1
law 3593
subst 3586 0 48 3592 3594
mp 3584 3585 3595
* 17 6
= 3597 1
+ 59 5
+ 69 17
= 3600 1
* 6 17
= 1 3602
spec 62 1 362
spec 61 5 3604
refl 3580
law 3606
subst 3603 3580 1960 3605 3607
= 3600 42
refl 3599
law 3610
subst 3609 59 64 362 3611
subst 3601 1960 3580 3608 3612
mulS 5 1
law 3614
subst 3598 3599 3580 3613 3615
intro 3616
gen 3617
mp 3583 3596 3618
gen 3619
mp 67 3578 3620
intro 3621
* 6 138
+ 3579 138
= 3623 3624
imp 61 3625
all 3626
* 138 0
+ 1434 0
= 3628 3629
ind 61
* 6 0
= 3632 1
= 0 1
+ 3480 0
= 1 3635
add0 1434
law 3637
refl 3629
law 3639
subst 3636 3629 1434 3638 3640
= 1 3480
refl 1434
law 3643
subst 3642 1434 0 3594 3644
subst 3634 1434 3629 3641 3645
mul0 138
law 3647
subst 3633 0 3629 3646 3648
mp 3630 3631 3649
* 112 6
= 3651 1
+ 58 6
* 112 5
+ 3654 112
= 3655 1
+ 60 6
+ 69 5
+ 3658 112
= 3659 1
+ 60 5
s 3661
+ 3658 17
s 3663
= 3664 1
+ 3599 1
s 3666
+ 3600 5
s 3668
= 3669 1
+ 3599 138
+ 3600 6
= 3672 3233
= 1 3597
refl 3579
law 3675
subst 3674 3579 3599 3615 3676
refl 3671
law 3678
subst 3673 3599 3579 3677 3679
= 1 3672
addS 3599 1
law 3682
subst 3681 3671 3667 3683 3679
subst 3670 3671 3624 3680 3684
= 3664 138
+ 3658 1
+ 3489 5
= 3687 3688
+ 3523 5
+ 3690 1
+ 3531 5
= 3691 3692
all 3693
spec 29 59 362
spec 3694 1 3695
spec 3689 5 3696
refl 3662
law 3698
subst 3686 3661 3666 3697 3699
subst 3665 3667 3624 3685 3700
addS 60 5
law 3702
subst 3660 3662 3624 3701 3703
= 3655 3237
refl 3653
law 3706
subst 3705 58 60 362 3707
subst 3656 3657 3624 3704 3708
mulS 6 1
law 3710
subst 3652 3653 3624 3709 3711
intro 3712
gen 3713
mp 3627 3650 3714
gen 3715
mp 63 3622 3716
intro 3717
* 51 138
= 3719 138
imp 56 3720
all 3721
= 154 0
ind 56
mp 3723 3724 746
* 51 6
= 3726 1
+ 55 51
+ 929 51
= 3729 1
+ 55 0
s 3731
+ 929 0
s 3733
= 3734 1
s 55
s 929
= 3737 138
refl 3736
law 3739
subst 3738 55 1 362 3740
= 3734 138
add0 55
law 3743
refl 3732
law 3745
subst 3742 3731 55 3744 3746
subst 3735 3736 138 3741 3747
addS 55 0
law 3749
subst 3730 3732 138 3748 3750
mulS 51 1
law 3752
subst 3727 3728 138 3751 3753
intro 3754
gen 3755
mp 3722 3725 3756
mp 57 3718 3757
intro 3758
= 1603 1
+ 1434 1
+ 3480 5
= 3762 1
spec 3 1 362
= 3762 13
refl 3761
law 3766
subst 3765 1434 0 3594 3767
subst 3763 2 1 3764 3768
mulS 1 0
law 3770
subst 3760 3761 1 3769 3771
gen 3772
mp 54 3759 3773
intro 3774
* 0 138
= 3776 0
imp 49 3777
all 3778
= 123 0
ind 49
mp 3780 3781 397
* 0 6
= 3783 1
+ 48 0
+ 3587 0
= 3786 1
add0 48
law 3788
subst 3787 48 0 362 3789
mulS 0 1
law 3791
subst 3784 3785 0 3790 3792
intro 3793
gen 3794
mp 3779 3782 3795
mp 50 3775 3796
intro 3797
= 92 25
= 91 17
imp 3799 3800
= 3294 8
= 3194 5
imp 3802 3803
all 3804
spec 40 17 362
spec 3805 5 3806
spec 3801 1 3807
= 2176 1
+ 5 91
= 3810 1
spec 14 5 554
subst 3811 13 8 3812 362
= 92 3556
spec 15 17 362
spec 3814 1 3815
subst 3809 42 8 3813 3816
mp 36 3808 3817
intro 3818
gen 3819
gen 3820
gen 3821
mp 47 3798 3822
intro 3823
+ 17 138
= 3825 3231
imp 3826 37
imp 38 3827
all 3828
= 590 416
imp 3830 82
ind 38
= 17 1
subst 3420 416 1 594 362
subst 3833 590 1 3834 3252
intro 3835
mp 3831 3832 3836
s 25
= 3838 9
inj 25 8
law 3840
s 2176
= 3842 1
+ 91 6
= 3844 1
subst 3845 3231 9 3567 362
= 1 3844
addS 17 1
law 3848
refl 3825
law 3850
subst 3847 3825 3838 3849 3851
subst 3843 3825 9 3846 3852
mp 3839 3841 3853
mp 36 362 3854
intro 3855
intro 3856
gen 3857
mp 3829 3837 3858
gen 3859
gen 3860
mp 41 3824 3861
intro 3862
+ 91 18
= 3864 1
+ 3429 5
= 3866 1
+ 2139 1
+ 17 91
+ 3869 1
+ 17 92
= 3870 3871
spec 2179 17 2180
spec 3872 1 3873
= 3866 13
spec 3814 5 3815
refl 19
law 3877
subst 3875 18 2139 3876 3878
subst 3867 3868 31 3874 3879
= 1 3866
+ 3429 1
+ 91 25
= 3882 3883
= 3331 3305
all 3885
spec 23 17 362
spec 3886 5 3887
spec 3884 1 3888
subst 3881 19 20 3889 3878
subst 3865 19 31 3880 3890
gen 3891
gen 3892
gen 3893
mp 35 3863 3894
intro 3895
+ 17 13
+ 2176 17
= 1 3898
spec 3886 1 3887
spec 2178 5 3900
refl 26
law 3902
subst 3899 26 3897 3901 3903
= 3864 92
refl 20
law 3906
subst 3905 8 13 2164 3907
subst 3865 3897 26 3904 3908
subst 3867 20 26 3909 3889
gen 3910
gen 3911
gen 3912
mp 30 3896 3913
intro 3914
+ 18 138
+ 17 3231
= 3916 3917
imp 21 3918
all 3919
+ 8 0
+ 5 416
= 3921 3922
ind 21
+ 18 0
= 3925 1
= 18 25
= 1 590
refl 416
law 3929
subst 3928 416 1 594 3930
refl 8
law 3932
subst 3927 1 416 3931 3933
add0 8
law 3935
subst 3926 8 3922 3934 3936
mp 3923 3924 3937
+ 3429 6
= 3939 1
s 19
s 3866
= 3942 1
s 20
s 3864
= 3945 1
+ 17 9
+ 91 3515
= 3948 92
= 1 3245
subst 3950 3231 9 3567 3277
refl 3947
law 3952
subst 3949 9 3231 3951 3953
= 1 3948
addS 17 8
law 3956
subst 3955 3947 3944 3957 3953
subst 3946 3947 3917 3954 3958
= 3942 138
refl 3941
law 3961
subst 3960 19 20 362 3962
subst 3943 3944 3917 3959 3963
addS 18 1
law 3965
subst 3940 3941 3917 3964 3966
intro 3967
gen 3968
mp 3920 3938 3969
gen 3970
gen 3971
mp 24 3915 3972
intro 3973
+ 138 5
= 3231 3975
imp 14 3976
all 3977
= 416 2
ind 14
+ 0 5
= 1 3981
refl 2
law 3983
subst 3982 2 1 3764 3984
subst 3418 1 2 3985 594
mp 3979 3980 3986
= 3515 1
s 13
+ 6 17
= 1 3990
spec 11 1 362
spec 10 5 3992
refl 3975
law 3994
subst 3991 3975 3989 3993 3995
= 3515 138
refl 9
law 3998
subst 3997 8 13 362 3999
subst 3988 3989 3975 3996 4000
subst 3246 9 3975 4001 3567
intro 4002
gen 4003
mp 3978 3987 4004
gen 4005
mp 16 3974 4006
intro 4007
+ 6 138
s 3231
= 4009 4010
imp 10 4011
all 4012
+ 138 0
= 4014 589
ind 10
+ 6 0
= 4017 1
= 6 138
refl 138
law 4020
subst 4019 1 416 3931 4021
add0 138
law 4023
subst 4018 138 589 4022 4024
mp 4015 4016 4025
+ 112 6
= 4027 1
s 7
s 3247
= 4030 1
s 9
s 3515
= 4033 138
refl 4032
law 4035
subst 4034 9 3231 3951 4036
= 4030 138
refl 4029
law 4039
subst 4038 7 9 362 4040
subst 4031 4032 4010 4037 4041
addS 6 1
law 4043
subst 4028 4029 4010 4042 4044
intro 4045
gen 4046
mp 4013 4026 4047
gen 4048
mp 12 4008 4049
intro 4050
+ 0 138
= 4052 138
imp 3 4053
all 4054
= 128 0
ind 3
mp 4056 4057 393
+ 0 6
= 4059 1
s 2
s 3981
= 4062 138
refl 4061
law 4064
subst 4063 2 1 362 4065
addS 0 1
law 4067
subst 4060 4061 138 4066 4068
intro 4069
gen 4070
mp 4055 4058 4071
mp 4 4051 4072"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((0 * 0) + (0 * 0)) + 0) = (((0 * 0) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = (0 + 0))) → ((((((((0 * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = (0 + (Nat.succ 0)))) → ((((((((0 * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((0 + (Nat.succ 0)) = (0 + 0))) → ((((((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = (0 + (Nat.succ (Nat.succ n1))))) → ((((((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((0 + (Nat.succ (Nat.succ n1))) = (0 + 0))) → (((((((((Nat.succ 0) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((Nat.succ 0) + 0) = (0 + 0))) → (((((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → (((((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0))) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) → (((((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((Nat.succ 0) + 0) = (0 + (Nat.succ (Nat.succ n1))))) → (((((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((Nat.succ 0) + (Nat.succ (Nat.succ n1))) = (0 + 0))) → ((((((((0 * 0) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = ((Nat.succ 0) + 0))) → ((((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) → ((((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → ((((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = ((Nat.succ 0) + (Nat.succ (Nat.succ n1))))) → ((((((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((0 + (Nat.succ (Nat.succ n1))) = ((Nat.succ 0) + 0))) → (((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((Nat.succ (Nat.succ n0)) + 0) = (0 + 0))) → (((((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0)))) → (((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0))) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0))) → (((((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ (Nat.succ n1))))) → (((((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((Nat.succ (Nat.succ n0)) + (Nat.succ (Nat.succ n1))) = (0 + 0))) → ((((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = ((Nat.succ (Nat.succ n0)) + 0))) → ((((((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0)))) → ((((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0))) → ((((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ (Nat.succ n1))))) → ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((0 + (Nat.succ (Nat.succ n1))) = ((Nat.succ (Nat.succ n0)) + 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((0 * 0) + (0 * 0)) + 0) = (((0 * 0) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = (0 + 0))) ∧ ((((((0 * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = (0 + (Nat.succ 0)))) ∧ ((((((0 * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((0 + (Nat.succ 0)) = (0 + 0))) ∧ ((((((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = (0 + (Nat.succ (Nat.succ n1))))) ∧ ((((((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((0 + (Nat.succ (Nat.succ n1))) = (0 + 0))) ∧ (((((((Nat.succ 0) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((Nat.succ 0) + 0) = (0 + 0))) ∧ (((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) ∧ (((((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + (Nat.succ 0))) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))) ∧ (((((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + (Nat.succ 0))) → (((Nat.succ 0) + 0) = (0 + (Nat.succ (Nat.succ n1))))) ∧ (((((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((Nat.succ 0) + (Nat.succ (Nat.succ n1))) = (0 + 0))) ∧ ((((((0 * 0) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * 0) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = ((Nat.succ 0) + 0))) ∧ ((((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = ((Nat.succ 0) + (Nat.succ 0)))) ∧ ((((((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) ∧ ((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)) + 0) = ((((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = ((Nat.succ 0) + (Nat.succ (Nat.succ n1))))) ∧ ((((((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((0 + (Nat.succ (Nat.succ n1))) = ((Nat.succ 0) + 0))) ∧ (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((Nat.succ (Nat.succ n0)) + 0) = (0 + 0))) ∧ (((((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + 0) = (((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0)))) ∧ (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + (Nat.succ 0))) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0))) ∧ (((((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + 0) = (((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + (Nat.succ 0))) → (((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ (Nat.succ n1))))) ∧ (((((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + 0) = (((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → (((Nat.succ (Nat.succ n0)) + (Nat.succ (Nat.succ n1))) = (0 + 0))) ∧ ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ ((((((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0)))) ∧ ((((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))) + (Nat.succ 0))) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ ((((((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)) + 0) = ((((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)) + (Nat.succ 0))) → ((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ (Nat.succ n1))))) ∧ (((((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))) + 0) = ((((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))) + (Nat.succ 0))) → ((0 + (Nat.succ (Nat.succ n1))) = ((Nat.succ (Nat.succ n0)) + 0))))))))))))))))))))))))))))) :=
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
