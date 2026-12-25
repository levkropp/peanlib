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
+ 0 0
v n0
+ 1 2
= 3 1
bot
imp 4 5
all 6
imp 7 5
imp 8 5
imp 8 9
imp 10 5
imp 11 5
imp 12 11
* 0 0
+ 14 14
+ 0 15
+ 16 2
= 17 16
imp 18 5
all 19
imp 20 5
imp 13 21
s 0
+ 0 23
= 3 24
imp 25 5
all 26
imp 27 5
imp 28 5
imp 8 29
imp 30 5
imp 31 5
+ 23 0
+ 33 2
= 34 1
imp 35 5
all 36
imp 37 5
imp 38 5
imp 8 39
imp 40 5
imp 32 41
* 0 23
+ 43 14
+ 0 44
+ 45 2
= 46 45
imp 47 5
all 48
imp 49 5
imp 42 50
+ 24 2
= 52 1
imp 53 5
all 54
imp 55 5
imp 56 5
imp 8 57
imp 58 5
imp 59 5
= 3 33
imp 61 5
all 62
imp 63 5
imp 64 5
imp 8 65
imp 66 5
imp 60 67
+ 14 43
+ 0 69
+ 70 2
= 71 70
imp 72 5
all 73
imp 74 5
imp 68 75
v n1
s 77
s 78
+ 0 79
= 3 80
imp 81 5
all 82
imp 83 5
imp 84 5
imp 8 85
imp 86 5
imp 87 5
+ 79 0
+ 89 2
= 90 1
imp 91 5
all 92
imp 93 5
imp 94 5
imp 8 95
imp 96 5
imp 88 97
* 0 79
+ 99 14
+ 0 100
+ 101 2
= 102 101
imp 103 5
all 104
imp 105 5
imp 98 106
+ 80 2
= 108 1
imp 109 5
all 110
imp 111 5
imp 112 5
imp 8 113
imp 114 5
imp 115 5
= 3 89
imp 117 5
all 118
imp 119 5
imp 120 5
imp 8 121
imp 122 5
imp 116 123
+ 14 99
+ 0 125
+ 126 2
= 127 126
imp 128 5
all 129
imp 130 5
imp 124 131
imp 28 9
imp 133 5
imp 134 5
imp 38 9
imp 136 5
imp 135 137
* 23 0
+ 14 139
+ 0 140
+ 141 2
+ 139 14
+ 0 143
= 142 144
imp 145 5
all 146
imp 147 5
imp 138 148
imp 28 29
imp 150 5
imp 151 5
imp 38 39
imp 153 5
imp 152 154
+ 43 139
+ 0 156
+ 157 2
* 23 23
+ 159 14
+ 0 160
= 158 161
imp 162 5
all 163
imp 164 5
imp 155 165
imp 28 57
imp 167 5
imp 168 5
imp 38 65
imp 170 5
imp 169 171
+ 14 159
+ 0 173
+ 174 2
+ 139 43
+ 0 176
= 175 177
imp 178 5
all 179
imp 180 5
imp 172 181
imp 28 85
imp 183 5
imp 184 5
imp 38 95
imp 186 5
imp 185 187
+ 99 139
+ 0 189
+ 190 2
* 23 79
+ 192 14
+ 0 193
= 191 194
imp 195 5
all 196
imp 197 5
imp 188 198
imp 28 113
imp 200 5
imp 201 5
imp 38 121
imp 203 5
imp 202 204
+ 14 192
+ 0 206
+ 207 2
+ 139 99
+ 0 209
= 208 210
imp 211 5
all 212
imp 213 5
imp 205 214
imp 56 9
imp 216 5
imp 217 5
imp 64 9
imp 219 5
imp 218 220
+ 144 2
= 222 141
imp 223 5
all 224
imp 225 5
imp 221 226
imp 56 29
imp 228 5
imp 229 5
imp 64 39
imp 231 5
imp 230 232
+ 161 2
= 234 157
imp 235 5
all 236
imp 237 5
imp 233 238
imp 56 57
imp 240 5
imp 241 5
imp 64 65
imp 243 5
imp 242 244
+ 177 2
= 246 174
imp 247 5
all 248
imp 249 5
imp 245 250
imp 56 85
imp 252 5
imp 253 5
imp 64 95
imp 255 5
imp 254 256
+ 194 2
= 258 190
imp 259 5
all 260
imp 261 5
imp 257 262
imp 56 113
imp 264 5
imp 265 5
imp 64 121
imp 267 5
imp 266 268
+ 210 2
= 270 207
imp 271 5
all 272
imp 273 5
imp 269 274
v n2
s 276
s 277
+ 0 278
= 3 279
imp 280 5
all 281
imp 282 5
imp 283 9
imp 284 5
imp 285 5
+ 278 0
+ 287 2
= 288 1
imp 289 5
all 290
imp 291 5
imp 292 9
imp 293 5
imp 286 294
* 278 0
+ 14 296
+ 0 297
+ 298 2
+ 296 14
+ 0 300
= 299 301
imp 302 5
all 303
imp 304 5
imp 295 305
imp 283 29
imp 307 5
imp 308 5
imp 292 39
imp 310 5
imp 309 311
+ 43 296
+ 0 313
+ 314 2
* 278 23
+ 316 14
+ 0 317
= 315 318
imp 319 5
all 320
imp 321 5
imp 312 322
imp 283 57
imp 324 5
imp 325 5
imp 292 65
imp 327 5
imp 326 328
+ 14 316
+ 0 330
+ 331 2
+ 296 43
+ 0 333
= 332 334
imp 335 5
all 336
imp 337 5
imp 329 338
imp 283 85
imp 340 5
imp 341 5
imp 292 95
imp 343 5
imp 342 344
+ 99 296
+ 0 346
+ 347 2
* 278 79
+ 349 14
+ 0 350
= 348 351
imp 352 5
all 353
imp 354 5
imp 345 355
imp 283 113
imp 357 5
imp 358 5
imp 292 121
imp 360 5
imp 359 361
+ 14 349
+ 0 363
+ 364 2
+ 296 99
+ 0 366
= 365 367
imp 368 5
all 369
imp 370 5
imp 362 371
+ 279 2
= 373 1
imp 374 5
all 375
imp 376 5
imp 377 9
imp 378 5
imp 379 5
= 3 287
imp 381 5
all 382
imp 383 5
imp 384 9
imp 385 5
imp 380 386
+ 301 2
= 388 298
imp 389 5
all 390
imp 391 5
imp 387 392
imp 377 29
imp 394 5
imp 395 5
imp 384 39
imp 397 5
imp 396 398
+ 318 2
= 400 314
imp 401 5
all 402
imp 403 5
imp 399 404
imp 377 57
imp 406 5
imp 407 5
imp 384 65
imp 409 5
imp 408 410
+ 334 2
= 412 331
imp 413 5
all 414
imp 415 5
imp 411 416
imp 377 85
imp 418 5
imp 419 5
imp 384 95
imp 421 5
imp 420 422
+ 351 2
= 424 347
imp 425 5
all 426
imp 427 5
imp 423 428
imp 377 113
imp 430 5
imp 431 5
imp 384 121
imp 433 5
imp 432 434
+ 367 2
= 436 364
imp 437 5
all 438
imp 439 5
imp 435 440
imp 441 5
imp 429 442
imp 443 5
imp 444 5
imp 417 445
imp 446 5
imp 447 5
imp 405 448
imp 449 5
imp 450 5
imp 393 451
imp 452 5
imp 453 5
imp 372 454
imp 455 5
imp 456 5
imp 356 457
imp 458 5
imp 459 5
imp 339 460
imp 461 5
imp 462 5
imp 323 463
imp 464 5
imp 465 5
imp 306 466
imp 467 5
imp 468 5
imp 275 469
imp 470 5
imp 471 5
imp 263 472
imp 473 5
imp 474 5
imp 251 475
imp 476 5
imp 477 5
imp 239 478
imp 479 5
imp 480 5
imp 227 481
imp 482 5
imp 483 5
imp 215 484
imp 485 5
imp 486 5
imp 199 487
imp 488 5
imp 489 5
imp 182 490
imp 491 5
imp 492 5
imp 166 493
imp 494 5
imp 495 5
imp 149 496
imp 497 5
imp 498 5
imp 132 499
imp 500 5
imp 501 5
imp 107 502
imp 503 5
imp 504 5
imp 76 505
imp 506 5
imp 507 5
imp 51 508
imp 509 5
imp 510 5
imp 22 511
imp 512 5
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
+ 0 0
+ 148 1
= 149 148
imp 150 83
all 151
imp 152 83
+ 0 51
= 149 154
imp 155 83
all 156
imp 157 83
imp 158 83
imp 153 159
imp 160 83
imp 161 83
+ 51 0
+ 163 1
= 164 148
imp 165 83
all 166
imp 167 83
imp 168 83
imp 153 169
imp 170 83
imp 162 171
* 0 51
* 0 0
+ 173 174
+ 0 175
+ 176 1
= 177 176
imp 178 83
all 179
imp 180 83
imp 172 181
+ 154 1
= 183 148
imp 184 83
all 185
imp 186 83
imp 187 83
imp 153 188
imp 189 83
imp 190 83
= 149 163
imp 192 83
all 193
imp 194 83
imp 195 83
imp 153 196
imp 197 83
imp 191 198
+ 174 173
+ 0 200
+ 201 1
= 202 201
imp 203 83
all 204
imp 205 83
imp 199 206
s 6
+ 0 208
= 149 209
imp 210 83
all 211
imp 212 83
imp 213 83
imp 153 214
imp 215 83
imp 216 83
+ 208 0
+ 218 1
= 219 148
imp 220 83
all 221
imp 222 83
imp 223 83
imp 153 224
imp 225 83
imp 217 226
* 0 208
+ 228 174
+ 0 229
+ 230 1
= 231 230
imp 232 83
all 233
imp 234 83
imp 227 235
+ 209 1
= 237 148
imp 238 83
all 239
imp 240 83
imp 241 83
imp 153 242
imp 243 83
imp 244 83
= 149 218
imp 246 83
all 247
imp 248 83
imp 249 83
imp 153 250
imp 251 83
imp 245 252
+ 174 228
+ 0 254
+ 255 1
= 256 255
imp 257 83
all 258
imp 259 83
imp 253 260
imp 153 83
imp 158 262
imp 263 83
imp 264 83
imp 168 262
imp 266 83
imp 265 267
* 51 0
+ 174 269
+ 0 270
+ 271 1
+ 269 174
+ 0 273
= 272 274
imp 275 83
all 276
imp 277 83
imp 268 278
imp 158 159
imp 280 83
imp 281 83
imp 168 169
imp 283 83
imp 282 284
+ 173 269
+ 0 286
+ 287 1
* 51 51
+ 289 174
+ 0 290
= 288 291
imp 292 83
all 293
imp 294 83
imp 285 295
imp 158 188
imp 297 83
imp 298 83
imp 168 196
imp 300 83
imp 299 301
+ 174 289
+ 0 303
+ 304 1
+ 269 173
+ 0 306
= 305 307
imp 308 83
all 309
imp 310 83
imp 302 311
imp 158 214
imp 313 83
imp 314 83
imp 168 224
imp 316 83
imp 315 317
+ 228 269
+ 0 319
+ 320 1
* 51 208
+ 322 174
+ 0 323
= 321 324
imp 325 83
all 326
imp 327 83
imp 318 328
imp 158 242
imp 330 83
imp 331 83
imp 168 250
imp 333 83
imp 332 334
+ 174 322
+ 0 336
+ 337 1
+ 269 228
+ 0 339
= 338 340
imp 341 83
all 342
imp 343 83
imp 335 344
imp 187 262
imp 346 83
imp 347 83
imp 195 262
imp 349 83
imp 348 350
+ 274 1
= 352 271
imp 353 83
all 354
imp 355 83
imp 351 356
imp 187 159
imp 358 83
imp 359 83
imp 195 169
imp 361 83
imp 360 362
+ 291 1
= 364 287
imp 365 83
all 366
imp 367 83
imp 363 368
imp 187 188
imp 370 83
imp 371 83
imp 195 196
imp 373 83
imp 372 374
+ 307 1
= 376 304
imp 377 83
all 378
imp 379 83
imp 375 380
imp 187 214
imp 382 83
imp 383 83
imp 195 224
imp 385 83
imp 384 386
+ 324 1
= 388 320
imp 389 83
all 390
imp 391 83
imp 387 392
imp 187 242
imp 394 83
imp 395 83
imp 195 250
imp 397 83
imp 396 398
+ 340 1
= 400 337
imp 401 83
all 402
imp 403 83
imp 399 404
s 117
+ 0 406
= 149 407
imp 408 83
all 409
imp 410 83
imp 411 262
imp 412 83
imp 413 83
+ 406 0
+ 415 1
= 416 148
imp 417 83
all 418
imp 419 83
imp 420 262
imp 421 83
imp 414 422
* 406 0
+ 174 424
+ 0 425
+ 426 1
+ 424 174
+ 0 428
= 427 429
imp 430 83
all 431
imp 432 83
imp 423 433
imp 411 159
imp 435 83
imp 436 83
imp 420 169
imp 438 83
imp 437 439
+ 173 424
+ 0 441
+ 442 1
* 406 51
+ 444 174
+ 0 445
= 443 446
imp 447 83
all 448
imp 449 83
imp 440 450
imp 411 188
imp 452 83
imp 453 83
imp 420 196
imp 455 83
imp 454 456
+ 174 444
+ 0 458
+ 459 1
+ 424 173
+ 0 461
= 460 462
imp 463 83
all 464
imp 465 83
imp 457 466
imp 411 214
imp 468 83
imp 469 83
imp 420 224
imp 471 83
imp 470 472
+ 228 424
+ 0 474
+ 475 1
* 406 208
+ 477 174
+ 0 478
= 476 479
imp 480 83
all 481
imp 482 83
imp 473 483
imp 411 242
imp 485 83
imp 486 83
imp 420 250
imp 488 83
imp 487 489
+ 174 477
+ 0 491
+ 492 1
+ 424 228
+ 0 494
= 493 495
imp 496 83
all 497
imp 498 83
imp 490 499
+ 407 1
= 501 148
imp 502 83
all 503
imp 504 83
imp 505 262
imp 506 83
imp 507 83
= 149 415
imp 509 83
all 510
imp 511 83
imp 512 262
imp 513 83
imp 508 514
+ 429 1
= 516 426
imp 517 83
all 518
imp 519 83
imp 515 520
imp 505 159
imp 522 83
imp 523 83
imp 512 169
imp 525 83
imp 524 526
+ 446 1
= 528 442
imp 529 83
all 530
imp 531 83
imp 527 532
imp 505 188
imp 534 83
imp 535 83
imp 512 196
imp 537 83
imp 536 538
+ 462 1
= 540 459
imp 541 83
all 542
imp 543 83
imp 539 544
imp 505 214
imp 546 83
imp 547 83
imp 512 224
imp 549 83
imp 548 550
+ 479 1
= 552 475
imp 553 83
all 554
imp 555 83
imp 551 556
imp 505 242
imp 558 83
imp 559 83
imp 512 250
imp 561 83
imp 560 562
+ 495 1
= 564 492
imp 565 83
all 566
imp 567 83
imp 563 568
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
imp 153 262
imp 639 83
imp 640 83
imp 641 640
+ 174 174
+ 0 643
+ 644 1
= 645 644
imp 646 83
all 647
imp 648 83
imp 642 649
hyp
+ 644 0
= 652 644
spec 647 0 651
= 652 1
= 1 644
= 644 1
add0 0
law 658
= 644 2
= 643 1
+ 0 174
= 662 2
mul0 0
law 664
refl 662
law 666
subst 663 174 0 665 667
+ 1 174
= 643 669
refl 643
law 671
subst 670 174 0 665 672
subst 661 662 148 668 673
subst 661 148 0 659 674
refl 644
law 676
subst 660 643 0 675 677
subst 657 148 0 659 678
subst 656 644 0 679 677
+ 1 0
= 652 681
refl 652
law 683
subst 682 644 0 679 684
subst 655 148 0 659 685
subst 655 0 644 680 686
mp 653 654 687
intro 688
intro 689
mp 650 651 690
+ 176 0
= 692 176
spec 179 0 651
= 692 1
= 1 176
= 176 1
= 176 2
= 175 1
= 175 669
spec 49 51 651
refl 175
law 702
subst 700 173 0 701 703
subst 699 662 148 668 704
subst 699 148 0 659 705
refl 176
law 707
subst 698 175 0 706 708
subst 697 148 0 659 709
subst 696 176 0 710 708
= 692 681
refl 692
law 713
subst 712 176 0 710 714
subst 695 148 0 659 715
subst 695 0 176 711 716
mp 693 694 717
intro 718
intro 719
mp 182 651 720
+ 201 0
= 722 201
spec 204 0 651
= 722 1
= 1 201
= 201 1
= 201 2
= 200 1
+ 0 173
= 730 2
refl 730
law 732
subst 731 173 0 701 733
+ 1 173
= 200 735
refl 200
law 737
subst 736 174 0 665 738
subst 729 730 148 734 739
subst 729 148 0 659 740
refl 201
law 742
subst 728 200 0 741 743
subst 727 148 0 659 744
subst 726 201 0 745 743
= 722 681
refl 722
law 748
subst 747 201 0 745 749
subst 725 148 0 659 750
subst 725 0 201 746 751
mp 723 724 752
intro 753
intro 754
mp 207 651 755
s 129
* 0 757
+ 758 174
+ 0 759
+ 760 0
= 761 760
spec 233 0 651
+ 230 0
= 764 1
= 1 230
= 230 1
= 230 2
= 229 1
= 229 669
= 228 1
+ 51 1
+ 51 772
* 0 773
spec 49 773 651
= 228 48
= 208 1
+ 772 51
+ 51 5
+ 779 51
= 780 1
+ 1 51
+ 51 782
+ 5 51
+ 51 784
= 785 772
spec 15 1 651
spec 14 51 787
refl 783
law 789
subst 786 782 772 788 790
+ 779 1
+ 51 8
= 792 793
all 794
spec 23 51 651
spec 795 1 796
spec 794 51 797
subst 781 783 773 791 798
s 772
= 1 780
+ 772 0
s 802
+ 779 0
s 804
= 805 129
add0 772
law 807
refl 803
law 809
subst 806 802 772 808 810
addS 772 0
law 812
subst 781 803 800 811 813
refl 778
law 815
subst 801 778 800 814 816
= 208 129
= 6 1
= 1 784
= 784 1
s 681
+ 5 0
s 823
= 824 129
add0 1
law 826
refl 822
law 828
subst 825 681 1 827 829
addS 1 0
law 831
subst 821 822 129 830 832
refl 782
law 834
subst 820 782 129 833 835
subst 819 782 772 788 836
refl 757
law 838
subst 818 129 772 837 839
subst 777 800 778 817 840
subst 777 778 773 799 841
refl 758
law 843
subst 776 757 773 842 844
subst 771 774 0 775 845
refl 759
law 847
subst 770 758 0 846 848
subst 769 662 148 668 849
subst 769 148 0 659 850
refl 760
law 852
subst 768 759 0 851 853
subst 767 148 0 659 854
subst 766 760 0 855 853
= 764 681
refl 761
law 858
subst 857 760 0 855 859
subst 765 148 0 659 860
subst 765 0 760 856 861
mp 762 763 862
intro 863
intro 864
mp 236 651 865
+ 174 758
+ 0 867
+ 868 0
= 869 868
spec 258 0 651
+ 255 0
= 872 1
= 1 255
= 255 1
= 255 2
= 254 1
+ 0 758
+ 0 228
= 879 2
refl 878
law 881
subst 880 758 0 846 882
+ 1 228
= 254 884
refl 867
law 886
subst 885 174 0 665 887
subst 877 878 148 883 888
subst 877 148 0 659 889
refl 868
law 891
subst 876 867 0 890 892
subst 875 148 0 659 893
subst 874 868 0 894 892
= 872 681
refl 869
law 897
subst 896 868 0 894 898
subst 873 148 0 659 899
subst 873 0 868 895 900
mp 870 871 901
intro 902
intro 903
mp 261 651 904
+ 271 0
= 906 274
spec 276 0 651
= 906 1
= 1 274
= 274 1
= 274 2
= 273 1
= 273 669
mul0 51
law 915
refl 273
law 917
subst 914 269 0 916 918
subst 913 662 148 668 919
subst 913 148 0 659 920
refl 274
law 922
subst 912 273 0 921 923
subst 911 148 0 659 924
subst 910 274 0 925 923
= 906 681
= 271 1
= 271 2
= 270 1
+ 0 269
= 931 2
refl 931
law 933
subst 932 269 0 916 934
+ 1 269
= 270 936
refl 270
law 938
subst 937 174 0 665 939
subst 930 931 148 935 940
subst 930 148 0 659 941
refl 271
law 943
subst 929 270 0 942 944
subst 928 148 0 659 945
refl 906
law 947
subst 927 271 0 946 948
subst 909 148 0 659 949
subst 909 0 274 926 950
mp 907 908 951
intro 952
intro 953
mp 279 651 954
+ 287 51
= 956 291
spec 293 51 651
= 956 1
= 1 291
= 291 1
spec 3 51 651
= 291 2
= 290 1
add0 51
law 965
+ 51 174
= 967 772
refl 967
law 969
subst 968 174 0 665 970
= 290 669
spec 56 51 651
refl 290
law 974
subst 972 289 51 973 975
subst 964 967 163 971 976
subst 964 163 51 966 977
refl 291
law 979
subst 963 290 51 978 980
subst 961 154 51 962 981
subst 960 291 51 982 980
= 956 782
= 287 1
= 287 2
= 286 1
= 286 936
refl 286
law 989
subst 988 173 0 701 990
subst 987 931 148 935 991
subst 987 148 0 659 992
refl 287
law 994
subst 986 286 0 993 995
subst 985 148 0 659 996
refl 956
law 998
subst 984 287 0 997 999
subst 959 154 51 962 1000
subst 959 51 291 983 1001
mp 957 958 1002
intro 1003
intro 1004
mp 296 651 1005
= 148 163
s 148
+ 1008 1
= 1009 163
imp 1010 83
all 1011
imp 1012 83
= 1009 5
imp 1014 83
all 1015
imp 1016 83
= 148 1
imp 1018 83
imp 1017 1019
spec 125 148 651
spec 1020 163 1021
+ 1008 0
= 1023 163
spec 1011 0 651
= 1023 1
= 1 163
refl 163
law 1028
subst 1027 163 51 966 1029
= 1023 681
= 1008 129
refl 1008
law 1033
subst 1032 148 0 659 1034
refl 1023
law 1036
subst 1031 1008 51 1035 1037
subst 1026 163 51 966 1038
subst 1026 51 163 1030 1039
mp 1024 1025 1040
intro 1041
mp 1013 1022 1042
= 149 5
imp 1044 83
all 1045
imp 1046 83
= 8 148
imp 1048 83
all 1049
imp 1050 83
imp 1051 1018
imp 1047 1052
spec 146 148 651
spec 1053 163 1054
= 149 1008
imp 1056 83
all 1057
imp 1058 83
imp 1017 1047
imp 1059 1060
= 149 17
imp 1062 83
all 1063
imp 1064 83
imp 92 1047
imp 1065 1066
all 1067
spec 109 148 651
spec 1068 1008 1069
spec 1061 163 1070
spec 86 148 651
mp 1059 1071 1072
mp 1013 1073 1042
mp 195 1055 1074
mp 168 1075 651
mp 1007 1043 1076
intro 1077
mp 168 651 651
intro 1079
intro 1080
mp 300 651 1081
intro 1082
dne 1083
mp 168 1078 1084
intro 1085
= 148 154
= 1009 154
imp 1088 83
all 1089
imp 1090 83
spec 1020 154 1021
= 1023 154
spec 1089 0 651
= 1 154
refl 154
law 1096
subst 1095 154 51 962 1097
subst 1026 51 154 1098 1039
mp 1093 1094 1099
intro 1100
mp 1091 1092 1101
spec 1053 154 1054
spec 1061 154 1070
mp 1059 1104 1072
mp 1091 1105 1101
mp 158 1103 1106
mp 187 1107 651
mp 1087 1102 1108
intro 1109
mp 187 651 651
intro 1111
intro 1112
mp 297 651 1113
intro 1114
dne 1115
mp 187 1110 1116
intro 1117
mp 298 1118 651
intro 1119
dne 1120
intro 1121
mp 299 651 1122
mp 301 1086 1123
intro 1124
mp 302 1125 651
intro 1126
dne 1127
intro 1128
mp 312 651 1129
+ 758 269
+ 0 1131
s 51
+ 1133 1
+ 1132 1134
* 51 757
+ 1136 174
+ 0 1137
= 1135 1138
spec 326 1134 651
+ 1133 5
+ 320 1141
= 1142 1
= 1 324
= 324 1
+ 0 773
spec 3 773 651
= 324 2
= 323 1
+ 773 0
add0 773
law 1151
+ 773 174
+ 51 779
+ 1154 174
+ 1154 1
= 1155 1156
refl 1153
law 1158
subst 1157 174 0 665 1159
= 323 669
= 322 1
* 51 773
* 51 1154
= 1164 1
* 51 772
+ 289 1166
* 51 779
+ 289 1168
= 1169 1
+ 51 1166
+ 51 1168
= 1172 772
= 1168 1
+ 289 55
* 51 5
+ 289 1176
= 1177 1
+ 51 55
+ 51 1176
= 1180 772
spec 56 1 651
refl 1179
law 1183
subst 1181 55 1 1182 1184
+ 1 1176
= 1177 1186
refl 1175
law 1188
subst 1187 289 51 973 1189
subst 1178 1179 772 1185 1190
= 1166 1175
* 51 8
+ 1176 55
= 1193 1194
all 1195
spec 74 51 651
spec 1196 51 1197
spec 1192 1 1198
subst 1174 1175 772 1191 1199
refl 1171
law 1201
subst 1173 1166 772 1200 1202
+ 1 1168
= 1169 1204
refl 1167
law 1206
subst 1205 289 51 973 1207
subst 1170 1171 773 1203 1208
spec 1192 772 1198
subst 1165 1167 773 1209 1210
= 322 55
refl 1136
law 1213
subst 1212 757 773 842 1214
subst 1162 1163 773 1211 1215
refl 1137
law 1217
subst 1161 1136 773 1216 1218
subst 1149 1153 1150 1160 1219
subst 1149 1150 773 1152 1220
refl 1138
law 1222
subst 1148 1137 773 1221 1223
subst 1145 1146 773 1147 1224
subst 1144 1138 773 1225 1223
+ 0 1134
+ 0 1141
= 1228 2
= 1141 1
+ 51 51
+ 1231 1
= 1232 773
spec 795 51 796
spec 1233 1 1234
= 1141 13
= 1 1231
= 1231 1
s 163
= 1239 129
refl 1239
law 1241
subst 1240 163 51 966 1242
addS 51 0
law 1244
subst 1238 1239 1133 1243 1245
refl 1231
law 1247
subst 1237 1231 1133 1246 1248
refl 1134
law 1250
subst 1236 1133 1231 1249 1251
subst 1230 1232 773 1235 1252
refl 1227
law 1254
subst 1229 1134 773 1253 1255
+ 1 1141
= 1142 1257
= 320 1
= 320 2
= 319 1
= 319 936
refl 1131
law 1263
subst 1262 758 0 846 1264
subst 1261 931 148 935 1265
subst 1261 148 0 659 1266
refl 1132
law 1268
subst 1260 1131 0 1267 1269
subst 1259 148 0 659 1270
refl 1135
law 1272
subst 1258 1132 0 1271 1273
subst 1143 1227 1146 1256 1274
subst 1143 1146 773 1147 1275
subst 1143 773 1138 1226 1276
mp 1139 1140 1277
intro 1278
intro 1279
mp 329 651 1280
mp 333 651 1081
intro 1282
dne 1283
mp 168 1078 1284
intro 1285
+ 0 757
= 148 1287
= 1009 209
imp 1289 83
all 1290
imp 1291 83
spec 1020 1287 1021
+ 1008 772
= 1294 1287
spec 1290 772 651
+ 1008 779
= 1297 1
= 1 209
= 209 1
= 209 2
refl 1287
law 1302
subst 1301 757 773 842 1303
subst 1300 1146 773 1147 1304
subst 1299 1287 773 1305 1303
+ 1 779
= 1297 1307
refl 1294
law 1309
subst 1308 1008 51 1035 1310
subst 1298 773 1287 1306 1311
mp 1295 1296 1312
intro 1313
mp 1292 1293 1314
spec 1053 1287 1054
spec 1061 1287 1070
mp 1059 1317 1072
mp 1292 1318 1314
mp 213 1316 1319
mp 241 1320 651
mp 1288 1315 1321
intro 1322
mp 241 651 651
intro 1324
intro 1325
mp 330 651 1326
intro 1327
dne 1328
mp 241 1323 1329
intro 1330
mp 331 1331 651
intro 1332
dne 1333
intro 1334
mp 332 651 1335
mp 334 1286 1336
intro 1337
mp 335 1338 651
intro 1339
dne 1340
intro 1341
mp 345 651 1342
+ 274 0
= 1344 271
spec 354 0 651
= 1344 1
= 1 271
subst 1348 271 0 946 944
= 1344 681
refl 1344
law 1351
subst 1350 274 0 925 1352
subst 1347 148 0 659 1353
subst 1347 0 271 1349 1354
mp 1345 1346 1355
intro 1356
intro 1357
mp 357 651 1358
mp 361 651 1081
intro 1360
dne 1361
mp 168 1078 1362
intro 1363
mp 358 651 1113
intro 1365
dne 1366
mp 187 1110 1367
intro 1368
mp 359 1369 651
intro 1370
dne 1371
intro 1372
mp 360 651 1373
mp 362 1364 1374
intro 1375
mp 363 1376 651
intro 1377
dne 1378
intro 1379
mp 369 651 1380
+ 307 51
= 1382 304
spec 378 51 651
= 1382 1
= 1 304
= 304 1
= 304 2
= 303 1
+ 0 289
= 1390 2
refl 1390
law 1392
subst 1391 289 51 973 1393
+ 1 289
= 303 1395
refl 303
law 1397
subst 1396 174 0 665 1398
subst 1389 1390 154 1394 1399
subst 1389 154 51 962 1400
refl 304
law 1402
subst 1388 303 51 1401 1403
subst 1387 154 51 962 1404
subst 1386 304 51 1405 1403
= 1382 782
= 307 1
= 307 2
= 306 1
= 306 735
refl 306
law 1412
subst 1411 269 0 916 1413
subst 1410 730 148 734 1414
subst 1410 148 0 659 1415
refl 307
law 1417
subst 1409 306 0 1416 1418
subst 1408 148 0 659 1419
refl 1382
law 1421
subst 1407 307 0 1420 1422
subst 1385 154 51 962 1423
subst 1385 51 304 1406 1424
mp 1383 1384 1425
intro 1426
intro 1427
mp 381 651 1428
+ 757 0
= 148 1430
= 1009 218
imp 1432 83
all 1433
imp 1434 83
spec 1020 1430 1021
= 1294 1430
spec 1433 772 651
= 1 218
= 218 1
= 218 681
refl 1430
law 1442
subst 1441 757 773 842 1443
subst 1440 1150 773 1152 1444
subst 1439 1430 773 1445 1443
subst 1298 773 1430 1446 1311
mp 1437 1438 1447
intro 1448
mp 1435 1436 1449
spec 1053 1430 1054
spec 1061 1430 1070
mp 1059 1452 1072
mp 1435 1453 1449
mp 249 1451 1454
mp 223 1455 651
mp 1431 1450 1456
intro 1457
mp 223 651 651
intro 1459
intro 1460
mp 385 651 1461
intro 1462
dne 1463
mp 223 1458 1464
intro 1465
mp 382 651 1113
intro 1467
dne 1468
mp 187 1110 1469
intro 1470
mp 383 1471 651
intro 1472
dne 1473
intro 1474
mp 384 651 1475
mp 386 1466 1476
intro 1477
mp 387 1478 651
intro 1479
dne 1480
intro 1481
mp 393 651 1482
+ 269 758
+ 0 1484
+ 1485 1134
+ 174 1136
+ 0 1487
= 1486 1488
spec 402 1134 651
+ 340 1141
= 1491 1
= 1 337
= 337 1
= 337 2
= 336 1
+ 0 1136
+ 0 322
= 1498 2
refl 1497
law 1500
subst 1499 1136 773 1216 1501
+ 1 322
= 336 1503
refl 1487
law 1505
subst 1504 174 0 665 1506
subst 1496 1497 1146 1502 1507
subst 1496 1146 773 1147 1508
refl 1488
law 1510
subst 1495 1487 773 1509 1511
subst 1494 1146 773 1147 1512
subst 1493 1488 773 1513 1511
= 1491 1257
= 340 1
= 340 2
= 339 1
= 339 884
refl 1484
law 1520
subst 1519 269 0 916 1521
subst 1518 878 148 883 1522
subst 1518 148 0 659 1523
refl 1485
law 1525
subst 1517 1484 0 1524 1526
subst 1516 148 0 659 1527
refl 1486
law 1529
subst 1515 1485 0 1528 1530
subst 1492 1227 1146 1256 1531
subst 1492 1146 773 1147 1532
subst 1492 773 1488 1514 1533
mp 1489 1490 1534
intro 1535
intro 1536
mp 405 651 1537
* 208 0
+ 174 1539
+ 0 1540
+ 1541 0
+ 1539 174
+ 0 1543
= 1542 1544
spec 431 0 651
+ 426 0
= 1547 1
= 1 429
= 429 1
= 429 2
= 428 1
= 428 669
= 424 1
* 1154 0
mul0 1154
law 1556
* 1 0
= 424 1558
= 406 1
+ 51 17
+ 1561 51
= 1562 1
+ 17 51
+ 51 1564
= 1565 772
= 25 42
spec 15 5 651
spec 1567 51 1568
refl 785
law 1570
subst 1566 784 779 1569 1571
+ 1561 1
+ 51 25
= 1573 1574
spec 795 5 796
spec 1575 51 1576
subst 1563 785 1154 1572 1577
s 779
= 1 1562
+ 1561 0
s 1581
= 1582 129
add0 779
law 1584
refl 805
law 1586
subst 1583 804 779 1585 1587
addS 779 0
law 1589
subst 1563 805 1579 1588 1590
refl 780
law 1592
subst 1580 780 1579 1591 1593
= 406 129
= 117 1
= 1 1564
= 1564 1
+ 17 0
s 1599
= 1600 129
add0 5
law 1602
refl 824
law 1604
subst 1601 823 5 1603 1605
addS 5 0
law 1607
subst 1598 824 6 1606 1608
refl 784
law 1610
subst 1597 784 6 1609 1611
subst 1596 784 779 1569 1612
refl 208
law 1614
subst 1595 6 779 1613 1615
subst 1560 1579 780 1594 1616
subst 1560 780 1154 1578 1617
refl 1539
law 1619
subst 1559 208 1154 1618 1620
subst 1554 1555 0 1557 1621
refl 1543
law 1623
subst 1553 1539 0 1622 1624
subst 1552 662 148 668 1625
subst 1552 148 0 659 1626
refl 1544
law 1628
subst 1551 1543 0 1627 1629
subst 1550 148 0 659 1630
subst 1549 1544 0 1631 1629
= 1547 681
= 426 1
= 426 2
= 425 1
+ 0 1539
+ 0 424
= 1638 2
refl 1637
law 1640
subst 1639 1539 0 1622 1641
+ 1 424
= 425 1643
refl 1540
law 1645
subst 1644 174 0 665 1646
subst 1636 1637 148 1642 1647
subst 1636 148 0 659 1648
refl 1541
law 1650
subst 1635 1540 0 1649 1651
subst 1634 148 0 659 1652
refl 1542
law 1654
subst 1633 1541 0 1653 1655
subst 1548 148 0 659 1656
subst 1548 0 1544 1632 1657
mp 1545 1546 1658
intro 1659
intro 1660
mp 434 651 1661
+ 173 1539
+ 0 1663
+ 1664 1141
* 208 51
+ 1666 174
+ 0 1667
= 1665 1668
spec 448 1141 651
+ 1133 17
+ 442 1671
= 1672 1
= 1 446
= 446 1
+ 0 1154
spec 3 1154 651
= 446 2
= 445 1
+ 1154 0
add0 1154
law 1681
+ 51 1561
+ 1683 174
+ 1683 1
= 1684 1685
refl 1155
law 1687
subst 1686 174 0 665 1688
= 445 669
= 444 1
* 1154 51
* 1683 51
= 1693 1
* 779 51
+ 289 1695
* 1561 51
+ 289 1697
= 1698 1
+ 51 1695
+ 51 1697
= 1701 772
= 1697 1
* 5 51
+ 289 1704
* 17 51
+ 289 1706
= 1707 1
+ 51 1704
+ 51 1706
= 1710 772
spec 53 5 651
refl 1709
law 1713
subst 1711 1704 5 1712 1714
+ 1 1706
= 1707 1716
refl 1705
law 1718
subst 1717 289 51 973 1719
subst 1708 1709 779 1715 1720
* 1561 1
+ 55 70
= 1722 1723
* 779 1
+ 55 59
= 1725 1726
all 1727
spec 80 51 651
spec 1728 5 1729
spec 1724 51 1730
subst 1703 1705 779 1721 1731
refl 1700
law 1733
subst 1702 1695 779 1732 1734
+ 1 1697
= 1698 1736
refl 1696
law 1738
subst 1737 289 51 973 1739
subst 1699 1700 1154 1735 1740
* 1683 1
+ 55 1722
= 1742 1743
spec 1728 779 1729
spec 1744 51 1745
subst 1694 1696 1154 1741 1746
= 444 52
refl 1666
law 1749
subst 1748 208 1154 1618 1750
subst 1691 1692 1154 1747 1751
refl 1667
law 1753
subst 1690 1666 1154 1752 1754
subst 1679 1155 1680 1689 1755
subst 1679 1680 1154 1682 1756
refl 1668
law 1758
subst 1678 1667 1154 1757 1759
subst 1675 1676 1154 1677 1760
subst 1674 1668 1154 1761 1759
+ 0 1671
= 1763 2
= 1671 1
+ 1231 5
spec 1233 5 1234
= 1671 42
refl 1141
law 1769
subst 1768 1133 1231 1249 1770
subst 1765 1766 1154 1767 1771
refl 1228
law 1773
subst 1764 1141 1154 1772 1774
+ 1 1671
= 1672 1776
= 442 1
= 442 2
= 441 1
= 441 1643
refl 1663
law 1782
subst 1781 173 0 701 1783
subst 1780 1637 148 1642 1784
subst 1780 148 0 659 1785
refl 1664
law 1787
subst 1779 1663 0 1786 1788
subst 1778 148 0 659 1789
refl 1665
law 1791
subst 1777 1664 0 1790 1792
subst 1673 1228 1676 1775 1793
subst 1673 1676 1154 1677 1794
subst 1673 1154 1668 1762 1795
mp 1669 1670 1796
intro 1797
intro 1798
mp 451 651 1799
= 148 218
= 1009 415
imp 1802 83
all 1803
imp 1804 83
spec 1020 218 1021
= 1297 218
spec 1803 779 651
+ 1008 1561
= 1809 1
= 1 415
= 415 1
= 415 681
refl 218
law 1814
subst 1813 208 1154 1618 1815
subst 1812 1680 1154 1682 1816
subst 1811 218 1154 1817 1815
+ 1 1561
= 1809 1819
refl 1297
law 1821
subst 1820 1008 51 1035 1822
subst 1810 1154 218 1818 1823
mp 1807 1808 1824
intro 1825
mp 1805 1806 1826
spec 1053 218 1054
spec 1061 218 1070
mp 1059 1829 1072
mp 1805 1830 1826
mp 512 1828 1831
mp 420 1832 651
mp 1801 1827 1833
intro 1834
mp 420 651 651
intro 1836
intro 1837
mp 455 651 1838
intro 1839
dne 1840
mp 420 1835 1841
intro 1842
mp 452 651 1113
intro 1844
dne 1845
mp 187 1110 1846
intro 1847
mp 453 1848 651
intro 1849
dne 1850
intro 1851
mp 454 651 1852
mp 456 1843 1853
intro 1854
mp 457 1855 651
intro 1856
dne 1857
intro 1858
mp 467 651 1859
+ 758 1539
+ 0 1861
s 1133
s 1863
* 1133 5
+ 1864 1865
+ 1866 59
* 1133 1
+ 1867 1868
+ 1862 1869
* 208 757
+ 1871 174
+ 0 1872
= 1870 1873
spec 481 1869 651
* 1133 17
+ 1864 1876
+ 1877 69
+ 1878 1865
+ 475 1879
= 1880 1
+ 5 5
+ 64 1882
+ 1 1883
+ 1 1884
+ 51 1885
+ 51 1886
+ 51 1887
+ 51 1888
= 1 479
= 479 1
+ 0 1889
spec 3 1889 651
= 479 2
= 478 1
+ 1889 0
add0 1889
law 1897
+ 1889 174
* 5 17
+ 17 17
+ 1900 1901
+ 5 1902
+ 5 1903
+ 51 1904
+ 51 1905
+ 51 1906
+ 51 1907
+ 1908 174
+ 1908 1
= 1909 1910
refl 1899
law 1912
subst 1911 174 0 665 1913
= 478 669
= 477 1
* 1154 773
* 1683 1154
= 1918 1
+ 51 1884
+ 51 1920
+ 773 1921
+ 51 1903
+ 51 1923
+ 1154 1924
= 1925 1
+ 772 1921
+ 51 1927
+ 779 1924
+ 51 1929
= 1930 772
= 1929 1
+ 1 1921
+ 51 1933
+ 5 1924
+ 51 1935
= 1936 772
= 1935 1
+ 1 1920
+ 51 1939
+ 5 1923
+ 51 1941
= 1942 772
+ 5 772
= 1944 793
spec 34 1 651
spec 33 51 1946
spec 1945 1884 1947
refl 1940
law 1949
subst 1943 1939 1886 1948 1950
spec 1945 1920 1947
subst 1938 1940 1887 1951 1952
refl 1934
law 1954
subst 1937 1933 1887 1953 1955
spec 794 1921 797
subst 1932 1934 1888 1956 1957
refl 1928
law 1959
subst 1931 1927 1888 1958 1960
+ 51 792
= 1156 1962
spec 795 772 796
spec 1963 1921 1964
subst 1926 1928 1889 1961 1965
* 779 773
+ 1163 1967
* 1561 1154
+ 1164 1969
= 1970 1
+ 773 1967
+ 1154 1969
= 1973 1156
= 1969 1
+ 773 1883
+ 1154 1902
= 1977 1
+ 772 1883
+ 51 1979
+ 779 1902
+ 51 1981
= 1982 772
spec 794 1883 797
refl 1980
law 1985
subst 1983 1979 1920 1984 1986
spec 1963 1883 1964
subst 1978 1980 1921 1987 1988
* 5 773
+ 1163 1990
* 17 1154
+ 1164 1992
= 1993 1
+ 773 1990
+ 1154 1992
= 1996 1156
= 1992 1
+ 64 5
+ 5 1999
+ 1900 1
+ 17 2001
+ 1900 25
= 2002 2003
+ 96 8
+ 5 97
= 2005 2006
all 2007
spec 34 5 651
spec 2008 64 2009
spec 2004 5 2010
* 5 772
+ 1704 2012
* 17 779
+ 1706 2014
= 2015 1
+ 5 2012
+ 17 2014
= 2018 25
= 2014 1
+ 5 64
spec 1567 64 1568
+ 1704 59
+ 1706 69
= 2024 1
+ 5 59
+ 17 69
= 2027 25
* 1 17
= 70 2029
spec 66 5 651
spec 2030 1 2031
refl 2026
law 2033
subst 2028 59 64 2032 2034
+ 1 69
= 2024 2036
refl 2023
law 2038
subst 2037 1704 5 1712 2039
subst 2025 2026 2021 2035 2040
* 17 772
+ 1706 70
= 2042 2043
* 96 8
* 96 5
* 96 1
+ 2046 2047
= 2045 2048
all 2049
spec 74 5 651
spec 2050 51 2051
spec 2044 1 2052
subst 2020 2023 2021 2041 2053
subst 2020 2021 1999 2022 2054
refl 2017
law 2056
subst 2019 2012 1999 2055 2057
+ 1 2014
= 2015 2059
refl 2013
law 2061
subst 2060 1704 5 1712 2062
subst 2016 2017 2000 2058 2063
spec 2044 772 2052
subst 1998 2013 2000 2064 2065
subst 1998 2000 1883 2011 2066
refl 1995
law 2068
subst 1997 1990 1883 2067 2069
+ 1 1992
= 1993 2071
refl 1991
law 2073
subst 2072 1163 773 1211 2074
subst 1994 1995 1976 2070 2075
spec 1724 773 1730
subst 1975 1991 1976 2076 2077
subst 1975 1976 1921 1989 2078
refl 1972
law 2080
subst 1974 1967 1921 2079 2081
+ 1 1969
= 1970 2083
refl 1968
law 2085
subst 2084 1163 773 1211 2086
subst 1971 1972 1922 2082 2087
spec 1744 773 1745
subst 1919 1968 1922 2088 2089
subst 1919 1922 1889 1966 2090
* 1154 757
* 1683 208
= 2093 1742
refl 2092
law 2095
subst 2094 757 773 842 2096
* 1 208
= 477 2098
refl 1871
law 2100
subst 2099 208 1154 1618 2101
subst 1916 2092 1917 2097 2102
subst 1916 1917 1889 2091 2103
refl 1872
law 2105
subst 1915 1871 1889 2104 2106
subst 1895 1899 1896 1914 2107
subst 1895 1896 1889 1898 2108
refl 1873
law 2110
subst 1894 1872 1889 2109 2111
subst 1891 1892 1889 1893 2112
subst 1890 1873 1889 2113 2111
+ 0 1869
+ 0 1879
= 2116 2
= 1879 1
+ 51 1883
+ 51 2119
+ 51 2120
+ 51 2121
+ 1 1
+ 2122 2123
+ 51 1902
+ 51 2125
+ 51 2126
+ 51 2127
+ 2128 1882
= 2129 1
+ 2121 2123
+ 51 2131
+ 2127 1882
+ 51 2133
= 2134 772
= 2133 1
+ 2120 2123
+ 51 2137
+ 2126 1882
+ 51 2139
= 2140 772
= 2139 1
+ 2119 2123
+ 51 2143
+ 2125 1882
+ 51 2145
= 2146 772
= 2145 1
+ 1883 2123
+ 51 2149
+ 1902 1882
+ 51 2151
= 2152 772
= 2151 1
+ 1 1882
+ 1 2155
+ 64 2156
+ 5 1901
+ 5 2158
+ 1900 2159
= 2160 1
+ 64 2155
+ 1 2162
+ 1900 2158
+ 5 2164
= 2165 8
+ 1900 8
+ 5 2001
= 2167 2168
* 17 96
+ 2170 8
+ 2170 1
+ 5 2172
= 2171 2173
all 2174
spec 34 64 651
spec 2175 1 2176
spec 2169 1882 2177
refl 2163
law 2179
subst 2166 2162 1884 2178 2180
spec 2169 2155 2177
subst 2161 2163 1885 2181 2182
+ 1882 2123
+ 64 2184
+ 1901 1882
+ 1900 2186
= 2187 2001
= 2186 1
+ 1 13
+ 5 2190
+ 5 17
+ 5 2192
+ 17 2193
= 2194 1
+ 5 13
+ 1 2196
+ 17 2192
+ 5 2198
= 2199 8
spec 2008 1 2009
spec 32 5 2201
refl 2197
law 2203
subst 2200 2196 2155 2202 2204
spec 32 13 2201
subst 2195 2197 2156 2205 2206
+ 5 2123
+ 5 2208
+ 17 1882
+ 17 2210
= 2211 25
= 2210 1
+ 1 8
+ 5 18
= 2215 8
spec 1567 1 1568
refl 2214
law 2218
subst 2216 8 13 2217 2219
spec 32 1 2201
subst 2213 2214 2190 2220 2221
refl 2209
law 2223
subst 2212 2208 2190 2222 2224
+ 1901 1
+ 17 25
= 2226 2227
+ 96 5
+ 2229 1
= 2230 2005
all 2231
spec 23 5 651
spec 2232 5 2233
spec 2228 2123 2234
subst 2189 2209 2191 2225 2235
subst 2189 2191 2156 2207 2236
refl 2185
law 2238
subst 2188 2184 2156 2237 2239
+ 1902 1
+ 1900 2226
= 2241 2242
+ 2170 5
+ 2244 1
= 2245 2171
all 2246
spec 23 64 651
spec 2247 1882 2248
spec 2243 2123 2249
subst 2154 2185 2157 2240 2250
subst 2154 2157 1885 2183 2251
refl 2150
law 2253
subst 2153 2149 1885 2252 2254
+ 2125 1
+ 51 2241
= 2256 2257
spec 795 1883 796
spec 2258 2123 2259
subst 2148 2150 1886 2255 2260
refl 2144
law 2262
subst 2147 2143 1886 2261 2263
+ 2126 1
+ 51 2256
= 2265 2266
spec 795 2119 796
spec 2267 2123 2268
subst 2142 2144 1887 2264 2269
refl 2138
law 2271
subst 2141 2137 1887 2270 2272
+ 2127 1
+ 51 2265
= 2274 2275
spec 795 2120 796
spec 2276 2123 2277
subst 2136 2138 1888 2273 2278
refl 2132
law 2280
subst 2135 2131 1888 2279 2281
+ 2128 1
+ 51 2274
= 2283 2284
spec 795 2121 796
spec 2285 2123 2286
subst 2130 2132 1889 2282 2287
+ 2122 1868
+ 2128 1865
= 2290 2283
= 1865 1
* 1231 1
* 1231 5
= 2294 1
+ 55 55
+ 1176 1176
= 2297 1
+ 1 55
+ 5 1176
= 2300 8
refl 2299
law 2302
subst 2301 55 1 1182 2303
= 2297 1186
refl 2296
law 2306
subst 2305 55 1 1182 2307
subst 2298 2299 2123 2304 2308
= 2293 2296
spec 1728 51 1729
spec 2310 1 2311
subst 2295 2296 2123 2309 2312
= 1865 64
refl 1868
law 2315
subst 2314 1133 1231 1249 2316
subst 2292 2293 2123 2313 2317
refl 2289
law 2319
subst 2291 1868 2123 2318 2320
+ 1 1865
= 1879 2322
= 1878 1
+ 51 1882
+ 51 2325
+ 51 2326
+ 51 2327
+ 2328 64
+ 51 1901
+ 51 2330
+ 51 2331
+ 51 2332
+ 2333 1900
= 2334 1
+ 2327 64
+ 51 2336
+ 2332 1900
+ 51 2338
= 2339 772
= 2338 1
+ 2326 64
+ 51 2342
+ 2331 1900
+ 51 2344
= 2345 772
= 2344 1
+ 2325 64
+ 51 2348
+ 2330 1900
+ 51 2350
= 2351 772
= 2350 1
+ 1882 64
+ 51 2354
+ 1901 1900
+ 51 2356
= 2357 772
= 2356 1
+ 5 2021
+ 17 1900
+ 17 2361
= 2362 25
refl 2360
law 2364
subst 2363 2021 1999 2022 2365
spec 2228 64 2234
subst 2359 2360 2000 2366 2367
subst 2359 2000 1883 2011 2368
refl 2355
law 2370
subst 2358 2354 1883 2369 2371
+ 2330 1
+ 51 2226
= 2373 2374
spec 795 1882 796
spec 2375 64 2376
subst 2353 2355 2119 2372 2377
refl 2349
law 2379
subst 2352 2348 2119 2378 2380
+ 2331 1
+ 51 2373
= 2382 2383
spec 795 2325 796
spec 2384 64 2385
subst 2347 2349 2120 2381 2386
refl 2343
law 2388
subst 2346 2342 2120 2387 2389
+ 2332 1
+ 51 2382
= 2391 2392
spec 795 2326 796
spec 2393 64 2394
subst 2341 2343 2121 2390 2395
refl 2337
law 2397
subst 2340 2336 2121 2396 2398
+ 2333 1
+ 51 2391
= 2400 2401
spec 795 2327 796
spec 2402 64 2403
subst 2335 2337 2122 2399 2404
+ 2328 59
+ 2333 69
= 2407 2400
refl 2406
law 2409
subst 2408 59 64 2032 2410
= 1878 2036
= 1877 1
+ 51 1231
+ 51 2414
+ 2415 1882
+ 2415 1901
= 2417 1
+ 2414 1882
+ 51 2419
+ 2414 1901
+ 51 2421
= 2422 772
= 2421 1
+ 1231 1882
+ 51 2425
+ 1231 1901
+ 51 2427
= 2428 772
spec 1233 1882 1234
refl 2426
law 2431
subst 2429 2425 2326 2430 2432
+ 2414 1
+ 51 1232
= 2434 2435
spec 795 1231 796
spec 2436 1882 2437
subst 2424 2426 2327 2433 2438
refl 2420
law 2440
subst 2423 2419 2327 2439 2441
+ 2415 1
+ 51 2434
= 2443 2444
spec 795 2414 796
spec 2445 1882 2446
subst 2418 2420 2328 2442 2447
+ 2415 1865
+ 2415 1876
= 2450 2443
= 1876 1
* 1231 17
= 2453 1
* 51 17
+ 2455 2455
= 2456 1
+ 17 2455
= 2458 25
spec 56 5 651
refl 2300
law 2461
subst 2459 1176 5 2460 2462
+ 1 2455
= 2456 2464
refl 2297
law 2466
subst 2465 1176 5 2460 2467
subst 2457 2300 1882 2463 2468
spec 2310 5 2311
subst 2454 2297 1882 2469 2470
= 1876 2029
refl 1865
law 2473
subst 2472 1133 1231 1249 2474
subst 2452 2294 1882 2471 2475
refl 2449
law 2477
subst 2451 1865 1882 2476 2478
+ 1 1876
= 1877 2480
= 1864 1
+ 2414 51
= 2483 1
+ 1231 51
+ 51 2485
= 2486 772
spec 1233 51 1234
refl 2486
law 2489
subst 2487 2485 2414 2488 2490
spec 2436 51 2437
subst 2484 2486 2415 2491 2492
s 2414
= 1 2483
+ 2414 0
s 2496
= 2497 129
add0 2414
law 2499
refl 2497
law 2501
subst 2498 2496 2414 2500 2502
addS 2414 0
law 2504
subst 2484 2497 2494 2503 2505
refl 2483
law 2507
subst 2495 2483 2494 2506 2508
= 1864 129
= 1863 1
s 1231
= 1 2485
= 2485 1
+ 1231 0
s 2515
= 2516 129
add0 1231
law 2518
refl 2516
law 2520
subst 2517 2515 1231 2519 2521
addS 1231 0
law 2523
subst 2514 2516 2512 2522 2524
refl 2485
law 2526
subst 2513 2485 2512 2525 2527
= 1863 129
refl 1863
law 2530
subst 2529 1133 1231 1249 2531
subst 2511 2512 2485 2528 2532
subst 2511 2485 2414 2488 2533
refl 1864
law 2535
subst 2510 1863 2414 2534 2536
subst 2482 2494 2483 2509 2537
subst 2482 2483 2415 2493 2538
refl 1866
law 2540
subst 2481 1864 2415 2539 2541
subst 2413 2449 2416 2479 2542
subst 2413 2416 2328 2448 2543
refl 1867
law 2545
subst 2412 1866 2328 2544 2546
subst 2324 2406 2329 2411 2547
subst 2324 2329 2122 2405 2548
refl 1869
law 2550
subst 2323 1867 2122 2549 2551
subst 2118 2289 2124 2321 2552
subst 2118 2124 1889 2288 2553
refl 2115
law 2555
subst 2117 1869 1889 2554 2556
+ 1 1879
= 1880 2558
= 475 1
= 475 2
= 474 1
= 474 1643
refl 1861
law 2564
subst 2563 758 0 846 2565
subst 2562 1637 148 1642 2566
subst 2562 148 0 659 2567
refl 1862
law 2569
subst 2561 1861 0 2568 2570
subst 2560 148 0 659 2571
refl 1870
law 2573
subst 2559 1862 0 2572 2574
subst 1881 2115 1892 2557 2575
subst 1881 1892 1889 1893 2576
subst 1881 1889 1873 2114 2577
mp 1874 1875 2578
intro 2579
intro 2580
mp 484 651 2581
mp 488 651 1838
intro 2583
dne 2584
mp 420 1835 2585
intro 2586
mp 485 651 1326
intro 2588
dne 2589
mp 241 1323 2590
intro 2591
mp 486 2592 651
intro 2593
dne 2594
intro 2595
mp 487 651 2596
mp 489 2587 2597
intro 2598
mp 490 2599 651
intro 2600
dne 2601
intro 2602
mp 500 651 2603
+ 1544 0
= 2605 1541
spec 518 0 651
+ 429 0
= 2608 1
= 1 426
subst 2610 1541 0 1653 1651
= 2608 681
refl 2605
law 2613
subst 2612 1544 0 1631 2614
subst 2609 148 0 659 2615
subst 2609 0 1541 2611 2616
mp 2606 2607 2617
intro 2618
intro 2619
mp 521 651 2620
mp 525 651 1081
intro 2622
dne 2623
mp 168 1078 2624
intro 2625
= 148 209
= 1009 407
imp 2628 83
all 2629
imp 2630 83
spec 1020 209 1021
= 1297 209
spec 2629 779 651
= 1 407
= 407 1
= 407 2
refl 209
law 2638
subst 2637 208 1154 1618 2639
subst 2636 1676 1154 1677 2640
subst 2635 209 1154 2641 2639
subst 1810 1154 209 2642 1823
mp 2633 2634 2643
intro 2644
mp 2631 2632 2645
spec 1053 209 1054
spec 1061 209 1070
mp 1059 2648 1072
mp 2631 2649 2645
mp 411 2647 2650
mp 505 2651 651
mp 2627 2646 2652
intro 2653
mp 505 651 651
intro 2655
intro 2656
mp 522 651 2657
intro 2658
dne 2659
mp 505 2654 2660
intro 2661
mp 523 2662 651
intro 2663
dne 2664
intro 2665
mp 524 651 2666
mp 526 2626 2667
intro 2668
mp 527 2669 651
intro 2670
dne 2671
intro 2672
mp 533 651 2673
+ 1539 173
+ 0 2675
+ 2676 1141
+ 174 1666
+ 0 2678
= 2677 2679
spec 542 1141 651
+ 462 1671
= 2682 1
= 1 459
= 459 1
= 459 2
= 458 1
+ 0 1666
+ 0 444
= 2689 2
refl 2688
law 2691
subst 2690 1666 1154 1752 2692
+ 1 444
= 458 2694
refl 2678
law 2696
subst 2695 174 0 665 2697
subst 2687 2688 1676 2693 2698
subst 2687 1676 1154 1677 2699
refl 2679
law 2701
subst 2686 2678 1154 2700 2702
subst 2685 1676 1154 1677 2703
subst 2684 2679 1154 2704 2702
= 2682 1776
= 462 1
= 462 2
= 461 1
= 461 735
refl 2675
law 2711
subst 2710 1539 0 1622 2712
subst 2709 730 148 734 2713
subst 2709 148 0 659 2714
refl 2676
law 2716
subst 2708 2675 0 2715 2717
subst 2707 148 0 659 2718
refl 2677
law 2720
subst 2706 2676 0 2719 2721
subst 2683 1228 1676 1775 2722
subst 2683 1676 1154 1677 2723
subst 2683 1154 2679 2705 2724
mp 2680 2681 2725
intro 2726
intro 2727
mp 545 651 2728
mp 549 651 1461
intro 2730
dne 2731
mp 223 1458 2732
intro 2733
mp 546 651 2657
intro 2735
dne 2736
mp 505 2654 2737
intro 2738
mp 547 2739 651
intro 2740
dne 2741
intro 2742
mp 548 651 2743
mp 550 2734 2744
intro 2745
mp 551 2746 651
intro 2747
dne 2748
intro 2749
mp 557 651 2750
+ 1539 758
+ 0 2752
+ 2753 1869
+ 174 1871
+ 0 2755
= 2754 2756
spec 566 1869 651
+ 495 1879
= 2759 1
= 1 492
= 492 1
= 492 2
= 491 1
+ 0 1871
+ 0 477
= 2766 2
refl 2765
law 2768
subst 2767 1871 1889 2104 2769
+ 1 477
= 491 2771
refl 2755
law 2773
subst 2772 174 0 665 2774
subst 2764 2765 1892 2770 2775
subst 2764 1892 1889 1893 2776
refl 2756
law 2778
subst 2763 2755 1889 2777 2779
subst 2762 1892 1889 1893 2780
subst 2761 2756 1889 2781 2779
= 2759 2558
= 495 1
= 495 2
= 494 1
= 494 884
refl 2752
law 2788
subst 2787 1539 0 1622 2789
subst 2786 878 148 883 2790
subst 2786 148 0 659 2791
refl 2753
law 2793
subst 2785 2752 0 2792 2794
subst 2784 148 0 659 2795
refl 2754
law 2797
subst 2783 2753 0 2796 2798
subst 2760 2115 1892 2557 2799
subst 2760 1892 1889 1893 2800
subst 2760 1889 2756 2782 2801
mp 2757 2758 2802
intro 2803
intro 2804
mp 569 2751 2805
intro 2806
mp 572 2729 2807
intro 2808
mp 575 2674 2809
intro 2810
mp 578 2621 2811
intro 2812
mp 581 2604 2813
intro 2814
mp 584 2582 2815
intro 2816
mp 587 1860 2817
intro 2818
mp 590 1800 2819
intro 2820
mp 593 1662 2821
intro 2822
mp 596 1538 2823
intro 2824
mp 599 1483 2825
intro 2826
mp 602 1429 2827
intro 2828
mp 605 1381 2829
intro 2830
mp 608 1359 2831
intro 2832
mp 611 1343 2833
intro 2834
mp 614 1281 2835
intro 2836
mp 617 1130 2837
intro 2838
mp 620 1006 2839
intro 2840
mp 623 955 2841
intro 2842
mp 626 905 2843
intro 2844
mp 629 866 2845
intro 2846
mp 632 756 2847
intro 2848
mp 635 721 2849
intro 2850
mp 638 691 2851
intro 2852
gen 2853
gen 2854
intro 2855
= 118 17
imp 2857 83
all 2858
imp 2859 83
spec 115 5 651
s 96
+ 2862 1
= 2863 17
imp 2864 83
all 2865
imp 2866 83
= 2863 5
imp 2868 83
all 2869
imp 2870 83
imp 92 2871
imp 2867 2872
v n4
s 2874
+ 2875 1
= 2876 17
imp 2877 83
all 2878
imp 2879 83
= 2876 5
imp 2881 83
all 2882
imp 2883 83
imp 92 2884
imp 2880 2885
all 2886
spec 109 6 651
spec 2887 1 2888
spec 2873 5 2889
= 17 1
imp 2891 83
imp 2892 2871
imp 105 2893
spec 138 5 651
spec 2894 1 2895
mp 92 2896 651
mp 123 2897 651
mp 122 2890 2898
mp 143 2899 651
mp 2860 2861 2900
intro 2901
dne 2902
intro 2903
intro 2904
gen 2905
gen 2906
mp 147 2856 2907
intro 2908
spec 134 1 651
mp 128 2910 651
= 2876 96
imp 2912 83
all 2913
imp 2914 83
spec 2913 1 651
+ 2875 5
= 2917 1
= 1 96
+ 2874 17
= 1 2920
refl 2229
law 2922
subst 2921 2229 17 651 2923
refl 17
law 2925
subst 2919 17 2229 2924 2926
+ 2874 1
= 2917 2928
= 1 17
refl 5
law 2931
subst 2930 5 129 651 2932
+ 1 96
+ 51 2934
+ 96 129
+ 2874 6
= 1 2937
= 2937 1
+ 96 772
+ 2874 779
= 2941 1
+ 51 97
+ 2874 5
+ 51 2944
= 2945 772
+ 1 2874
= 2928 2947
spec 15 96 651
spec 2948 1 2949
refl 2943
law 2951
subst 2946 97 2934 2950 2952
+ 2874 772
+ 51 2928
= 2954 2955
v n5
+ 2957 8
+ 2957 1
+ 5 2959
= 2958 2960
all 2961
spec 34 96 651
spec 2962 51 2963
spec 2956 1 2964
subst 2942 2943 2935 2953 2965
= 2937 2928
refl 2936
law 2968
subst 2967 129 772 837 2969
subst 2939 2940 2935 2966 2970
subst 2938 2936 2935 2971 2969
+ 51 96
+ 2973 1
+ 51 2874
+ 2975 5
= 2976 1
+ 2975 1
= 2978 2955
spec 795 96 796
spec 2979 1 2980
subst 2977 2943 2935 2953 2981
= 2917 13
= 2875 1
+ 96 51
spec 2948 51 2949
+ 2874 51
= 1 2987
= 2987 1
+ 96 0
s 2990
+ 2874 0
s 2992
= 2993 129
add0 96
law 2995
refl 2991
law 2997
subst 2994 2990 96 2996 2998
addS 96 0
law 3000
subst 2989 2991 2862 2999 3001
refl 2985
law 3003
subst 2988 2985 2862 3002 3004
subst 2984 2985 2973 2986 3005
refl 2863
law 3007
subst 2983 2862 2973 3006 3008
subst 2918 2974 2935 2982 3009
subst 2918 2935 2936 2972 3010
subst 2929 129 5 2933 3011
subst 2918 2229 17 2927 3012
mp 2864 2916 3013
intro 3014
mp 2915 651 3015
intro 3016
gen 3017
mp 132 2911 3018
intro 3019
dne 3020
mp 2867 651 3021
intro 3022
= 96 1
= 96 97
= 1 5
refl 1
law 3027
subst 3026 1 0 651 3028
= 1 2990
add0 17
law 3031
refl 1599
law 3033
subst 3030 1599 17 3032 3034
subst 3025 0 1 3029 3035
subst 3024 25 5 651 3036
mp 37 651 3037
intro 3038
dne 3039
mp 2867 651 3040
intro 3041
mp 128 3023 3042
intro 3043
dne 3044
mp 2867 651 3045
intro 3046
gen 3047
mp 91 651 3048
intro 3049
dne 3050
intro 3051
intro 3052
gen 3053
gen 3054
mp 139 2909 3055
intro 3056
= 129 0
imp 3058 83
= 6 129
imp 3060 83
all 3061
imp 3062 83
imp 3059 3063
imp 134 3064
all 3065
= 0 0
imp 3067 83
= 0 129
imp 3069 83
all 3070
imp 3071 83
imp 3068 3072
ind 134
refl 0
law 3075
mp 3067 651 3076
intro 3077
dne 3078
intro 3079
mp 3073 3074 3080
= 129 129
spec 3061 1 651
refl 129
law 3084
mp 3082 3083 3085
intro 3086
intro 3087
intro 3088
gen 3089
mp 3066 3081 3090
mp 135 3057 3091
intro 3092
mp 122 2890 651
spec 94 1 651
spec 93 5 3095
subst 2930 5 1 651 2932
mp 3026 3096 3097
mp 143 3094 3098
mp 2860 2861 3099
intro 3100
intro 3101
gen 3102
gen 3103
mp 126 3093 3104
intro 3105
nz 1
law 3107
+ 5 129
= 3109 823
+ 1 6
= 3111 681
= 6 0
imp 3112 3113
+ 1 117
= 3115 13
= 117 5
imp 3116 3117
all 3118
spec 46 129 651
spec 3119 0 3120
spec 3114 5 3121
+ 17 6
= 3123 1
+ 117 5
= 3125 1
= 1 1599
refl 823
law 3128
subst 3127 823 5 1603 3129
subst 3126 5 823 3130 651
+ 51 13
= 1 3125
+ 1561 5
= 3134 1
+ 51 18
= 3136 772
refl 793
law 3138
subst 3137 8 13 2217 3139
spec 1575 1 1576
subst 3135 793 3132 3140 3141
= 3125 13
refl 7
law 3144
subst 3143 6 779 1613 3145
subst 3126 792 3132 3142 3146
subst 3133 7 3132 3147 3145
+ 17 779
= 3149 1
+ 17 772
= 3151 1574
spec 2008 51 2009
spec 3152 1 3153
subst 3150 793 3132 3140 3154
= 3123 25
refl 3109
law 3157
subst 3156 129 772 837 3158
subst 3124 1944 3132 3155 3159
subst 3124 3132 7 3148 3160
subst 3124 7 823 3131 3161
mp 3110 3122 3162
mp 3058 3108 3163
mp 83 651 3164
intro 3165
gen 3166
mp 113 651 3167
intro 3168
dne 3169
intro 3170
gen 3171
mp 116 3106 3172
intro 3173
= 2928 17
imp 3175 83
all 3176
imp 3177 83
= 2959 96
imp 3179 83
all 3180
imp 3181 83
+ 2874 8
= 3183 17
spec 3180 8 651
+ 2957 18
= 3186 1
= 1 2944
refl 97
law 3189
subst 3188 97 17 651 3190
subst 2919 17 97 3191 2926
= 3186 13
= 1 2874
+ 2957 17
= 1 3195
refl 2944
law 3197
subst 3196 2944 96 651 3198
refl 96
law 3200
subst 3194 96 2944 3199 3201
+ 5 2874
+ 1 3203
+ 2944 1
+ 3195 5
= 1 3206
= 3206 1
+ 3203 1
+ 17 2957
+ 3210 5
= 3211 1
+ 5 2947
spec 32 2874 2201
+ 5 2928
+ 2957 5
+ 17 3216
= 3217 25
+ 1 2957
= 2959 3219
spec 15 2874 651
spec 3220 1 3221
refl 3215
law 3223
subst 3218 2928 2947 3222 3224
+ 3210 1
+ 17 2959
= 3226 3227
spec 2232 2874 2233
spec 3228 1 3229
subst 3212 3215 3213 3225 3230
subst 3212 3213 3204 3214 3231
= 3206 13
spec 3220 5 3221
refl 3205
law 3235
subst 3233 2944 3203 3234 3236
subst 3208 3209 3204 3232 3237
subst 3207 3205 3204 3238 3236
+ 2874 13
+ 2957 2192
= 3241 1
+ 1 2944
+ 5 3195
= 3244 8
refl 3243
law 3246
subst 3245 2944 3203 3234 3247
v n6
+ 3249 8
+ 3249 1
+ 5 3251
= 3250 3252
all 3253
spec 34 2874 651
spec 3254 1 3255
spec 2961 5 3256
subst 3242 3243 3204 3248 3257
= 3186 2959
refl 3183
law 3260
subst 3259 8 13 2217 3261
subst 3187 3240 3204 3258 3262
subst 3187 3204 3205 3239 3263
subst 3193 2944 96 3202 3264
subst 3187 97 17 3192 3265
mp 3184 3185 3266
intro 3267
mp 3182 651 3268
intro 3269
gen 3270
mp 100 651 3271
intro 3272
dne 3273
mp 3178 651 3274
intro 3275
gen 3276
mp 100 651 3277
intro 3278
dne 3279
intro 3280
intro 3281
gen 3282
gen 3283
gen 3284
mp 110 3174 3285
intro 3286
= 823 1
spec 90 0 651
= 1599 1
subst 3290 5 1 651 1603
mp 3288 3289 3291
intro 3292
intro 3293
gen 3294
gen 3295
mp 95 3287 3296
intro 3297
= 782 129
spec 84 51 651
= 1 6
subst 3301 129 772 837 3085
subst 821 772 129 3302 788
mp 3299 3300 3303
intro 3304
gen 3305
mp 87 3298 3306
intro 3307
+ 96 17
* 3309 5
= 3310 1
* 1 18
* 5 3309
= 3313 1
+ 2029 64
* 5 96
+ 3316 1900
= 3317 1
+ 70 64
+ 2046 1900
+ 2046 1
= 3320 3321
spec 66 1 651
spec 65 5 3323
refl 3319
law 3325
subst 3322 64 59 3324 3326
+ 1 1900
= 3317 3328
spec 65 17 3323
refl 3315
law 3331
subst 3329 2029 70 3330 3332
subst 3318 3319 77 3327 3333
* 5 97
+ 3316 59
= 3335 3336
spec 74 1 651
spec 73 17 3338
spec 3337 5 3339
subst 3314 3315 77 3334 3340
* 3309 1
* 1 3309
= 3342 3343
spec 66 18 651
spec 3344 1 3345
subst 3311 3312 77 3341 3346
gen 3347
gen 3348
gen 3349
mp 81 3308 3350
intro 3351
* 17 3109
* 17 129
+ 69 3354
= 3353 3355
imp 72 3356
all 3357
* 5 681
* 5 0
+ 59 3360
= 3359 3361
ind 72
* 17 823
= 3364 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 3368 3369
* 17 0
= 1 3371
mul0 5
law 3373
refl 3360
law 3375
subst 3372 3360 0 3374 3376
refl 3367
law 3378
subst 3370 0 3360 3377 3379
= 1 3368
add0 59
law 3382
subst 3381 3367 59 3383 3379
subst 3366 3367 3361 3380 3384
= 3364 70
refl 3359
law 3387
subst 3386 681 1 827 3388
subst 3365 59 3361 3385 3389
mp 3362 3363 3390
* 96 3123
= 3392 1
* 17 9
s 18
* 96 3395
= 3396 1
+ 68 17
* 96 18
+ 3399 96
= 3400 1
+ 71 17
* 96 17
+ 3403 2046
+ 3404 96
= 3405 1
+ 70 17
+ 69 3407
+ 2046 96
+ 3403 3409
+ 3403 1
= 3410 3411
* 96 6
= 1 3413
mulS 17 1
law 3415
refl 3354
law 3417
subst 3414 3354 3407 3416 3418
refl 3408
law 3420
subst 3412 3407 3354 3419 3421
+ 3404 1
+ 3403 3321
= 3423 3424
* 2874 96
+ 3426 5
+ 3427 1
+ 3426 8
= 3428 3429
all 3430
spec 23 69 651
spec 3431 70 3432
spec 3425 17 3433
subst 3406 3408 3355 3422 3434
= 3400 2934
refl 3398
law 3437
subst 3436 68 71 651 3438
subst 3401 3402 3355 3435 3439
mulS 17 8
law 3441
subst 3397 3398 3355 3440 3442
= 3392 2047
addS 5 1
law 3445
refl 3353
law 3447
subst 3444 3109 9 3446 3448
subst 3393 3394 3355 3443 3449
intro 3450
gen 3451
mp 3358 3391 3452
gen 3453
gen 3454
mp 75 3352 3455
intro 3456
* 5 129
* 129 5
= 3458 3459
imp 65 3460
all 3461
= 1558 48
ind 65
= 3360 1
* 0 5
= 1 3466
spec 49 1 651
refl 48
law 3469
subst 3467 48 0 3468 3470
mul0 1
law 3472
subst 3465 0 48 3471 3473
mp 3463 3464 3474
* 17 6
= 3476 1
+ 59 5
+ 69 17
= 3479 1
* 6 17
= 1 3481
spec 62 1 651
spec 61 5 3483
refl 3459
law 3485
subst 3482 3459 1999 3484 3486
= 3479 42
refl 3478
law 3489
subst 3488 59 64 651 3490
subst 3480 1999 3459 3487 3491
mulS 5 1
law 3493
subst 3477 3478 3459 3492 3494
intro 3495
gen 3496
mp 3462 3475 3497
gen 3498
mp 67 3457 3499
intro 3500
* 6 129
+ 3458 129
= 3502 3503
imp 61 3504
all 3505
* 129 0
+ 1558 0
= 3507 3508
ind 61
* 6 0
= 3511 1
= 0 1
+ 3360 0
= 1 3514
add0 1558
law 3516
refl 3508
law 3518
subst 3515 3508 1558 3517 3519
= 1 3360
refl 1558
law 3522
subst 3521 1558 0 3473 3523
subst 3513 1558 3508 3520 3524
mul0 129
law 3526
subst 3512 0 3508 3525 3527
mp 3509 3510 3528
* 117 6
= 3530 1
+ 58 6
* 117 5
+ 3533 117
= 3534 1
+ 60 6
+ 69 5
+ 3537 117
= 3538 1
+ 60 5
s 3540
+ 3537 17
s 3542
= 3543 1
+ 3478 1
s 3545
+ 3479 5
s 3547
= 3548 1
+ 3478 129
+ 3479 6
= 3551 3111
= 1 3476
refl 3458
law 3554
subst 3553 3458 3478 3494 3555
refl 3550
law 3557
subst 3552 3478 3458 3556 3558
= 1 3551
addS 3478 1
law 3561
subst 3560 3550 3546 3562 3558
subst 3549 3550 3503 3559 3563
= 3543 129
+ 3537 1
+ 3369 5
= 3566 3567
+ 3403 5
+ 3569 1
+ 3411 5
= 3570 3571
all 3572
spec 29 59 651
spec 3573 1 3574
spec 3568 5 3575
refl 3541
law 3577
subst 3565 3540 3545 3576 3578
subst 3544 3546 3503 3564 3579
addS 60 5
law 3581
subst 3539 3541 3503 3580 3582
= 3534 3115
refl 3532
law 3585
subst 3584 58 60 651 3586
subst 3535 3536 3503 3583 3587
mulS 6 1
law 3589
subst 3531 3532 3503 3588 3590
intro 3591
gen 3592
mp 3506 3529 3593
gen 3594
mp 63 3501 3595
intro 3596
* 51 129
= 3598 129
imp 56 3599
all 3600
= 269 0
ind 56
mp 3602 3603 916
* 51 6
= 3605 1
+ 55 51
+ 1176 51
= 3608 1
+ 55 0
s 3610
+ 1176 0
s 3612
= 3613 1
s 55
s 1176
= 3616 129
refl 3615
law 3618
subst 3617 55 1 651 3619
= 3613 129
add0 55
law 3622
refl 3611
law 3624
subst 3621 3610 55 3623 3625
subst 3614 3615 129 3620 3626
addS 55 0
law 3628
subst 3609 3611 129 3627 3629
mulS 51 1
law 3631
subst 3606 3607 129 3630 3632
intro 3633
gen 3634
mp 3601 3604 3635
mp 57 3597 3636
intro 3637
= 1704 1
+ 1558 1
+ 3360 5
= 3641 1
spec 3 1 651
= 3641 13
refl 3640
law 3645
subst 3644 1558 0 3473 3646
subst 3642 2 1 3643 3647
mulS 1 0
law 3649
subst 3639 3640 1 3648 3650
gen 3651
mp 54 3638 3652
intro 3653
* 0 129
= 3655 0
imp 49 3656
all 3657
= 174 0
ind 49
mp 3659 3660 665
* 0 6
= 3662 1
+ 48 0
+ 3466 0
= 3665 1
add0 48
law 3667
subst 3666 48 0 651 3668
mulS 0 1
law 3670
subst 3663 3664 0 3669 3671
intro 3672
gen 3673
mp 3658 3661 3674
mp 50 3654 3675
intro 3676
= 97 25
= 96 17
imp 3678 3679
= 2928 8
= 2874 5
imp 3681 3682
all 3683
spec 40 17 651
spec 3684 5 3685
spec 3680 1 3686
= 2229 1
+ 5 96
= 3689 1
spec 14 5 787
subst 3690 13 8 3691 651
= 97 2934
spec 15 17 651
spec 3693 1 3694
subst 3688 42 8 3692 3695
mp 36 3687 3696
intro 3697
gen 3698
gen 3699
gen 3700
mp 47 3677 3701
intro 3702
+ 17 129
= 3704 3109
imp 3705 37
imp 38 3706
all 3707
= 823 681
imp 3709 88
ind 38
subst 3290 681 1 827 651
subst 2891 823 1 3712 3130
intro 3713
mp 3710 3711 3714
s 25
= 3716 9
inj 25 8
law 3718
s 2229
= 3720 1
+ 96 6
= 3722 1
subst 3723 3109 9 3446 651
= 1 3722
addS 17 1
law 3726
refl 3704
law 3728
subst 3725 3704 3716 3727 3729
subst 3721 3704 9 3724 3730
mp 3717 3719 3731
mp 36 651 3732
intro 3733
intro 3734
gen 3735
mp 3708 3715 3736
gen 3737
gen 3738
mp 41 3703 3739
intro 3740
+ 96 18
= 3742 1
+ 3309 5
= 3744 1
+ 2192 1
+ 17 96
+ 3747 1
+ 17 97
= 3748 3749
spec 2232 17 2233
spec 3750 1 3751
= 3744 13
spec 3693 5 3694
refl 19
law 3755
subst 3753 18 2192 3754 3756
subst 3745 3746 31 3752 3757
= 1 3744
+ 3309 1
+ 96 25
= 3760 3761
= 3205 3183
all 3763
spec 23 17 651
spec 3764 5 3765
spec 3762 1 3766
subst 3759 19 20 3767 3756
subst 3743 19 31 3758 3768
gen 3769
gen 3770
gen 3771
mp 35 3741 3772
intro 3773
+ 17 13
+ 2229 17
= 1 3776
spec 3764 1 3765
spec 2231 5 3778
refl 26
law 3780
subst 3777 26 3775 3779 3781
= 3742 97
refl 20
law 3784
subst 3783 8 13 2217 3785
subst 3743 3775 26 3782 3786
subst 3745 20 26 3787 3767
gen 3788
gen 3789
gen 3790
mp 30 3774 3791
intro 3792
+ 18 129
+ 17 3109
= 3794 3795
imp 21 3796
all 3797
+ 8 0
+ 5 681
= 3799 3800
ind 21
+ 18 0
= 3803 1
= 18 25
= 1 823
refl 681
law 3807
subst 3806 681 1 827 3808
refl 8
law 3810
subst 3805 1 681 3809 3811
add0 8
law 3813
subst 3804 8 3800 3812 3814
mp 3801 3802 3815
+ 3309 6
= 3817 1
s 19
s 3744
= 3820 1
s 20
s 3742
= 3823 1
+ 17 9
+ 96 3395
= 3826 97
= 1 3123
subst 3828 3109 9 3446 3158
refl 3825
law 3830
subst 3827 9 3109 3829 3831
= 1 3826
addS 17 8
law 3834
subst 3833 3825 3822 3835 3831
subst 3824 3825 3795 3832 3836
= 3820 129
refl 3819
law 3839
subst 3838 19 20 651 3840
subst 3821 3822 3795 3837 3841
addS 18 1
law 3843
subst 3818 3819 3795 3842 3844
intro 3845
gen 3846
mp 3798 3816 3847
gen 3848
gen 3849
mp 24 3793 3850
intro 3851
+ 129 5
= 3109 3853
imp 14 3854
all 3855
= 681 2
ind 14
+ 0 5
= 1 3859
refl 2
law 3861
subst 3860 2 1 3643 3862
subst 3288 1 2 3863 827
mp 3857 3858 3864
= 3395 1
s 13
+ 6 17
= 1 3868
spec 11 1 651
spec 10 5 3870
refl 3853
law 3872
subst 3869 3853 3867 3871 3873
= 3395 129
refl 9
law 3876
subst 3875 8 13 651 3877
subst 3866 3867 3853 3874 3878
subst 3124 9 3853 3879 3446
intro 3880
gen 3881
mp 3856 3865 3882
gen 3883
mp 16 3852 3884
intro 3885
+ 6 129
s 3109
= 3887 3888
imp 10 3889
all 3890
+ 129 0
= 3892 822
ind 10
+ 6 0
= 3895 1
subst 3060 1 681 3809 3085
add0 129
law 3898
subst 3896 129 822 3897 3899
mp 3893 3894 3900
+ 117 6
= 3902 1
s 7
s 3125
= 3905 1
s 9
s 3395
= 3908 129
refl 3907
law 3910
subst 3909 9 3109 3829 3911
= 3905 129
refl 3904
law 3914
subst 3913 7 9 651 3915
subst 3906 3907 3888 3912 3916
addS 6 1
law 3918
subst 3903 3904 3888 3917 3919
intro 3920
gen 3921
mp 3891 3901 3922
gen 3923
mp 12 3886 3924
intro 3925
+ 0 129
= 3927 129
imp 3 3928
all 3929
= 148 0
ind 3
mp 3931 3932 659
+ 0 6
= 3934 1
s 2
s 3859
= 3937 129
refl 3936
law 3939
subst 3938 2 1 651 3940
addS 0 1
law 3942
subst 3935 3936 129 3941 3943
intro 3944
gen 3945
mp 3930 3933 3946
mp 4 3926 3947"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + (0 * 0)))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + (0 * 0)))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ 0))))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * 0)))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0)))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0))))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1))))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * 0)))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0)))) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, (((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ 0))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ 0) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ 0) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))))) → False)) → False)) → ((((((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)))) → False)) → False)) → ((((((((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)) → False)) → False) → False)) → False) → False) → ((((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0)) → False)) → False) → (((∀ n2 : Nat, ((((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0)) → False)) → False) → False)) → False)) → ((∀ n2 : Nat, ((((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + (0 * 0)))))) ∧ ((((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + (0 * 0)))))) ∧ ((((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ 0))))))) ∧ ((((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + (0 * 0)))))) ∧ ((((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + (0 * (Nat.succ (Nat.succ n1)))))))) ∧ ((((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * 0)))))) ∧ ((((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)))))) ∧ ((((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0)))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0))))))) ∧ ((((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0))) + n2) = (0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0)))))) ∧ ((((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0)))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1))))) + n2) = (0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1)))))))) ∧ ((((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ 0) * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * 0)))))) ∧ ((((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ 0) * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)))))) ∧ ((((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ 0))))))) ∧ ((((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ 0) * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ 0) * 0)))))) ∧ ((((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ 0) * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + ((Nat.succ 0) * (Nat.succ (Nat.succ n1)))))))) ∧ ((((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0)))))) ∧ ((((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0)))))) ∧ ((((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0)))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0))))))) ∧ ((((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0)))))) ∧ ((((((∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n0))))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, ((((Nat.succ (Nat.succ n0)) + 0) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0))))) → (∃ n2 : Nat, (((0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))))) + n2) = (0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1)))))))) ∧ ((((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * 0))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * 0)))))) ∧ ((((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ 0))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ 0) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ 0)) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ 0)) + ((Nat.succ (Nat.succ n0)) * 0)))))) ∧ ((((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ 0) + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ 0)))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ 0))))))) ∧ ((((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = (0 + (Nat.succ (Nat.succ n1)))))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + 0) + n2) = (0 + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1))) + (0 * 0))) + n2) = (0 + ((0 * (Nat.succ (Nat.succ n1))) + ((Nat.succ (Nat.succ n0)) * 0)))))) ∧ (((((∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n0))) + n2) = (0 + 0))) ∧ (∃ n2 : Nat, (((0 + (Nat.succ (Nat.succ n1))) + n2) = (0 + 0)))) → False) → ((∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (∃ n2 : Nat, (((0 + 0) + n2) = ((Nat.succ (Nat.succ n1)) + 0))))) → (∃ n2 : Nat, (((0 + (((Nat.succ (Nat.succ n0)) * 0) + (0 * (Nat.succ (Nat.succ n1))))) + n2) = (0 + ((0 * 0) + ((Nat.succ (Nat.succ n0)) * (Nat.succ (Nat.succ n1)))))))))))))))))))))))))))))))))) :=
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
