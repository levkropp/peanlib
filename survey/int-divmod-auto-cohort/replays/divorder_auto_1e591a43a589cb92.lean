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



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace Peanis.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end Peanis.ReplayBlock


namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
v n9
+ 0 1
s 2
v n0
+ 3 4
v n10
+ 0 6
= 5 7
bot
imp 8 9
all 10
imp 11 9
v n6
+ 13 0
s 14
+ 15 4
v n5
+ 17 0
= 16 18
imp 19 9
all 20
imp 21 9
v n11
v n8
v n3
* 24 25
v n2
* 1 27
+ 26 28
+ 23 29
* 1 25
* 24 27
+ 31 32
+ 6 33
= 30 34
v n7
v n4
v n1
* 37 38
* 17 4
+ 39 40
+ 36 41
* 17 38
* 37 4
+ 43 44
+ 13 45
= 42 46
+ 37 38
+ 48 4
+ 25 27
= 49 50
imp 51 9
all 52
imp 53 9
* 24 6
* 36 1
+ 55 56
v n12
* 17 58
* 13 23
+ 59 60
+ 57 61
+ 62 4
* 36 6
* 24 1
+ 64 65
* 13 58
* 17 23
+ 67 68
+ 66 69
= 63 70
imp 71 9
all 72
imp 73 9
imp 54 74
imp 74 54
imp 76 9
imp 75 77
imp 78 9
imp 47 79
imp 35 80
imp 22 81
imp 12 82
all 83
all 84
all 85
all 86
all 87
all 88
all 89
all 90
all 91
all 92
all 93
all 94"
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 8 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 2 5
imp 91 86
all 92
imp 93 86
all 94
= 8 6
imp 96 86
all 97
imp 98 86
all 99
= 5 1
= 25 5
imp 102 86
all 103
imp 104 86
imp 101 105
all 106
all 107
v n3
+ 109 1
= 110 17
imp 111 86
all 112
imp 113 86
= 110 5
imp 115 86
all 116
imp 117 86
imp 105 118
imp 114 119
all 120
all 121
all 122
v n4
+ 124 1
= 125 109
imp 126 86
all 127
imp 128 86
* 124 17
+ 130 1
* 109 5
= 131 132
imp 133 86
all 134
imp 135 86
imp 105 136
imp 129 137
all 138
all 139
all 140
all 141
+ 109 5
+ 143 1
= 144 18
imp 145 86
all 146
imp 147 86
imp 148 114
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 86
all 156
imp 157 86
imp 105 158
all 159
all 160
= 7 5
imp 162 86
all 163
imp 164 86
imp 165 86
all 166
= 154 5
imp 168 86
all 169
imp 170 86
imp 101 86
imp 171 172
all 173
all 174
= 1 0
imp 176 86
s 1
= 5 178
imp 179 86
all 180
imp 181 86
imp 177 182
all 183
imp 105 86
= 8 17
imp 186 86
all 187
imp 188 86
imp 185 189
all 190
all 191
imp 172 171
imp 105 193
all 194
all 195
imp 189 101
imp 105 197
all 198
all 199
= 8 0
imp 201 176
all 202
all 203
* 17 178
* 5 178
= 205 206
imp 207 37
imp 114 208
all 209
all 210
all 211
all 208
all 213
all 214
* 109 6
+ 216 1
* 17 6
= 217 218
imp 219 86
all 220
imp 221 86
imp 222 114
all 223
all 224
all 225
= 109 17
imp 227 86
* 5 109
* 1 17
+ 229 230
* 1 109
* 5 17
+ 232 233
= 231 234
imp 235 101
imp 228 236
all 237
all 238
all 239
all 240
s 109
+ 242 1
= 243 124
imp 244 86
all 245
imp 246 86
* 17 124
+ 248 229
+ 249 1
* 5 124
* 17 109
+ 251 252
= 250 253
imp 254 86
all 255
imp 256 86
imp 105 257
imp 247 258
all 259
all 260
all 261
all 262
imp 257 105
imp 247 264
all 265
all 266
all 267
all 268
s 249
+ 270 1
= 271 253
imp 272 86
all 273
imp 274 86
imp 171 275
imp 247 276
all 277
all 278
all 279
all 280
imp 275 171
imp 247 282
all 283
all 284
all 285
all 286
v n8
v n10
* 288 289
v n7
v n9
* 291 292
+ 290 293
v n5
v n12
* 295 296
v n6
v n11
* 298 299
+ 297 300
+ 294 301
+ 302 1
* 291 289
* 288 292
+ 304 305
* 298 296
* 295 299
+ 307 308
+ 306 309
= 303 310
imp 311 86
all 312
imp 313 86
+ 124 5
+ 315 1
+ 109 17
= 316 317
imp 318 86
all 319
imp 320 86
imp 314 321
imp 321 314
hyp
* 315 289
* 317 292
+ 325 326
+ 327 1
* 317 289
* 315 292
+ 329 330
= 328 331
imp 332 86
all 333
imp 334 86
* 327 295
* 331 298
+ 336 337
+ 338 1
* 331 295
* 327 298
+ 340 341
= 339 342
imp 343 86
all 344
imp 345 86
* 292 299
+ 347 290
v n13
* 298 349
* 291 296
+ 350 351
+ 348 352
+ 353 1
* 288 299
* 292 289
+ 355 356
* 291 349
+ 358 307
+ 357 359
= 354 360
imp 361 86
all 362
imp 363 86
spec 362 1 324
* 292 124
* 289 109
+ 366 367
+ 296 368
* 369 295
* 289 124
* 292 109
+ 371 372
+ 299 373
* 374 298
+ 370 375
* 295 17
* 298 5
+ 377 378
+ 288 379
* 380 289
* 298 17
* 295 5
+ 382 383
+ 291 384
* 385 292
+ 381 386
+ 376 387
* 339 51
* 342 0
+ 389 390
+ 388 391
* 374 295
* 369 298
+ 393 394
* 385 289
* 380 292
+ 396 397
+ 395 398
* 342 51
* 339 0
+ 400 401
+ 399 402
= 392 403
+ 303 403
+ 310 403
= 405 406
+ 353 5
+ 408 1
+ 360 1
= 409 410
= 408 360
imp 411 412
* 289 296
+ 414 347
v n14
* 291 416
* 288 349
+ 417 418
+ 415 419
+ 420 17
+ 421 1
= 422 8
= 421 5
imp 423 424
all 425
spec 40 303 324
spec 426 310 427
spec 413 403 428
mp 407 429 324
intro 430
* 299 295
+ 432 371
+ 296 433
* 434 298
* 289 295
* 299 124
+ 436 437
+ 349 438
* 439 291
+ 435 440
* 291 109
+ 442 382
+ 288 443
* 444 299
* 298 109
* 291 17
+ 446 447
+ 292 448
* 449 289
+ 445 450
+ 441 451
+ 124 109
* 453 299
+ 295 17
* 455 289
+ 454 456
* 457 298
* 455 299
* 453 289
+ 459 460
* 461 291
+ 458 462
* 463 51
* 461 298
* 457 291
+ 465 466
+ 467 5
* 468 0
+ 464 469
+ 452 470
+ 408 471
= 472 1
+ 310 392
+ 360 471
= 410 475
* 439 298
* 434 291
+ 477 478
* 449 299
* 444 289
+ 480 481
+ 479 482
* 468 51
* 463 0
+ 484 485
+ 483 486
= 1 487
refl 392
law 489
subst 488 392 403 324 490
refl 406
law 492
subst 476 403 392 491 493
* 295 292
* 5 495
* 295 289
* 5 497
* 298 292
* 5 499
* 298 289
* 5 501
* 17 495
* 17 497
* 17 499
* 17 501
* 109 495
* 109 497
* 109 499
* 109 501
* 124 495
* 124 497
* 124 499
* 124 501
+ 305 290
+ 304 515
+ 293 516
+ 307 517
+ 300 518
+ 297 519
+ 308 520
+ 514 521
+ 513 522
+ 512 523
+ 511 524
+ 510 525
+ 509 526
+ 508 527
+ 507 528
+ 506 529
+ 505 530
+ 504 531
+ 503 532
+ 502 533
+ 500 534
+ 498 535
+ 496 536
+ 1 537
+ 360 487
= 1 539
= 539 1
+ 307 306
+ 308 542
+ 293 290
+ 300 544
+ 297 545
+ 514 546
+ 513 547
+ 512 548
+ 511 549
+ 510 550
+ 509 551
+ 508 552
+ 507 553
+ 506 554
+ 505 555
+ 504 556
+ 503 557
+ 502 558
+ 500 559
+ 498 560
+ 496 561
+ 1 562
+ 543 563
+ 358 357
+ 307 565
* 17 300
* 17 304
* 291 299
* 17 569
* 109 300
* 109 304
* 109 569
* 124 300
* 124 304
* 124 569
* 295 501
* 295 300
* 295 304
* 295 569
+ 290 347
+ 351 581
+ 350 582
+ 580 583
+ 579 584
+ 578 585
+ 577 586
+ 576 587
+ 575 588
+ 574 589
+ 514 590
+ 573 591
+ 572 592
+ 571 593
+ 510 594
+ 570 595
+ 568 596
+ 567 597
+ 506 598
+ 5 599
+ 566 600
= 601 1
+ 514 520
+ 513 603
+ 512 604
+ 511 605
+ 510 606
+ 509 607
+ 508 608
+ 507 609
+ 506 610
+ 505 611
+ 504 612
+ 503 613
+ 502 614
+ 500 615
+ 498 616
+ 496 617
+ 1 618
+ 308 619
+ 356 347
+ 355 621
+ 290 622
+ 358 623
+ 351 624
+ 350 625
+ 580 626
+ 579 627
+ 578 628
+ 577 629
+ 576 630
+ 575 631
+ 574 632
+ 514 633
+ 573 634
+ 572 635
+ 571 636
+ 510 637
+ 570 638
+ 568 639
+ 567 640
+ 506 641
+ 5 642
+ 307 643
= 644 1
+ 308 618
+ 1 646
+ 307 642
+ 5 648
= 649 8
= 648 1
+ 308 617
+ 496 652
+ 307 641
+ 506 654
+ 506 1
= 655 656
= 654 1
+ 308 616
+ 498 659
+ 307 640
+ 567 661
+ 567 1
= 662 663
= 661 1
+ 308 615
+ 500 666
+ 307 639
+ 568 668
+ 568 1
= 669 670
= 668 1
+ 308 614
+ 502 673
+ 307 638
+ 570 675
+ 570 1
= 676 677
= 675 1
+ 308 613
+ 503 680
+ 307 637
+ 510 682
+ 510 1
= 683 684
= 682 1
+ 308 612
+ 504 687
+ 307 636
+ 571 689
+ 571 1
= 690 691
= 689 1
+ 308 611
+ 505 694
+ 307 635
+ 572 696
+ 572 1
= 697 698
= 696 1
+ 308 610
+ 506 701
+ 307 634
+ 573 703
+ 573 1
= 704 705
= 703 1
+ 308 609
+ 507 708
+ 307 633
+ 514 710
+ 514 1
= 711 712
= 710 1
+ 308 608
+ 508 715
+ 307 632
+ 574 717
+ 574 1
= 718 719
= 717 1
+ 308 607
+ 509 722
+ 307 631
+ 575 724
+ 575 1
= 725 726
= 724 1
+ 308 606
+ 510 729
+ 307 630
+ 576 731
+ 576 1
= 732 733
= 731 1
+ 308 605
+ 511 736
+ 307 629
+ 577 738
+ 577 1
= 739 740
= 738 1
+ 308 604
+ 512 743
+ 307 628
+ 578 745
+ 578 1
= 746 747
= 745 1
+ 308 603
+ 513 750
+ 307 627
+ 579 752
+ 579 1
= 753 754
+ 580 1
+ 307 756
+ 307 1
+ 580 758
= 757 759
+ 358 8
+ 358 1
+ 5 762
= 761 763
all 764
spec 34 308 324
spec 765 514 766
spec 760 520 767
refl 751
law 769
subst 755 750 522 768 770
+ 307 754
+ 579 758
= 772 773
spec 765 513 766
spec 774 603 775
subst 749 751 523 771 776
refl 744
law 778
subst 748 743 523 777 779
+ 307 747
+ 578 758
= 781 782
spec 765 512 766
spec 783 604 784
subst 742 744 524 780 785
refl 737
law 787
subst 741 736 524 786 788
+ 307 740
+ 577 758
= 790 791
spec 765 511 766
spec 792 605 793
subst 735 737 525 789 794
refl 730
law 796
subst 734 729 525 795 797
+ 307 733
+ 576 758
= 799 800
spec 765 510 766
spec 801 606 802
subst 728 730 526 798 803
refl 723
law 805
subst 727 722 526 804 806
+ 307 726
+ 575 758
= 808 809
spec 765 509 766
spec 810 607 811
subst 721 723 527 807 812
refl 716
law 814
subst 720 715 527 813 815
+ 307 719
+ 574 758
= 817 818
spec 765 508 766
spec 819 608 820
subst 714 716 528 816 821
refl 709
law 823
subst 713 708 528 822 824
+ 307 712
+ 514 758
= 826 827
spec 765 507 766
spec 828 609 829
subst 707 709 529 825 830
refl 702
law 832
subst 706 701 529 831 833
+ 307 705
+ 573 758
= 835 836
spec 765 506 766
spec 837 610 838
subst 700 702 530 834 839
refl 695
law 841
subst 699 694 530 840 842
+ 307 698
+ 572 758
= 844 845
spec 765 505 766
spec 846 611 847
subst 693 695 531 843 848
refl 688
law 850
subst 692 687 531 849 851
+ 307 691
+ 571 758
= 853 854
spec 765 504 766
spec 855 612 856
subst 686 688 532 852 857
refl 681
law 859
subst 685 680 532 858 860
+ 307 684
+ 510 758
= 862 863
spec 765 503 766
spec 864 613 865
subst 679 681 533 861 866
refl 674
law 868
subst 678 673 533 867 869
+ 307 677
+ 570 758
= 871 872
spec 765 502 766
spec 873 614 874
subst 672 674 534 870 875
refl 667
law 877
subst 671 666 534 876 878
+ 307 670
+ 568 758
= 880 881
spec 765 500 766
spec 882 615 883
subst 665 667 535 879 884
refl 660
law 886
subst 664 659 535 885 887
+ 307 663
+ 567 758
= 889 890
spec 765 498 766
spec 891 616 892
subst 658 660 536 888 893
refl 653
law 895
subst 657 652 536 894 896
+ 307 656
+ 506 758
= 898 899
spec 765 496 766
spec 900 617 901
subst 651 653 537 897 902
refl 647
law 904
subst 650 646 537 903 905
+ 307 8
+ 5 758
= 907 908
spec 765 1 766
spec 909 618 910
subst 645 647 538 906 911
+ 542 563
+ 308 913
+ 565 600
+ 307 915
= 916 758
= 915 1
+ 300 517
+ 297 919
+ 514 920
+ 513 921
+ 512 922
+ 511 923
+ 510 924
+ 509 925
+ 508 926
+ 507 927
+ 506 928
+ 505 929
+ 504 930
+ 503 931
+ 502 932
+ 500 933
+ 498 934
+ 496 935
+ 1 936
+ 307 937
+ 351 623
+ 350 939
+ 580 940
+ 579 941
+ 578 942
+ 577 943
+ 576 944
+ 575 945
+ 574 946
+ 514 947
+ 573 948
+ 572 949
+ 571 950
+ 510 951
+ 570 952
+ 568 953
+ 567 954
+ 506 955
+ 5 956
+ 358 957
= 958 1
+ 307 936
+ 1 960
+ 358 956
+ 5 962
= 963 8
= 962 1
+ 307 935
+ 496 966
+ 358 955
+ 506 968
= 969 656
= 968 1
+ 307 934
+ 498 972
+ 358 954
+ 567 974
= 975 663
= 974 1
+ 307 933
+ 500 978
+ 358 953
+ 568 980
= 981 670
= 980 1
+ 307 932
+ 502 984
+ 358 952
+ 570 986
= 987 677
= 986 1
+ 307 931
+ 503 990
+ 358 951
+ 510 992
= 993 684
= 992 1
+ 307 930
+ 504 996
+ 358 950
+ 571 998
= 999 691
= 998 1
+ 307 929
+ 505 1002
+ 358 949
+ 572 1004
= 1005 698
= 1004 1
+ 307 928
+ 506 1008
+ 358 948
+ 573 1010
= 1011 705
= 1010 1
+ 307 927
+ 507 1014
+ 358 947
+ 514 1016
= 1017 712
= 1016 1
+ 307 926
+ 508 1020
+ 358 946
+ 574 1022
= 1023 719
= 1022 1
+ 307 925
+ 509 1026
+ 358 945
+ 575 1028
= 1029 726
= 1028 1
+ 307 924
+ 510 1032
+ 358 944
+ 576 1034
= 1035 733
= 1034 1
+ 307 923
+ 511 1038
+ 358 943
+ 577 1040
= 1041 740
= 1040 1
+ 307 922
+ 512 1044
+ 358 942
+ 578 1046
= 1047 747
= 1046 1
+ 307 921
+ 513 1050
+ 358 941
+ 579 1052
= 1053 754
= 1052 1
+ 307 920
+ 514 1056
+ 358 940
+ 580 1058
= 1059 756
= 1058 1
+ 307 919
+ 297 1062
+ 358 939
+ 350 1064
+ 350 1
= 1065 1066
+ 351 1
+ 358 1068
+ 351 762
= 1069 1070
* 288 416
+ 1072 8
+ 1072 1
+ 5 1074
= 1073 1075
all 1076
spec 34 307 324
spec 1077 300 1078
spec 1071 517 1079
refl 1063
law 1081
subst 1067 1062 519 1080 1082
+ 358 1066
+ 350 762
= 1084 1085
spec 1077 297 1078
spec 1086 919 1087
subst 1061 1063 520 1083 1088
refl 1057
law 1090
subst 1060 1056 520 1089 1091
+ 358 756
+ 580 762
= 1093 1094
spec 1077 514 1078
spec 1095 920 1096
subst 1055 1057 603 1092 1097
refl 1051
law 1099
subst 1054 1050 603 1098 1100
+ 358 754
+ 579 762
= 1102 1103
spec 1077 513 1078
spec 1104 921 1105
subst 1049 1051 604 1101 1106
refl 1045
law 1108
subst 1048 1044 604 1107 1109
+ 358 747
+ 578 762
= 1111 1112
spec 1077 512 1078
spec 1113 922 1114
subst 1043 1045 605 1110 1115
refl 1039
law 1117
subst 1042 1038 605 1116 1118
+ 358 740
+ 577 762
= 1120 1121
spec 1077 511 1078
spec 1122 923 1123
subst 1037 1039 606 1119 1124
refl 1033
law 1126
subst 1036 1032 606 1125 1127
+ 358 733
+ 576 762
= 1129 1130
spec 1077 510 1078
spec 1131 924 1132
subst 1031 1033 607 1128 1133
refl 1027
law 1135
subst 1030 1026 607 1134 1136
+ 358 726
+ 575 762
= 1138 1139
spec 1077 509 1078
spec 1140 925 1141
subst 1025 1027 608 1137 1142
refl 1021
law 1144
subst 1024 1020 608 1143 1145
+ 358 719
+ 574 762
= 1147 1148
spec 1077 508 1078
spec 1149 926 1150
subst 1019 1021 609 1146 1151
refl 1015
law 1153
subst 1018 1014 609 1152 1154
+ 358 712
+ 514 762
= 1156 1157
spec 1077 507 1078
spec 1158 927 1159
subst 1013 1015 610 1155 1160
refl 1009
law 1162
subst 1012 1008 610 1161 1163
+ 358 705
+ 573 762
= 1165 1166
spec 1077 506 1078
spec 1167 928 1168
subst 1007 1009 611 1164 1169
refl 1003
law 1171
subst 1006 1002 611 1170 1172
+ 358 698
+ 572 762
= 1174 1175
spec 1077 505 1078
spec 1176 929 1177
subst 1001 1003 612 1173 1178
refl 997
law 1180
subst 1000 996 612 1179 1181
+ 358 691
+ 571 762
= 1183 1184
spec 1077 504 1078
spec 1185 930 1186
subst 995 997 613 1182 1187
refl 991
law 1189
subst 994 990 613 1188 1190
+ 358 684
+ 510 762
= 1192 1193
spec 1077 503 1078
spec 1194 931 1195
subst 989 991 614 1191 1196
refl 985
law 1198
subst 988 984 614 1197 1199
+ 358 677
+ 570 762
= 1201 1202
spec 1077 502 1078
spec 1203 932 1204
subst 983 985 615 1200 1205
refl 979
law 1207
subst 982 978 615 1206 1208
+ 358 670
+ 568 762
= 1210 1211
spec 1077 500 1078
spec 1212 933 1213
subst 977 979 616 1209 1214
refl 973
law 1216
subst 976 972 616 1215 1217
+ 358 663
+ 567 762
= 1219 1220
spec 1077 498 1078
spec 1221 934 1222
subst 971 973 617 1218 1223
refl 967
law 1225
subst 970 966 617 1224 1226
+ 358 656
+ 506 762
= 1228 1229
spec 1077 496 1078
spec 1230 935 1231
subst 965 967 618 1227 1232
refl 961
law 1234
subst 964 960 618 1233 1235
spec 1077 1 1078
spec 764 936 1237
subst 959 961 619 1236 1238
+ 306 563
+ 307 1240
+ 357 600
+ 358 1242
= 1243 762
= 1242 1
+ 293 515
+ 300 1246
+ 297 1247
+ 514 1248
+ 513 1249
+ 512 1250
+ 511 1251
+ 510 1252
+ 509 1253
+ 508 1254
+ 507 1255
+ 506 1256
+ 505 1257
+ 504 1258
+ 503 1259
+ 502 1260
+ 500 1261
+ 498 1262
+ 496 1263
+ 1 1264
+ 304 1265
+ 290 621
+ 351 1267
+ 350 1268
+ 580 1269
+ 579 1270
+ 578 1271
+ 577 1272
+ 576 1273
+ 575 1274
+ 574 1275
+ 514 1276
+ 573 1277
+ 572 1278
+ 571 1279
+ 510 1280
+ 570 1281
+ 568 1282
+ 567 1283
+ 506 1284
+ 5 1285
+ 355 1286
= 1287 1
+ 304 1264
+ 1 1289
+ 355 1285
+ 5 1291
= 1292 8
= 1291 1
+ 304 1263
+ 496 1295
+ 355 1284
+ 506 1297
= 1298 656
= 1297 1
+ 304 1262
+ 498 1301
+ 355 1283
+ 567 1303
= 1304 663
= 1303 1
+ 304 1261
+ 500 1307
+ 355 1282
+ 568 1309
= 1310 670
= 1309 1
+ 304 1260
+ 502 1313
+ 355 1281
+ 570 1315
= 1316 677
= 1315 1
+ 304 1259
+ 503 1319
+ 355 1280
+ 510 1321
= 1322 684
= 1321 1
+ 304 1258
+ 504 1325
+ 355 1279
+ 571 1327
= 1328 691
= 1327 1
+ 304 1257
+ 505 1331
+ 355 1278
+ 572 1333
= 1334 698
= 1333 1
+ 304 1256
+ 506 1337
+ 355 1277
+ 573 1339
= 1340 705
= 1339 1
+ 304 1255
+ 507 1343
+ 355 1276
+ 514 1345
= 1346 712
= 1345 1
+ 304 1254
+ 508 1349
+ 355 1275
+ 574 1351
= 1352 719
= 1351 1
+ 304 1253
+ 509 1355
+ 355 1274
+ 575 1357
= 1358 726
= 1357 1
+ 304 1252
+ 510 1361
+ 355 1273
+ 576 1363
= 1364 733
= 1363 1
+ 304 1251
+ 511 1367
+ 355 1272
+ 577 1369
= 1370 740
= 1369 1
+ 304 1250
+ 512 1373
+ 355 1271
+ 578 1375
= 1376 747
= 1375 1
+ 304 1249
+ 513 1379
+ 355 1270
+ 579 1381
= 1382 754
= 1381 1
+ 304 1248
+ 514 1385
+ 355 1269
+ 580 1387
= 1388 756
= 1387 1
+ 304 1247
+ 297 1391
+ 355 1268
+ 350 1393
= 1394 1066
= 1393 1
+ 304 1246
+ 300 1397
+ 355 1267
+ 351 1399
= 1400 1068
+ 290 1
+ 355 1402
+ 355 1
+ 290 1404
= 1403 1405
* 292 296
+ 1407 8
+ 1407 1
+ 5 1409
= 1408 1410
all 1411
spec 34 304 324
spec 1412 293 1413
spec 1406 515 1414
refl 1398
law 1416
subst 1401 1397 517 1415 1417
+ 355 1068
+ 351 1404
= 1419 1420
spec 1412 300 1413
spec 1421 1246 1422
subst 1396 1398 919 1418 1423
refl 1392
law 1425
subst 1395 1391 919 1424 1426
+ 355 1066
+ 350 1404
= 1428 1429
spec 1412 297 1413
spec 1430 1247 1431
subst 1390 1392 920 1427 1432
refl 1386
law 1434
subst 1389 1385 920 1433 1435
+ 355 756
+ 580 1404
= 1437 1438
spec 1412 514 1413
spec 1439 1248 1440
subst 1384 1386 921 1436 1441
refl 1380
law 1443
subst 1383 1379 921 1442 1444
+ 355 754
+ 579 1404
= 1446 1447
spec 1412 513 1413
spec 1448 1249 1449
subst 1378 1380 922 1445 1450
refl 1374
law 1452
subst 1377 1373 922 1451 1453
+ 355 747
+ 578 1404
= 1455 1456
spec 1412 512 1413
spec 1457 1250 1458
subst 1372 1374 923 1454 1459
refl 1368
law 1461
subst 1371 1367 923 1460 1462
+ 355 740
+ 577 1404
= 1464 1465
spec 1412 511 1413
spec 1466 1251 1467
subst 1366 1368 924 1463 1468
refl 1362
law 1470
subst 1365 1361 924 1469 1471
+ 355 733
+ 576 1404
= 1473 1474
spec 1412 510 1413
spec 1475 1252 1476
subst 1360 1362 925 1472 1477
refl 1356
law 1479
subst 1359 1355 925 1478 1480
+ 355 726
+ 575 1404
= 1482 1483
spec 1412 509 1413
spec 1484 1253 1485
subst 1354 1356 926 1481 1486
refl 1350
law 1488
subst 1353 1349 926 1487 1489
+ 355 719
+ 574 1404
= 1491 1492
spec 1412 508 1413
spec 1493 1254 1494
subst 1348 1350 927 1490 1495
refl 1344
law 1497
subst 1347 1343 927 1496 1498
+ 355 712
+ 514 1404
= 1500 1501
spec 1412 507 1413
spec 1502 1255 1503
subst 1342 1344 928 1499 1504
refl 1338
law 1506
subst 1341 1337 928 1505 1507
+ 355 705
+ 573 1404
= 1509 1510
spec 1412 506 1413
spec 1511 1256 1512
subst 1336 1338 929 1508 1513
refl 1332
law 1515
subst 1335 1331 929 1514 1516
+ 355 698
+ 572 1404
= 1518 1519
spec 1412 505 1413
spec 1520 1257 1521
subst 1330 1332 930 1517 1522
refl 1326
law 1524
subst 1329 1325 930 1523 1525
+ 355 691
+ 571 1404
= 1527 1528
spec 1412 504 1413
spec 1529 1258 1530
subst 1324 1326 931 1526 1531
refl 1320
law 1533
subst 1323 1319 931 1532 1534
+ 355 684
+ 510 1404
= 1536 1537
spec 1412 503 1413
spec 1538 1259 1539
subst 1318 1320 932 1535 1540
refl 1314
law 1542
subst 1317 1313 932 1541 1543
+ 355 677
+ 570 1404
= 1545 1546
spec 1412 502 1413
spec 1547 1260 1548
subst 1312 1314 933 1544 1549
refl 1308
law 1551
subst 1311 1307 933 1550 1552
+ 355 670
+ 568 1404
= 1554 1555
spec 1412 500 1413
spec 1556 1261 1557
subst 1306 1308 934 1553 1558
refl 1302
law 1560
subst 1305 1301 934 1559 1561
+ 355 663
+ 567 1404
= 1563 1564
spec 1412 498 1413
spec 1565 1262 1566
subst 1300 1302 935 1562 1567
refl 1296
law 1569
subst 1299 1295 935 1568 1570
+ 355 656
+ 506 1404
= 1572 1573
spec 1412 496 1413
spec 1574 1263 1575
subst 1294 1296 936 1571 1576
refl 1290
law 1578
subst 1293 1289 936 1577 1579
+ 355 8
+ 5 1404
= 1581 1582
spec 1412 1 1413
spec 1583 1264 1584
subst 1288 1290 937 1580 1585
+ 305 563
+ 304 1587
+ 356 600
+ 355 1589
= 1590 1404
= 1589 1
+ 305 562
+ 1 1593
+ 356 599
+ 5 1595
= 1596 8
= 1595 1
+ 305 561
+ 496 1599
+ 356 598
+ 506 1601
= 1602 656
= 1601 1
+ 305 560
+ 498 1605
+ 356 597
+ 567 1607
= 1608 663
= 1607 1
+ 305 559
+ 500 1611
+ 356 596
+ 568 1613
= 1614 670
= 1613 1
+ 305 558
+ 502 1617
+ 356 595
+ 570 1619
= 1620 677
= 1619 1
+ 305 557
+ 503 1623
+ 356 594
+ 510 1625
= 1626 684
= 1625 1
+ 305 556
+ 504 1629
+ 356 593
+ 571 1631
= 1632 691
= 1631 1
+ 305 555
+ 505 1635
+ 356 592
+ 572 1637
= 1638 698
= 1637 1
+ 305 554
+ 506 1641
+ 356 591
+ 573 1643
= 1644 705
= 1643 1
+ 305 553
+ 507 1647
+ 356 590
+ 514 1649
= 1650 712
= 1649 1
+ 305 552
+ 508 1653
+ 356 589
+ 574 1655
= 1656 719
= 1655 1
+ 305 551
+ 509 1659
+ 356 588
+ 575 1661
= 1662 726
= 1661 1
+ 305 550
+ 510 1665
+ 356 587
+ 576 1667
= 1668 733
= 1667 1
+ 305 549
+ 511 1671
+ 356 586
+ 577 1673
= 1674 740
= 1673 1
+ 305 548
+ 512 1677
+ 356 585
+ 578 1679
= 1680 747
= 1679 1
+ 305 547
+ 513 1683
+ 356 584
+ 579 1685
= 1686 754
= 1685 1
+ 305 546
+ 514 1689
+ 356 583
+ 580 1691
= 1692 756
= 1691 1
+ 305 545
+ 297 1695
+ 356 582
+ 350 1697
= 1698 1066
= 1697 1
+ 305 544
+ 300 1701
+ 356 581
+ 351 1703
= 1704 1068
+ 356 1402
+ 356 1
+ 290 1707
= 1706 1708
* 289 299
+ 1710 8
+ 1710 1
+ 5 1712
= 1711 1713
all 1714
spec 34 305 324
spec 1715 293 1716
spec 1709 290 1717
refl 1702
law 1719
subst 1705 1701 1246 1718 1720
+ 356 1068
+ 351 1707
= 1722 1723
spec 1715 300 1716
spec 1724 544 1725
subst 1700 1702 1247 1721 1726
refl 1696
law 1728
subst 1699 1695 1247 1727 1729
+ 356 1066
+ 350 1707
= 1731 1732
spec 1715 297 1716
spec 1733 545 1734
subst 1694 1696 1248 1730 1735
refl 1690
law 1737
subst 1693 1689 1248 1736 1738
+ 356 756
+ 580 1707
= 1740 1741
spec 1715 514 1716
spec 1742 546 1743
subst 1688 1690 1249 1739 1744
refl 1684
law 1746
subst 1687 1683 1249 1745 1747
+ 356 754
+ 579 1707
= 1749 1750
spec 1715 513 1716
spec 1751 547 1752
subst 1682 1684 1250 1748 1753
refl 1678
law 1755
subst 1681 1677 1250 1754 1756
+ 356 747
+ 578 1707
= 1758 1759
spec 1715 512 1716
spec 1760 548 1761
subst 1676 1678 1251 1757 1762
refl 1672
law 1764
subst 1675 1671 1251 1763 1765
+ 356 740
+ 577 1707
= 1767 1768
spec 1715 511 1716
spec 1769 549 1770
subst 1670 1672 1252 1766 1771
refl 1666
law 1773
subst 1669 1665 1252 1772 1774
+ 356 733
+ 576 1707
= 1776 1777
spec 1715 510 1716
spec 1778 550 1779
subst 1664 1666 1253 1775 1780
refl 1660
law 1782
subst 1663 1659 1253 1781 1783
+ 356 726
+ 575 1707
= 1785 1786
spec 1715 509 1716
spec 1787 551 1788
subst 1658 1660 1254 1784 1789
refl 1654
law 1791
subst 1657 1653 1254 1790 1792
+ 356 719
+ 574 1707
= 1794 1795
spec 1715 508 1716
spec 1796 552 1797
subst 1652 1654 1255 1793 1798
refl 1648
law 1800
subst 1651 1647 1255 1799 1801
+ 356 712
+ 514 1707
= 1803 1804
spec 1715 507 1716
spec 1805 553 1806
subst 1646 1648 1256 1802 1807
refl 1642
law 1809
subst 1645 1641 1256 1808 1810
+ 356 705
+ 573 1707
= 1812 1813
spec 1715 506 1716
spec 1814 554 1815
subst 1640 1642 1257 1811 1816
refl 1636
law 1818
subst 1639 1635 1257 1817 1819
+ 356 698
+ 572 1707
= 1821 1822
spec 1715 505 1716
spec 1823 555 1824
subst 1634 1636 1258 1820 1825
refl 1630
law 1827
subst 1633 1629 1258 1826 1828
+ 356 691
+ 571 1707
= 1830 1831
spec 1715 504 1716
spec 1832 556 1833
subst 1628 1630 1259 1829 1834
refl 1624
law 1836
subst 1627 1623 1259 1835 1837
+ 356 684
+ 510 1707
= 1839 1840
spec 1715 503 1716
spec 1841 557 1842
subst 1622 1624 1260 1838 1843
refl 1618
law 1845
subst 1621 1617 1260 1844 1846
+ 356 677
+ 570 1707
= 1848 1849
spec 1715 502 1716
spec 1850 558 1851
subst 1616 1618 1261 1847 1852
refl 1612
law 1854
subst 1615 1611 1261 1853 1855
+ 356 670
+ 568 1707
= 1857 1858
spec 1715 500 1716
spec 1859 559 1860
subst 1610 1612 1262 1856 1861
refl 1606
law 1863
subst 1609 1605 1262 1862 1864
+ 356 663
+ 567 1707
= 1866 1867
spec 1715 498 1716
spec 1868 560 1869
subst 1604 1606 1263 1865 1870
refl 1600
law 1872
subst 1603 1599 1263 1871 1873
+ 356 656
+ 506 1707
= 1875 1876
spec 1715 496 1716
spec 1877 561 1878
subst 1598 1600 1264 1874 1879
refl 1594
law 1881
subst 1597 1593 1264 1880 1882
+ 356 8
+ 5 1707
= 1884 1885
spec 1715 1 1716
spec 1886 562 1887
subst 1592 1594 1265 1883 1888
refl 1588
law 1890
subst 1591 1587 1265 1889 1891
+ 357 1
+ 355 1707
= 1893 1894
+ 1407 5
+ 1896 1
= 1897 1408
all 1898
spec 23 304 324
spec 1899 305 1900
spec 1895 563 1901
subst 1245 1588 1266 1892 1902
subst 1245 1266 937 1586 1903
refl 1241
law 1905
subst 1244 1240 937 1904 1906
+ 565 1
+ 358 1893
= 1908 1909
+ 1072 5
+ 1911 1
= 1912 1073
all 1913
spec 23 307 324
spec 1914 306 1915
spec 1910 563 1916
subst 918 1241 938 1907 1917
subst 918 938 619 1239 1918
refl 914
law 1920
subst 917 913 619 1919 1921
+ 566 1
+ 307 1908
= 1923 1924
+ 358 5
+ 1926 1
= 1927 761
all 1928
spec 23 308 324
spec 1929 542 1930
spec 1925 563 1931
subst 602 914 620 1922 1932
subst 602 620 538 912 1933
+ 543 392
+ 566 487
= 1936 1923
= 487 1
+ 511 547
+ 509 1939
+ 508 1940
+ 505 1941
+ 504 1942
+ 502 1943
+ 496 1944
+ 512 513
+ 510 1946
+ 507 1947
+ 506 1948
+ 503 1949
+ 500 1950
+ 498 1951
+ 1 1952
+ 1945 1953
+ 577 584
+ 575 1955
+ 574 1956
+ 572 1957
+ 571 1958
+ 570 1959
+ 506 1960
+ 578 579
+ 576 1962
+ 514 1963
+ 573 1964
+ 510 1965
+ 568 1966
+ 567 1967
+ 5 1968
+ 1961 1969
= 1970 1
+ 1 561
+ 496 1972
+ 506 8
+ 5 656
= 1974 1975
+ 573 8
+ 5 705
= 1977 1978
all 1979
spec 34 496 324
spec 1980 1 1981
spec 1976 561 1982
+ 1944 1953
+ 496 1984
+ 1960 1969
+ 506 1986
= 1987 656
= 1986 1
+ 500 558
+ 498 1990
+ 1 1991
+ 502 1992
+ 568 595
+ 567 1994
+ 5 1995
+ 570 1996
= 1997 1
+ 502 1991
+ 1 1999
+ 570 1995
+ 5 2001
= 2002 8
= 2001 1
+ 502 1990
+ 498 2005
+ 570 1994
+ 567 2007
= 2008 663
+ 570 670
+ 568 677
= 2010 2011
* 288 296
* 109 2013
+ 2014 8
+ 2014 1
+ 5 2016
= 2015 2017
all 2018
spec 34 502 324
spec 2019 500 2020
spec 2012 558 2021
refl 2006
law 2023
subst 2009 2005 560 2022 2024
+ 570 663
+ 567 677
= 2026 2027
spec 2019 498 2020
spec 2028 1990 2029
subst 2004 2006 561 2025 2030
refl 2000
law 2032
subst 2003 1999 561 2031 2033
+ 570 8
+ 5 677
= 2035 2036
spec 2019 1 2020
spec 2037 1991 2038
subst 1998 2000 1972 2034 2039
+ 1943 1953
+ 502 2041
+ 1959 1969
+ 570 2043
= 2044 677
= 2043 1
+ 503 556
+ 500 2047
+ 498 2048
+ 1 2049
+ 504 2050
+ 510 593
+ 568 2052
+ 567 2053
+ 5 2054
+ 571 2055
= 2056 1
+ 504 2049
+ 1 2058
+ 571 2054
+ 5 2060
= 2061 8
= 2060 1
+ 504 2048
+ 498 2064
+ 571 2053
+ 567 2066
= 2067 663
= 2066 1
+ 504 2047
+ 500 2070
+ 571 2052
+ 568 2072
= 2073 670
+ 571 684
+ 510 691
= 2075 2076
* 124 351
+ 2078 8
+ 2078 1
+ 5 2080
= 2079 2081
all 2082
spec 34 504 324
spec 2083 503 2084
spec 2077 556 2085
refl 2071
law 2087
subst 2074 2070 558 2086 2088
+ 571 670
+ 568 691
= 2090 2091
spec 2083 500 2084
spec 2092 2047 2093
subst 2069 2071 1990 2089 2094
refl 2065
law 2096
subst 2068 2064 1990 2095 2097
+ 571 663
+ 567 691
= 2099 2100
spec 2083 498 2084
spec 2101 2048 2102
subst 2063 2065 1991 2098 2103
refl 2059
law 2105
subst 2062 2058 1991 2104 2106
+ 571 8
+ 5 691
= 2108 2109
spec 2083 1 2084
spec 2110 2049 2111
subst 2057 2059 1992 2107 2112
+ 1942 1953
+ 504 2114
+ 1958 1969
+ 571 2116
= 2117 691
= 2116 1
+ 503 555
+ 500 2120
+ 498 2121
+ 1 2122
+ 505 2123
+ 510 592
+ 568 2125
+ 567 2126
+ 5 2127
+ 572 2128
= 2129 1
+ 505 2122
+ 1 2131
+ 572 2127
+ 5 2133
= 2134 8
= 2133 1
+ 505 2121
+ 498 2137
+ 572 2126
+ 567 2139
= 2140 663
= 2139 1
+ 505 2120
+ 500 2143
+ 572 2125
+ 568 2145
= 2146 670
+ 572 684
+ 510 698
= 2148 2149
* 124 355
+ 2151 8
+ 2151 1
+ 5 2153
= 2152 2154
all 2155
spec 34 505 324
spec 2156 503 2157
spec 2150 555 2158
refl 2144
law 2160
subst 2147 2143 2047 2159 2161
+ 572 670
+ 568 698
= 2163 2164
spec 2156 500 2157
spec 2165 2120 2166
subst 2142 2144 2048 2162 2167
refl 2138
law 2169
subst 2141 2137 2048 2168 2170
+ 572 663
+ 567 698
= 2172 2173
spec 2156 498 2157
spec 2174 2121 2175
subst 2136 2138 2049 2171 2176
refl 2132
law 2178
subst 2135 2131 2049 2177 2179
+ 572 8
+ 5 698
= 2181 2182
spec 2156 1 2157
spec 2183 2122 2184
subst 2130 2132 2050 2180 2185
+ 1941 1953
+ 505 2187
+ 1957 1969
+ 572 2189
= 2190 698
= 2189 1
+ 507 552
+ 506 2193
+ 503 2194
+ 500 2195
+ 498 2196
+ 1 2197
+ 508 2198
+ 514 589
+ 573 2200
+ 510 2201
+ 568 2202
+ 567 2203
+ 5 2204
+ 574 2205
= 2206 1
+ 508 2197
+ 1 2208
+ 574 2204
+ 5 2210
= 2211 8
= 2210 1
+ 508 2196
+ 498 2214
+ 574 2203
+ 567 2216
= 2217 663
= 2216 1
+ 508 2195
+ 500 2220
+ 574 2202
+ 568 2222
= 2223 670
= 2222 1
+ 508 2194
+ 503 2226
+ 574 2201
+ 510 2228
= 2229 684
= 2228 1
+ 508 2193
+ 506 2232
+ 574 2200
+ 573 2234
= 2235 705
+ 574 712
+ 514 719
= 2237 2238
* 295 351
+ 2240 8
+ 2240 1
+ 5 2242
= 2241 2243
all 2244
spec 34 508 324
spec 2245 507 2246
spec 2239 552 2247
refl 2233
law 2249
subst 2236 2232 554 2248 2250
+ 574 705
+ 573 719
= 2252 2253
spec 2245 506 2246
spec 2254 2193 2255
subst 2231 2233 555 2251 2256
refl 2227
law 2258
subst 2230 2226 555 2257 2259
+ 574 684
+ 510 719
= 2261 2262
spec 2245 503 2246
spec 2263 2194 2264
subst 2225 2227 2120 2260 2265
refl 2221
law 2267
subst 2224 2220 2120 2266 2268
+ 574 670
+ 568 719
= 2270 2271
spec 2245 500 2246
spec 2272 2195 2273
subst 2219 2221 2121 2269 2274
refl 2215
law 2276
subst 2218 2214 2121 2275 2277
+ 574 663
+ 567 719
= 2279 2280
spec 2245 498 2246
spec 2281 2196 2282
subst 2213 2215 2122 2278 2283
refl 2209
law 2285
subst 2212 2208 2122 2284 2286
+ 574 8
+ 5 719
= 2288 2289
spec 2245 1 2246
spec 2290 2197 2291
subst 2207 2209 2123 2287 2292
+ 1940 1953
+ 508 2294
+ 1956 1969
+ 574 2296
= 2297 719
= 2296 1
+ 507 551
+ 506 2300
+ 503 2301
+ 500 2302
+ 498 2303
+ 1 2304
+ 509 2305
+ 514 588
+ 573 2307
+ 510 2308
+ 568 2309
+ 567 2310
+ 5 2311
+ 575 2312
= 2313 1
+ 509 2304
+ 1 2315
+ 575 2311
+ 5 2317
= 2318 8
= 2317 1
+ 509 2303
+ 498 2321
+ 575 2310
+ 567 2323
= 2324 663
= 2323 1
+ 509 2302
+ 500 2327
+ 575 2309
+ 568 2329
= 2330 670
= 2329 1
+ 509 2301
+ 503 2333
+ 575 2308
+ 510 2335
= 2336 684
= 2335 1
+ 509 2300
+ 506 2339
+ 575 2307
+ 573 2341
= 2342 705
+ 575 712
+ 514 726
= 2344 2345
* 295 355
+ 2347 8
+ 2347 1
+ 5 2349
= 2348 2350
all 2351
spec 34 509 324
spec 2352 507 2353
spec 2346 551 2354
refl 2340
law 2356
subst 2343 2339 2193 2355 2357
+ 575 705
+ 573 726
= 2359 2360
spec 2352 506 2353
spec 2361 2300 2362
subst 2338 2340 2194 2358 2363
refl 2334
law 2365
subst 2337 2333 2194 2364 2366
+ 575 684
+ 510 726
= 2368 2369
spec 2352 503 2353
spec 2370 2301 2371
subst 2332 2334 2195 2367 2372
refl 2328
law 2374
subst 2331 2327 2195 2373 2375
+ 575 670
+ 568 726
= 2377 2378
spec 2352 500 2353
spec 2379 2302 2380
subst 2326 2328 2196 2376 2381
refl 2322
law 2383
subst 2325 2321 2196 2382 2384
+ 575 663
+ 567 726
= 2386 2387
spec 2352 498 2353
spec 2388 2303 2389
subst 2320 2322 2197 2385 2390
refl 2316
law 2392
subst 2319 2315 2197 2391 2393
+ 575 8
+ 5 726
= 2395 2396
spec 2352 1 2353
spec 2397 2304 2398
subst 2314 2316 2198 2394 2399
+ 1939 1953
+ 509 2401
+ 1955 1969
+ 575 2403
= 2404 726
= 2403 1
+ 510 549
+ 507 2407
+ 506 2408
+ 503 2409
+ 500 2410
+ 498 2411
+ 1 2412
+ 511 2413
+ 576 586
+ 514 2415
+ 573 2416
+ 510 2417
+ 568 2418
+ 567 2419
+ 5 2420
+ 577 2421
= 2422 1
+ 511 2412
+ 1 2424
+ 577 2420
+ 5 2426
= 2427 8
= 2426 1
+ 511 2411
+ 498 2430
+ 577 2419
+ 567 2432
= 2433 663
= 2432 1
+ 511 2410
+ 500 2436
+ 577 2418
+ 568 2438
= 2439 670
= 2438 1
+ 511 2409
+ 503 2442
+ 577 2417
+ 510 2444
= 2445 684
= 2444 1
+ 511 2408
+ 506 2448
+ 577 2416
+ 573 2450
= 2451 705
= 2450 1
+ 511 2407
+ 507 2454
+ 577 2415
+ 514 2456
= 2457 712
+ 577 733
+ 576 740
= 2459 2460
* 298 569
+ 2462 8
+ 2462 1
+ 5 2464
= 2463 2465
all 2466
spec 34 511 324
spec 2467 510 2468
spec 2461 549 2469
refl 2455
law 2471
subst 2458 2454 551 2470 2472
+ 577 712
+ 514 740
= 2474 2475
spec 2467 507 2468
spec 2476 2407 2477
subst 2453 2455 2300 2473 2478
refl 2449
law 2480
subst 2452 2448 2300 2479 2481
+ 577 705
+ 573 740
= 2483 2484
spec 2467 506 2468
spec 2485 2408 2486
subst 2447 2449 2301 2482 2487
refl 2443
law 2489
subst 2446 2442 2301 2488 2490
+ 577 684
+ 510 740
= 2492 2493
spec 2467 503 2468
spec 2494 2409 2495
subst 2441 2443 2302 2491 2496
refl 2437
law 2498
subst 2440 2436 2302 2497 2499
+ 577 670
+ 568 740
= 2501 2502
spec 2467 500 2468
spec 2503 2410 2504
subst 2435 2437 2303 2500 2505
refl 2431
law 2507
subst 2434 2430 2303 2506 2508
+ 577 663
+ 567 740
= 2510 2511
spec 2467 498 2468
spec 2512 2411 2513
subst 2429 2431 2304 2509 2514
refl 2425
law 2516
subst 2428 2424 2304 2515 2517
+ 577 8
+ 5 740
= 2519 2520
spec 2467 1 2468
spec 2521 2412 2522
subst 2423 2425 2305 2518 2523
+ 547 1953
+ 511 2525
+ 584 1969
+ 577 2527
= 2528 740
= 2527 1
+ 513 546
+ 512 2531
+ 510 2532
+ 507 2533
+ 506 2534
+ 503 2535
+ 500 2536
+ 498 2537
+ 1 2538
+ 514 2539
+ 579 583
+ 578 2541
+ 576 2542
+ 514 2543
+ 573 2544
+ 510 2545
+ 568 2546
+ 567 2547
+ 5 2548
+ 580 2549
= 2550 1
+ 514 2538
+ 1 2552
+ 580 2548
+ 5 2554
= 2555 8
= 2554 1
+ 514 2537
+ 498 2558
+ 580 2547
+ 567 2560
= 2561 663
= 2560 1
+ 514 2536
+ 500 2564
+ 580 2546
+ 568 2566
= 2567 670
= 2566 1
+ 514 2535
+ 503 2570
+ 580 2545
+ 510 2572
= 2573 684
= 2572 1
+ 514 2534
+ 506 2576
+ 580 2544
+ 573 2578
= 2579 705
= 2578 1
+ 514 2533
+ 507 2582
+ 580 2543
+ 514 2584
= 2585 712
= 2584 1
+ 514 2532
+ 510 2588
+ 580 2542
+ 576 2590
= 2591 733
= 2590 1
+ 514 2531
+ 512 2594
+ 580 2541
+ 578 2596
= 2597 747
+ 580 754
+ 579 756
= 2599 2600
* 298 2013
+ 2602 8
+ 2602 1
+ 5 2604
= 2603 2605
all 2606
spec 34 514 324
spec 2607 513 2608
spec 2601 546 2609
refl 2595
law 2611
subst 2598 2594 548 2610 2612
+ 580 747
+ 578 756
= 2614 2615
spec 2607 512 2608
spec 2616 2531 2617
subst 2593 2595 549 2613 2618
refl 2589
law 2620
subst 2592 2588 549 2619 2621
+ 580 733
+ 576 756
= 2623 2624
spec 2607 510 2608
spec 2625 2532 2626
subst 2587 2589 2407 2622 2627
refl 2583
law 2629
subst 2586 2582 2407 2628 2630
+ 580 712
+ 514 756
= 2632 2633
spec 2607 507 2608
spec 2634 2533 2635
subst 2581 2583 2408 2631 2636
refl 2577
law 2638
subst 2580 2576 2408 2637 2639
+ 580 705
+ 573 756
= 2641 2642
spec 2607 506 2608
spec 2643 2534 2644
subst 2575 2577 2409 2640 2645
refl 2571
law 2647
subst 2574 2570 2409 2646 2648
+ 580 684
+ 510 756
= 2650 2651
spec 2607 503 2608
spec 2652 2535 2653
subst 2569 2571 2410 2649 2654
refl 2565
law 2656
subst 2568 2564 2410 2655 2657
+ 580 670
+ 568 756
= 2659 2660
spec 2607 500 2608
spec 2661 2536 2662
subst 2563 2565 2411 2658 2663
refl 2559
law 2665
subst 2562 2558 2411 2664 2666
+ 580 663
+ 567 756
= 2668 2669
spec 2607 498 2608
spec 2670 2537 2671
subst 2557 2559 2412 2667 2672
refl 2553
law 2674
subst 2556 2552 2412 2673 2675
+ 580 8
+ 5 756
= 2677 2678
spec 2607 1 2608
spec 2679 2538 2680
subst 2551 2553 2413 2676 2681
+ 546 1953
+ 514 2683
+ 583 1969
+ 580 2685
= 2686 756
= 2685 1
+ 513 545
+ 512 2689
+ 510 2690
+ 507 2691
+ 506 2692
+ 503 2693
+ 500 2694
+ 498 2695
+ 1 2696
+ 297 2697
+ 579 582
+ 578 2699
+ 576 2700
+ 514 2701
+ 573 2702
+ 510 2703
+ 568 2704
+ 567 2705
+ 5 2706
+ 350 2707
= 2708 1
+ 297 2696
+ 1 2710
+ 350 2706
+ 5 2712
= 2713 8
= 2712 1
+ 297 2695
+ 498 2716
+ 350 2705
+ 567 2718
= 2719 663
= 2718 1
+ 297 2694
+ 500 2722
+ 350 2704
+ 568 2724
= 2725 670
= 2724 1
+ 297 2693
+ 503 2728
+ 350 2703
+ 510 2730
= 2731 684
= 2730 1
+ 297 2692
+ 506 2734
+ 350 2702
+ 573 2736
= 2737 705
= 2736 1
+ 297 2691
+ 507 2740
+ 350 2701
+ 514 2742
= 2743 712
= 2742 1
+ 297 2690
+ 510 2746
+ 350 2700
+ 576 2748
= 2749 733
= 2748 1
+ 297 2689
+ 512 2752
+ 350 2699
+ 578 2754
= 2755 747
+ 350 754
+ 579 1066
= 2757 2758
+ 417 8
+ 417 1
+ 5 2761
= 2760 2762
all 2763
spec 34 297 324
spec 2764 513 2765
spec 2759 545 2766
refl 2753
law 2768
subst 2756 2752 2531 2767 2769
+ 350 747
+ 578 1066
= 2771 2772
spec 2764 512 2765
spec 2773 2689 2774
subst 2751 2753 2532 2770 2775
refl 2747
law 2777
subst 2750 2746 2532 2776 2778
+ 350 733
+ 576 1066
= 2780 2781
spec 2764 510 2765
spec 2782 2690 2783
subst 2745 2747 2533 2779 2784
refl 2741
law 2786
subst 2744 2740 2533 2785 2787
+ 350 712
+ 514 1066
= 2789 2790
spec 2764 507 2765
spec 2791 2691 2792
subst 2739 2741 2534 2788 2793
refl 2735
law 2795
subst 2738 2734 2534 2794 2796
+ 350 705
+ 573 1066
= 2798 2799
spec 2764 506 2765
spec 2800 2692 2801
subst 2733 2735 2535 2797 2802
refl 2729
law 2804
subst 2732 2728 2535 2803 2805
+ 350 684
+ 510 1066
= 2807 2808
spec 2764 503 2765
spec 2809 2693 2810
subst 2727 2729 2536 2806 2811
refl 2723
law 2813
subst 2726 2722 2536 2812 2814
+ 350 670
+ 568 1066
= 2816 2817
spec 2764 500 2765
spec 2818 2694 2819
subst 2721 2723 2537 2815 2820
refl 2717
law 2822
subst 2720 2716 2537 2821 2823
+ 350 663
+ 567 1066
= 2825 2826
spec 2764 498 2765
spec 2827 2695 2828
subst 2715 2717 2538 2824 2829
refl 2711
law 2831
subst 2714 2710 2538 2830 2832
+ 350 8
+ 5 1066
= 2834 2835
spec 2764 1 2765
spec 2836 2696 2837
subst 2709 2711 2539 2833 2838
+ 545 1953
+ 297 2840
+ 582 1969
+ 350 2842
= 2843 1066
= 2842 1
+ 513 544
+ 512 2846
+ 510 2847
+ 507 2848
+ 506 2849
+ 503 2850
+ 500 2851
+ 498 2852
+ 1 2853
+ 300 2854
+ 579 581
+ 578 2856
+ 576 2857
+ 514 2858
+ 573 2859
+ 510 2860
+ 568 2861
+ 567 2862
+ 5 2863
+ 351 2864
= 2865 1
+ 300 2853
+ 1 2867
+ 351 2863
+ 5 2869
= 2870 8
= 2869 1
+ 300 2852
+ 498 2873
+ 351 2862
+ 567 2875
= 2876 663
= 2875 1
+ 300 2851
+ 500 2879
+ 351 2861
+ 568 2881
= 2882 670
= 2881 1
+ 300 2850
+ 503 2885
+ 351 2860
+ 510 2887
= 2888 684
= 2887 1
+ 300 2849
+ 506 2891
+ 351 2859
+ 573 2893
= 2894 705
= 2893 1
+ 300 2848
+ 507 2897
+ 351 2858
+ 514 2899
= 2900 712
= 2899 1
+ 300 2847
+ 510 2903
+ 351 2857
+ 576 2905
= 2906 733
= 2905 1
+ 300 2846
+ 512 2909
+ 351 2856
+ 578 2911
= 2912 747
+ 351 754
+ 579 1068
= 2914 2915
+ 418 8
+ 418 1
+ 5 2918
= 2917 2919
all 2920
spec 34 300 324
spec 2921 513 2922
spec 2916 544 2923
refl 2910
law 2925
subst 2913 2909 2689 2924 2926
+ 351 747
+ 578 1068
= 2928 2929
spec 2921 512 2922
spec 2930 2846 2931
subst 2908 2910 2690 2927 2932
refl 2904
law 2934
subst 2907 2903 2690 2933 2935
+ 351 733
+ 576 1068
= 2937 2938
spec 2921 510 2922
spec 2939 2847 2940
subst 2902 2904 2691 2936 2941
refl 2898
law 2943
subst 2901 2897 2691 2942 2944
+ 351 712
+ 514 1068
= 2946 2947
spec 2921 507 2922
spec 2948 2848 2949
subst 2896 2898 2692 2945 2950
refl 2892
law 2952
subst 2895 2891 2692 2951 2953
+ 351 705
+ 573 1068
= 2955 2956
spec 2921 506 2922
spec 2957 2849 2958
subst 2890 2892 2693 2954 2959
refl 2886
law 2961
subst 2889 2885 2693 2960 2962
+ 351 684
+ 510 1068
= 2964 2965
spec 2921 503 2922
spec 2966 2850 2967
subst 2884 2886 2694 2963 2968
refl 2880
law 2970
subst 2883 2879 2694 2969 2971
+ 351 670
+ 568 1068
= 2973 2974
spec 2921 500 2922
spec 2975 2851 2976
subst 2878 2880 2695 2972 2977
refl 2874
law 2979
subst 2877 2873 2695 2978 2980
+ 351 663
+ 567 1068
= 2982 2983
spec 2921 498 2922
spec 2984 2852 2985
subst 2872 2874 2696 2981 2986
refl 2868
law 2988
subst 2871 2867 2696 2987 2989
+ 351 8
+ 5 1068
= 2991 2992
spec 2921 1 2922
spec 2993 2853 2994
subst 2866 2868 2697 2990 2995
+ 544 1953
+ 300 2997
+ 581 1969
+ 351 2999
= 3000 1068
= 2999 1
+ 513 290
+ 512 3003
+ 510 3004
+ 507 3005
+ 506 3006
+ 503 3007
+ 500 3008
+ 498 3009
+ 1 3010
+ 293 3011
+ 579 347
+ 578 3013
+ 576 3014
+ 514 3015
+ 573 3016
+ 510 3017
+ 568 3018
+ 567 3019
+ 5 3020
+ 290 3021
= 3022 1
+ 293 3010
+ 1 3024
+ 290 3020
+ 5 3026
= 3027 8
= 3026 1
+ 293 3009
+ 498 3030
+ 290 3019
+ 567 3032
= 3033 663
= 3032 1
+ 293 3008
+ 500 3036
+ 290 3018
+ 568 3038
= 3039 670
= 3038 1
+ 293 3007
+ 503 3042
+ 290 3017
+ 510 3044
= 3045 684
= 3044 1
+ 293 3006
+ 506 3048
+ 290 3016
+ 573 3050
= 3051 705
= 3050 1
+ 293 3005
+ 507 3054
+ 290 3015
+ 514 3056
= 3057 712
= 3056 1
+ 293 3004
+ 510 3060
+ 290 3014
+ 576 3062
= 3063 733
= 3062 1
+ 293 3003
+ 512 3066
+ 290 3013
+ 578 3068
= 3069 747
+ 290 754
+ 579 1402
= 3071 3072
+ 347 8
+ 347 1
+ 5 3075
= 3074 3076
all 3077
spec 34 293 324
spec 3078 513 3079
spec 3073 290 3080
refl 3067
law 3082
subst 3070 3066 2846 3081 3083
+ 290 747
+ 578 1402
= 3085 3086
spec 3078 512 3079
spec 3087 3003 3088
subst 3065 3067 2847 3084 3089
refl 3061
law 3091
subst 3064 3060 2847 3090 3092
+ 290 733
+ 576 1402
= 3094 3095
spec 3078 510 3079
spec 3096 3004 3097
subst 3059 3061 2848 3093 3098
refl 3055
law 3100
subst 3058 3054 2848 3099 3101
+ 290 712
+ 514 1402
= 3103 3104
spec 3078 507 3079
spec 3105 3005 3106
subst 3053 3055 2849 3102 3107
refl 3049
law 3109
subst 3052 3048 2849 3108 3110
+ 290 705
+ 573 1402
= 3112 3113
spec 3078 506 3079
spec 3114 3006 3115
subst 3047 3049 2850 3111 3116
refl 3043
law 3118
subst 3046 3042 2850 3117 3119
+ 290 684
+ 510 1402
= 3121 3122
spec 3078 503 3079
spec 3123 3007 3124
subst 3041 3043 2851 3120 3125
refl 3037
law 3127
subst 3040 3036 2851 3126 3128
+ 290 670
+ 568 1402
= 3130 3131
spec 3078 500 3079
spec 3132 3008 3133
subst 3035 3037 2852 3129 3134
refl 3031
law 3136
subst 3034 3030 2852 3135 3137
+ 290 663
+ 567 1402
= 3139 3140
spec 3078 498 3079
spec 3141 3009 3142
subst 3029 3031 2853 3138 3143
refl 3025
law 3145
subst 3028 3024 2853 3144 3146
+ 290 8
+ 5 1402
= 3148 3149
spec 3078 1 3079
spec 3150 3010 3151
subst 3023 3025 2854 3147 3152
+ 290 1953
+ 293 3154
+ 347 1969
+ 290 3156
= 3157 1402
= 3156 1
+ 290 1952
+ 1 3160
+ 347 1968
+ 5 3162
= 3163 8
= 3162 1
+ 290 1951
+ 498 3166
+ 347 1967
+ 567 3168
= 3169 663
= 3168 1
+ 290 1950
+ 500 3172
+ 347 1966
+ 568 3174
= 3175 670
= 3174 1
+ 290 1949
+ 503 3178
+ 347 1965
+ 510 3180
= 3181 684
= 3180 1
+ 290 1948
+ 506 3184
+ 347 1964
+ 573 3186
= 3187 705
= 3186 1
+ 290 1947
+ 507 3190
+ 347 1963
+ 514 3192
= 3193 712
= 3192 1
+ 290 1946
+ 510 3196
+ 347 1962
+ 576 3198
= 3199 733
= 3198 1
+ 290 513
+ 512 3202
+ 347 579
+ 578 3204
= 3205 747
+ 1 347
= 3075 3207
spec 15 290 324
spec 3208 513 3209
refl 3203
law 3211
subst 3206 3202 3003 3210 3212
+ 347 747
+ 578 3075
= 3214 3215
+ 414 8
+ 414 1
+ 5 3218
= 3217 3219
all 3220
spec 34 290 324
spec 3221 512 3222
spec 3216 513 3223
subst 3201 3203 3004 3213 3224
refl 3197
law 3226
subst 3200 3196 3004 3225 3227
+ 347 733
+ 576 3075
= 3229 3230
spec 3221 510 3222
spec 3231 1946 3232
subst 3195 3197 3005 3228 3233
refl 3191
law 3235
subst 3194 3190 3005 3234 3236
+ 347 712
+ 514 3075
= 3238 3239
spec 3221 507 3222
spec 3240 1947 3241
subst 3189 3191 3006 3237 3242
refl 3185
law 3244
subst 3188 3184 3006 3243 3245
+ 347 705
+ 573 3075
= 3247 3248
spec 3221 506 3222
spec 3249 1948 3250
subst 3183 3185 3007 3246 3251
refl 3179
law 3253
subst 3182 3178 3007 3252 3254
+ 347 684
+ 510 3075
= 3256 3257
spec 3221 503 3222
spec 3258 1949 3259
subst 3177 3179 3008 3255 3260
refl 3173
law 3262
subst 3176 3172 3008 3261 3263
+ 347 670
+ 568 3075
= 3265 3266
spec 3221 500 3222
spec 3267 1950 3268
subst 3171 3173 3009 3264 3269
refl 3167
law 3271
subst 3170 3166 3009 3270 3272
+ 347 663
+ 567 3075
= 3274 3275
spec 3221 498 3222
spec 3276 1951 3277
subst 3165 3167 3010 3273 3278
refl 3161
law 3280
subst 3164 3160 3010 3279 3281
spec 3221 1 3222
spec 3077 1952 3283
subst 3159 3161 3011 3282 3284
refl 3155
law 3286
subst 3158 3154 3011 3285 3287
+ 581 1
+ 290 3075
= 3289 3290
+ 347 5
+ 3292 1
= 3293 3074
all 3294
spec 23 293 324
spec 3295 290 3296
spec 3291 1953 3297
subst 3002 3155 3012 3288 3298
subst 3002 3012 2854 3153 3299
refl 2998
law 3301
subst 3001 2997 2854 3300 3302
+ 582 1
+ 351 3289
= 3304 3305
+ 418 5
+ 3307 1
= 3308 2917
all 3309
spec 23 300 324
spec 3310 544 3311
spec 3306 1953 3312
subst 2845 2998 2855 3303 3313
subst 2845 2855 2697 2996 3314
refl 2841
law 3316
subst 2844 2840 2697 3315 3317
+ 583 1
+ 350 3304
= 3319 3320
+ 417 5
+ 3322 1
= 3323 2760
all 3324
spec 23 297 324
spec 3325 545 3326
spec 3321 1953 3327
subst 2688 2841 2698 3318 3328
subst 2688 2698 2539 2839 3329
refl 2684
law 3331
subst 2687 2683 2539 3330 3332
+ 584 1
+ 580 3319
= 3334 3335
+ 2602 5
+ 3337 1
= 3338 2603
all 3339
spec 23 514 324
spec 3340 546 3341
spec 3336 1953 3342
subst 2530 2684 2540 3333 3343
subst 2530 2540 2413 2682 3344
refl 2526
law 3346
subst 2529 2525 2413 3345 3347
+ 1955 1
+ 577 3334
= 3349 3350
+ 2462 5
+ 3352 1
= 3353 2463
all 3354
spec 23 511 324
spec 3355 547 3356
spec 3351 1953 3357
subst 2406 2526 2414 3348 3358
subst 2406 2414 2305 2524 3359
refl 2402
law 3361
subst 2405 2401 2305 3360 3362
+ 1956 1
+ 575 3349
= 3364 3365
+ 2347 5
+ 3367 1
= 3368 2348
all 3369
spec 23 509 324
spec 3370 1939 3371
spec 3366 1953 3372
subst 2299 2402 2306 3363 3373
subst 2299 2306 2198 2400 3374
refl 2295
law 3376
subst 2298 2294 2198 3375 3377
+ 1957 1
+ 574 3364
= 3379 3380
+ 2240 5
+ 3382 1
= 3383 2241
all 3384
spec 23 508 324
spec 3385 1940 3386
spec 3381 1953 3387
subst 2192 2295 2199 3378 3388
subst 2192 2199 2123 2293 3389
refl 2188
law 3391
subst 2191 2187 2123 3390 3392
+ 1958 1
+ 572 3379
= 3394 3395
+ 2151 5
+ 3397 1
= 3398 2152
all 3399
spec 23 505 324
spec 3400 1941 3401
spec 3396 1953 3402
subst 2119 2188 2124 3393 3403
subst 2119 2124 2050 2186 3404
refl 2115
law 3406
subst 2118 2114 2050 3405 3407
+ 1959 1
+ 571 3394
= 3409 3410
+ 2078 5
+ 3412 1
= 3413 2079
all 3414
spec 23 504 324
spec 3415 1942 3416
spec 3411 1953 3417
subst 2046 2115 2051 3408 3418
subst 2046 2051 1992 2113 3419
refl 2042
law 3421
subst 2045 2041 1992 3420 3422
+ 1960 1
+ 570 3409
= 3424 3425
+ 2014 5
+ 3427 1
= 3428 2015
all 3429
spec 23 502 324
spec 3430 1943 3431
spec 3426 1953 3432
subst 1989 2042 1993 3423 3433
subst 1989 1993 1972 2040 3434
refl 1985
law 3436
subst 1988 1984 1972 3435 3437
+ 1961 1
+ 506 3424
= 3439 3440
+ 573 5
+ 3442 1
= 3443 1977
all 3444
spec 23 496 324
spec 3445 1944 3446
spec 3441 1953 3447
subst 1971 1985 1973 3438 3448
subst 1971 1973 563 1983 3449
+ 1945 391
+ 1961 486
= 3452 3439
= 486 1
+ 1953 0
add0 1953
law 3456
+ 1953 390
+ 1969 485
+ 1969 1
= 3459 3460
= 485 1
+ 511 514
+ 509 3463
+ 508 3464
+ 505 3465
+ 504 3466
+ 502 3467
+ 496 3468
* 3469 0
mul0 3469
law 3471
* 1 0
= 485 3473
= 463 1
+ 508 511
+ 504 3476
+ 496 3477
+ 509 514
+ 505 3479
+ 502 3480
+ 3478 3481
+ 574 577
+ 571 3483
+ 506 3484
+ 575 580
+ 572 3486
+ 570 3487
+ 3485 3488
= 3489 1
+ 3477 3481
+ 496 3491
+ 3484 3488
+ 506 3493
= 3494 656
= 3493 1
+ 502 3466
+ 504 3497
+ 571 677
+ 570 691
= 3499 3500
spec 2083 502 2084
spec 3501 3466 3502
+ 3476 3481
+ 504 3504
+ 3483 3488
+ 571 3506
= 3507 691
= 3506 1
+ 505 3464
+ 502 3510
+ 508 3511
+ 577 580
+ 575 3513
+ 572 3514
+ 570 3515
+ 574 3516
= 3517 1
+ 508 3510
+ 502 3519
+ 574 3515
+ 570 3521
= 3522 677
+ 574 698
+ 572 719
= 3524 3525
spec 2245 505 2246
spec 3526 3464 3527
refl 3520
law 3529
subst 3523 3519 3466 3528 3530
+ 574 677
+ 570 719
= 3532 3533
spec 2245 502 2246
spec 3534 3510 3535
subst 3518 3520 3497 3531 3536
+ 511 3481
+ 508 3538
+ 577 3488
+ 574 3540
= 3541 719
= 3540 1
+ 511 3480
+ 502 3544
+ 577 3487
+ 570 3546
= 3547 677
= 3546 1
+ 511 3479
+ 505 3550
+ 577 3486
+ 572 3552
= 3553 698
+ 577 726
+ 575 740
= 3555 3556
spec 2467 509 2468
spec 3557 514 3558
refl 3551
law 3560
subst 3554 3550 3464 3559 3561
+ 577 698
+ 572 740
= 3563 3564
spec 2467 505 2468
spec 3565 3479 3566
subst 3549 3551 3510 3562 3567
refl 3545
law 3569
subst 3548 3544 3510 3568 3570
+ 577 677
+ 570 740
= 3572 3573
spec 2467 502 2468
spec 3574 3480 3575
subst 3543 3545 3511 3571 3576
refl 3539
law 3578
subst 3542 3538 3511 3577 3579
+ 3483 1
+ 574 740
= 3581 3582
spec 3385 511 3386
spec 3583 3481 3584
subst 3509 3539 3512 3580 3585
subst 3509 3512 3497 3537 3586
refl 3505
law 3588
subst 3508 3504 3497 3587 3589
+ 3484 1
+ 571 3581
= 3591 3592
spec 3415 3476 3416
spec 3593 3481 3594
subst 3496 3505 3498 3590 3595
subst 3496 3498 3468 3503 3596
refl 3492
law 3598
subst 3495 3491 3468 3597 3599
+ 3485 1
+ 506 3591
= 3601 3602
spec 3445 3477 3446
spec 3603 3481 3604
subst 3490 3492 3469 3600 3605
+ 3478 341
+ 3485 462
= 3608 3601
= 462 1
* 5 289
* 17 292
* 109 292
* 124 289
+ 3613 3614
+ 3612 3615
+ 3611 3616
* 3617 298
* 17 299
* 109 289
+ 3614 308
+ 3620 3621
+ 3619 3622
* 3623 291
= 3624 1
* 3611 298
* 3616 298
+ 3626 3627
* 3619 291
* 3622 291
+ 3629 3630
= 3631 1
+ 502 3627
+ 570 3630
= 3634 677
= 3630 1
* 3612 298
* 3615 298
+ 3637 3638
* 3620 291
* 3621 291
+ 3640 3641
= 3642 1
+ 505 3638
+ 572 3641
= 3645 698
= 3641 1
* 3613 298
* 3614 298
+ 3648 3649
* 3614 291
* 308 291
+ 3651 3652
= 3653 1
+ 509 3649
+ 575 3652
= 3656 726
= 3652 1
* 289 298
* 124 3659
* 299 291
* 295 3661
* 295 1
= 3662 3663
* 299 1
* 1 299
= 3665 3666
spec 63 289 324
spec 3667 298 3668
refl 3660
law 3670
subst 3664 3659 501 3669 3671
* 308 1
* 295 3665
= 3673 3674
* 378 1
* 298 56
= 3676 3677
all 3678
spec 83 124 324
spec 3679 289 3680
spec 3675 298 3681
subst 3658 3660 514 3672 3682
refl 3655
law 3684
subst 3657 3649 514 3683 3685
+ 1 3652
= 3653 3687
= 3651 1
* 292 298
* 109 3690
* 289 291
* 124 3692
* 124 1
= 3693 3694
* 289 1
* 1 289
= 3696 3697
spec 63 292 324
spec 3698 298 3699
refl 3691
law 3701
subst 3695 3690 499 3700 3702
* 3614 1
* 124 3696
= 3704 3705
* 383 1
* 295 56
= 3707 3708
all 3709
spec 83 109 324
spec 3710 292 3711
spec 3706 298 3712
subst 3689 3691 509 3703 3713
refl 3650
law 3715
subst 3688 3648 509 3714 3716
subst 3654 3655 3479 3686 3717
* 3621 1
+ 3704 3673
= 3719 3720
+ 308 5
* 3722 1
+ 3673 56
= 3723 3724
all 3725
spec 77 3613 324
spec 3726 3614 3727
spec 3721 298 3728
subst 3647 3650 3479 3718 3729
refl 3644
law 3731
subst 3646 3638 3479 3730 3732
+ 1 3641
= 3642 3734
= 3640 1
* 17 3690
* 109 3692
* 109 1
= 3738 3739
refl 3737
law 3741
subst 3740 3690 499 3700 3742
* 3620 1
* 109 3696
= 3744 3745
* 124 5
* 3747 1
* 124 56
= 3748 3749
all 3750
spec 83 17 324
spec 3751 292 3752
spec 3746 298 3753
subst 3736 3737 505 3743 3754
refl 3639
law 3756
subst 3735 3637 505 3755 3757
subst 3643 3644 3480 3733 3758
* 3622 1
+ 3744 3719
= 3760 3761
* 124 299
+ 3763 5
* 3764 1
* 3763 1
+ 3766 56
= 3765 3767
all 3768
spec 77 3612 324
spec 3769 3615 3770
spec 3762 298 3771
subst 3636 3639 3480 3759 3772
refl 3633
law 3774
subst 3635 3627 3480 3773 3775
+ 1 3630
= 3631 3777
= 3629 1
* 5 3659
* 17 3661
= 3781 67
refl 3780
law 3783
subst 3782 3659 501 3669 3784
* 3619 1
* 17 3665
= 3786 3787
* 132 1
* 109 56
= 3789 3790
all 3791
spec 83 5 324
spec 3792 289 3793
spec 3788 298 3794
subst 3779 3780 502 3785 3795
refl 3628
law 3797
subst 3778 3626 502 3796 3798
subst 3632 3633 3481 3776 3799
* 3623 1
+ 3786 3760
= 3801 3802
* 109 296
+ 3804 5
* 3805 1
* 3804 1
+ 3807 56
= 3806 3808
all 3809
spec 77 3611 324
spec 3810 3616 3811
spec 3803 298 3812
subst 3625 3628 3481 3800 3813
* 1 291
= 462 3815
= 461 1
+ 3611 3614
+ 3612 3613
+ 3818 3819
+ 3619 308
+ 3620 3614
+ 3821 3822
= 3823 1
+ 3614 3819
+ 3611 3825
+ 308 3822
+ 3619 3827
+ 3619 1
= 3828 3829
= 3827 1
+ 3614 3613
+ 3612 3832
+ 308 3614
+ 3620 3834
+ 3620 1
= 3835 3836
+ 308 1
+ 1 308
= 3838 3839
spec 15 3614 324
spec 3840 3613 3841
refl 3833
law 3843
subst 3837 3832 3615 3842 3844
+ 308 3836
+ 3620 3838
= 3846 3847
all 909
spec 34 3614 324
spec 3849 3612 3850
spec 3848 3613 3851
subst 3831 3833 3616 3845 3852
refl 3826
law 3854
subst 3830 3825 3616 3853 3855
+ 3821 1
+ 3619 3838
= 3857 3858
+ 3805 1
+ 3804 8
= 3860 3861
all 3862
spec 23 3611 324
spec 3863 3614 3864
spec 3859 3819 3865
subst 3824 3826 3617 3856 3866
+ 3818 326
+ 3821 460
= 3869 3857
= 460 1
+ 17 109
* 3872 292
+ 109 124
* 3874 1
+ 3739 3694
= 3875 3876
* 315 1
+ 3694 56
= 3878 3879
all 3880
spec 77 17 324
spec 3881 109 3882
spec 3877 292 3883
= 460 3697
+ 1 124
= 125 3886
spec 15 109 324
spec 3887 17 3888
refl 326
law 3890
subst 3885 317 3872 3889 3891
subst 3871 3873 3819 3884 3892
refl 3868
law 3894
subst 3870 326 3819 3893 3895
+ 1 460
= 461 3897
= 459 1
+ 5 124
* 3900 289
+ 17 295
* 3902 1
+ 67 3663
= 3903 3904
* 143 1
+ 3739 56
= 3906 3907
all 3908
spec 77 5 324
spec 3909 124 3910
spec 3905 289 3911
= 459 3666
+ 295 1
+ 1 295
= 3914 3915
spec 15 124 324
spec 3916 5 3917
refl 325
law 3919
subst 3913 315 3900 3918 3920
subst 3899 3901 3818 3912 3921
refl 327
law 3923
subst 3898 325 3818 3922 3924
subst 3817 3868 3820 3896 3925
subst 3817 3820 3617 3867 3926
refl 341
law 3928
subst 3816 327 3617 3927 3929
subst 3610 3618 3481 3814 3930
refl 3607
law 3932
subst 3609 341 3481 3931 3933
+ 1 462
= 463 3935
= 458 1
* 5 292
* 17 289
* 124 292
+ 3620 3940
+ 3939 3941
+ 3938 3942
* 3943 295
* 109 299
+ 3763 497
+ 3945 3946
+ 3939 3947
* 3948 298
= 3949 1
* 3938 295
* 3942 295
+ 3951 3952
* 3939 298
* 3947 298
+ 3954 3955
= 3956 1
+ 496 3952
+ 506 3955
= 3959 656
= 3955 1
* 3939 295
* 3941 295
+ 3962 3963
* 3945 298
* 3946 298
+ 3965 3966
= 3967 1
+ 504 3963
+ 571 3966
= 3970 691
= 3966 1
* 3620 295
* 3940 295
+ 3973 3974
* 3763 298
* 497 298
+ 3976 3977
= 3978 1
+ 508 3974
+ 574 3977
= 3981 719
= 3977 1
* 292 295
* 124 3984
* 295 3659
= 3986 3663
spec 3698 295 3699
refl 3985
law 3989
subst 3987 3984 495 3988 3990
* 497 1
* 295 3696
= 3992 3993
spec 3679 292 3680
spec 3994 295 3995
subst 3983 3985 511 3991 3996
refl 3980
law 3998
subst 3982 3974 511 3997 3999
+ 1 3977
= 3978 4001
= 3976 1
* 109 436
* 299 298
* 124 4005
= 4006 3694
spec 3667 295 3668
refl 4004
law 4009
subst 4007 436 497 4008 4010
* 124 3665
= 3766 4012
spec 3710 289 3711
spec 4013 295 4014
subst 4003 4004 508 4011 4015
refl 3975
law 4017
subst 4002 3973 508 4016 4018
subst 3979 3980 3476 4000 4019
* 3946 1
+ 3766 3992
= 4021 4022
+ 297 5
* 4024 1
* 297 1
+ 4026 56
= 4025 4027
all 4028
spec 77 3620 324
spec 4029 3940 4030
spec 4023 295 4031
subst 3972 3975 3476 4020 4032
refl 3969
law 4034
subst 3971 3963 3476 4033 4035
+ 1 3966
= 3967 4037
= 3965 1
* 17 436
* 109 4005
= 4041 3739
refl 4040
law 4043
subst 4042 436 497 4008 4044
* 3945 1
* 109 3665
= 4046 4047
spec 3751 289 3752
spec 4048 295 4049
subst 4039 4040 504 4045 4050
refl 3964
law 4052
subst 4038 3962 504 4051 4053
subst 3968 3969 3477 4036 4054
* 3947 1
+ 4046 4021
= 4056 4057
* 124 296
+ 4059 5
* 4060 1
* 4059 1
+ 4062 56
= 4061 4063
all 4064
spec 77 3939 324
spec 4065 3941 4066
spec 4058 295 4067
subst 3961 3964 3477 4055 4068
refl 3958
law 4070
subst 3960 3952 3477 4069 4071
+ 1 3955
= 3956 4073
= 3954 1
* 5 3984
* 17 3659
= 4077 67
refl 4076
law 4079
subst 4078 3984 495 3988 4080
* 3939 1
* 17 3696
= 4082 4083
spec 3792 292 3793
spec 4084 295 4085
subst 4075 4076 496 4081 4086
refl 3953
law 4088
subst 4074 3951 496 4087 4089
subst 3957 3958 3478 4072 4090
* 3948 1
+ 4082 4056
= 4092 4093
+ 3945 5
* 4095 1
+ 4046 56
= 4096 4097
all 4098
spec 77 3938 324
spec 4099 3942 4100
spec 4094 295 4101
subst 3950 3953 3478 4091 4102
* 1 298
= 458 4104
= 457 1
+ 3939 3620
+ 3938 3940
+ 4107 4108
+ 3945 3763
+ 3939 497
+ 4110 4111
= 4112 1
+ 3938 3941
+ 3939 4114
+ 3939 1
+ 3945 4116
+ 3945 1
+ 3939 4118
= 4117 4119
+ 4059 8
+ 4059 1
+ 5 4122
= 4121 4123
all 4124
spec 34 3939 324
spec 4125 3938 4126
spec 4120 3941 4127
+ 3620 4108
+ 3939 4129
+ 3763 4111
+ 3945 4131
= 4132 4118
+ 3763 4116
+ 3763 1
+ 3939 4135
= 4134 4136
+ 297 8
+ 297 1
+ 5 4139
= 4138 4140
all 4141
spec 34 3620 324
spec 4142 3938 4143
spec 4137 3940 4144
refl 4130
law 4146
subst 4133 4129 4114 4145 4147
+ 4110 1
+ 3945 4135
= 4149 4150
+ 4060 1
= 4152 4121
all 4153
spec 23 3939 324
spec 4154 3620 4155
spec 4151 4108 4156
subst 4113 4130 4115 4148 4157
subst 4113 4115 3943 4128 4158
+ 4107 330
+ 4110 456
= 4161 4149
= 456 1
* 3900 292
spec 3905 292 3911
= 456 3697
refl 330
law 4167
subst 4166 315 3900 3918 4168
subst 4163 4164 4108 4165 4169
refl 4160
law 4171
subst 4162 330 4108 4170 4172
+ 1 456
= 457 4174
= 454 1
* 3872 289
spec 3877 289 3883
= 454 3666
refl 329
law 4180
subst 4179 317 3872 3889 4181
subst 4176 4177 4107 4178 4182
refl 331
law 4184
subst 4175 329 4107 4183 4185
subst 4106 4160 4109 4173 4186
subst 4106 4109 3943 4159 4187
refl 340
law 4189
subst 4105 331 3943 4188 4190
subst 3937 3944 3478 4103 4191
refl 342
law 4193
subst 3936 340 3478 4192 4194
subst 3475 3607 3482 3934 4195
subst 3475 3482 3469 3606 4196
refl 390
law 4198
subst 3474 342 3469 4197 4199
subst 3462 3470 0 3472 4200
refl 3458
law 4202
subst 3461 390 0 4201 4203
+ 1 485
= 486 4205
= 484 1
* 1953 51
* 1969 51
= 4209 1
* 1952 51
+ 52 4211
* 5 51
* 1968 51
+ 4213 4214
= 4215 1
+ 1 4211
+ 5 4214
= 4218 8
= 4214 1
* 498 51
* 1951 51
+ 4221 4222
* 567 51
* 1967 51
+ 4224 4225
= 4226 1
+ 498 4222
+ 567 4225
= 4229 663
= 4225 1
* 500 51
* 1950 51
+ 4232 4233
* 568 51
* 1966 51
+ 4235 4236
= 4237 1
+ 500 4233
+ 568 4236
= 4240 670
= 4236 1
* 503 51
* 1949 51
+ 4243 4244
* 510 51
* 1965 51
+ 4246 4247
= 4248 1
+ 503 4244
+ 510 4247
= 4251 684
= 4247 1
* 506 51
* 1948 51
+ 4254 4255
* 573 51
* 1964 51
+ 4257 4258
= 4259 1
+ 506 4255
+ 573 4258
= 4262 705
= 4258 1
* 507 51
* 1947 51
+ 4265 4266
* 514 51
* 1963 51
+ 4268 4269
= 4270 1
+ 507 4266
+ 514 4269
= 4273 712
= 4269 1
* 1946 51
+ 4246 4276
* 576 51
* 1962 51
+ 4278 4279
= 4280 1
+ 510 4276
+ 576 4279
= 4283 733
= 4279 1
* 512 51
* 513 51
+ 4286 4287
* 578 51
* 579 51
+ 4289 4290
= 4291 1
+ 512 4287
+ 578 4290
= 4294 747
spec 53 513 324
refl 4293
law 4297
subst 4295 4287 513 4296 4298
+ 1 4290
= 4291 4300
spec 53 512 324
refl 4288
law 4303
subst 4301 4286 512 4302 4304
subst 4292 4293 1946 4299 4305
* 1962 1
* 578 1
* 579 1
+ 4308 4309
= 4307 4310
* 298 351
+ 4312 5
* 4313 1
* 4312 1
+ 4315 56
= 4314 4316
all 4317
spec 77 512 324
spec 4318 513 4319
spec 4311 51 4320
subst 4285 4288 1946 4306 4321
refl 4282
law 4323
subst 4284 4276 1946 4322 4324
+ 1 4279
= 4280 4326
spec 53 510 324
refl 4277
law 4329
subst 4327 4246 510 4328 4330
subst 4281 4282 1947 4325 4331
* 1963 1
* 576 1
+ 4334 4307
= 4333 4335
* 295 2013
+ 4337 5
* 4338 1
* 4337 1
+ 4340 56
= 4339 4341
all 4342
spec 77 510 324
spec 4343 1946 4344
spec 4336 51 4345
subst 4275 4277 1947 4332 4346
refl 4272
law 4348
subst 4274 4266 1947 4347 4349
+ 1 4269
= 4270 4351
spec 53 507 324
refl 4267
law 4354
subst 4352 4265 507 4353 4355
subst 4271 4272 1948 4350 4356
* 1964 1
* 514 1
+ 4359 4333
= 4358 4360
+ 580 5
* 4362 1
* 580 1
+ 4364 56
= 4363 4365
all 4366
spec 77 507 324
spec 4367 1947 4368
spec 4361 51 4369
subst 4264 4267 1948 4357 4370
refl 4261
law 4372
subst 4263 4255 1948 4371 4373
+ 1 4258
= 4259 4375
spec 53 506 324
refl 4256
law 4378
subst 4376 4254 506 4377 4379
subst 4260 4261 1949 4374 4380
* 1965 1
* 573 1
+ 4383 4358
= 4382 4384
* 124 2013
+ 4386 5
* 4387 1
* 4386 1
+ 4389 56
= 4388 4390
all 4391
spec 77 506 324
spec 4392 1948 4393
spec 4385 51 4394
subst 4253 4256 1949 4381 4395
refl 4250
law 4397
subst 4252 4244 1949 4396 4398
+ 1 4247
= 4248 4400
spec 53 503 324
refl 4245
law 4403
subst 4401 4243 503 4402 4404
subst 4249 4250 1950 4399 4405
* 1966 1
* 510 1
+ 4408 4382
= 4407 4409
+ 576 5
* 4411 1
+ 4334 56
= 4412 4413
all 4414
spec 77 503 324
spec 4415 1949 4416
spec 4410 51 4417
subst 4242 4245 1950 4406 4418
refl 4239
law 4420
subst 4241 4233 1950 4419 4421
+ 1 4236
= 4237 4423
spec 53 500 324
refl 4234
law 4426
subst 4424 4232 500 4425 4427
subst 4238 4239 1951 4422 4428
* 1967 1
* 568 1
+ 4431 4407
= 4430 4432
* 109 355
+ 4434 5
* 4435 1
* 4434 1
+ 4437 56
= 4436 4438
all 4439
spec 77 500 324
spec 4440 1950 4441
spec 4433 51 4442
subst 4231 4234 1951 4429 4443
refl 4228
law 4445
subst 4230 4222 1951 4444 4446
+ 1 4225
= 4226 4448
spec 53 498 324
refl 4223
law 4451
subst 4449 4221 498 4450 4452
subst 4227 4228 1952 4447 4453
* 1968 1
* 567 1
+ 4456 4430
= 4455 4457
* 109 351
+ 4459 5
* 4460 1
* 4459 1
+ 4462 56
= 4461 4463
all 4464
spec 77 498 324
spec 4465 1951 4466
spec 4458 51 4467
subst 4220 4223 1952 4454 4468
refl 4217
law 4470
subst 4219 4211 1952 4469 4471
+ 1 4214
= 4215 4473
spec 53 1 324
refl 4212
law 4476
subst 4474 52 1 4475 4477
subst 4216 4217 1953 4472 4478
* 1969 1
+ 56 4455
= 4480 4481
spec 77 1 324
spec 76 1952 4483
spec 4482 51 4484
subst 4210 4212 1953 4479 4485
= 484 52
= 468 1
+ 1952 1
+ 1968 5
= 4490 1
+ 1 1951
+ 498 4492
+ 567 8
+ 5 663
= 4494 4495
+ 4459 8
+ 4459 1
+ 5 4498
= 4497 4499
all 4500
spec 34 498 324
spec 4501 1 4502
spec 4496 1951 4503
+ 1951 1
+ 498 4505
+ 1967 5
+ 567 4507
= 4508 663
= 4507 1
+ 1 1950
+ 500 4511
+ 568 8
+ 5 670
= 4513 4514
+ 4434 8
+ 4434 1
+ 5 4517
= 4516 4518
all 4519
spec 34 500 324
spec 4520 1 4521
spec 4515 1950 4522
+ 1950 1
+ 500 4524
+ 1966 5
+ 568 4526
= 4527 670
= 4526 1
+ 1 1949
+ 503 4530
+ 510 8
+ 5 684
= 4532 4533
+ 576 8
+ 5 733
= 4535 4536
all 4537
spec 34 503 324
spec 4538 1 4539
spec 4534 1949 4540
+ 1949 1
+ 503 4542
+ 1965 5
+ 510 4544
= 4545 684
= 4544 1
+ 1 1948
+ 506 4548
+ 4386 8
+ 4386 1
+ 5 4551
= 4550 4552
all 4553
spec 34 506 324
spec 4554 1 4555
spec 1979 1948 4556
+ 1948 1
+ 506 4558
+ 1964 5
+ 573 4560
= 4561 705
= 4560 1
+ 1 1947
+ 507 4564
+ 514 8
+ 5 712
= 4566 4567
all 2679
spec 34 507 324
spec 4569 1 4570
spec 4568 1947 4571
+ 1947 1
+ 507 4573
+ 1963 5
+ 514 4575
= 4576 712
= 4575 1
+ 1 1946
+ 510 4579
+ 4337 8
+ 4337 1
+ 5 4582
= 4581 4583
all 4584
spec 34 510 324
spec 4585 1 4586
spec 4537 1946 4587
+ 1946 1
+ 510 4589
+ 1962 5
+ 576 4591
= 4592 733
= 4591 1
+ 1 513
+ 512 4595
+ 578 8
+ 5 747
= 4597 4598
+ 4312 8
+ 4312 1
+ 5 4601
= 4600 4602
all 4603
spec 34 512 324
spec 4604 1 4605
spec 4599 513 4606
+ 513 1
+ 512 4608
+ 579 5
+ 578 4610
= 4611 747
+ 1 579
= 754 4613
spec 15 513 324
spec 4614 1 4615
refl 4609
law 4617
subst 4612 4608 4595 4616 4618
+ 1962 1
+ 578 754
= 4620 4621
+ 4313 1
= 4623 4600
all 4624
spec 23 512 324
spec 4625 513 4626
spec 4622 1 4627
subst 4594 4609 4596 4619 4628
subst 4594 4596 4579 4607 4629
refl 4590
law 4631
subst 4593 4589 4579 4630 4632
+ 1963 1
+ 576 4620
= 4634 4635
+ 4338 1
= 4637 4581
all 4638
spec 23 510 324
spec 4639 1946 4640
spec 4636 1 4641
subst 4578 4590 4580 4633 4642
subst 4578 4580 4564 4588 4643
refl 4574
law 4645
subst 4577 4573 4564 4644 4646
+ 1964 1
+ 514 4634
= 4648 4649
+ 4362 1
= 4651 2677
all 4652
spec 23 507 324
spec 4653 1947 4654
spec 4650 1 4655
subst 4563 4574 4565 4647 4656
subst 4563 4565 4548 4572 4657
refl 4559
law 4659
subst 4562 4558 4548 4658 4660
+ 1965 1
+ 573 4648
= 4662 4663
+ 4387 1
= 4665 4550
all 4666
spec 23 506 324
spec 4667 1948 4668
spec 4664 1 4669
subst 4547 4559 4549 4661 4670
subst 4547 4549 4530 4557 4671
refl 4543
law 4673
subst 4546 4542 4530 4672 4674
+ 1966 1
+ 510 4662
= 4676 4677
+ 4411 1
= 4679 4535
all 4680
spec 23 503 324
spec 4681 1949 4682
spec 4678 1 4683
subst 4529 4543 4531 4675 4684
subst 4529 4531 4511 4541 4685
refl 4525
law 4687
subst 4528 4524 4511 4686 4688
+ 1967 1
+ 568 4676
= 4690 4691
+ 4435 1
= 4693 4516
all 4694
spec 23 500 324
spec 4695 1950 4696
spec 4692 1 4697
subst 4510 4525 4512 4689 4698
subst 4510 4512 4492 4523 4699
refl 4506
law 4701
subst 4509 4505 4492 4700 4702
+ 1968 1
+ 567 4690
= 4704 4705
+ 4460 1
= 4707 4497
all 4708
spec 23 498 324
spec 4709 1951 4710
spec 4706 1 4711
subst 4491 4506 4493 4703 4712
subst 4491 4493 1953 4504 4713
= 468 13
= 467 1
+ 507 512
+ 503 4717
+ 498 4718
+ 510 513
+ 506 4720
+ 500 4721
+ 4719 4722
+ 514 578
+ 510 4724
+ 567 4725
+ 576 579
+ 573 4727
+ 568 4728
+ 4726 4729
= 4730 1
+ 4718 4722
+ 498 4732
+ 4725 4729
+ 567 4734
= 4735 663
= 4734 1
+ 500 1949
+ 503 4738
+ 510 670
+ 568 684
= 4740 4741
spec 4538 500 4539
spec 4742 1949 4743
+ 4717 4722
+ 503 4745
+ 4724 4729
+ 510 4747
= 4748 684
= 4747 1
+ 506 1947
+ 500 4751
+ 507 4752
+ 573 1963
+ 568 4754
+ 514 4755
= 4756 1
+ 507 4751
+ 500 4758
+ 514 4754
+ 568 4760
= 4761 670
+ 514 705
+ 573 712
= 4763 4764
spec 4569 506 4570
spec 4765 1947 4766
refl 4759
law 4768
subst 4762 4758 1949 4767 4769
+ 514 670
+ 568 712
= 4771 4772
spec 4569 500 4570
spec 4773 4751 4774
subst 4757 4759 4738 4770 4775
+ 512 4722
+ 507 4777
+ 578 4729
+ 514 4779
= 4780 712
= 4779 1
+ 512 4721
+ 500 4783
+ 578 4728
+ 568 4785
= 4786 670
= 4785 1
+ 512 4720
+ 506 4789
+ 578 4727
+ 573 4791
= 4792 705
+ 578 733
+ 576 747
= 4794 4795
spec 4604 510 4605
spec 4796 513 4797
refl 4790
law 4799
subst 4793 4789 1947 4798 4800
+ 578 705
+ 573 747
= 4802 4803
spec 4604 506 4605
spec 4804 4720 4805
subst 4788 4790 4751 4801 4806
refl 4784
law 4808
subst 4787 4783 4751 4807 4809
+ 578 670
+ 568 747
= 4811 4812
spec 4604 500 4605
spec 4813 4721 4814
subst 4782 4784 4752 4810 4815
refl 4778
law 4817
subst 4781 4777 4752 4816 4818
+ 4724 1
+ 514 747
= 4820 4821
spec 4653 512 4654
spec 4822 4722 4823
subst 4750 4778 4753 4819 4824
subst 4750 4753 4738 4776 4825
refl 4746
law 4827
subst 4749 4745 4738 4826 4828
+ 4725 1
+ 510 4820
= 4830 4831
spec 4681 4717 4682
spec 4832 4722 4833
subst 4737 4746 4739 4829 4834
subst 4737 4739 1951 4744 4835
refl 4733
law 4837
subst 4736 4732 1951 4836 4838
+ 4726 1
+ 567 4830
= 4840 4841
spec 4709 4718 4710
spec 4842 4722 4843
subst 4731 4733 1952 4839 4844
+ 4719 337
+ 4726 466
= 4847 4840
= 466 1
* 3943 298
* 3948 291
= 4851 1
* 3938 298
* 3942 298
+ 4853 4854
* 3939 291
* 3947 291
+ 4856 4857
= 4858 1
+ 500 4854
+ 568 4857
= 4861 670
= 4857 1
* 3941 298
+ 3954 4864
* 3945 291
* 3946 291
+ 4866 4867
= 4868 1
+ 506 4864
+ 573 4867
= 4871 705
= 4867 1
* 3620 298
* 3940 298
+ 4874 4875
* 3763 291
* 497 291
+ 4877 4878
= 4879 1
+ 510 4875
+ 576 4878
= 4882 733
= 4878 1
* 124 3690
* 295 3692
= 4886 3663
refl 4885
law 4888
subst 4887 3690 499 3700 4889
spec 3994 298 3995
subst 4884 4885 513 4890 4891
refl 4881
law 4893
subst 4883 4875 513 4892 4894
+ 1 4878
= 4879 4896
= 4877 1
* 109 3659
* 124 3661
= 4900 3694
refl 4899
law 4902
subst 4901 3659 501 3669 4903
spec 4013 298 4014
subst 4898 4899 510 4904 4905
refl 4876
law 4907
subst 4897 4874 510 4906 4908
subst 4880 4881 4720 4895 4909
spec 4023 298 4031
subst 4873 4876 4720 4910 4911
refl 4870
law 4913
subst 4872 4864 4720 4912 4914
+ 1 4867
= 4868 4916
= 4866 1
* 109 3661
= 4919 3739
refl 4077
law 4921
subst 4920 3659 501 3669 4922
spec 4048 298 4049
subst 4918 4077 506 4923 4924
refl 4865
law 4926
subst 4917 3954 506 4925 4927
subst 4869 4870 4721 4915 4928
spec 4058 298 4067
subst 4863 4865 4721 4929 4930
refl 4860
law 4932
subst 4862 4854 4721 4931 4933
+ 1 4857
= 4858 4935
= 4856 1
* 5 3690
* 17 3692
= 4939 67
refl 4938
law 4941
subst 4940 3690 499 3700 4942
spec 4084 298 4085
subst 4937 4938 500 4943 4944
refl 4855
law 4946
subst 4936 4853 500 4945 4947
subst 4859 4860 4722 4934 4948
spec 4094 298 4101
subst 4852 4855 4722 4949 4950
= 466 3815
refl 337
law 4953
subst 4952 331 3943 4188 4954
subst 4849 4850 4722 4951 4955
refl 4846
law 4957
subst 4848 337 4722 4956 4958
+ 1 466
= 467 4960
= 465 1
* 3617 295
* 3623 298
= 4964 1
* 3611 295
* 3616 295
+ 4966 4967
* 3619 298
* 3622 298
+ 4969 4970
= 4971 1
+ 498 4967
+ 567 4970
= 4974 663
= 4970 1
* 3612 295
* 3615 295
+ 4977 4978
* 3621 298
+ 4874 4980
= 4981 1
+ 503 4978
+ 510 4980
= 4984 684
= 4980 1
* 3613 295
* 3614 295
+ 4987 4988
* 308 298
+ 3649 4990
= 4991 1
+ 507 4988
+ 514 4990
= 4994 712
= 4990 1
* 124 436
* 295 4005
= 4998 3663
refl 4997
law 5000
subst 4999 436 497 4008 5001
spec 3675 295 3681
subst 4996 4997 512 5002 5003
refl 4993
law 5005
subst 4995 4988 512 5004 5006
+ 1 4990
= 4991 5008
= 3649 1
* 109 3984
= 3660 3694
refl 5011
law 5013
subst 5012 3984 495 3988 5014
spec 3706 295 3712
subst 5010 5011 507 5015 5016
refl 4989
law 5018
subst 5009 4987 507 5017 5019
subst 4992 4993 4717 5007 5020
spec 3721 295 3728
subst 4986 4989 4717 5021 5022
refl 4983
law 5024
subst 4985 4978 4717 5023 5025
+ 1 4980
= 4981 5027
= 4874 1
* 17 3984
= 4899 3739
refl 5030
law 5032
subst 5031 3984 495 3988 5033
spec 3746 295 3753
subst 5029 5030 503 5034 5035
refl 4979
law 5037
subst 5028 4977 503 5036 5038
subst 4982 4983 4718 5026 5039
spec 3762 295 3771
subst 4976 4979 4718 5040 5041
refl 4973
law 5043
subst 4975 4967 4718 5042 5044
+ 1 4970
= 4971 5046
= 4969 1
* 5 436
* 17 4005
= 5050 67
refl 5049
law 5052
subst 5051 436 497 4008 5053
spec 3788 295 3794
subst 5048 5049 498 5054 5055
refl 4968
law 5057
subst 5047 4966 498 5056 5058
subst 4972 4973 4719 5045 5059
spec 3803 295 3812
subst 4965 4968 4719 5060 5061
= 465 4104
refl 336
law 5064
subst 5063 327 3617 3927 5065
subst 4962 4963 4719 5062 5066
refl 338
law 5068
subst 4961 336 4719 5067 5069
subst 4716 4846 4723 4959 5070
subst 4716 4723 1952 4845 5071
refl 339
law 5073
subst 4715 338 1952 5072 5074
subst 4488 4489 1953 4714 5075
refl 389
law 5077
subst 4487 339 1953 5076 5078
subst 4207 4208 1953 4486 5079
refl 391
law 5081
subst 4206 389 1953 5080 5082
subst 3454 3458 3455 4204 5083
subst 3454 3455 1953 3457 5084
refl 3451
law 5086
subst 3453 391 1953 5085 5087
+ 1 486
= 487 5089
= 483 1
+ 514 301
+ 511 5092
+ 509 5093
+ 508 5094
+ 505 544
+ 504 5096
+ 502 5097
+ 496 5098
+ 5095 5099
+ 580 352
+ 577 5101
+ 575 5102
+ 574 5103
+ 572 581
+ 571 5105
+ 570 5106
+ 506 5107
+ 5104 5108
= 5109 1
+ 505 1940
+ 504 5111
+ 502 5112
+ 496 5113
+ 508 5114
+ 572 1956
+ 571 5116
+ 570 5117
+ 506 5118
+ 574 5119
= 5120 1
+ 508 5113
+ 496 5122
+ 574 5118
+ 506 5124
= 5125 656
= 5124 1
+ 508 5112
+ 502 5128
+ 574 5117
+ 570 5130
= 5131 677
= 5130 1
+ 508 5111
+ 504 5134
+ 574 5116
+ 571 5136
= 5137 691
spec 3526 1940 3527
refl 5135
law 5140
subst 5138 5134 1942 5139 5141
+ 574 691
+ 571 719
= 5143 5144
spec 2245 504 2246
spec 5145 5111 5146
subst 5133 5135 1943 5142 5147
refl 5129
law 5149
subst 5132 5128 1943 5148 5150
spec 3534 5112 3535
subst 5127 5129 1944 5151 5152
refl 5123
law 5154
subst 5126 5122 1944 5153 5155
+ 574 656
+ 506 719
= 5157 5158
spec 2245 496 2246
spec 5159 5113 5160
subst 5121 5123 1945 5156 5161
+ 5094 5099
+ 508 5163
+ 5103 5108
+ 574 5165
= 5166 719
= 5165 1
+ 505 1939
+ 504 5169
+ 502 5170
+ 496 5171
+ 509 5172
+ 572 1955
+ 571 5174
+ 570 5175
+ 506 5176
+ 575 5177
= 5178 1
+ 509 5171
+ 496 5180
+ 575 5176
+ 506 5182
= 5183 656
= 5182 1
+ 509 5170
+ 502 5186
+ 575 5175
+ 570 5188
= 5189 677
= 5188 1
+ 509 5169
+ 504 5192
+ 575 5174
+ 571 5194
= 5195 691
+ 575 698
+ 572 726
= 5197 5198
spec 2352 505 2353
spec 5199 1939 5200
refl 5193
law 5202
subst 5196 5192 5111 5201 5203
+ 575 691
+ 571 726
= 5205 5206
spec 2352 504 2353
spec 5207 5169 5208
subst 5191 5193 5112 5204 5209
refl 5187
law 5211
subst 5190 5186 5112 5210 5212
+ 575 677
+ 570 726
= 5214 5215
spec 2352 502 2353
spec 5216 5170 5217
subst 5185 5187 5113 5213 5218
refl 5181
law 5220
subst 5184 5180 5113 5219 5221
+ 575 656
+ 506 726
= 5223 5224
spec 2352 496 2353
spec 5225 5171 5226
subst 5179 5181 5114 5222 5227
+ 5093 5099
+ 509 5229
+ 5102 5108
+ 575 5231
= 5232 726
= 5231 1
+ 505 547
+ 504 5235
+ 502 5236
+ 496 5237
+ 511 5238
+ 572 584
+ 571 5240
+ 570 5241
+ 506 5242
+ 577 5243
= 5244 1
+ 511 5237
+ 496 5246
+ 577 5242
+ 506 5248
= 5249 656
= 5248 1
+ 511 5236
+ 502 5252
+ 577 5241
+ 570 5254
= 5255 677
= 5254 1
+ 511 5235
+ 504 5258
+ 577 5240
+ 571 5260
= 5261 691
spec 3565 547 3566
refl 5259
law 5264
subst 5262 5258 5169 5263 5265
+ 577 691
+ 571 740
= 5267 5268
spec 2467 504 2468
spec 5269 5235 5270
subst 5257 5259 5170 5266 5271
refl 5253
law 5273
subst 5256 5252 5170 5272 5274
spec 3574 5236 3575
subst 5251 5253 5171 5275 5276
refl 5247
law 5278
subst 5250 5246 5171 5277 5279
+ 577 656
+ 506 740
= 5281 5282
spec 2467 496 2468
spec 5283 5237 5284
subst 5245 5247 5172 5280 5285
+ 5092 5099
+ 511 5287
+ 5101 5108
+ 577 5289
= 5290 740
= 5289 1
+ 505 546
+ 504 5293
+ 502 5294
+ 496 5295
+ 514 5296
+ 572 583
+ 571 5298
+ 570 5299
+ 506 5300
+ 580 5301
= 5302 1
+ 514 5295
+ 496 5304
+ 580 5300
+ 506 5306
= 5307 656
= 5306 1
+ 514 5294
+ 502 5310
+ 580 5299
+ 570 5312
= 5313 677
= 5312 1
+ 514 5293
+ 504 5316
+ 580 5298
+ 571 5318
= 5319 691
+ 580 698
+ 572 756
= 5321 5322
spec 2607 505 2608
spec 5323 546 5324
refl 5317
law 5326
subst 5320 5316 5235 5325 5327
+ 580 691
+ 571 756
= 5329 5330
spec 2607 504 2608
spec 5331 5293 5332
subst 5315 5317 5236 5328 5333
refl 5311
law 5335
subst 5314 5310 5236 5334 5336
+ 580 677
+ 570 756
= 5338 5339
spec 2607 502 2608
spec 5340 5294 5341
subst 5309 5311 5237 5337 5342
refl 5305
law 5344
subst 5308 5304 5237 5343 5345
+ 580 656
+ 506 756
= 5347 5348
spec 2607 496 2608
spec 5349 5295 5350
subst 5303 5305 5238 5346 5351
+ 301 5099
+ 514 5353
+ 352 5108
+ 580 5355
= 5356 756
= 5355 1
+ 505 545
+ 504 5359
+ 502 5360
+ 496 5361
+ 297 5362
+ 572 582
+ 571 5364
+ 570 5365
+ 506 5366
+ 350 5367
= 5368 1
+ 297 5361
+ 496 5370
+ 350 5366
+ 506 5372
= 5373 656
= 5372 1
+ 297 5360
+ 502 5376
+ 350 5365
+ 570 5378
= 5379 677
= 5378 1
+ 297 5359
+ 504 5382
+ 350 5364
+ 571 5384
= 5385 691
+ 350 698
+ 572 1066
= 5387 5388
spec 2764 505 2765
spec 5389 545 5390
refl 5383
law 5392
subst 5386 5382 5293 5391 5393
+ 350 691
+ 571 1066
= 5395 5396
spec 2764 504 2765
spec 5397 5359 5398
subst 5381 5383 5294 5394 5399
refl 5377
law 5401
subst 5380 5376 5294 5400 5402
+ 350 677
+ 570 1066
= 5404 5405
spec 2764 502 2765
spec 5406 5360 5407
subst 5375 5377 5295 5403 5408
refl 5371
law 5410
subst 5374 5370 5295 5409 5411
+ 350 656
+ 506 1066
= 5413 5414
spec 2764 496 2765
spec 5415 5361 5416
subst 5369 5371 5296 5412 5417
+ 300 5099
+ 297 5419
+ 351 5108
+ 350 5421
= 5422 1066
= 5421 1
+ 300 5098
+ 496 5425
+ 351 5107
+ 506 5427
= 5428 656
= 5427 1
+ 300 5097
+ 502 5431
+ 351 5106
+ 570 5433
= 5434 677
= 5433 1
+ 300 5096
+ 504 5437
+ 351 5105
+ 571 5439
= 5440 691
+ 351 698
+ 572 1068
= 5442 5443
spec 2921 505 2922
spec 5444 544 5445
refl 5438
law 5447
subst 5441 5437 5359 5446 5448
+ 351 691
+ 571 1068
= 5450 5451
spec 2921 504 2922
spec 5452 5096 5453
subst 5436 5438 5360 5449 5454
refl 5432
law 5456
subst 5435 5431 5360 5455 5457
+ 351 677
+ 570 1068
= 5459 5460
spec 2921 502 2922
spec 5461 5097 5462
subst 5430 5432 5361 5458 5463
refl 5426
law 5465
subst 5429 5425 5361 5464 5466
+ 351 656
+ 506 1068
= 5468 5469
spec 2921 496 2922
spec 5470 5098 5471
subst 5424 5426 5362 5467 5472
refl 5420
law 5474
subst 5423 5419 5362 5473 5475
+ 352 1
+ 350 1068
= 5477 5478
spec 3325 300 3326
spec 5479 5099 5480
subst 5358 5420 5363 5476 5481
subst 5358 5363 5296 5418 5482
refl 5354
law 5484
subst 5357 5353 5296 5483 5485
+ 5101 1
+ 580 5477
= 5487 5488
spec 3340 301 3341
spec 5489 5099 5490
subst 5292 5354 5297 5486 5491
subst 5292 5297 5238 5352 5492
refl 5288
law 5494
subst 5291 5287 5238 5493 5495
+ 5102 1
+ 577 5487
= 5497 5498
spec 3355 5092 3356
spec 5499 5099 5500
subst 5234 5288 5239 5496 5501
subst 5234 5239 5172 5286 5502
refl 5230
law 5504
subst 5233 5229 5172 5503 5505
+ 5103 1
+ 575 5497
= 5507 5508
spec 3370 5093 3371
spec 5509 5099 5510
subst 5168 5230 5173 5506 5511
subst 5168 5173 5114 5228 5512
refl 5164
law 5514
subst 5167 5163 5114 5513 5515
+ 5104 1
+ 574 5507
= 5517 5518
spec 3385 5094 3386
spec 5519 5099 5520
subst 5110 5164 5115 5516 5521
subst 5110 5115 1945 5162 5522
+ 5095 387
+ 5104 482
= 5525 5517
= 482 1
+ 504 290
+ 502 5528
+ 505 293
+ 496 5530
+ 5529 5531
+ 571 347
+ 570 5533
+ 572 290
+ 506 5535
+ 5534 5536
= 5537 1
+ 496 5097
+ 502 5539
+ 570 656
+ 506 677
= 5541 5542
spec 2019 496 2020
spec 5543 5097 5544
+ 5528 5531
+ 502 5546
+ 5533 5536
+ 570 5548
= 5549 677
= 5548 1
+ 496 5096
+ 504 5552
+ 571 656
+ 506 691
= 5554 5555
spec 2083 496 2084
spec 5556 5096 5557
+ 290 5531
+ 504 5559
+ 347 5536
+ 571 5561
= 5562 691
= 5561 1
+ 290 5530
+ 496 5565
+ 347 5535
+ 506 5567
= 5568 656
= 5567 1
+ 505 294
+ 572 348
= 5572 698
spec 3208 293 3209
refl 5571
law 5575
subst 5573 294 544 5574 5576
+ 347 698
+ 572 3075
= 5578 5579
spec 3221 505 3222
spec 5580 293 5581
subst 5570 5571 5096 5577 5582
refl 5566
law 5584
subst 5569 5565 5096 5583 5585
+ 347 656
+ 506 3075
= 5587 5588
spec 3221 496 3222
spec 5589 5530 5590
subst 5564 5566 5552 5586 5591
refl 5560
law 5593
subst 5563 5559 5552 5592 5594
+ 5533 1
+ 571 3075
= 5596 5597
spec 3415 290 3416
spec 5598 5531 5599
subst 5551 5560 5553 5595 5600
subst 5551 5553 5539 5558 5601
refl 5547
law 5603
subst 5550 5546 5539 5602 5604
+ 5534 1
+ 570 5596
= 5606 5607
spec 3430 5528 3431
spec 5608 5531 5609
subst 5538 5547 5540 5605 5610
subst 5538 5540 5099 5545 5611
+ 5529 386
+ 5534 481
= 5614 5606
= 481 1
* 5 295
* 17 298
+ 5618 291
+ 5617 5619
* 5620 292
* 109 291
+ 5622 288
+ 5618 5623
* 5624 289
= 5625 1
* 5617 292
* 5619 292
+ 5627 5628
* 5618 289
* 5623 289
+ 5630 5631
= 5632 1
+ 496 5628
+ 506 5631
= 5635 656
= 5631 1
* 5618 292
+ 5638 293
* 5622 289
+ 5640 290
+ 1 290
= 5641 5642
* 5622 1
* 291 1
* 109 5645
= 5644 5646
spec 3751 298 3752
spec 5647 292 5648
refl 5639
law 5650
subst 5643 5638 505 5649 5651
* 5623 1
* 288 1
+ 5644 5654
= 5653 5655
* 124 288
+ 5657 5
* 5658 1
* 5657 1
+ 5660 56
= 5659 5661
all 5662
spec 77 5618 324
spec 5663 291 5664
spec 5656 292 5665
subst 5637 5639 5530 5652 5666
refl 5634
law 5668
subst 5636 5628 5530 5667 5669
+ 1 5631
= 5632 5671
* 5618 1
* 298 1
* 17 5674
= 5673 5675
spec 3792 295 3793
spec 5676 292 5677
refl 5629
law 5679
subst 5672 5627 496 5678 5680
subst 5633 5634 5531 5670 5681
* 5624 1
+ 5673 5653
= 5683 5684
+ 5622 5
* 5686 1
+ 5644 56
= 5687 5688
all 5689
spec 77 5617 324
spec 5690 5619 5691
spec 5685 292 5692
subst 5626 5629 5531 5682 5693
= 481 3697
= 444 1
+ 5617 5618
+ 291 5697
+ 5618 5622
+ 288 5699
= 5700 1
+ 291 5618
+ 5617 5702
+ 288 5622
+ 5618 5704
+ 5618 1
= 5705 5706
+ 288 1
+ 1 288
= 5708 5709
spec 15 291 324
spec 5710 5618 5711
refl 5703
law 5713
subst 5707 5702 5619 5712 5714
+ 288 5706
+ 5618 5708
= 5716 5717
+ 292 8
+ 292 1
+ 5 5720
= 5719 5721
all 5722
spec 34 291 324
spec 5723 5617 5724
spec 5718 5618 5725
subst 5701 5703 5620 5715 5726
= 444 5708
= 443 1
+ 5618 5617
+ 5622 1
+ 1 5622
= 5731 5732
spec 15 5618 324
spec 5733 5617 5734
+ 5618 383
+ 5622 382
= 5737 5731
= 5674 4104
spec 63 295 324
spec 5739 5 5740
refl 5736
law 5742
subst 5738 383 5617 5741 5743
+ 1 382
= 443 5745
= 5645 3815
spec 63 298 324
spec 5747 17 5748
refl 384
law 5750
subst 5746 382 5618 5749 5751
subst 5729 5736 5730 5744 5752
subst 5729 5730 5697 5735 5753
refl 385
law 5755
subst 5728 384 5697 5754 5756
subst 5696 5698 5620 5727 5757
refl 386
law 5759
subst 5695 385 5620 5758 5760
subst 5616 5621 5531 5694 5761
refl 5613
law 5763
subst 5615 386 5531 5762 5764
+ 1 481
= 482 5766
= 480 1
* 5 298
* 17 295
+ 5770 288
+ 5769 5771
* 5772 289
* 17 291
* 109 298
+ 5775 292
+ 5774 5776
* 5777 299
= 5778 1
* 5769 289
* 5771 289
+ 5780 5781
* 5774 299
* 5776 299
+ 5783 5784
= 5785 1
+ 502 5781
+ 570 5784
= 5788 677
= 5784 1
* 5770 289
+ 5791 290
* 5775 299
+ 5793 347
= 5794 3207
* 5775 1
* 109 5674
= 5796 5797
spec 3751 295 3752
spec 5798 289 5799
refl 5792
law 5801
subst 5795 5791 504 5800 5802
* 5776 1
* 292 1
+ 5796 5805
= 5804 5806
* 124 291
+ 5808 5
* 5809 1
* 5808 1
+ 5811 56
= 5810 5812
all 5813
spec 77 5770 324
spec 5814 288 5815
spec 5807 289 5816
subst 5790 5792 5528 5803 5817
refl 5787
law 5819
subst 5789 5781 5528 5818 5820
+ 1 5784
= 5785 5822
* 5774 1
* 17 5645
= 5824 5825
spec 3792 298 3793
spec 5826 289 5827
refl 5782
law 5829
subst 5823 5780 502 5828 5830
subst 5786 5787 5529 5821 5831
* 5777 1
+ 5824 5804
= 5833 5834
* 109 288
+ 5836 5
* 5837 1
* 5836 1
+ 5839 56
= 5838 5840
all 5841
spec 77 5769 324
spec 5842 5771 5843
spec 5835 289 5844
subst 5779 5782 5529 5832 5845
= 480 3666
= 449 1
+ 5769 5770
+ 288 5849
+ 5774 5775
+ 292 5851
= 5852 1
+ 288 5770
+ 5769 5854
+ 292 5775
+ 5774 5856
+ 5774 1
= 5857 5858
+ 1 292
= 5720 5860
spec 15 288 324
spec 5861 5770 5862
refl 5855
law 5864
subst 5859 5854 5771 5863 5865
+ 292 5858
+ 5774 5720
= 5867 5868
+ 289 8
+ 289 1
+ 5 5871
= 5870 5872
all 5873
spec 34 288 324
spec 5874 5769 5875
spec 5869 5770 5876
subst 5853 5855 5772 5866 5877
= 449 5720
= 448 1
+ 5770 5769
+ 5775 1
+ 1 5775
= 5882 5883
spec 15 5770 324
spec 5884 5769 5885
+ 5770 378
+ 5775 447
= 5888 5882
spec 5747 5 5748
refl 5887
law 5891
subst 5889 378 5769 5890 5892
+ 1 447
= 448 5894
spec 5739 17 5740
refl 379
law 5897
subst 5895 377 5770 5896 5898
subst 5880 5887 5881 5893 5899
subst 5880 5881 5849 5886 5900
refl 380
law 5902
subst 5879 379 5849 5901 5903
subst 5848 5850 5772 5878 5904
refl 381
law 5906
subst 5847 380 5772 5905 5907
subst 5768 5773 5529 5846 5908
refl 387
law 5910
subst 5767 381 5529 5909 5911
subst 5527 5613 5532 5765 5912
subst 5527 5532 5099 5612 5913
refl 5524
law 5915
subst 5526 387 5099 5914 5916
+ 1 482
= 483 5918
= 479 1
+ 511 297
+ 508 5921
+ 514 300
+ 509 5923
+ 5922 5924
+ 577 350
+ 574 5926
+ 580 351
+ 575 5928
+ 5927 5929
= 5930 1
+ 5921 5924
+ 508 5932
+ 5926 5929
+ 574 5934
= 5935 719
= 5934 1
+ 509 5092
+ 511 5938
spec 3557 5092 3558
+ 297 5924
+ 511 5941
+ 350 5929
+ 577 5943
= 5944 740
= 5943 1
+ 297 5923
+ 509 5947
+ 350 5928
+ 575 5949
= 5950 726
+ 350 756
+ 580 1066
= 5952 5953
spec 2764 514 2765
spec 5954 300 5955
refl 5948
law 5957
subst 5951 5947 5092 5956 5958
+ 350 726
+ 575 1066
= 5960 5961
spec 2764 509 2765
spec 5962 5923 5963
subst 5946 5948 5938 5959 5964
refl 5942
law 5966
subst 5945 5941 5938 5965 5967
+ 5926 1
+ 577 1066
= 5969 5970
spec 3355 297 3356
spec 5971 5924 5972
subst 5937 5942 5939 5968 5973
subst 5937 5939 5094 5940 5974
refl 5933
law 5976
subst 5936 5932 5094 5975 5977
+ 5927 1
+ 574 5969
= 5979 5980
spec 3385 5921 3386
spec 5981 5924 5982
subst 5931 5933 5095 5978 5983
+ 5922 375
+ 5927 478
= 5986 5979
= 478 1
+ 3614 299
+ 3613 5989
* 5990 298
+ 308 296
+ 3614 5992
* 5993 291
= 5994 1
* 5989 298
+ 3648 5996
* 5992 291
+ 3651 5998
= 5999 1
+ 509 5996
+ 575 5998
= 6002 726
= 5998 1
+ 3649 4005
* 296 291
+ 3652 6006
= 6007 1
+ 514 4005
+ 580 6006
= 6010 756
* 296 1
* 1 296
= 6012 6013
spec 63 299 324
spec 6014 298 6015
refl 6009
law 6017
subst 6011 4005 300 6016 6018
+ 1 6006
= 6007 6020
refl 6005
law 6022
subst 6021 3649 514 3683 6023
subst 6008 6009 5923 6019 6024
* 5992 1
+ 3673 6012
= 6026 6027
+ 307 5
* 6029 1
* 307 1
+ 6031 56
= 6030 6032
all 6033
spec 77 3614 324
spec 6034 299 6035
spec 6028 298 6036
subst 6004 6005 5923 6025 6037
refl 6001
law 6039
subst 6003 5996 5923 6038 6040
+ 1 5998
= 5999 6042
refl 5997
law 6044
subst 6043 3648 509 3714 6045
subst 6000 6001 5924 6041 6046
* 5993 1
+ 3704 6026
= 6048 6049
spec 3726 5989 3727
spec 6050 298 6051
subst 5995 5997 5924 6047 6052
= 478 3815
= 434 1
+ 299 3615
+ 296 3621
= 6057 1
+ 299 3614
+ 3613 6059
+ 296 308
+ 3614 6061
+ 3614 1
= 6062 6063
+ 296 1
+ 1 296
= 6065 6066
spec 15 299 324
spec 6067 3614 6068
refl 6060
law 6070
subst 6064 6059 5989 6069 6071
+ 296 6063
+ 3614 6065
= 6073 6074
+ 349 8
+ 349 1
+ 5 6077
= 6076 6078
all 6079
spec 34 299 324
spec 6080 3613 6081
spec 6075 3614 6082
subst 6058 6060 5990 6072 6083
= 434 6065
= 433 1
+ 3614 372
+ 308 371
= 6088 3838
spec 3698 109 3699
refl 6087
law 6091
subst 6089 372 3613 6090 6092
+ 1 371
= 433 6094
spec 3667 124 3668
refl 373
law 6097
subst 6095 371 3614 6096 6098
subst 6086 6087 3832 6093 6099
subst 6086 3832 3615 3842 6100
refl 374
law 6102
subst 6085 373 3615 6101 6103
subst 6055 6056 5990 6084 6104
refl 375
law 6106
subst 6054 374 5990 6105 6107
subst 5988 5991 5924 6053 6108
refl 5985
law 6110
subst 5987 375 5924 6109 6111
+ 1 478
= 479 6113
= 477 1
+ 3940 296
+ 3620 6116
* 6117 295
+ 497 349
+ 3763 6119
* 6120 298
= 6121 1
* 6116 295
+ 3973 6123
* 6119 298
+ 3976 6125
= 6126 1
+ 508 6123
+ 574 6125
= 6129 719
= 6125 1
* 296 295
+ 3974 6132
* 349 298
+ 3977 6134
= 6135 1
+ 511 6132
+ 577 6134
= 6138 740
* 349 1
* 1 349
= 6140 6141
spec 63 296 324
spec 6142 295 6143
refl 6137
law 6145
subst 6139 6132 297 6144 6146
+ 1 6134
= 6135 6148
refl 6133
law 6150
subst 6149 3974 511 3997 6151
subst 6136 6137 5921 6147 6152
* 6119 1
+ 3992 6140
= 6154 6155
+ 300 5
* 6157 1
* 300 1
+ 6159 56
= 6158 6160
all 6161
spec 77 3940 324
spec 6162 296 6163
spec 6156 295 6164
subst 6131 6133 5921 6153 6165
refl 6128
law 6167
subst 6130 6123 5921 6166 6168
+ 1 6125
= 6126 6170
refl 6124
law 6172
subst 6171 3973 508 4016 6173
subst 6127 6128 5922 6169 6174
* 6120 1
+ 3766 6154
= 6176 6177
spec 4029 6116 4030
spec 6178 295 6179
subst 6122 6124 5922 6175 6180
= 477 4104
= 439 1
+ 296 3941
+ 349 3946
= 6185 1
+ 296 3940
+ 3620 6187
+ 349 497
+ 3763 6189
= 6190 4135
+ 1 349
= 6077 6192
spec 15 296 324
spec 6193 3940 6194
refl 6188
law 6196
subst 6191 6187 6116 6195 6197
+ 349 4135
+ 3763 6077
= 6199 6200
+ 416 8
+ 416 1
+ 5 6203
= 6202 6204
all 6205
spec 34 296 324
spec 6206 3620 6207
spec 6201 3940 6208
subst 6186 6188 6117 6198 6209
= 439 6077
= 438 1
+ 3940 3620
+ 497 1
+ 1 497
= 6214 6215
spec 15 3940 324
spec 6216 3620 6217
+ 3940 367
+ 497 437
= 6220 6214
spec 3667 109 3668
refl 6219
law 6223
subst 6221 367 3620 6222 6224
+ 1 437
= 438 6226
spec 3698 124 3699
refl 368
law 6229
subst 6227 366 3940 6228 6230
subst 6212 6219 6213 6225 6231
subst 6212 6213 3941 6218 6232
refl 369
law 6234
subst 6211 368 3941 6233 6235
subst 6183 6184 6117 6210 6236
refl 370
law 6238
subst 6182 369 6117 6237 6239
subst 6115 6118 5922 6181 6240
refl 376
law 6242
subst 6114 370 5922 6241 6243
subst 5920 5985 5925 6112 6244
subst 5920 5925 5095 5984 6245
refl 388
law 6247
subst 5919 376 5095 6246 6248
subst 5091 5524 5100 5917 6249
subst 5091 5100 1945 5523 6250
subst 5090 388 1945 6251 490
subst 1938 3451 1954 5088 6252
subst 1938 1954 563 3450 6253
refl 1935
law 6255
subst 1937 392 563 6254 6256
+ 1 487
= 539 6258
= 360 1
+ 308 307
+ 306 6261
+ 307 358
+ 357 6263
= 6264 1
+ 307 305
+ 308 6266
+ 304 6267
+ 358 356
+ 307 6269
+ 355 6270
= 6271 1
+ 304 6266
+ 308 6273
+ 355 6269
+ 307 6275
= 6276 758
+ 355 762
+ 358 1404
= 6278 6279
spec 1412 307 1413
spec 6280 305 6281
refl 6274
law 6283
subst 6277 6273 542 6282 6284
+ 355 758
+ 307 1404
= 6286 6287
spec 1412 308 1413
spec 6288 6266 6289
subst 6272 6274 543 6285 6290
+ 305 6261
+ 304 6292
+ 356 6263
+ 355 6294
= 6295 1404
= 6294 1
+ 305 307
+ 308 6298
+ 356 358
+ 307 6300
= 6301 758
+ 1 356
= 1707 6303
spec 15 305 324
spec 6304 307 6305
refl 6299
law 6307
subst 6302 6298 6266 6306 6308
+ 356 758
+ 307 1707
= 6310 6311
spec 1715 308 1716
spec 6312 307 6313
subst 6297 6299 6267 6309 6314
refl 6293
law 6316
subst 6296 6292 6267 6315 6317
spec 1895 6261 1901
subst 6265 6293 6268 6318 6319
subst 6265 6268 543 6291 6320
= 360 1893
+ 1 358
= 762 6323
spec 15 307 324
spec 6324 308 6325
refl 310
law 6327
subst 6322 309 6261 6326 6328
subst 6260 6262 543 6321 6329
refl 474
law 6331
subst 6259 310 543 6330 6332
subst 541 1935 564 6257 6333
subst 541 564 538 1934 6334
subst 540 474 538 6335 6332
+ 1 546
+ 514 543
+ 513 6338
+ 512 6339
+ 511 6340
+ 510 6341
+ 509 6342
+ 508 6343
+ 507 6344
+ 506 6345
+ 505 6346
+ 504 6347
+ 503 6348
+ 502 6349
+ 500 6350
+ 498 6351
+ 496 6352
+ 6337 6353
+ 5 583
+ 580 566
+ 579 6356
+ 578 6357
+ 577 6358
+ 576 6359
+ 575 6360
+ 574 6361
+ 514 6362
+ 573 6363
+ 572 6364
+ 571 6365
+ 510 6366
+ 570 6367
+ 568 6368
+ 567 6369
+ 506 6370
+ 6355 6371
= 6372 1
+ 546 6353
+ 1 6374
+ 583 6371
+ 5 6376
= 6377 8
= 6376 1
+ 308 519
+ 514 6380
+ 513 6381
+ 512 6382
+ 511 6383
+ 510 6384
+ 509 6385
+ 508 6386
+ 507 6387
+ 506 6388
+ 505 6389
+ 504 6390
+ 503 6391
+ 502 6392
+ 500 6393
+ 498 6394
+ 496 6395
+ 297 6396
+ 307 625
+ 580 6398
+ 579 6399
+ 578 6400
+ 577 6401
+ 576 6402
+ 575 6403
+ 574 6404
+ 514 6405
+ 573 6406
+ 572 6407
+ 571 6408
+ 510 6409
+ 570 6410
+ 568 6411
+ 567 6412
+ 506 6413
+ 350 6414
= 6415 1
+ 297 6395
+ 496 6417
+ 350 6413
+ 506 6419
= 6420 656
= 6419 1
+ 297 6394
+ 498 6423
+ 350 6412
+ 567 6425
= 6426 663
= 6425 1
+ 297 6393
+ 500 6429
+ 350 6411
+ 568 6431
= 6432 670
= 6431 1
+ 297 6392
+ 502 6435
+ 350 6410
+ 570 6437
= 6438 677
= 6437 1
+ 297 6391
+ 503 6441
+ 350 6409
+ 510 6443
= 6444 684
= 6443 1
+ 297 6390
+ 504 6447
+ 350 6408
+ 571 6449
= 6450 691
= 6449 1
+ 297 6389
+ 505 6453
+ 350 6407
+ 572 6455
= 6456 698
= 6455 1
+ 297 6388
+ 506 6459
+ 350 6406
+ 573 6461
= 6462 705
= 6461 1
+ 297 6387
+ 507 6465
+ 350 6405
+ 514 6467
= 6468 712
= 6467 1
+ 297 6386
+ 508 6471
+ 350 6404
+ 574 6473
= 6474 719
= 6473 1
+ 297 6385
+ 509 6477
+ 350 6403
+ 575 6479
= 6480 726
= 6479 1
+ 297 6384
+ 510 6483
+ 350 6402
+ 576 6485
= 6486 733
= 6485 1
+ 297 6383
+ 511 6489
+ 350 6401
+ 577 6491
= 6492 740
= 6491 1
+ 297 6382
+ 512 6495
+ 350 6400
+ 578 6497
= 6498 747
= 6497 1
+ 297 6381
+ 513 6501
+ 350 6399
+ 579 6503
= 6504 754
= 6503 1
+ 297 6380
+ 514 6507
+ 350 6398
+ 580 6509
= 6510 756
+ 350 758
+ 307 1066
= 6512 6513
spec 2764 308 2765
spec 6514 519 6515
refl 6508
law 6517
subst 6511 6507 521 6516 6518
spec 5954 6380 5955
subst 6506 6508 522 6519 6520
refl 6502
law 6522
subst 6505 6501 522 6521 6523
spec 2759 6381 2766
subst 6500 6502 523 6524 6525
refl 6496
law 6527
subst 6499 6495 523 6526 6528
spec 2773 6382 2774
subst 6494 6496 524 6529 6530
refl 6490
law 6532
subst 6493 6489 524 6531 6533
+ 350 740
= 6535 5970
spec 2764 511 2765
spec 6536 6383 6537
subst 6488 6490 525 6534 6538
refl 6484
law 6540
subst 6487 6483 525 6539 6541
spec 2782 6384 2783
subst 6482 6484 526 6542 6543
refl 6478
law 6545
subst 6481 6477 526 6544 6546
spec 5962 6385 5963
subst 6476 6478 527 6547 6548
refl 6472
law 6550
subst 6475 6471 527 6549 6551
+ 350 719
+ 574 1066
= 6553 6554
spec 2764 508 2765
spec 6555 6386 6556
subst 6470 6472 528 6552 6557
refl 6466
law 6559
subst 6469 6465 528 6558 6560
spec 2791 6387 2792
subst 6464 6466 529 6561 6562
refl 6460
law 6564
subst 6463 6459 529 6563 6565
spec 2800 6388 2801
subst 6458 6460 530 6566 6567
refl 6454
law 6569
subst 6457 6453 530 6568 6570
spec 5389 6389 5390
subst 6452 6454 531 6571 6572
refl 6448
law 6574
subst 6451 6447 531 6573 6575
spec 5397 6390 5398
subst 6446 6448 532 6576 6577
refl 6442
law 6579
subst 6445 6441 532 6578 6580
spec 2809 6391 2810
subst 6440 6442 533 6581 6582
refl 6436
law 6584
subst 6439 6435 533 6583 6585
spec 5406 6392 5407
subst 6434 6436 534 6586 6587
refl 6430
law 6589
subst 6433 6429 534 6588 6590
spec 2818 6393 2819
subst 6428 6430 535 6591 6592
refl 6424
law 6594
subst 6427 6423 535 6593 6595
spec 2827 6394 2828
subst 6422 6424 536 6596 6597
refl 6418
law 6599
subst 6421 6417 536 6598 6600
spec 5415 6395 5416
subst 6416 6418 537 6601 6602
+ 545 6353
+ 297 6604
+ 582 6371
+ 350 6606
= 6607 1066
= 6606 1
+ 308 518
+ 514 6610
+ 513 6611
+ 512 6612
+ 511 6613
+ 510 6614
+ 509 6615
+ 508 6616
+ 507 6617
+ 506 6618
+ 505 6619
+ 504 6620
+ 503 6621
+ 502 6622
+ 500 6623
+ 498 6624
+ 496 6625
+ 300 6626
+ 307 624
+ 580 6628
+ 579 6629
+ 578 6630
+ 577 6631
+ 576 6632
+ 575 6633
+ 574 6634
+ 514 6635
+ 573 6636
+ 572 6637
+ 571 6638
+ 510 6639
+ 570 6640
+ 568 6641
+ 567 6642
+ 506 6643
+ 351 6644
= 6645 1
+ 300 6625
+ 496 6647
+ 351 6643
+ 506 6649
= 6650 656
= 6649 1
+ 300 6624
+ 498 6653
+ 351 6642
+ 567 6655
= 6656 663
= 6655 1
+ 300 6623
+ 500 6659
+ 351 6641
+ 568 6661
= 6662 670
= 6661 1
+ 300 6622
+ 502 6665
+ 351 6640
+ 570 6667
= 6668 677
= 6667 1
+ 300 6621
+ 503 6671
+ 351 6639
+ 510 6673
= 6674 684
= 6673 1
+ 300 6620
+ 504 6677
+ 351 6638
+ 571 6679
= 6680 691
= 6679 1
+ 300 6619
+ 505 6683
+ 351 6637
+ 572 6685
= 6686 698
= 6685 1
+ 300 6618
+ 506 6689
+ 351 6636
+ 573 6691
= 6692 705
= 6691 1
+ 300 6617
+ 507 6695
+ 351 6635
+ 514 6697
= 6698 712
= 6697 1
+ 300 6616
+ 508 6701
+ 351 6634
+ 574 6703
= 6704 719
= 6703 1
+ 300 6615
+ 509 6707
+ 351 6633
+ 575 6709
= 6710 726
= 6709 1
+ 300 6614
+ 510 6713
+ 351 6632
+ 576 6715
= 6716 733
= 6715 1
+ 300 6613
+ 511 6719
+ 351 6631
+ 577 6721
= 6722 740
= 6721 1
+ 300 6612
+ 512 6725
+ 351 6630
+ 578 6727
= 6728 747
= 6727 1
+ 300 6611
+ 513 6731
+ 351 6629
+ 579 6733
= 6734 754
= 6733 1
+ 300 6610
+ 514 6737
+ 351 6628
+ 580 6739
= 6740 756
+ 351 758
+ 307 1068
= 6742 6743
spec 2921 308 2922
spec 6744 518 6745
refl 6738
law 6747
subst 6741 6737 6380 6746 6748
+ 351 756
+ 580 1068
= 6750 6751
spec 2921 514 2922
spec 6752 6610 6753
subst 6736 6738 6381 6749 6754
refl 6732
law 6756
subst 6735 6731 6381 6755 6757
spec 2916 6611 2923
subst 6730 6732 6382 6758 6759
refl 6726
law 6761
subst 6729 6725 6382 6760 6762
spec 2930 6612 2931
subst 6724 6726 6383 6763 6764
refl 6720
law 6766
subst 6723 6719 6383 6765 6767
+ 351 740
+ 577 1068
= 6769 6770
spec 2921 511 2922
spec 6771 6613 6772
subst 6718 6720 6384 6768 6773
refl 6714
law 6775
subst 6717 6713 6384 6774 6776
spec 2939 6614 2940
subst 6712 6714 6385 6777 6778
refl 6708
law 6780
subst 6711 6707 6385 6779 6781
+ 351 726
+ 575 1068
= 6783 6784
spec 2921 509 2922
spec 6785 6615 6786
subst 6706 6708 6386 6782 6787
refl 6702
law 6789
subst 6705 6701 6386 6788 6790
+ 351 719
+ 574 1068
= 6792 6793
spec 2921 508 2922
spec 6794 6616 6795
subst 6700 6702 6387 6791 6796
refl 6696
law 6798
subst 6699 6695 6387 6797 6799
spec 2948 6617 2949
subst 6694 6696 6388 6800 6801
refl 6690
law 6803
subst 6693 6689 6388 6802 6804
spec 2957 6618 2958
subst 6688 6690 6389 6805 6806
refl 6684
law 6808
subst 6687 6683 6389 6807 6809
spec 5444 6619 5445
subst 6682 6684 6390 6810 6811
refl 6678
law 6813
subst 6681 6677 6390 6812 6814
spec 5452 6620 5453
subst 6676 6678 6391 6815 6816
refl 6672
law 6818
subst 6675 6671 6391 6817 6819
spec 2966 6621 2967
subst 6670 6672 6392 6820 6821
refl 6666
law 6823
subst 6669 6665 6392 6822 6824
spec 5461 6622 5462
subst 6664 6666 6393 6825 6826
refl 6660
law 6828
subst 6663 6659 6393 6827 6829
spec 2975 6623 2976
subst 6658 6660 6394 6830 6831
refl 6654
law 6833
subst 6657 6653 6394 6832 6834
spec 2984 6624 2985
subst 6652 6654 6395 6835 6836
refl 6648
law 6838
subst 6651 6647 6395 6837 6839
spec 5470 6625 5471
subst 6646 6648 6396 6840 6841
+ 544 6353
+ 300 6843
+ 581 6371
+ 351 6845
= 6846 1068
= 6845 1
+ 307 516
+ 308 6849
+ 514 6850
+ 513 6851
+ 512 6852
+ 511 6853
+ 510 6854
+ 509 6855
+ 508 6856
+ 507 6857
+ 506 6858
+ 505 6859
+ 504 6860
+ 503 6861
+ 502 6862
+ 500 6863
+ 498 6864
+ 496 6865
+ 293 6866
+ 358 622
+ 307 6868
+ 580 6869
+ 579 6870
+ 578 6871
+ 577 6872
+ 576 6873
+ 575 6874
+ 574 6875
+ 514 6876
+ 573 6877
+ 572 6878
+ 571 6879
+ 510 6880
+ 570 6881
+ 568 6882
+ 567 6883
+ 506 6884
+ 290 6885
= 6886 1
+ 293 6865
+ 496 6888
+ 290 6884
+ 506 6890
= 6891 656
= 6890 1
+ 293 6864
+ 498 6894
+ 290 6883
+ 567 6896
= 6897 663
= 6896 1
+ 293 6863
+ 500 6900
+ 290 6882
+ 568 6902
= 6903 670
= 6902 1
+ 293 6862
+ 502 6906
+ 290 6881
+ 570 6908
= 6909 677
= 6908 1
+ 293 6861
+ 503 6912
+ 290 6880
+ 510 6914
= 6915 684
= 6914 1
+ 293 6860
+ 504 6918
+ 290 6879
+ 571 6920
= 6921 691
= 6920 1
+ 293 6859
+ 505 6924
+ 290 6878
+ 572 6926
= 6927 698
= 6926 1
+ 293 6858
+ 506 6930
+ 290 6877
+ 573 6932
= 6933 705
= 6932 1
+ 293 6857
+ 507 6936
+ 290 6876
+ 514 6938
= 6939 712
= 6938 1
+ 293 6856
+ 508 6942
+ 290 6875
+ 574 6944
= 6945 719
= 6944 1
+ 293 6855
+ 509 6948
+ 290 6874
+ 575 6950
= 6951 726
= 6950 1
+ 293 6854
+ 510 6954
+ 290 6873
+ 576 6956
= 6957 733
= 6956 1
+ 293 6853
+ 511 6960
+ 290 6872
+ 577 6962
= 6963 740
= 6962 1
+ 293 6852
+ 512 6966
+ 290 6871
+ 578 6968
= 6969 747
= 6968 1
+ 293 6851
+ 513 6972
+ 290 6870
+ 579 6974
= 6975 754
= 6974 1
+ 293 6850
+ 514 6978
+ 290 6869
+ 580 6980
= 6981 756
= 6980 1
+ 293 6849
+ 308 6984
+ 290 6868
+ 307 6986
= 6987 758
+ 290 762
+ 358 1402
= 6989 6990
spec 3078 307 3079
spec 6991 516 6992
refl 6985
law 6994
subst 6988 6984 518 6993 6995
+ 290 758
+ 307 1402
= 6997 6998
spec 3078 308 3079
spec 6999 6849 7000
subst 6983 6985 6610 6996 7001
refl 6979
law 7003
subst 6982 6978 6610 7002 7004
+ 290 756
+ 580 1402
= 7006 7007
spec 3078 514 3079
spec 7008 6850 7009
subst 6977 6979 6611 7005 7010
refl 6973
law 7012
subst 6976 6972 6611 7011 7013
spec 3073 6851 3080
subst 6971 6973 6612 7014 7015
refl 6967
law 7017
subst 6970 6966 6612 7016 7018
spec 3087 6852 3088
subst 6965 6967 6613 7019 7020
refl 6961
law 7022
subst 6964 6960 6613 7021 7023
+ 290 740
+ 577 1402
= 7025 7026
spec 3078 511 3079
spec 7027 6853 7028
subst 6959 6961 6614 7024 7029
refl 6955
law 7031
subst 6958 6954 6614 7030 7032
spec 3096 6854 3097
subst 6953 6955 6615 7033 7034
refl 6949
law 7036
subst 6952 6948 6615 7035 7037
+ 290 726
+ 575 1402
= 7039 7040
spec 3078 509 3079
spec 7041 6855 7042
subst 6947 6949 6616 7038 7043
refl 6943
law 7045
subst 6946 6942 6616 7044 7046
+ 290 719
+ 574 1402
= 7048 7049
spec 3078 508 3079
spec 7050 6856 7051
subst 6941 6943 6617 7047 7052
refl 6937
law 7054
subst 6940 6936 6617 7053 7055
spec 3105 6857 3106
subst 6935 6937 6618 7056 7057
refl 6931
law 7059
subst 6934 6930 6618 7058 7060
spec 3114 6858 3115
subst 6929 6931 6619 7061 7062
refl 6925
law 7064
subst 6928 6924 6619 7063 7065
+ 290 698
+ 572 1402
= 7067 7068
spec 3078 505 3079
spec 7069 6859 7070
subst 6923 6925 6620 7066 7071
refl 6919
law 7073
subst 6922 6918 6620 7072 7074
+ 290 691
+ 571 1402
= 7076 7077
spec 3078 504 3079
spec 7078 6860 7079
subst 6917 6919 6621 7075 7080
refl 6913
law 7082
subst 6916 6912 6621 7081 7083
spec 3123 6861 3124
subst 6911 6913 6622 7084 7085
refl 6907
law 7087
subst 6910 6906 6622 7086 7088
+ 290 677
+ 570 1402
= 7090 7091
spec 3078 502 3079
spec 7092 6862 7093
subst 6905 6907 6623 7089 7094
refl 6901
law 7096
subst 6904 6900 6623 7095 7097
spec 3132 6863 3133
subst 6899 6901 6624 7098 7099
refl 6895
law 7101
subst 6898 6894 6624 7100 7102
spec 3141 6864 3142
subst 6893 6895 6625 7103 7104
refl 6889
law 7106
subst 6892 6888 6625 7105 7107
+ 290 656
+ 506 1402
= 7109 7110
spec 3078 496 3079
spec 7111 6865 7112
subst 6887 6889 6626 7108 7113
+ 290 6353
+ 293 7115
+ 347 6371
+ 290 7117
= 7118 1402
= 7117 1
+ 290 6352
+ 496 7121
+ 347 6370
+ 506 7123
= 7124 656
= 7123 1
+ 290 6351
+ 498 7127
+ 347 6369
+ 567 7129
= 7130 663
= 7129 1
+ 290 6350
+ 500 7133
+ 347 6368
+ 568 7135
= 7136 670
= 7135 1
+ 290 6349
+ 502 7139
+ 347 6367
+ 570 7141
= 7142 677
= 7141 1
+ 290 6348
+ 503 7145
+ 347 6366
+ 510 7147
= 7148 684
= 7147 1
+ 290 6347
+ 504 7151
+ 347 6365
+ 571 7153
= 7154 691
= 7153 1
+ 290 6346
+ 505 7157
+ 347 6364
+ 572 7159
= 7160 698
= 7159 1
+ 290 6345
+ 506 7163
+ 347 6363
+ 573 7165
= 7166 705
= 7165 1
+ 290 6344
+ 507 7169
+ 347 6362
+ 514 7171
= 7172 712
= 7171 1
+ 290 6343
+ 508 7175
+ 347 6361
+ 574 7177
= 7178 719
= 7177 1
+ 290 6342
+ 509 7181
+ 347 6360
+ 575 7183
= 7184 726
= 7183 1
+ 290 6341
+ 510 7187
+ 347 6359
+ 576 7189
= 7190 733
= 7189 1
+ 290 6340
+ 511 7193
+ 347 6358
+ 577 7195
= 7196 740
= 7195 1
+ 290 6339
+ 512 7199
+ 347 6357
+ 578 7201
= 7202 747
= 7201 1
+ 290 6338
+ 513 7205
+ 347 6356
+ 579 7207
= 7208 754
= 7207 1
+ 290 543
+ 514 7211
+ 347 566
+ 580 7213
= 7214 756
= 7213 1
+ 290 542
+ 308 7217
+ 347 565
+ 307 7219
= 7220 758
= 7219 1
+ 290 306
+ 307 7223
+ 347 357
+ 358 7225
= 7226 762
= 7225 1
+ 290 305
+ 304 7229
+ 347 356
+ 355 7231
= 7232 1404
spec 3208 305 3209
refl 7230
law 7235
subst 7233 7229 515 7234 7236
+ 347 1404
+ 355 3075
= 7238 7239
spec 3221 304 3222
spec 7240 305 7241
subst 7228 7230 516 7237 7242
refl 7224
law 7244
subst 7227 7223 516 7243 7245
+ 347 762
+ 358 3075
= 7247 7248
spec 3221 307 3222
spec 7249 306 7250
subst 7222 7224 6849 7246 7251
refl 7218
law 7253
subst 7221 7217 6849 7252 7254
+ 347 758
+ 307 3075
= 7256 7257
spec 3221 308 3222
spec 7258 542 7259
subst 7216 7218 6850 7255 7260
refl 7212
law 7262
subst 7215 7211 6850 7261 7263
+ 347 756
+ 580 3075
= 7265 7266
spec 3221 514 3222
spec 7267 543 7268
subst 7210 7212 6851 7264 7269
refl 7206
law 7271
subst 7209 7205 6851 7270 7272
+ 347 754
+ 579 3075
= 7274 7275
spec 3221 513 3222
spec 7276 6338 7277
subst 7204 7206 6852 7273 7278
refl 7200
law 7280
subst 7203 7199 6852 7279 7281
spec 3216 6339 3223
subst 7198 7200 6853 7282 7283
refl 7194
law 7285
subst 7197 7193 6853 7284 7286
+ 347 740
+ 577 3075
= 7288 7289
spec 3221 511 3222
spec 7290 6340 7291
subst 7192 7194 6854 7287 7292
refl 7188
law 7294
subst 7191 7187 6854 7293 7295
spec 3231 6341 3232
subst 7186 7188 6855 7296 7297
refl 7182
law 7299
subst 7185 7181 6855 7298 7300
+ 347 726
+ 575 3075
= 7302 7303
spec 3221 509 3222
spec 7304 6342 7305
subst 7180 7182 6856 7301 7306
refl 7176
law 7308
subst 7179 7175 6856 7307 7309
+ 347 719
+ 574 3075
= 7311 7312
spec 3221 508 3222
spec 7313 6343 7314
subst 7174 7176 6857 7310 7315
refl 7170
law 7317
subst 7173 7169 6857 7316 7318
spec 3240 6344 3241
subst 7168 7170 6858 7319 7320
refl 7164
law 7322
subst 7167 7163 6858 7321 7323
spec 3249 6345 3250
subst 7162 7164 6859 7324 7325
refl 7158
law 7327
subst 7161 7157 6859 7326 7328
spec 5580 6346 5581
subst 7156 7158 6860 7329 7330
refl 7152
law 7332
subst 7155 7151 6860 7331 7333
+ 347 691
= 7335 5597
spec 3221 504 3222
spec 7336 6347 7337
subst 7150 7152 6861 7334 7338
refl 7146
law 7340
subst 7149 7145 6861 7339 7341
spec 3258 6348 3259
subst 7144 7146 6862 7342 7343
refl 7140
law 7345
subst 7143 7139 6862 7344 7346
+ 347 677
+ 570 3075
= 7348 7349
spec 3221 502 3222
spec 7350 6349 7351
subst 7138 7140 6863 7347 7352
refl 7134
law 7354
subst 7137 7133 6863 7353 7355
spec 3267 6350 3268
subst 7132 7134 6864 7356 7357
refl 7128
law 7359
subst 7131 7127 6864 7358 7360
spec 3276 6351 3277
subst 7126 7128 6865 7361 7362
refl 7122
law 7364
subst 7125 7121 6865 7363 7365
spec 5589 6352 5590
subst 7120 7122 6866 7366 7367
refl 7116
law 7369
subst 7119 7115 6866 7368 7370
spec 3291 6353 3297
subst 6848 7116 6867 7371 7372
subst 6848 6867 6626 7114 7373
refl 6844
law 7375
subst 6847 6843 6626 7374 7376
spec 3306 6353 3312
subst 6609 6844 6627 7377 7378
subst 6609 6627 6396 6842 7379
refl 6605
law 7381
subst 6608 6604 6396 7380 7382
spec 3321 6353 3327
subst 6379 6605 6397 7383 7384
subst 6379 6397 537 6603 7385
refl 6375
law 7387
subst 6378 6374 537 7386 7388
+ 6355 1
+ 5 3319
= 7390 7391
spec 23 1 324
spec 22 546 7393
spec 7392 6353 7394
subst 6373 6375 538 7389 7395
+ 6337 403
+ 6355 471
= 7398 7390
= 471 1
+ 513 543
+ 512 7401
+ 510 7402
+ 507 7403
+ 506 7404
+ 503 7405
+ 500 7406
+ 498 7407
+ 7408 3469
+ 579 566
+ 578 7410
+ 576 7411
+ 514 7412
+ 573 7413
+ 510 7414
+ 568 7415
+ 567 7416
+ 574 3514
+ 572 7418
+ 571 7419
+ 570 7420
+ 506 7421
+ 7417 7422
= 7423 1
+ 496 6351
+ 498 7425
+ 567 656
+ 506 663
= 7427 7428
spec 4501 496 4502
spec 7429 6351 7430
+ 7407 3469
+ 498 7432
+ 7416 7422
+ 567 7434
= 7435 663
= 7434 1
+ 496 6350
+ 500 7438
+ 568 656
+ 506 670
= 7440 7441
spec 4520 496 4521
spec 7442 6350 7443
+ 7406 3469
+ 500 7445
+ 7415 7422
+ 568 7447
= 7448 670
= 7447 1
+ 502 6348
+ 496 7451
+ 503 7452
+ 570 6366
+ 506 7454
+ 510 7455
= 7456 1
+ 503 7451
+ 496 7458
+ 510 7454
+ 506 7460
= 7461 656
+ 510 677
+ 570 684
= 7463 7464
spec 4538 502 4539
spec 7465 6348 7466
refl 7459
law 7468
subst 7462 7458 6350 7467 7469
+ 510 656
+ 506 684
= 7471 7472
spec 4538 496 4539
spec 7473 7451 7474
subst 7457 7459 7438 7470 7475
+ 7405 3469
+ 503 7477
+ 7414 7422
+ 510 7479
= 7480 684
= 7479 1
+ 505 6345
+ 504 7483
+ 502 7484
+ 496 7485
+ 506 7486
+ 572 6363
+ 571 7488
+ 570 7489
+ 506 7490
+ 573 7491
= 7492 1
+ 506 7485
+ 496 7494
+ 573 7490
+ 506 7496
= 7497 656
= 7496 1
+ 506 7484
+ 502 7500
+ 573 7489
+ 570 7502
= 7503 677
= 7502 1
+ 506 7483
+ 504 7506
+ 573 7488
+ 571 7508
= 7509 691
+ 573 698
+ 572 705
= 7511 7512
spec 4554 505 4555
spec 7513 6345 7514
refl 7507
law 7516
subst 7510 7506 6347 7515 7517
+ 573 691
+ 571 705
= 7519 7520
spec 4554 504 4555
spec 7521 7483 7522
subst 7505 7507 6348 7518 7523
refl 7501
law 7525
subst 7504 7500 6348 7524 7526
+ 573 677
+ 570 705
= 7528 7529
spec 4554 502 4555
spec 7530 7484 7531
subst 7499 7501 7451 7527 7532
refl 7495
law 7534
subst 7498 7494 7451 7533 7535
+ 573 656
+ 506 705
= 7537 7538
spec 4554 496 4555
spec 7539 7485 7540
subst 7493 7495 7452 7536 7541
+ 7404 3469
+ 506 7543
+ 7413 7422
+ 573 7545
= 7546 705
= 7545 1
+ 505 6344
+ 504 7549
+ 502 7550
+ 496 7551
+ 507 7552
+ 572 6362
+ 571 7554
+ 570 7555
+ 506 7556
+ 514 7557
= 7558 1
+ 507 7551
+ 496 7560
+ 514 7556
+ 506 7562
= 7563 656
= 7562 1
+ 507 7550
+ 502 7566
+ 514 7555
+ 570 7568
= 7569 677
= 7568 1
+ 507 7549
+ 504 7572
+ 514 7554
+ 571 7574
= 7575 691
+ 514 698
+ 572 712
= 7577 7578
spec 4569 505 4570
spec 7579 6344 7580
refl 7573
law 7582
subst 7576 7572 7483 7581 7583
+ 514 691
+ 571 712
= 7585 7586
spec 4569 504 4570
spec 7587 7549 7588
subst 7571 7573 7484 7584 7589
refl 7567
law 7591
subst 7570 7566 7484 7590 7592
+ 514 677
+ 570 712
= 7594 7595
spec 4569 502 4570
spec 7596 7550 7597
subst 7565 7567 7485 7593 7598
refl 7561
law 7600
subst 7564 7560 7485 7599 7601
+ 514 656
+ 506 712
= 7603 7604
spec 4569 496 4570
spec 7605 7551 7606
subst 7559 7561 7486 7602 7607
+ 7403 3469
+ 507 7609
+ 7412 7422
+ 514 7611
= 7612 712
= 7611 1
+ 509 6341
+ 508 7615
+ 505 7616
+ 504 7617
+ 502 7618
+ 496 7619
+ 510 7620
+ 575 6359
+ 574 7622
+ 572 7623
+ 571 7624
+ 570 7625
+ 506 7626
+ 576 7627
= 7628 1
+ 510 7619
+ 496 7630
+ 576 7626
+ 506 7632
= 7633 656
= 7632 1
+ 510 7618
+ 502 7636
+ 576 7625
+ 570 7638
= 7639 677
= 7638 1
+ 510 7617
+ 504 7642
+ 576 7624
+ 571 7644
= 7645 691
= 7644 1
+ 510 7616
+ 505 7648
+ 576 7623
+ 572 7650
= 7651 698
= 7650 1
+ 510 7615
+ 508 7654
+ 576 7622
+ 574 7656
= 7657 719
+ 576 726
+ 575 733
= 7659 7660
spec 4585 509 4586
spec 7661 6341 7662
refl 7655
law 7664
subst 7658 7654 6343 7663 7665
+ 576 719
+ 574 733
= 7667 7668
spec 4585 508 4586
spec 7669 7615 7670
subst 7653 7655 6344 7666 7671
refl 7649
law 7673
subst 7652 7648 6344 7672 7674
+ 576 698
+ 572 733
= 7676 7677
spec 4585 505 4586
spec 7678 7616 7679
subst 7647 7649 7549 7675 7680
refl 7643
law 7682
subst 7646 7642 7549 7681 7683
+ 576 691
+ 571 733
= 7685 7686
spec 4585 504 4586
spec 7687 7617 7688
subst 7641 7643 7550 7684 7689
refl 7637
law 7691
subst 7640 7636 7550 7690 7692
+ 576 677
+ 570 733
= 7694 7695
spec 4585 502 4586
spec 7696 7618 7697
subst 7635 7637 7551 7693 7698
refl 7631
law 7700
subst 7634 7630 7551 7699 7701
+ 576 656
+ 506 733
= 7703 7704
spec 4585 496 4586
spec 7705 7619 7706
subst 7629 7631 7552 7702 7707
+ 7402 3469
+ 510 7709
+ 7411 7422
+ 576 7711
= 7712 733
= 7711 1
+ 511 6339
+ 509 7715
+ 508 7716
+ 505 7717
+ 504 7718
+ 502 7719
+ 496 7720
+ 512 7721
+ 577 6357
+ 575 7723
+ 574 7724
+ 572 7725
+ 571 7726
+ 570 7727
+ 506 7728
+ 578 7729
= 7730 1
+ 512 7720
+ 496 7732
+ 578 7728
+ 506 7734
= 7735 656
= 7734 1
+ 512 7719
+ 502 7738
+ 578 7727
+ 570 7740
= 7741 677
= 7740 1
+ 512 7718
+ 504 7744
+ 578 7726
+ 571 7746
= 7747 691
= 7746 1
+ 512 7717
+ 505 7750
+ 578 7725
+ 572 7752
= 7753 698
= 7752 1
+ 512 7716
+ 508 7756
+ 578 7724
+ 574 7758
= 7759 719
= 7758 1
+ 512 7715
+ 509 7762
+ 578 7723
+ 575 7764
= 7765 726
+ 578 740
+ 577 747
= 7767 7768
spec 4604 511 4605
spec 7769 6339 7770
refl 7763
law 7772
subst 7766 7762 6341 7771 7773
+ 578 726
+ 575 747
= 7775 7776
spec 4604 509 4605
spec 7777 7715 7778
subst 7761 7763 7615 7774 7779
refl 7757
law 7781
subst 7760 7756 7615 7780 7782
+ 578 719
+ 574 747
= 7784 7785
spec 4604 508 4605
spec 7786 7716 7787
subst 7755 7757 7616 7783 7788
refl 7751
law 7790
subst 7754 7750 7616 7789 7791
+ 578 698
+ 572 747
= 7793 7794
spec 4604 505 4605
spec 7795 7717 7796
subst 7749 7751 7617 7792 7797
refl 7745
law 7799
subst 7748 7744 7617 7798 7800
+ 578 691
+ 571 747
= 7802 7803
spec 4604 504 4605
spec 7804 7718 7805
subst 7743 7745 7618 7801 7806
refl 7739
law 7808
subst 7742 7738 7618 7807 7809
+ 578 677
+ 570 747
= 7811 7812
spec 4604 502 4605
spec 7813 7719 7814
subst 7737 7739 7619 7810 7815
refl 7733
law 7817
subst 7736 7732 7619 7816 7818
+ 578 656
+ 506 747
= 7820 7821
spec 4604 496 4605
spec 7822 7720 7823
subst 7731 7733 7620 7819 7824
+ 7401 3469
+ 512 7826
+ 7410 7422
+ 578 7828
= 7829 747
= 7828 1
+ 511 6338
+ 509 7832
+ 508 7833
+ 505 7834
+ 504 7835
+ 502 7836
+ 496 7837
+ 513 7838
+ 577 6356
+ 575 7840
+ 574 7841
+ 572 7842
+ 571 7843
+ 570 7844
+ 506 7845
+ 579 7846
= 7847 1
+ 513 7837
+ 496 7849
+ 579 7845
+ 506 7851
= 7852 656
= 7851 1
+ 513 7836
+ 502 7855
+ 579 7844
+ 570 7857
= 7858 677
= 7857 1
+ 513 7835
+ 504 7861
+ 579 7843
+ 571 7863
= 7864 691
= 7863 1
+ 513 7834
+ 505 7867
+ 579 7842
+ 572 7869
= 7870 698
= 7869 1
+ 513 7833
+ 508 7873
+ 579 7841
+ 574 7875
= 7876 719
= 7875 1
+ 513 7832
+ 509 7879
+ 579 7840
+ 575 7881
= 7882 726
+ 579 740
+ 577 754
= 7884 7885
* 298 355
+ 7887 8
+ 7887 1
+ 5 7889
= 7888 7890
all 7891
spec 34 513 324
spec 7892 511 7893
spec 7886 6338 7894
refl 7880
law 7896
subst 7883 7879 7715 7895 7897
+ 579 726
+ 575 754
= 7899 7900
spec 7892 509 7893
spec 7901 7832 7902
subst 7878 7880 7716 7898 7903
refl 7874
law 7905
subst 7877 7873 7716 7904 7906
+ 579 719
+ 574 754
= 7908 7909
spec 7892 508 7893
spec 7910 7833 7911
subst 7872 7874 7717 7907 7912
refl 7868
law 7914
subst 7871 7867 7717 7913 7915
+ 579 698
+ 572 754
= 7917 7918
spec 7892 505 7893
spec 7919 7834 7920
subst 7866 7868 7718 7916 7921
refl 7862
law 7923
subst 7865 7861 7718 7922 7924
+ 579 691
+ 571 754
= 7926 7927
spec 7892 504 7893
spec 7928 7835 7929
subst 7860 7862 7719 7925 7930
refl 7856
law 7932
subst 7859 7855 7719 7931 7933
+ 579 677
+ 570 754
= 7935 7936
spec 7892 502 7893
spec 7937 7836 7938
subst 7854 7856 7720 7934 7939
refl 7850
law 7941
subst 7853 7849 7720 7940 7942
+ 579 656
+ 506 754
= 7944 7945
spec 7892 496 7893
spec 7946 7837 7947
subst 7848 7850 7721 7943 7948
+ 543 3469
+ 513 7950
+ 566 7422
+ 579 7952
= 7953 754
= 7952 1
+ 514 542
+ 511 7956
+ 509 7957
+ 508 7958
+ 505 7959
+ 504 7960
+ 502 7961
+ 496 7962
+ 308 7963
+ 580 565
+ 577 7965
+ 575 7966
+ 574 7967
+ 572 7968
+ 571 7969
+ 570 7970
+ 506 7971
+ 307 7972
= 7973 1
+ 308 7962
+ 496 7975
+ 307 7971
+ 506 7977
= 7978 656
= 7977 1
+ 308 7961
+ 502 7981
+ 307 7970
+ 570 7983
= 7984 677
= 7983 1
+ 308 7960
+ 504 7987
+ 307 7969
+ 571 7989
= 7990 691
= 7989 1
+ 308 7959
+ 505 7993
+ 307 7968
+ 572 7995
= 7996 698
= 7995 1
+ 308 7958
+ 508 7999
+ 307 7967
+ 574 8001
= 8002 719
= 8001 1
+ 308 7957
+ 509 8005
+ 307 7966
+ 575 8007
= 8008 726
= 8007 1
+ 308 7956
+ 511 8011
+ 307 7965
+ 577 8013
= 8014 740
spec 760 542 767
refl 8012
law 8017
subst 8015 8011 6338 8016 8018
spec 792 7956 793
subst 8010 8012 7832 8019 8020
refl 8006
law 8022
subst 8009 8005 7832 8021 8023
spec 810 7957 811
subst 8004 8006 7833 8024 8025
refl 8000
law 8027
subst 8003 7999 7833 8026 8028
spec 819 7958 820
subst 7998 8000 7834 8029 8030
refl 7994
law 8032
subst 7997 7993 7834 8031 8033
spec 846 7959 847
subst 7992 7994 7835 8034 8035
refl 7988
law 8037
subst 7991 7987 7835 8036 8038
spec 855 7960 856
subst 7986 7988 7836 8039 8040
refl 7982
law 8042
subst 7985 7981 7836 8041 8043
spec 873 7961 874
subst 7980 7982 7837 8044 8045
refl 7976
law 8047
subst 7979 7975 7837 8046 8048
spec 900 7962 901
subst 7974 7976 7838 8049 8050
+ 542 3469
+ 308 8052
+ 565 7422
+ 307 8054
= 8055 758
= 8054 1
+ 514 306
+ 511 8058
+ 509 8059
+ 508 8060
+ 505 8061
+ 504 8062
+ 502 8063
+ 496 8064
+ 307 8065
+ 580 357
+ 577 8067
+ 575 8068
+ 574 8069
+ 572 8070
+ 571 8071
+ 570 8072
+ 506 8073
+ 358 8074
= 8075 1
+ 307 8064
+ 496 8077
+ 358 8073
+ 506 8079
= 8080 656
= 8079 1
+ 307 8063
+ 502 8083
+ 358 8072
+ 570 8085
= 8086 677
= 8085 1
+ 307 8062
+ 504 8089
+ 358 8071
+ 571 8091
= 8092 691
= 8091 1
+ 307 8061
+ 505 8095
+ 358 8070
+ 572 8097
= 8098 698
= 8097 1
+ 307 8060
+ 508 8101
+ 358 8069
+ 574 8103
= 8104 719
= 8103 1
+ 307 8059
+ 509 8107
+ 358 8068
+ 575 8109
= 8110 726
= 8109 1
+ 307 8058
+ 511 8113
+ 358 8067
+ 577 8115
= 8116 740
spec 1095 306 1096
refl 8114
law 8119
subst 8117 8113 7956 8118 8120
spec 1122 8058 1123
subst 8112 8114 7957 8121 8122
refl 8108
law 8124
subst 8111 8107 7957 8123 8125
spec 1140 8059 1141
subst 8106 8108 7958 8126 8127
refl 8102
law 8129
subst 8105 8101 7958 8128 8130
spec 1149 8060 1150
subst 8100 8102 7959 8131 8132
refl 8096
law 8134
subst 8099 8095 7959 8133 8135
spec 1176 8061 1177
subst 8094 8096 7960 8136 8137
refl 8090
law 8139
subst 8093 8089 7960 8138 8140
spec 1185 8062 1186
subst 8088 8090 7961 8141 8142
refl 8084
law 8144
subst 8087 8083 7961 8143 8145
spec 1203 8063 1204
subst 8082 8084 7962 8146 8147
refl 8078
law 8149
subst 8081 8077 7962 8148 8150
spec 1230 8064 1231
subst 8076 8078 7963 8151 8152
+ 306 3469
+ 307 8154
+ 357 7422
+ 358 8156
= 8157 762
= 8156 1
+ 514 305
+ 511 8160
+ 509 8161
+ 508 8162
+ 505 8163
+ 504 8164
+ 502 8165
+ 496 8166
+ 304 8167
+ 580 356
+ 577 8169
+ 575 8170
+ 574 8171
+ 572 8172
+ 571 8173
+ 570 8174
+ 506 8175
+ 355 8176
= 8177 1
+ 304 8166
+ 496 8179
+ 355 8175
+ 506 8181
= 8182 656
= 8181 1
+ 304 8165
+ 502 8185
+ 355 8174
+ 570 8187
= 8188 677
= 8187 1
+ 304 8164
+ 504 8191
+ 355 8173
+ 571 8193
= 8194 691
= 8193 1
+ 304 8163
+ 505 8197
+ 355 8172
+ 572 8199
= 8200 698
= 8199 1
+ 304 8162
+ 508 8203
+ 355 8171
+ 574 8205
= 8206 719
= 8205 1
+ 304 8161
+ 509 8209
+ 355 8170
+ 575 8211
= 8212 726
= 8211 1
+ 304 8160
+ 511 8215
+ 355 8169
+ 577 8217
= 8218 740
spec 1439 305 1440
refl 8216
law 8221
subst 8219 8215 8058 8220 8222
spec 1466 8160 1467
subst 8214 8216 8059 8223 8224
refl 8210
law 8226
subst 8213 8209 8059 8225 8227
spec 1484 8161 1485
subst 8208 8210 8060 8228 8229
refl 8204
law 8231
subst 8207 8203 8060 8230 8232
spec 1493 8162 1494
subst 8202 8204 8061 8233 8234
refl 8198
law 8236
subst 8201 8197 8061 8235 8237
spec 1520 8163 1521
subst 8196 8198 8062 8238 8239
refl 8192
law 8241
subst 8195 8191 8062 8240 8242
spec 1529 8164 1530
subst 8190 8192 8063 8243 8244
refl 8186
law 8246
subst 8189 8185 8063 8245 8247
spec 1547 8165 1548
subst 8184 8186 8064 8248 8249
refl 8180
law 8251
subst 8183 8179 8064 8250 8252
spec 1574 8166 1575
subst 8178 8180 8065 8253 8254
+ 305 3469
+ 304 8256
+ 356 7422
+ 355 8258
= 8259 1404
= 8258 1
+ 305 3468
+ 496 8262
+ 356 7421
+ 506 8264
= 8265 656
= 8264 1
+ 305 3467
+ 502 8268
+ 356 7420
+ 570 8270
= 8271 677
= 8270 1
+ 305 3466
+ 504 8274
+ 356 7419
+ 571 8276
= 8277 691
= 8276 1
+ 305 3465
+ 505 8280
+ 356 7418
+ 572 8282
= 8283 698
= 8282 1
+ 305 3464
+ 508 8286
+ 356 3514
+ 574 8288
= 8289 719
= 8288 1
+ 305 3463
+ 509 8292
+ 356 3513
+ 575 8294
= 8295 726
= 8294 1
+ 305 514
+ 511 8298
+ 356 580
+ 577 8300
= 8301 740
spec 6304 514 6305
refl 8299
law 8304
subst 8302 8298 8160 8303 8305
spec 1769 514 1770
subst 8297 8299 8161 8306 8307
refl 8293
law 8309
subst 8296 8292 8161 8308 8310
spec 1787 3463 1788
subst 8291 8293 8162 8311 8312
refl 8287
law 8314
subst 8290 8286 8162 8313 8315
spec 1796 3464 1797
subst 8285 8287 8163 8316 8317
refl 8281
law 8319
subst 8284 8280 8163 8318 8320
spec 1823 3465 1824
subst 8279 8281 8164 8321 8322
refl 8275
law 8324
subst 8278 8274 8164 8323 8325
spec 1832 3466 1833
subst 8273 8275 8165 8326 8327
refl 8269
law 8329
subst 8272 8268 8165 8328 8330
spec 1850 3467 1851
subst 8267 8269 8166 8331 8332
refl 8263
law 8334
subst 8266 8262 8166 8333 8335
spec 1877 3468 1878
subst 8261 8263 8167 8336 8337
refl 8257
law 8339
subst 8260 8256 8167 8338 8340
spec 1895 3469 1901
subst 8159 8257 8168 8341 8342
subst 8159 8168 8065 8255 8343
refl 8155
law 8345
subst 8158 8154 8065 8344 8346
spec 1910 3469 1916
subst 8057 8155 8066 8347 8348
subst 8057 8066 7963 8153 8349
refl 8053
law 8351
subst 8056 8052 7963 8350 8352
spec 1925 3469 1931
subst 7955 8053 7964 8353 8354
subst 7955 7964 7838 8051 8355
refl 7951
law 8357
subst 7954 7950 7838 8356 8358
+ 7410 1
+ 579 1923
= 8360 8361
+ 7887 5
+ 8363 1
= 8364 7888
all 8365
spec 23 513 324
spec 8366 543 8367
spec 8362 3469 8368
subst 7831 7951 7839 8359 8369
subst 7831 7839 7721 7949 8370
refl 7827
law 8372
subst 7830 7826 7721 8371 8373
+ 7411 1
+ 578 8360
= 8375 8376
spec 4625 7401 4626
spec 8377 3469 8378
subst 7714 7827 7722 8374 8379
subst 7714 7722 7620 7825 8380
refl 7710
law 8382
subst 7713 7709 7620 8381 8383
+ 7412 1
+ 576 8375
= 8385 8386
spec 4639 7402 4640
spec 8387 3469 8388
subst 7614 7710 7621 8384 8389
subst 7614 7621 7552 7708 8390
refl 7610
law 8392
subst 7613 7609 7552 8391 8393
+ 7413 1
+ 514 8385
= 8395 8396
spec 4653 7403 4654
spec 8397 3469 8398
subst 7548 7610 7553 8394 8399
subst 7548 7553 7486 7608 8400
refl 7544
law 8402
subst 7547 7543 7486 8401 8403
+ 7414 1
+ 573 8395
= 8405 8406
spec 4667 7404 4668
spec 8407 3469 8408
subst 7482 7544 7487 8404 8409
subst 7482 7487 7452 7542 8410
refl 7478
law 8412
subst 7481 7477 7452 8411 8413
+ 7415 1
+ 510 8405
= 8415 8416
spec 4681 7405 4682
spec 8417 3469 8418
subst 7450 7478 7453 8414 8419
subst 7450 7453 7438 7476 8420
refl 7446
law 8422
subst 7449 7445 7438 8421 8423
+ 7416 1
+ 568 8415
= 8425 8426
spec 4695 7406 4696
spec 8427 3469 8428
subst 7437 7446 7439 8424 8429
subst 7437 7439 7425 7444 8430
refl 7433
law 8432
subst 7436 7432 7425 8431 8433
+ 7417 1
+ 567 8425
= 8435 8436
spec 4709 7407 4710
spec 8437 3469 8438
subst 7424 7433 7426 8434 8439
subst 7424 7426 6353 7431 8440
+ 7408 402
+ 7417 470
= 8443 8435
= 470 1
+ 3469 0
add0 3469
law 8447
+ 3469 401
+ 7422 469
+ 7422 1
= 8450 8451
= 469 1
* 1953 0
mul0 1953
law 8455
= 469 3473
refl 401
law 8458
subst 8457 339 1953 5076 8459
subst 8453 8454 0 8456 8460
refl 8449
law 8462
subst 8452 401 0 8461 8463
+ 1 469
= 470 8465
= 464 1
* 3469 51
* 7422 51
= 8469 1
* 496 51
* 3468 51
+ 8471 8472
* 7421 51
+ 4254 8474
= 8475 1
+ 496 8472
+ 506 8474
= 8478 656
= 8474 1
* 502 51
* 3467 51
+ 8481 8482
* 570 51
* 7420 51
+ 8484 8485
= 8486 1
+ 502 8482
+ 570 8485
= 8489 677
= 8485 1
* 504 51
* 3466 51
+ 8492 8493
* 571 51
* 7419 51
+ 8495 8496
= 8497 1
+ 504 8493
+ 571 8496
= 8500 691
= 8496 1
* 505 51
* 3465 51
+ 8503 8504
* 572 51
* 7418 51
+ 8506 8507
= 8508 1
+ 505 8504
+ 572 8507
= 8511 698
= 8507 1
* 508 51
* 3464 51
+ 8514 8515
* 574 51
* 3514 51
+ 8517 8518
= 8519 1
+ 508 8515
+ 574 8518
= 8522 719
= 8518 1
* 509 51
* 3463 51
+ 8525 8526
* 575 51
* 3513 51
+ 8528 8529
= 8530 1
+ 509 8526
+ 575 8529
= 8533 726
= 8529 1
* 511 51
+ 8536 4268
* 577 51
* 580 51
+ 8538 8539
= 8540 1
+ 511 4268
+ 577 8539
= 8543 740
spec 53 514 324
refl 8542
law 8546
subst 8544 4268 514 8545 8547
+ 1 8539
= 8540 8549
spec 53 511 324
refl 8537
law 8552
subst 8550 8536 511 8551 8553
subst 8541 8542 3463 8548 8554
* 3513 1
* 577 1
+ 8557 4364
= 8556 8558
* 3352 1
* 2462 1
+ 8561 56
= 8560 8562
all 8563
spec 77 511 324
spec 8564 514 8565
spec 8559 51 8566
subst 8535 8537 3463 8555 8567
refl 8532
law 8569
subst 8534 8526 3463 8568 8570
+ 1 8529
= 8530 8572
spec 53 509 324
refl 8527
law 8575
subst 8573 8525 509 8574 8576
subst 8531 8532 3464 8571 8577
* 3514 1
* 575 1
+ 8580 8556
= 8579 8581
* 3367 1
* 2347 1
+ 8584 56
= 8583 8585
all 8586
spec 77 509 324
spec 8587 3463 8588
spec 8582 51 8589
subst 8524 8527 3464 8578 8590
refl 8521
law 8592
subst 8523 8515 3464 8591 8593
+ 1 8518
= 8519 8595
spec 53 508 324
refl 8516
law 8598
subst 8596 8514 508 8597 8599
subst 8520 8521 3465 8594 8600
* 7418 1
* 574 1
+ 8603 8579
= 8602 8604
* 3382 1
* 2240 1
+ 8607 56
= 8606 8608
all 8609
spec 77 508 324
spec 8610 3464 8611
spec 8605 51 8612
subst 8513 8516 3465 8601 8613
refl 8510
law 8615
subst 8512 8504 3465 8614 8616
+ 1 8507
= 8508 8618
spec 53 505 324
refl 8505
law 8621
subst 8619 8503 505 8620 8622
subst 8509 8510 3466 8617 8623
* 7419 1
* 572 1
+ 8626 8602
= 8625 8627
* 3397 1
* 2151 1
+ 8630 56
= 8629 8631
all 8632
spec 77 505 324
spec 8633 3465 8634
spec 8628 51 8635
subst 8502 8505 3466 8624 8636
refl 8499
law 8638
subst 8501 8493 3466 8637 8639
+ 1 8496
= 8497 8641
spec 53 504 324
refl 8494
law 8644
subst 8642 8492 504 8643 8645
subst 8498 8499 3467 8640 8646
* 7420 1
* 571 1
+ 8649 8625
= 8648 8650
* 3412 1
* 2078 1
+ 8653 56
= 8652 8654
all 8655
spec 77 504 324
spec 8656 3466 8657
spec 8651 51 8658
subst 8491 8494 3467 8647 8659
refl 8488
law 8661
subst 8490 8482 3467 8660 8662
+ 1 8485
= 8486 8664
spec 53 502 324
refl 8483
law 8667
subst 8665 8481 502 8666 8668
subst 8487 8488 3468 8663 8669
* 7421 1
* 570 1
+ 8672 8648
= 8671 8673
* 3427 1
* 2014 1
+ 8676 56
= 8675 8677
all 8678
spec 77 502 324
spec 8679 3467 8680
spec 8674 51 8681
subst 8480 8483 3468 8670 8682
refl 8477
law 8684
subst 8479 8472 3468 8683 8685
+ 1 8474
= 8475 8687
spec 53 496 324
refl 8473
law 8690
subst 8688 8471 496 8689 8691
subst 8476 8477 3469 8686 8692
* 7422 1
* 506 1
+ 8695 8671
= 8694 8696
* 3442 1
+ 4383 56
= 8698 8699
all 8700
spec 77 496 324
spec 8701 3468 8702
spec 8697 51 8703
subst 8470 8473 3469 8693 8704
= 464 52
refl 400
law 8707
subst 8706 342 3469 4197 8708
subst 8467 8468 3469 8705 8709
refl 402
law 8711
subst 8466 400 3469 8710 8712
subst 8445 8449 8446 8464 8713
subst 8445 8446 3469 8448 8714
refl 8442
law 8716
subst 8444 402 3469 8715 8717
+ 1 470
= 471 8719
= 452 1
+ 513 6261
+ 512 8722
+ 510 8723
+ 507 8724
+ 506 306
+ 503 8726
+ 500 8727
+ 498 8728
+ 8725 8729
+ 579 6263
+ 578 8731
+ 576 8732
+ 514 8733
+ 573 357
+ 510 8735
+ 568 8736
+ 567 8737
+ 8734 8738
= 8739 1
+ 506 7403
+ 503 8741
+ 500 8742
+ 498 8743
+ 507 8744
+ 573 7412
+ 510 8746
+ 568 8747
+ 567 8748
+ 514 8749
= 8750 1
+ 507 8743
+ 498 8752
+ 514 8748
+ 567 8754
= 8755 663
= 8754 1
+ 507 8742
+ 500 8758
+ 514 8747
+ 568 8760
= 8761 670
= 8760 1
+ 507 8741
+ 503 8764
+ 514 8746
+ 510 8766
= 8767 684
spec 4765 7403 4766
refl 8765
law 8770
subst 8768 8764 7405 8769 8771
+ 514 684
+ 510 712
= 8773 8774
spec 4569 503 4570
spec 8775 8741 8776
subst 8763 8765 7406 8772 8777
refl 8759
law 8779
subst 8762 8758 7406 8778 8780
spec 4773 8742 4774
subst 8757 8759 7407 8781 8782
refl 8753
law 8784
subst 8756 8752 7407 8783 8785
+ 514 663
+ 567 712
= 8787 8788
spec 4569 498 4570
spec 8789 8743 8790
subst 8751 8753 7408 8786 8791
+ 8724 8729
+ 507 8793
+ 8733 8738
+ 514 8795
= 8796 712
= 8795 1
+ 506 7402
+ 503 8799
+ 500 8800
+ 498 8801
+ 510 8802
+ 573 7411
+ 510 8804
+ 568 8805
+ 567 8806
+ 576 8807
= 8808 1
+ 510 8801
+ 498 8810
+ 576 8806
+ 567 8812
= 8813 663
= 8812 1
+ 510 8800
+ 500 8816
+ 576 8805
+ 568 8818
= 8819 670
= 8818 1
+ 510 8799
+ 503 8822
+ 576 8804
+ 510 8824
= 8825 684
+ 576 705
+ 573 733
= 8827 8828
spec 4585 506 4586
spec 8829 7402 8830
refl 8823
law 8832
subst 8826 8822 8741 8831 8833
+ 576 684
+ 510 733
= 8835 8836
spec 4585 503 4586
spec 8837 8799 8838
subst 8821 8823 8742 8834 8839
refl 8817
law 8841
subst 8820 8816 8742 8840 8842
+ 576 670
+ 568 733
= 8844 8845
spec 4585 500 4586
spec 8846 8800 8847
subst 8815 8817 8743 8843 8848
refl 8811
law 8850
subst 8814 8810 8743 8849 8851
+ 576 663
+ 567 733
= 8853 8854
spec 4585 498 4586
spec 8855 8801 8856
subst 8809 8811 8744 8852 8857
+ 8723 8729
+ 510 8859
+ 8732 8738
+ 576 8861
= 8862 733
= 8861 1
+ 506 7401
+ 503 8865
+ 500 8866
+ 498 8867
+ 512 8868
+ 573 7410
+ 510 8870
+ 568 8871
+ 567 8872
+ 578 8873
= 8874 1
+ 512 8867
+ 498 8876
+ 578 8872
+ 567 8878
= 8879 663
= 8878 1
+ 512 8866
+ 500 8882
+ 578 8871
+ 568 8884
= 8885 670
= 8884 1
+ 512 8865
+ 503 8888
+ 578 8870
+ 510 8890
= 8891 684
spec 4804 7401 4805
refl 8889
law 8894
subst 8892 8888 8799 8893 8895
+ 578 684
+ 510 747
= 8897 8898
spec 4604 503 4605
spec 8899 8865 8900
subst 8887 8889 8800 8896 8901
refl 8883
law 8903
subst 8886 8882 8800 8902 8904
spec 4813 8866 4814
subst 8881 8883 8801 8905 8906
refl 8877
law 8908
subst 8880 8876 8801 8907 8909
+ 578 663
+ 567 747
= 8911 8912
spec 4604 498 4605
spec 8913 8867 8914
subst 8875 8877 8802 8910 8915
+ 8722 8729
+ 512 8917
+ 8731 8738
+ 578 8919
= 8920 747
= 8919 1
+ 506 543
+ 503 8923
+ 500 8924
+ 498 8925
+ 513 8926
+ 573 566
+ 510 8928
+ 568 8929
+ 567 8930
+ 579 8931
= 8932 1
+ 513 8925
+ 498 8934
+ 579 8930
+ 567 8936
= 8937 663
= 8936 1
+ 513 8924
+ 500 8940
+ 579 8929
+ 568 8942
= 8943 670
= 8942 1
+ 513 8923
+ 503 8946
+ 579 8928
+ 510 8948
= 8949 684
+ 579 705
+ 573 754
= 8951 8952
spec 7892 506 7893
spec 8953 543 8954
refl 8947
law 8956
subst 8950 8946 8865 8955 8957
+ 579 684
+ 510 754
= 8959 8960
spec 7892 503 7893
spec 8961 8923 8962
subst 8945 8947 8866 8958 8963
refl 8941
law 8965
subst 8944 8940 8866 8964 8966
+ 579 670
+ 568 754
= 8968 8969
spec 7892 500 7893
spec 8970 8924 8971
subst 8939 8941 8867 8967 8972
refl 8935
law 8974
subst 8938 8934 8867 8973 8975
+ 579 663
+ 567 754
= 8977 8978
spec 7892 498 7893
spec 8979 8925 8980
subst 8933 8935 8868 8976 8981
+ 6261 8729
+ 513 8983
+ 6263 8738
+ 579 8985
= 8986 754
= 8985 1
+ 506 542
+ 503 8989
+ 500 8990
+ 498 8991
+ 308 8992
+ 573 565
+ 510 8994
+ 568 8995
+ 567 8996
+ 307 8997
= 8998 1
+ 308 8991
+ 498 9000
+ 307 8996
+ 567 9002
= 9003 663
= 9002 1
+ 308 8990
+ 500 9006
+ 307 8995
+ 568 9008
= 9009 670
= 9008 1
+ 308 8989
+ 503 9012
+ 307 8994
+ 510 9014
= 9015 684
spec 837 542 838
refl 9013
law 9018
subst 9016 9012 8923 9017 9019
spec 864 8989 865
subst 9011 9013 8924 9020 9021
refl 9007
law 9023
subst 9010 9006 8924 9022 9024
spec 882 8990 883
subst 9005 9007 8925 9025 9026
refl 9001
law 9028
subst 9004 9000 8925 9027 9029
spec 891 8991 892
subst 8999 9001 8926 9030 9031
+ 307 8729
+ 308 9033
+ 358 8738
+ 307 9035
= 9036 758
= 9035 1
+ 307 8728
+ 498 9039
+ 358 8737
+ 567 9041
= 9042 663
= 9041 1
+ 307 8727
+ 500 9045
+ 358 8736
+ 568 9047
= 9048 670
= 9047 1
+ 307 8726
+ 503 9051
+ 358 8735
+ 510 9053
= 9054 684
spec 1167 306 1168
refl 9052
law 9057
subst 9055 9051 8989 9056 9058
spec 1194 8726 1195
subst 9050 9052 8990 9059 9060
refl 9046
law 9062
subst 9049 9045 8990 9061 9063
spec 1212 8727 1213
subst 9044 9046 8991 9064 9065
refl 9040
law 9067
subst 9043 9039 8991 9066 9068
spec 1221 8728 1222
subst 9038 9040 8992 9069 9070
refl 9034
law 9072
subst 9037 9033 8992 9071 9073
+ 6263 1
+ 307 762
= 9075 9076
spec 1929 307 1930
spec 9077 8729 9078
subst 8988 9034 8993 9074 9079
subst 8988 8993 8926 9032 9080
refl 8984
law 9082
subst 8987 8983 8926 9081 9083
+ 8731 1
+ 579 9075
= 9085 9086
spec 8366 6261 8367
spec 9087 8729 9088
subst 8922 8984 8927 9084 9089
subst 8922 8927 8868 8982 9090
refl 8918
law 9092
subst 8921 8917 8868 9091 9093
+ 8732 1
+ 578 9085
= 9095 9096
spec 4625 8722 4626
spec 9097 8729 9098
subst 8864 8918 8869 9094 9099
subst 8864 8869 8802 8916 9100
refl 8860
law 9102
subst 8863 8859 8802 9101 9103
+ 8733 1
+ 576 9095
= 9105 9106
spec 4639 8723 4640
spec 9107 8729 9108
subst 8798 8860 8803 9104 9109
subst 8798 8803 8744 8858 9110
refl 8794
law 9112
subst 8797 8793 8744 9111 9113
+ 8734 1
+ 514 9105
= 9115 9116
spec 4653 8724 4654
spec 9117 8729 9118
subst 8740 8794 8745 9114 9119
subst 8740 8745 7408 8792 9120
+ 8725 398
+ 8734 451
= 9123 9115
= 451 1
+ 506 304
+ 498 9126
+ 503 305
+ 500 9128
+ 9127 9129
+ 573 355
+ 567 9131
+ 510 356
+ 568 9133
+ 9132 9134
= 9135 1
+ 9126 9129
+ 498 9137
+ 9131 9134
+ 567 9139
= 9140 663
= 9139 1
+ 503 306
+ 500 9143
+ 506 9144
+ 510 357
+ 568 9146
+ 573 9147
= 9148 1
+ 506 9143
+ 500 9150
+ 573 9146
+ 568 9152
= 9153 670
+ 573 684
+ 510 705
= 9155 9156
spec 4554 503 4555
spec 9157 306 9158
refl 9151
law 9160
subst 9154 9150 8727 9159 9161
+ 573 670
+ 568 705
= 9163 9164
spec 4554 500 4555
spec 9165 9143 9166
subst 9149 9151 8728 9162 9167
+ 304 9129
+ 506 9169
+ 355 9134
+ 573 9171
= 9172 705
= 9171 1
+ 304 9128
+ 500 9175
+ 355 9133
+ 568 9177
= 9178 670
spec 1538 305 1539
refl 9176
law 9181
subst 9179 9175 9143 9180 9182
spec 1556 9128 1557
subst 9174 9176 9144 9183 9184
refl 9170
law 9186
subst 9173 9169 9144 9185 9187
+ 9131 1
= 9189 1510
spec 4667 304 4668
spec 9190 9129 9191
subst 9142 9170 9145 9188 9192
subst 9142 9145 8728 9168 9193
refl 9138
law 9195
subst 9141 9137 8728 9194 9196
+ 9132 1
+ 567 9189
= 9198 9199
spec 4709 9126 4710
spec 9200 9129 9201
subst 9136 9138 8729 9197 9202
+ 9127 397
+ 9132 450
= 9205 9198
= 450 1
* 5772 292
* 5777 289
= 9209 1
* 5769 292
* 5771 292
+ 9211 9212
* 5774 289
* 5776 289
+ 9214 9215
= 9216 1
+ 500 9212
+ 568 9215
= 9219 670
= 9215 1
* 5770 292
+ 9222 305
* 5775 289
+ 9224 356
= 9225 6303
spec 5798 292 5799
refl 9223
law 9228
subst 9226 9222 503 9227 9229
spec 5807 292 5816
subst 9221 9223 9128 9230 9231
refl 9218
law 9233
subst 9220 9212 9128 9232 9234
+ 1 9215
= 9216 9236
spec 5826 292 5827
refl 9213
law 9239
subst 9237 9211 500 9238 9240
subst 9217 9218 9129 9235 9241
spec 5835 292 5844
subst 9210 9213 9129 9242 9243
= 450 3697
refl 397
law 9246
subst 9245 380 5772 5905 9247
subst 9207 9208 9129 9244 9248
refl 9204
law 9250
subst 9206 397 9129 9249 9251
+ 1 450
= 451 9253
= 445 1
* 5620 289
* 5624 299
= 9257 1
* 5617 289
* 5619 289
+ 9259 9260
* 5618 299
* 5623 299
+ 9262 9263
= 9264 1
+ 498 9260
+ 567 9263
= 9267 663
= 9263 1
+ 5630 304
* 5622 299
+ 9271 355
+ 1 355
= 9272 9273
spec 5647 289 5648
refl 9270
law 9276
subst 9274 5630 506 9275 9277
spec 5656 289 5665
subst 9269 9270 9126 9278 9279
refl 9266
law 9281
subst 9268 9260 9126 9280 9282
+ 1 9263
= 9264 9284
spec 5676 289 5677
refl 9261
law 9287
subst 9285 9259 498 9286 9288
subst 9265 9266 9127 9283 9289
spec 5685 289 5692
subst 9258 9261 9127 9290 9291
= 445 3666
refl 396
law 9294
subst 9293 385 5620 5758 9295
subst 9255 9256 9127 9292 9296
refl 398
law 9298
subst 9254 396 9127 9297 9299
subst 9125 9204 9130 9252 9300
subst 9125 9130 8729 9203 9301
refl 9122
law 9303
subst 9124 398 8729 9302 9304
+ 1 451
= 452 9306
= 441 1
+ 512 308
+ 507 9309
+ 513 307
+ 510 9311
+ 9310 9312
+ 578 307
+ 514 9314
+ 579 358
+ 576 9316
+ 9315 9317
= 9318 1
+ 9309 9312
+ 507 9320
+ 9314 9317
+ 514 9322
= 9323 712
= 9322 1
+ 510 8722
+ 512 9326
spec 4796 8722 4797
+ 308 9312
+ 512 9329
+ 307 9317
+ 578 9331
= 9332 747
= 9331 1
+ 308 9311
+ 510 9335
+ 307 9316
+ 576 9337
= 9338 733
spec 774 307 775
refl 9336
law 9341
subst 9339 9335 8722 9340 9342
spec 801 9311 802
subst 9334 9336 9326 9343 9344
refl 9330
law 9346
subst 9333 9329 9326 9345 9347
+ 9314 1
= 9349 782
spec 4625 308 4626
spec 9350 9312 9351
subst 9325 9330 9327 9348 9352
subst 9325 9327 8724 9328 9353
refl 9321
law 9355
subst 9324 9320 8724 9354 9356
+ 9315 1
+ 514 9349
= 9358 9359
spec 4653 9309 4654
spec 9360 9312 9361
subst 9319 9321 8725 9357 9362
+ 9310 394
+ 9315 440
= 9365 9358
= 440 1
* 6117 298
* 6120 291
= 9369 1
* 6116 298
+ 4874 9371
* 6119 291
+ 4877 9373
= 9374 1
+ 510 9371
+ 576 9373
= 9377 733
= 9373 1
* 296 298
+ 4875 9380
* 349 291
+ 4878 9382
= 9383 1
+ 513 9380
+ 579 9382
= 9386 754
spec 6142 298 6143
refl 9385
law 9389
subst 9387 9380 307 9388 9390
+ 1 9382
= 9383 9392
refl 9381
law 9394
subst 9393 4875 513 4892 9395
subst 9384 9385 9311 9391 9396
spec 6156 298 6164
subst 9379 9381 9311 9397 9398
refl 9376
law 9400
subst 9378 9371 9311 9399 9401
+ 1 9373
= 9374 9403
refl 9372
law 9405
subst 9404 4874 510 4906 9406
subst 9375 9376 9312 9402 9407
spec 6178 298 6179
subst 9370 9372 9312 9408 9409
= 440 3815
refl 394
law 9412
subst 9411 369 6117 6237 9413
subst 9367 9368 9312 9410 9414
refl 9364
law 9416
subst 9366 394 9312 9415 9417
+ 1 440
= 441 9419
= 435 1
* 5990 295
* 5993 298
= 9423 1
* 5989 295
+ 4987 9425
* 5992 298
+ 3649 9427
= 9428 1
+ 507 9425
+ 514 9427
= 9431 712
= 9427 1
+ 4988 432
+ 4990 9380
= 9435 1
+ 512 432
+ 578 9380
= 9438 747
spec 6014 295 6015
refl 9437
law 9441
subst 9439 432 308 9440 9442
+ 1 9380
= 9435 9444
refl 9434
law 9446
subst 9445 4988 512 5004 9447
subst 9436 9437 9309 9443 9448
spec 6028 295 6036
subst 9433 9434 9309 9449 9450
refl 9430
law 9452
subst 9432 9425 9309 9451 9453
+ 1 9427
= 9428 9455
refl 9426
law 9457
subst 9456 4987 507 5017 9458
subst 9429 9430 9310 9454 9459
spec 6050 295 6051
subst 9424 9426 9310 9460 9461
= 435 4104
refl 393
law 9464
subst 9463 374 5990 6105 9465
subst 9421 9422 9310 9462 9466
refl 395
law 9468
subst 9420 393 9310 9467 9469
subst 9308 9364 9313 9418 9470
subst 9308 9313 8725 9363 9471
refl 399
law 9473
subst 9307 395 8725 9472 9474
subst 8721 9122 8730 9305 9475
subst 8721 8730 7408 9121 9476
refl 403
law 9478
subst 8720 399 7408 9477 9479
subst 7400 8442 7409 8718 9480
subst 7400 7409 6353 8441 9481
refl 7397
law 9483
subst 7399 403 6353 9482 9484
+ 1 471
= 472 9486
= 408 1
+ 546 1
+ 583 5
= 9490 1
+ 1 545
+ 297 9492
spec 2836 545 2837
+ 545 1
+ 297 9495
+ 582 5
+ 350 9497
= 9498 1066
= 9497 1
+ 1 544
+ 300 9501
spec 2993 544 2994
+ 544 1
+ 300 9504
+ 581 5
+ 351 9506
= 9507 1068
= 9506 1
+ 293 5642
spec 3150 290 3151
+ 293 1402
+ 290 3292
= 9513 1402
spec 3208 1 3209
refl 9512
law 9516
subst 9514 1402 5642 9515 9517
spec 3291 1 3297
subst 9509 9512 9510 9518 9519
subst 9509 9510 9501 9511 9520
refl 9505
law 9522
subst 9508 9504 9501 9521 9523
spec 3306 1 3312
subst 9500 9505 9502 9524 9525
subst 9500 9502 9492 9503 9526
refl 9496
law 9528
subst 9499 9495 9492 9527 9529
spec 3321 1 3327
subst 9491 9496 9493 9530 9531
subst 9491 9493 6337 9494 9532
= 408 13
= 353 1
+ 544 301
+ 581 352
= 9537 1
+ 300 290
+ 297 9539
+ 293 9540
+ 351 347
+ 350 9542
+ 290 9543
= 9544 1
+ 293 9539
+ 297 9546
+ 290 9542
+ 350 9548
= 9549 1066
+ 290 1068
+ 351 1402
= 9551 9552
spec 3078 300 3079
spec 9553 290 9554
refl 9547
law 9556
subst 9550 9546 545 9555 9557
+ 290 1066
+ 350 1402
= 9559 9560
spec 3078 297 3079
spec 9561 9539 9562
subst 9545 9547 546 9558 9563
+ 290 301
+ 293 9565
+ 347 352
+ 290 9567
= 9568 1402
= 9567 1
+ 290 300
+ 297 9571
+ 347 351
+ 350 9573
= 9574 1066
spec 3208 300 3209
refl 9572
law 9577
subst 9575 9571 9539 9576 9578
+ 347 1066
+ 350 3075
= 9580 9581
spec 3221 297 3222
spec 9582 300 9583
subst 9570 9572 9540 9579 9584
refl 9566
law 9586
subst 9569 9565 9540 9585 9587
spec 3291 301 3297
subst 9538 9566 9541 9588 9589
subst 9538 9541 546 9564 9590
+ 1 352
= 353 9592
refl 302
law 9594
subst 9593 294 544 5574 9595
subst 9535 9536 546 9591 9596
refl 303
law 9598
subst 9534 302 546 9597 9599
subst 9488 9489 6337 9533 9600
refl 405
law 9602
subst 9487 303 6337 9601 9603
subst 473 7397 6354 9485 9604
subst 473 6354 538 7396 9605
subst 473 538 474 6336 9606
subst 473 474 406 494 9607
mp 407 431 9608
intro 9609
+ 52 485
+ 483 9611
+ 464 3473
+ 452 9613
= 9612 9614
= 1 468
subst 9616 339 342 324 5074
+ 3666 481
+ 479 9618
+ 464 485
+ 9619 9620
+ 445 3697
+ 441 9622
+ 9623 9620
= 9621 9624
= 1 449
subst 9626 380 385 324 5903
+ 4104 478
+ 445 481
+ 9628 9629
+ 9630 9620
+ 435 3815
+ 9632 9629
+ 9633 9620
= 9631 9634
= 1 439
subst 9636 369 374 324 6235
+ 393 375
+ 396 386
+ 9638 9639
+ 400 390
+ 9640 9641
refl 9642
law 9643
subst 9635 374 369 9637 9644
subst 9625 385 380 9627 9645
subst 9615 342 339 9617 9646
mp 404 9610 9647
mp 311 365 9648
intro 9649
mp 364 324 9650
intro 9651
gen 9652
mp 345 324 9653
intro 9654
dne 9655
intro 9656
s 298
+ 9658 1
= 9659 295
imp 9660 86
all 9661
imp 9662 86
s 291
+ 9664 1
= 9665 298
imp 9666 86
all 9667
imp 9668 86
+ 461 1
= 9670 5
imp 9671 86
all 9672
imp 9673 86
* 5 291
+ 465 9675
+ 9676 1
+ 5769 462
= 9677 9678
imp 9679 86
all 9680
imp 9681 86
imp 9674 9682
imp 9669 9683
* 18 292
* 110 288
+ 9685 9686
s 288
+ 9688 1
= 9689 291
imp 9690 86
all 9691
imp 9692 86
* 5 288
+ 5774 9694
+ 9695 1
* 17 288
+ 9675 9697
= 9696 9698
imp 9699 86
all 9700
imp 9701 86
imp 105 9702
imp 9693 9703
all 9704
* 110 292
* 18 288
+ 9706 9707
= 243 288
imp 9709 86
all 9710
imp 9711 86
+ 9697 229
+ 9713 1
+ 9694 252
= 9714 9715
imp 9716 86
all 9717
imp 9718 86
imp 105 9719
imp 9712 9720
all 9721
all 9722
spec 262 124 324
spec 9723 295 9724
spec 9705 9708 9725
spec 9684 9687 9726
= 7 298
imp 9728 86
all 9729
imp 9730 86
+ 295 0
= 1 298
+ 298 0
= 1 9734
add0 295
law 9736
refl 9732
law 9738
subst 9735 9732 295 9737 9739
refl 295
law 9741
subst 9733 295 9732 9740 9742
+ 291 0
s 9744
+ 9745 1
= 9746 5
imp 9747 86
all 9748
imp 9749 86
+ 124 0
= 1 295
= 1 9732
add0 124
law 9754
refl 9751
law 9756
subst 9753 9751 124 9755 9757
refl 124
law 9759
subst 9752 124 9751 9758 9760
subst 9750 9751 124 9761 324
subst 9731 9732 295 9743 9762
mp 9663 9727 9763
mp 335 9764 324
mp 346 9657 9765
intro 9766
s 292
+ 9768 1
= 9769 289
imp 9770 86
all 9771
imp 9772 86
s 289
+ 9774 1
= 9775 299
imp 9776 86
all 9777
imp 9778 86
+ 455 1
= 9780 5
imp 9781 86
all 9782
imp 9783 86
+ 459 3611
+ 9785 1
* 5 299
+ 9787 456
= 9786 9788
imp 9789 86
all 9790
imp 9791 86
imp 9784 9792
imp 9779 9793
s 299
+ 9795 1
= 9796 296
imp 9797 86
all 9798
imp 9799 86
* 17 296
+ 9801 9787
+ 9802 1
* 5 296
+ 9804 3619
= 9803 9805
imp 9806 86
all 9807
imp 9808 86
imp 105 9809
imp 9800 9810
all 9811
= 243 349
imp 9813 86
all 9814
imp 9815 86
* 17 349
+ 9817 229
+ 9818 1
* 5 349
+ 9820 252
= 9819 9821
imp 9822 86
all 9823
imp 9824 86
imp 105 9825
imp 9816 9826
all 9827
all 9828
spec 262 292 324
spec 9829 288 9830
spec 9812 110 9831
spec 9794 18 9832
= 7 299
imp 9834 86
all 9835
imp 9836 86
+ 0 288
= 1 292
+ 0 292
= 1 9840
spec 3 288 324
refl 9838
law 9843
subst 9841 9838 288 9842 9844
refl 288
law 9846
subst 9839 288 9838 9845 9847
+ 0 289
s 9849
+ 9850 1
= 9851 5
imp 9852 86
all 9853
imp 9854 86
= 1 289
= 1 9849
spec 3 292 324
refl 9840
law 9859
subst 9857 9840 292 9858 9860
refl 292
law 9862
subst 9856 292 9840 9861 9863
subst 9855 9840 292 9864 324
subst 9837 9838 288 9848 9865
mp 9773 9833 9866
mp 321 9867 324
mp 335 9767 9868
intro 9869
mp 323 324 9870
intro 324
imp 9792 9784
imp 9779 9873
imp 9809 105
imp 9800 9875
all 9876
imp 9825 105
imp 9816 9878
all 9879
all 9880
spec 268 292 324
spec 9881 288 9882
spec 9877 110 9883
spec 9874 18 9884
mp 9773 9885 9866
mp 335 9886 324
mp 321 9872 9887
intro 9888
imp 9682 9674
imp 9669 9890
imp 9702 105
imp 9693 9892
all 9893
imp 9719 105
imp 9712 9895
all 9896
all 9897
spec 268 124 324
spec 9898 295 9899
spec 9894 9708 9900
spec 9891 9687 9901
mp 9663 9902 9763
mp 346 9903 324
mp 335 9889 9904
intro 9905
+ 467 1
= 9907 463
imp 9908 86
all 9909
imp 9910 86
spec 9909 1 324
+ 394 393
+ 397 396
+ 9913 9914
* 303 51
* 310 0
+ 9916 9917
+ 9915 9918
+ 375 370
+ 386 381
+ 9920 9921
* 310 51
* 303 0
+ 9923 9924
+ 9922 9925
= 9919 9926
+ 339 9926
+ 342 9926
= 9928 9929
+ 468 1
+ 463 1
= 9931 9932
= 468 463
imp 9933 9934
+ 298 109
* 9936 296
+ 295 124
* 9938 299
+ 9937 9939
* 9940 291
* 9938 296
* 9936 299
+ 9942 9943
* 9944 288
+ 9941 9945
+ 9946 17
+ 9947 1
= 9948 8
= 9947 5
imp 9949 9950
all 9951
spec 40 339 324
spec 9952 342 9953
spec 9935 9926 9954
mp 9930 9955 324
intro 9956
+ 478 477
+ 481 480
+ 9958 9959
* 360 51
* 408 0
+ 9961 9962
+ 9960 9963
+ 468 9964
= 9965 1
+ 342 9919
+ 463 9964
= 9932 9968
+ 440 435
+ 450 445
+ 9970 9971
* 408 51
* 360 0
+ 9973 9974
+ 9972 9975
= 1 9976
refl 9919
law 9978
subst 9977 9919 9926 324 9979
refl 9929
law 9981
subst 9969 9926 9919 9980 9982
+ 463 9976
= 1 9984
= 9984 1
+ 513 521
+ 512 9987
+ 510 9988
+ 507 9989
+ 506 9990
+ 503 9991
+ 500 9992
+ 498 9993
+ 1 9994
+ 3469 9995
+ 307 626
+ 579 9997
+ 578 9998
+ 576 9999
+ 514 10000
+ 573 10001
+ 510 10002
+ 568 10003
+ 567 10004
+ 5 10005
+ 7422 10006
= 10007 1
+ 1 536
+ 496 10009
spec 1976 536 1982
+ 3468 9995
+ 496 10012
+ 7421 10006
+ 506 10014
= 10015 656
= 10014 1
+ 500 533
+ 498 10018
+ 1 10019
+ 502 10020
+ 580 9997
+ 579 10022
+ 578 10023
+ 577 10024
+ 576 10025
+ 575 10026
+ 574 10027
+ 514 10028
+ 573 10029
+ 572 10030
+ 571 10031
+ 510 10032
+ 568 10033
+ 567 10034
+ 5 10035
+ 570 10036
= 10037 1
+ 502 10019
+ 1 10039
+ 570 10035
+ 5 10041
= 10042 8
= 10041 1
+ 502 10018
+ 498 10045
+ 570 10034
+ 567 10047
= 10048 663
spec 2012 533 2021
refl 10046
law 10051
subst 10049 10045 535 10050 10052
spec 2028 10018 2029
subst 10044 10046 536 10053 10054
refl 10040
law 10056
subst 10043 10039 536 10055 10057
spec 2037 10019 2038
subst 10038 10040 10009 10058 10059
+ 3467 9995
+ 502 10061
+ 7420 10006
+ 570 10063
= 10064 677
= 10063 1
+ 503 531
+ 500 10067
+ 498 10068
+ 1 10069
+ 504 10070
+ 510 10031
+ 568 10072
+ 567 10073
+ 5 10074
+ 571 10075
= 10076 1
+ 504 10069
+ 1 10078
+ 571 10074
+ 5 10080
= 10081 8
= 10080 1
+ 504 10068
+ 498 10084
+ 571 10073
+ 567 10086
= 10087 663
= 10086 1
+ 504 10067
+ 500 10090
+ 571 10072
+ 568 10092
= 10093 670
spec 2077 531 2085
refl 10091
law 10096
subst 10094 10090 533 10095 10097
spec 2092 10067 2093
subst 10089 10091 10018 10098 10099
refl 10085
law 10101
subst 10088 10084 10018 10100 10102
spec 2101 10068 2102
subst 10083 10085 10019 10103 10104
refl 10079
law 10106
subst 10082 10078 10019 10105 10107
spec 2110 10069 2111
subst 10077 10079 10020 10108 10109
+ 3466 9995
+ 504 10111
+ 7419 10006
+ 571 10113
= 10114 691
= 10113 1
+ 503 530
+ 500 10117
+ 498 10118
+ 1 10119
+ 505 10120
+ 510 10030
+ 568 10122
+ 567 10123
+ 5 10124
+ 572 10125
= 10126 1
+ 505 10119
+ 1 10128
+ 572 10124
+ 5 10130
= 10131 8
= 10130 1
+ 505 10118
+ 498 10134
+ 572 10123
+ 567 10136
= 10137 663
= 10136 1
+ 505 10117
+ 500 10140
+ 572 10122
+ 568 10142
= 10143 670
spec 2150 530 2158
refl 10141
law 10146
subst 10144 10140 10067 10145 10147
spec 2165 10117 2166
subst 10139 10141 10068 10148 10149
refl 10135
law 10151
subst 10138 10134 10068 10150 10152
spec 2174 10118 2175
subst 10133 10135 10069 10153 10154
refl 10129
law 10156
subst 10132 10128 10069 10155 10157
spec 2183 10119 2184
subst 10127 10129 10070 10158 10159
+ 3465 9995
+ 505 10161
+ 7418 10006
+ 572 10163
= 10164 698
= 10163 1
+ 507 527
+ 506 10167
+ 503 10168
+ 500 10169
+ 498 10170
+ 1 10171
+ 508 10172
+ 514 10027
+ 573 10174
+ 510 10175
+ 568 10176
+ 567 10177
+ 5 10178
+ 574 10179
= 10180 1
+ 508 10171
+ 1 10182
+ 574 10178
+ 5 10184
= 10185 8
= 10184 1
+ 508 10170
+ 498 10188
+ 574 10177
+ 567 10190
= 10191 663
= 10190 1
+ 508 10169
+ 500 10194
+ 574 10176
+ 568 10196
= 10197 670
= 10196 1
+ 508 10168
+ 503 10200
+ 574 10175
+ 510 10202
= 10203 684
= 10202 1
+ 508 10167
+ 506 10206
+ 574 10174
+ 573 10208
= 10209 705
spec 2239 527 2247
refl 10207
law 10212
subst 10210 10206 529 10211 10213
spec 2254 10167 2255
subst 10205 10207 530 10214 10215
refl 10201
law 10217
subst 10204 10200 530 10216 10218
spec 2263 10168 2264
subst 10199 10201 10117 10219 10220
refl 10195
law 10222
subst 10198 10194 10117 10221 10223
spec 2272 10169 2273
subst 10193 10195 10118 10224 10225
refl 10189
law 10227
subst 10192 10188 10118 10226 10228
spec 2281 10170 2282
subst 10187 10189 10119 10229 10230
refl 10183
law 10232
subst 10186 10182 10119 10231 10233
spec 2290 10171 2291
subst 10181 10183 10120 10234 10235
+ 3464 9995
+ 508 10237
+ 3514 10006
+ 574 10239
= 10240 719
= 10239 1
+ 507 526
+ 506 10243
+ 503 10244
+ 500 10245
+ 498 10246
+ 1 10247
+ 509 10248
+ 514 10026
+ 573 10250
+ 510 10251
+ 568 10252
+ 567 10253
+ 5 10254
+ 575 10255
= 10256 1
+ 509 10247
+ 1 10258
+ 575 10254
+ 5 10260
= 10261 8
= 10260 1
+ 509 10246
+ 498 10264
+ 575 10253
+ 567 10266
= 10267 663
= 10266 1
+ 509 10245
+ 500 10270
+ 575 10252
+ 568 10272
= 10273 670
= 10272 1
+ 509 10244
+ 503 10276
+ 575 10251
+ 510 10278
= 10279 684
= 10278 1
+ 509 10243
+ 506 10282
+ 575 10250
+ 573 10284
= 10285 705
spec 2346 526 2354
refl 10283
law 10288
subst 10286 10282 10167 10287 10289
spec 2361 10243 2362
subst 10281 10283 10168 10290 10291
refl 10277
law 10293
subst 10280 10276 10168 10292 10294
spec 2370 10244 2371
subst 10275 10277 10169 10295 10296
refl 10271
law 10298
subst 10274 10270 10169 10297 10299
spec 2379 10245 2380
subst 10269 10271 10170 10300 10301
refl 10265
law 10303
subst 10268 10264 10170 10302 10304
spec 2388 10246 2389
subst 10263 10265 10171 10305 10306
refl 10259
law 10308
subst 10262 10258 10171 10307 10309
spec 2397 10247 2398
subst 10257 10259 10172 10310 10311
+ 3463 9995
+ 509 10313
+ 3513 10006
+ 575 10315
= 10316 726
= 10315 1
+ 510 524
+ 507 10319
+ 506 10320
+ 503 10321
+ 500 10322
+ 498 10323
+ 1 10324
+ 511 10325
+ 576 10024
+ 514 10327
+ 573 10328
+ 510 10329
+ 568 10330
+ 567 10331
+ 5 10332
+ 577 10333
= 10334 1
+ 511 10324
+ 1 10336
+ 577 10332
+ 5 10338
= 10339 8
= 10338 1
+ 511 10323
+ 498 10342
+ 577 10331
+ 567 10344
= 10345 663
= 10344 1
+ 511 10322
+ 500 10348
+ 577 10330
+ 568 10350
= 10351 670
= 10350 1
+ 511 10321
+ 503 10354
+ 577 10329
+ 510 10356
= 10357 684
= 10356 1
+ 511 10320
+ 506 10360
+ 577 10328
+ 573 10362
= 10363 705
= 10362 1
+ 511 10319
+ 507 10366
+ 577 10327
+ 514 10368
= 10369 712
spec 2461 524 2469
refl 10367
law 10372
subst 10370 10366 526 10371 10373
spec 2476 10319 2477
subst 10365 10367 10243 10374 10375
refl 10361
law 10377
subst 10364 10360 10243 10376 10378
spec 2485 10320 2486
subst 10359 10361 10244 10379 10380
refl 10355
law 10382
subst 10358 10354 10244 10381 10383
spec 2494 10321 2495
subst 10353 10355 10245 10384 10385
refl 10349
law 10387
subst 10352 10348 10245 10386 10388
spec 2503 10322 2504
subst 10347 10349 10246 10389 10390
refl 10343
law 10392
subst 10346 10342 10246 10391 10393
spec 2512 10323 2513
subst 10341 10343 10247 10394 10395
refl 10337
law 10397
subst 10340 10336 10247 10396 10398
spec 2521 10324 2522
subst 10335 10337 10248 10399 10400
+ 514 9995
+ 511 10402
+ 580 10006
+ 577 10404
= 10405 740
= 10404 1
+ 514 9994
+ 1 10408
+ 580 10005
+ 5 10410
= 10411 8
= 10410 1
+ 514 9993
+ 498 10414
+ 580 10004
+ 567 10416
= 10417 663
= 10416 1
+ 514 9992
+ 500 10420
+ 580 10003
+ 568 10422
= 10423 670
= 10422 1
+ 514 9991
+ 503 10426
+ 580 10002
+ 510 10428
= 10429 684
= 10428 1
+ 514 9990
+ 506 10432
+ 580 10001
+ 573 10434
= 10435 705
= 10434 1
+ 514 9989
+ 507 10438
+ 580 10000
+ 514 10440
= 10441 712
= 10440 1
+ 514 9988
+ 510 10444
+ 580 9999
+ 576 10446
= 10447 733
= 10446 1
+ 514 9987
+ 512 10450
+ 580 9998
+ 578 10452
= 10453 747
spec 2601 521 2609
refl 10451
law 10456
subst 10454 10450 523 10455 10457
spec 2616 9987 2617
subst 10449 10451 524 10458 10459
refl 10445
law 10461
subst 10448 10444 524 10460 10462
spec 2625 9988 2626
subst 10443 10445 10319 10463 10464
refl 10439
law 10466
subst 10442 10438 10319 10465 10467
spec 2634 9989 2635
subst 10437 10439 10320 10468 10469
refl 10433
law 10471
subst 10436 10432 10320 10470 10472
spec 2643 9990 2644
subst 10431 10433 10321 10473 10474
refl 10427
law 10476
subst 10430 10426 10321 10475 10477
spec 2652 9991 2653
subst 10425 10427 10322 10478 10479
refl 10421
law 10481
subst 10424 10420 10322 10480 10482
spec 2661 9992 2662
subst 10419 10421 10323 10483 10484
refl 10415
law 10486
subst 10418 10414 10323 10485 10487
spec 2670 9993 2671
subst 10413 10415 10324 10488 10489
refl 10409
law 10491
subst 10412 10408 10324 10490 10492
spec 2679 9994 2680
subst 10407 10409 10325 10493 10494
refl 10403
law 10496
subst 10406 10402 10325 10495 10497
+ 3513 1
+ 577 756
= 10499 10500
spec 3355 514 3356
spec 10501 9995 10502
subst 10318 10403 10326 10498 10503
subst 10318 10326 10248 10401 10504
refl 10314
law 10506
subst 10317 10313 10248 10505 10507
+ 3514 1
+ 575 10499
= 10509 10510
spec 3370 3463 3371
spec 10511 9995 10512
subst 10242 10314 10249 10508 10513
subst 10242 10249 10172 10312 10514
refl 10238
law 10516
subst 10241 10237 10172 10515 10517
+ 7418 1
+ 574 10509
= 10519 10520
spec 3385 3464 3386
spec 10521 9995 10522
subst 10166 10238 10173 10518 10523
subst 10166 10173 10120 10236 10524
refl 10162
law 10526
subst 10165 10161 10120 10525 10527
+ 7419 1
+ 572 10519
= 10529 10530
spec 3400 3465 3401
spec 10531 9995 10532
subst 10116 10162 10121 10528 10533
subst 10116 10121 10070 10160 10534
refl 10112
law 10536
subst 10115 10111 10070 10535 10537
+ 7420 1
+ 571 10529
= 10539 10540
spec 3415 3466 3416
spec 10541 9995 10542
subst 10066 10112 10071 10538 10543
subst 10066 10071 10020 10110 10544
refl 10062
law 10546
subst 10065 10061 10020 10545 10547
+ 7421 1
+ 570 10539
= 10549 10550
spec 3430 3467 3431
spec 10551 9995 10552
subst 10017 10062 10021 10548 10553
subst 10017 10021 10009 10060 10554
refl 10013
law 10556
subst 10016 10012 10009 10555 10557
+ 506 10549
= 8451 10559
spec 3445 3468 3446
spec 10560 9995 10561
subst 10008 10013 10010 10558 10562
subst 10008 10010 538 10011 10563
+ 3469 9919
+ 7422 9976
= 10566 8451
= 9976 1
+ 7408 6337
+ 7417 6355
= 10570 1
+ 1 9993
+ 498 10572
spec 4496 9993 4503
+ 7407 6337
+ 498 10575
+ 7416 6355
+ 567 10577
= 10578 663
= 10577 1
+ 1 9992
+ 500 10581
spec 4515 9992 4522
+ 7406 6337
+ 500 10584
+ 7415 6355
+ 568 10586
= 10587 670
= 10586 1
+ 1 9991
+ 503 10590
spec 4534 9991 4540
+ 7405 6337
+ 503 10593
+ 7414 6355
+ 510 10595
= 10596 684
= 10595 1
+ 1 9990
+ 506 10599
spec 1979 9990 4556
+ 7404 6337
+ 506 10602
+ 7413 6355
+ 573 10604
= 10605 705
= 10604 1
+ 1 9989
+ 507 10608
spec 4568 9989 4571
+ 7403 6337
+ 507 10611
+ 7412 6355
+ 514 10613
= 10614 712
= 10613 1
+ 1 9988
+ 510 10617
spec 4537 9988 4587
+ 7402 6337
+ 510 10620
+ 7411 6355
+ 576 10622
= 10623 733
= 10622 1
+ 1 9987
+ 512 10626
spec 4599 9987 4606
+ 7401 6337
+ 512 10629
+ 7410 6355
+ 578 10631
= 10632 747
= 10631 1
+ 1 521
+ 513 10635
+ 579 8
+ 5 754
= 10637 10638
spec 7892 1 7893
spec 10639 521 10640
+ 543 6337
+ 513 10642
+ 566 6355
+ 579 10644
= 10645 754
= 10644 1
+ 1 520
+ 308 10648
spec 909 520 910
+ 542 6337
+ 308 10651
+ 565 6355
+ 307 10653
= 10654 758
= 10653 1
+ 1 920
+ 307 10657
+ 5 940
+ 358 10659
= 10660 1
+ 1 1056
+ 5 1058
= 10663 8
refl 10662
law 10665
subst 10664 1056 520 1089 10666
spec 764 920 1237
subst 10661 10662 10648 10667 10668
+ 306 6337
+ 307 10670
+ 357 6355
+ 358 10672
= 10673 762
= 10672 1
+ 1 1248
+ 304 10676
+ 5 1269
+ 355 10678
= 10679 1
+ 1 1385
+ 5 1387
= 10682 8
refl 10681
law 10684
subst 10683 1385 920 1433 10685
spec 1583 1248 1584
subst 10680 10681 10657 10686 10687
+ 305 6337
+ 304 10689
+ 356 6355
+ 355 10691
= 10692 1404
= 10691 1
+ 1 1689
+ 5 1691
= 10696 8
refl 10695
law 10698
subst 10697 1689 1248 1736 10699
spec 1886 546 1887
subst 10694 10695 10676 10700 10701
refl 10690
law 10703
subst 10693 10689 10676 10702 10704
spec 1895 6337 1901
subst 10675 10690 10677 10705 10706
subst 10675 10677 10657 10688 10707
refl 10671
law 10709
subst 10674 10670 10657 10708 10710
spec 1910 6337 1916
subst 10656 10671 10658 10711 10712
subst 10656 10658 10648 10669 10713
refl 10652
law 10715
subst 10655 10651 10648 10714 10716
spec 1925 6337 1931
subst 10647 10652 10649 10717 10718
subst 10647 10649 10635 10650 10719
refl 10643
law 10721
subst 10646 10642 10635 10720 10722
spec 8362 6337 8368
subst 10634 10643 10636 10723 10724
subst 10634 10636 10626 10641 10725
refl 10630
law 10727
subst 10633 10629 10626 10726 10728
spec 8377 6337 8378
subst 10625 10630 10627 10729 10730
subst 10625 10627 10617 10628 10731
refl 10621
law 10733
subst 10624 10620 10617 10732 10734
spec 8387 6337 8388
subst 10616 10621 10618 10735 10736
subst 10616 10618 10608 10619 10737
refl 10612
law 10739
subst 10615 10611 10608 10738 10740
spec 8397 6337 8398
subst 10607 10612 10609 10741 10742
subst 10607 10609 10599 10610 10743
refl 10603
law 10745
subst 10606 10602 10599 10744 10746
spec 8407 6337 8408
subst 10598 10603 10600 10747 10748
subst 10598 10600 10590 10601 10749
refl 10594
law 10751
subst 10597 10593 10590 10750 10752
spec 8417 6337 8418
subst 10589 10594 10591 10753 10754
subst 10589 10591 10581 10592 10755
refl 10585
law 10757
subst 10588 10584 10581 10756 10758
spec 8427 6337 8428
subst 10580 10585 10582 10759 10760
subst 10580 10582 10572 10583 10761
refl 10576
law 10763
subst 10579 10575 10572 10762 10764
spec 8437 6337 8438
subst 10571 10576 10573 10765 10766
subst 10571 10573 9995 10574 10767
+ 7408 9918
+ 7417 9975
= 10770 8435
= 9975 1
+ 6337 0
add0 6337
law 10774
+ 6337 9917
+ 6355 9974
= 10777 7390
= 9974 1
* 543 0
mul0 543
law 10781
= 9974 3473
refl 9917
law 10784
subst 10783 310 543 6330 10785
subst 10779 10780 0 10782 10786
refl 10776
law 10788
subst 10778 9917 0 10787 10789
+ 1 9974
= 9975 10791
= 9973 1
* 6337 51
* 6355 51
= 10795 1
* 546 51
+ 52 10797
* 583 51
+ 4213 10799
= 10800 1
+ 1 10797
+ 5 10799
= 10803 8
= 10799 1
* 297 51
* 545 51
+ 10806 10807
* 350 51
* 582 51
+ 10809 10810
= 10811 1
+ 297 10807
+ 350 10810
= 10814 1066
= 10810 1
* 300 51
* 544 51
+ 10817 10818
* 351 51
* 581 51
+ 10820 10821
= 10822 1
+ 300 10818
+ 351 10821
= 10825 1068
= 10821 1
* 293 51
* 290 51
+ 10828 10829
* 347 51
+ 10829 10831
= 10832 1
+ 293 10829
+ 290 10831
= 10835 1402
spec 53 290 324
refl 10834
law 10838
subst 10836 10829 290 10837 10839
+ 1 10831
= 10832 10841
spec 53 293 324
refl 10830
law 10844
subst 10842 10828 293 10843 10845
subst 10833 10834 544 10840 10846
* 581 1
* 290 1
* 347 1
+ 10849 10850
= 10848 10851
* 3292 1
+ 10850 56
= 10853 10854
all 10855
spec 77 293 324
spec 10856 290 10857
spec 10852 51 10858
subst 10827 10830 544 10847 10859
refl 10824
law 10861
subst 10826 10818 544 10860 10862
+ 1 10821
= 10822 10864
spec 53 300 324
refl 10819
law 10867
subst 10865 10817 300 10866 10868
subst 10823 10824 545 10863 10869
* 582 1
* 351 1
+ 10872 10848
= 10871 10873
* 3307 1
* 418 1
+ 10876 56
= 10875 10877
all 10878
spec 77 300 324
spec 10879 544 10880
spec 10874 51 10881
subst 10816 10819 545 10870 10882
refl 10813
law 10884
subst 10815 10807 545 10883 10885
+ 1 10810
= 10811 10887
spec 53 297 324
refl 10808
law 10890
subst 10888 10806 297 10889 10891
subst 10812 10813 546 10886 10892
* 583 1
* 350 1
+ 10895 10871
= 10894 10896
* 3322 1
* 417 1
+ 10899 56
= 10898 10900
all 10901
spec 77 297 324
spec 10902 545 10903
spec 10897 51 10904
subst 10805 10808 546 10893 10905
refl 10802
law 10907
subst 10804 10797 546 10906 10908
+ 1 10799
= 10800 10910
refl 10798
law 10912
subst 10911 52 1 4475 10913
subst 10801 10802 6337 10909 10914
* 6355 1
+ 56 10894
= 10916 10917
spec 76 546 4483
spec 10918 51 10919
subst 10796 10798 6337 10915 10920
= 9973 52
refl 9916
law 10923
subst 10922 303 6337 9601 10924
subst 10793 10794 6337 10921 10925
refl 9918
law 10927
subst 10792 9916 6337 10926 10928
subst 10772 10776 10773 10790 10929
subst 10772 10773 6337 10775 10930
refl 10769
law 10932
subst 10771 9918 6337 10931 10933
+ 1 9975
= 9976 10935
= 9972 1
+ 8725 9914
+ 8734 9971
= 10939 9115
= 9971 1
+ 9129 9127
+ 9134 9132
= 10943 1
+ 498 8727
+ 500 10945
+ 568 663
+ 567 670
= 10947 10948
spec 4520 498 4521
spec 10949 8727 10950
+ 9128 9127
+ 500 10952
+ 9133 9132
+ 568 10954
= 10955 670
= 10954 1
+ 498 8726
+ 503 10958
+ 510 663
+ 567 684
= 10960 10961
spec 4538 498 4539
spec 10962 8726 10963
+ 305 9127
+ 503 10965
+ 356 9132
+ 510 10967
= 10968 684
= 10967 1
+ 305 9126
+ 498 10971
+ 356 9131
+ 567 10973
= 10974 663
= 10973 1
+ 305 304
+ 506 10977
+ 356 355
+ 573 10979
= 10980 705
spec 6304 304 6305
refl 10978
law 10983
subst 10981 10977 306 10982 10984
spec 1814 304 1815
subst 10976 10978 8726 10985 10986
refl 10972
law 10988
subst 10975 10971 8726 10987 10989
spec 1868 9126 1869
subst 10970 10972 10958 10990 10991
refl 10966
law 10993
subst 10969 10965 10958 10992 10994
+ 9133 1
= 10996 1840
spec 4681 305 4682
spec 10997 9127 10998
subst 10957 10966 10959 10995 10999
subst 10957 10959 10945 10964 11000
refl 10953
law 11002
subst 10956 10952 10945 11001 11003
+ 9134 1
+ 568 10996
= 11005 11006
spec 4695 9128 4696
spec 11007 9127 11008
subst 10944 10953 10946 11004 11009
subst 10944 10946 8729 10951 11010
+ 9129 396
+ 9134 445
= 11013 11005
refl 11012
law 11015
subst 11014 396 9127 9297 11016
+ 1 445
= 9971 11018
refl 9914
law 11020
subst 11019 397 9129 9249 11021
subst 10941 11012 10942 11017 11022
subst 10941 10942 8729 11011 11023
refl 10938
law 11025
subst 10940 9914 8729 11024 11026
+ 1 9971
= 9972 11028
= 9970 1
+ 9312 9310
+ 9317 9315
= 11032 1
+ 507 8723
+ 510 11034
+ 576 712
+ 514 733
= 11036 11037
spec 4585 507 4586
spec 11038 8723 11039
+ 9311 9310
+ 510 11041
+ 9316 9315
+ 576 11043
= 11044 733
= 11043 1
+ 512 6261
+ 507 11047
+ 513 11048
+ 578 6263
+ 514 11050
+ 579 11051
= 11052 1
+ 513 11047
+ 507 11054
+ 579 11050
+ 514 11056
= 11057 712
+ 579 747
= 11059 4621
spec 7892 512 7893
spec 11060 6261 11061
refl 11055
law 11063
subst 11058 11054 8723 11062 11064
+ 579 712
+ 514 754
= 11066 11067
spec 7892 507 7893
spec 11068 11047 11069
subst 11053 11055 11034 11065 11070
+ 307 9310
+ 513 11072
+ 358 9315
+ 579 11074
= 11075 754
= 11074 1
+ 307 9309
+ 507 11078
+ 358 9314
+ 514 11080
= 11081 712
= 11080 1
+ 512 309
+ 578 359
= 11085 747
refl 11084
law 11087
subst 11086 309 6261 6326 11088
spec 1113 308 1114
subst 11083 11084 11047 11089 11090
refl 11079
law 11092
subst 11082 11078 11047 11091 11093
spec 1158 9309 1159
subst 11077 11079 11048 11094 11095
refl 11073
law 11097
subst 11076 11072 11048 11096 11098
+ 9316 1
= 11100 1103
spec 8366 307 8367
spec 11101 9310 11102
subst 11046 11073 11049 11099 11103
subst 11046 11049 11034 11071 11104
refl 11042
law 11106
subst 11045 11041 11034 11105 11107
+ 9317 1
+ 576 11100
= 11109 11110
spec 4639 9311 4640
spec 11111 9310 11112
subst 11033 11042 11035 11108 11113
subst 11033 11035 8725 11040 11114
+ 9312 393
+ 9317 435
= 11117 11109
refl 11116
law 11119
subst 11118 393 9310 9467 11120
+ 1 435
= 9970 11122
refl 9913
law 11124
subst 11123 394 9312 9415 11125
subst 11030 11116 11031 11121 11126
subst 11030 11031 8725 11115 11127
refl 9915
law 11129
subst 11029 9913 8725 11128 11130
subst 10937 10938 8730 11027 11131
subst 10937 8730 7408 9121 11132
subst 10936 9915 7408 11133 9979
subst 10568 10769 10569 10934 11134
subst 10568 10569 9995 10768 11135
refl 10565
law 11137
subst 10567 9919 9995 11136 11138
+ 1 9976
= 9984 11140
refl 9967
law 11142
subst 11141 342 3469 4197 11143
subst 9986 10565 9996 11139 11144
subst 9986 9996 538 10564 11145
subst 9985 9967 538 11146 11143
+ 511 522
+ 509 11148
+ 508 11149
+ 505 11150
+ 504 11151
+ 502 11152
+ 496 11153
+ 1953 11154
+ 577 10022
+ 575 11156
+ 574 11157
+ 572 11158
+ 571 11159
+ 570 11160
+ 506 11161
+ 1969 11162
= 11163 1
+ 1952 11154
+ 1 11165
+ 1968 11162
+ 5 11167
= 11168 8
= 11167 1
+ 496 535
+ 498 11171
spec 7429 535 7430
+ 1951 11154
+ 498 11174
+ 1967 11162
+ 567 11176
= 11177 663
= 11176 1
+ 496 534
+ 500 11180
spec 7442 534 7443
+ 1950 11154
+ 500 11183
+ 1966 11162
+ 568 11185
= 11186 670
= 11185 1
+ 502 532
+ 496 11189
+ 503 11190
+ 570 10032
+ 506 11192
+ 510 11193
= 11194 1
+ 503 11189
+ 496 11196
+ 510 11192
+ 506 11198
= 11199 656
spec 7465 532 7466
refl 11197
law 11202
subst 11200 11196 534 11201 11203
spec 7473 11189 7474
subst 11195 11197 11180 11204 11205
+ 1949 11154
+ 503 11207
+ 1965 11162
+ 510 11209
= 11210 684
= 11209 1
+ 505 529
+ 504 11213
+ 502 11214
+ 496 11215
+ 506 11216
+ 572 10029
+ 571 11218
+ 570 11219
+ 506 11220
+ 573 11221
= 11222 1
+ 506 11215
+ 496 11224
+ 573 11220
+ 506 11226
= 11227 656
= 11226 1
+ 506 11214
+ 502 11230
+ 573 11219
+ 570 11232
= 11233 677
= 11232 1
+ 506 11213
+ 504 11236
+ 573 11218
+ 571 11238
= 11239 691
spec 7513 529 7514
refl 11237
law 11242
subst 11240 11236 531 11241 11243
spec 7521 11213 7522
subst 11235 11237 532 11244 11245
refl 11231
law 11247
subst 11234 11230 532 11246 11248
spec 7530 11214 7531
subst 11229 11231 11189 11249 11250
refl 11225
law 11252
subst 11228 11224 11189 11251 11253
spec 7539 11215 7540
subst 11223 11225 11190 11254 11255
+ 1948 11154
+ 506 11257
+ 1964 11162
+ 573 11259
= 11260 705
= 11259 1
+ 505 528
+ 504 11263
+ 502 11264
+ 496 11265
+ 507 11266
+ 572 10028
+ 571 11268
+ 570 11269
+ 506 11270
+ 514 11271
= 11272 1
+ 507 11265
+ 496 11274
+ 514 11270
+ 506 11276
= 11277 656
= 11276 1
+ 507 11264
+ 502 11280
+ 514 11269
+ 570 11282
= 11283 677
= 11282 1
+ 507 11263
+ 504 11286
+ 514 11268
+ 571 11288
= 11289 691
spec 7579 528 7580
refl 11287
law 11292
subst 11290 11286 11213 11291 11293
spec 7587 11263 7588
subst 11285 11287 11214 11294 11295
refl 11281
law 11297
subst 11284 11280 11214 11296 11298
spec 7596 11264 7597
subst 11279 11281 11215 11299 11300
refl 11275
law 11302
subst 11278 11274 11215 11301 11303
spec 7605 11265 7606
subst 11273 11275 11216 11304 11305
+ 1947 11154
+ 507 11307
+ 1963 11162
+ 514 11309
= 11310 712
= 11309 1
+ 509 525
+ 508 11313
+ 505 11314
+ 504 11315
+ 502 11316
+ 496 11317
+ 510 11318
+ 575 10025
+ 574 11320
+ 572 11321
+ 571 11322
+ 570 11323
+ 506 11324
+ 576 11325
= 11326 1
+ 510 11317
+ 496 11328
+ 576 11324
+ 506 11330
= 11331 656
= 11330 1
+ 510 11316
+ 502 11334
+ 576 11323
+ 570 11336
= 11337 677
= 11336 1
+ 510 11315
+ 504 11340
+ 576 11322
+ 571 11342
= 11343 691
= 11342 1
+ 510 11314
+ 505 11346
+ 576 11321
+ 572 11348
= 11349 698
= 11348 1
+ 510 11313
+ 508 11352
+ 576 11320
+ 574 11354
= 11355 719
spec 7661 525 7662
refl 11353
law 11358
subst 11356 11352 527 11357 11359
spec 7669 11313 7670
subst 11351 11353 528 11360 11361
refl 11347
law 11363
subst 11350 11346 528 11362 11364
spec 7678 11314 7679
subst 11345 11347 11263 11365 11366
refl 11341
law 11368
subst 11344 11340 11263 11367 11369
spec 7687 11315 7688
subst 11339 11341 11264 11370 11371
refl 11335
law 11373
subst 11338 11334 11264 11372 11374
spec 7696 11316 7697
subst 11333 11335 11265 11375 11376
refl 11329
law 11378
subst 11332 11328 11265 11377 11379
spec 7705 11317 7706
subst 11327 11329 11266 11380 11381
+ 1946 11154
+ 510 11383
+ 1962 11162
+ 576 11385
= 11386 733
= 11385 1
+ 511 523
+ 509 11389
+ 508 11390
+ 505 11391
+ 504 11392
+ 502 11393
+ 496 11394
+ 512 11395
+ 577 10023
+ 575 11397
+ 574 11398
+ 572 11399
+ 571 11400
+ 570 11401
+ 506 11402
+ 578 11403
= 11404 1
+ 512 11394
+ 496 11406
+ 578 11402
+ 506 11408
= 11409 656
= 11408 1
+ 512 11393
+ 502 11412
+ 578 11401
+ 570 11414
= 11415 677
= 11414 1
+ 512 11392
+ 504 11418
+ 578 11400
+ 571 11420
= 11421 691
= 11420 1
+ 512 11391
+ 505 11424
+ 578 11399
+ 572 11426
= 11427 698
= 11426 1
+ 512 11390
+ 508 11430
+ 578 11398
+ 574 11432
= 11433 719
= 11432 1
+ 512 11389
+ 509 11436
+ 578 11397
+ 575 11438
= 11439 726
spec 7769 523 7770
refl 11437
law 11442
subst 11440 11436 525 11441 11443
spec 7777 11389 7778
subst 11435 11437 11313 11444 11445
refl 11431
law 11447
subst 11434 11430 11313 11446 11448
spec 7786 11390 7787
subst 11429 11431 11314 11449 11450
refl 11425
law 11452
subst 11428 11424 11314 11451 11453
spec 7795 11391 7796
subst 11423 11425 11315 11454 11455
refl 11419
law 11457
subst 11422 11418 11315 11456 11458
spec 7804 11392 7805
subst 11417 11419 11316 11459 11460
refl 11413
law 11462
subst 11416 11412 11316 11461 11463
spec 7813 11393 7814
subst 11411 11413 11317 11464 11465
refl 11407
law 11467
subst 11410 11406 11317 11466 11468
spec 7822 11394 7823
subst 11405 11407 11318 11469 11470
+ 513 11154
+ 512 11472
+ 579 11162
+ 578 11474
= 11475 747
= 11474 1
+ 513 11153
+ 496 11478
+ 579 11161
+ 506 11480
= 11481 656
= 11480 1
+ 513 11152
+ 502 11484
+ 579 11160
+ 570 11486
= 11487 677
= 11486 1
+ 513 11151
+ 504 11490
+ 579 11159
+ 571 11492
= 11493 691
= 11492 1
+ 513 11150
+ 505 11496
+ 579 11158
+ 572 11498
= 11499 698
= 11498 1
+ 513 11149
+ 508 11502
+ 579 11157
+ 574 11504
= 11505 719
= 11504 1
+ 513 11148
+ 509 11508
+ 579 11156
+ 575 11510
= 11511 726
spec 7886 522 7894
refl 11509
law 11514
subst 11512 11508 11389 11513 11515
spec 7901 11148 7902
subst 11507 11509 11390 11516 11517
refl 11503
law 11519
subst 11506 11502 11390 11518 11520
spec 7910 11149 7911
subst 11501 11503 11391 11521 11522
refl 11497
law 11524
subst 11500 11496 11391 11523 11525
spec 7919 11150 7920
subst 11495 11497 11392 11526 11527
refl 11491
law 11529
subst 11494 11490 11392 11528 11530
spec 7928 11151 7929
subst 11489 11491 11393 11531 11532
refl 11485
law 11534
subst 11488 11484 11393 11533 11535
spec 7937 11152 7938
subst 11483 11485 11394 11536 11537
refl 11479
law 11539
subst 11482 11478 11394 11538 11540
spec 7946 11153 7947
subst 11477 11479 11395 11541 11542
refl 11473
law 11544
subst 11476 11472 11395 11543 11545
spec 4622 11154 4627
subst 11388 11473 11396 11546 11547
subst 11388 11396 11318 11471 11548
refl 11384
law 11550
subst 11387 11383 11318 11549 11551
spec 4636 11154 4641
subst 11312 11384 11319 11552 11553
subst 11312 11319 11266 11382 11554
refl 11308
law 11556
subst 11311 11307 11266 11555 11557
spec 4650 11154 4655
subst 11262 11308 11267 11558 11559
subst 11262 11267 11216 11306 11560
refl 11258
law 11562
subst 11261 11257 11216 11561 11563
spec 4664 11154 4669
subst 11212 11258 11217 11564 11565
subst 11212 11217 11190 11256 11566
refl 11208
law 11568
subst 11211 11207 11190 11567 11569
spec 4678 11154 4683
subst 11188 11208 11191 11570 11571
subst 11188 11191 11180 11206 11572
refl 11184
law 11574
subst 11187 11183 11180 11573 11575
spec 4692 11154 4697
subst 11179 11184 11181 11576 11577
subst 11179 11181 11171 11182 11578
refl 11175
law 11580
subst 11178 11174 11171 11579 11581
spec 4706 11154 4711
subst 11170 11175 11172 11582 11583
subst 11170 11172 537 11173 11584
refl 11166
law 11586
subst 11169 11165 537 11585 11587
+ 5 4704
= 3460 11589
spec 22 1952 7393
spec 11590 11154 11591
subst 11164 11166 538 11588 11592
+ 1953 9926
+ 1969 9964
= 11595 3460
= 9964 1
+ 1945 543
+ 1961 566
= 11599 1
+ 1944 543
+ 496 11601
+ 1960 566
+ 506 11603
= 11604 656
= 11603 1
+ 1943 543
+ 502 11607
+ 1959 566
+ 570 11609
= 11610 677
= 11609 1
+ 1942 543
+ 504 11613
+ 1958 566
+ 571 11615
= 11616 691
= 11615 1
+ 1941 543
+ 505 11619
+ 1957 566
+ 572 11621
= 11622 698
= 11621 1
+ 1940 543
+ 508 11625
+ 1956 566
+ 574 11627
= 11628 719
= 11627 1
+ 1939 543
+ 509 11631
+ 1955 566
+ 575 11633
= 11634 726
= 11633 1
+ 547 543
+ 511 11637
+ 584 566
+ 577 11639
= 11640 740
= 11639 1
+ 546 543
+ 514 11643
+ 583 566
+ 580 11645
= 11646 756
= 11645 1
+ 545 543
+ 297 11649
+ 582 566
+ 350 11651
= 11652 1066
= 11651 1
+ 544 543
+ 300 11655
+ 581 566
+ 351 11657
= 11658 1068
= 11657 1
+ 293 7211
+ 290 7213
= 11662 1402
refl 11661
law 11664
subst 11663 7211 6850 7261 11665
spec 3291 543 3297
subst 11660 11661 6978 11666 11667
subst 11660 6978 6610 7002 11668
refl 11656
law 11670
subst 11659 11655 6610 11669 11671
spec 3306 543 3312
subst 11654 11656 6737 11672 11673
subst 11654 6737 6380 6746 11674
refl 11650
law 11676
subst 11653 11649 6380 11675 11677
spec 3321 543 3327
subst 11648 11650 6507 11678 11679
subst 11648 6507 521 6516 11680
refl 11644
law 11682
subst 11647 11643 521 11681 11683
spec 3336 543 3342
subst 11642 11644 522 11684 11685
refl 11638
law 11687
subst 11641 11637 522 11686 11688
spec 3351 543 3357
subst 11636 11638 11148 11689 11690
refl 11632
law 11692
subst 11635 11631 11148 11691 11693
spec 3366 543 3372
subst 11630 11632 11149 11694 11695
refl 11626
law 11697
subst 11629 11625 11149 11696 11698
spec 3381 543 3387
subst 11624 11626 11150 11699 11700
refl 11620
law 11702
subst 11623 11619 11150 11701 11703
spec 3396 543 3402
subst 11618 11620 11151 11704 11705
refl 11614
law 11707
subst 11617 11613 11151 11706 11708
spec 3411 543 3417
subst 11612 11614 11152 11709 11710
refl 11608
law 11712
subst 11611 11607 11152 11711 11713
spec 3426 543 3432
subst 11606 11608 11153 11714 11715
refl 11602
law 11717
subst 11605 11601 11153 11716 11718
spec 3441 543 3447
subst 11600 11602 11154 11719 11720
+ 1945 9925
+ 1961 9963
= 11723 3439
= 9963 1
+ 543 0
add0 543
law 11727
+ 543 9924
+ 566 9962
= 11730 1923
= 9962 1
* 6337 0
mul0 6337
law 11734
= 9962 3473
refl 9924
law 11737
subst 11736 303 6337 9601 11738
subst 11732 11733 0 11735 11739
refl 11729
law 11741
subst 11731 9924 0 11740 11742
+ 1 9962
= 9963 11744
= 9961 1
* 543 51
* 566 51
= 11748 1
* 308 51
* 542 51
+ 11750 11751
* 307 51
* 565 51
+ 11753 11754
= 11755 1
+ 308 11751
+ 307 11754
= 11758 758
= 11754 1
* 306 51
+ 11753 11761
* 358 51
* 357 51
+ 11763 11764
= 11765 1
+ 307 11761
+ 358 11764
= 11768 762
= 11764 1
* 304 51
* 305 51
+ 11771 11772
* 355 51
* 356 51
+ 11774 11775
= 11776 1
+ 304 11772
+ 355 11775
= 11779 1404
spec 53 305 324
refl 11778
law 11782
subst 11780 11772 305 11781 11783
+ 1 11775
= 11776 11785
spec 53 304 324
refl 11773
law 11788
subst 11786 11771 304 11787 11789
subst 11777 11778 306 11784 11790
* 357 1
* 355 1
* 356 1
+ 11793 11794
= 11792 11795
* 1896 1
* 1407 1
+ 11798 56
= 11797 11799
all 11800
spec 77 304 324
spec 11801 305 11802
spec 11796 51 11803
subst 11770 11773 306 11791 11804
refl 11767
law 11806
subst 11769 11761 306 11805 11807
+ 1 11764
= 11765 11809
spec 53 307 324
refl 11762
law 11812
subst 11810 11753 307 11811 11813
subst 11766 11767 542 11808 11814
* 565 1
* 358 1
+ 11817 11792
= 11816 11818
* 1911 1
* 1072 1
+ 11821 56
= 11820 11822
all 11823
spec 77 307 324
spec 11824 306 11825
spec 11819 51 11826
subst 11760 11762 542 11815 11827
refl 11757
law 11829
subst 11759 11751 542 11828 11830
+ 1 11754
= 11755 11832
spec 53 308 324
refl 11752
law 11835
subst 11833 11750 308 11834 11836
subst 11756 11757 543 11831 11837
* 566 1
+ 6031 11816
= 11839 11840
* 1926 1
+ 11817 56
= 11842 11843
all 11844
spec 77 308 324
spec 11845 542 11846
spec 11841 51 11847
subst 11749 11752 543 11838 11848
= 9961 52
refl 9923
law 11851
subst 11850 310 543 6330 11852
subst 11746 11747 543 11849 11853
refl 9925
law 11855
subst 11745 9923 543 11854 11856
subst 11725 11729 11726 11743 11857
subst 11725 11726 543 11728 11858
refl 11722
law 11860
subst 11724 9925 543 11859 11861
+ 1 9963
= 9964 11863
= 9960 1
+ 5095 9921
+ 5104 9959
= 11867 5517
= 9959 1
+ 5531 5529
+ 5536 5534
= 11871 1
+ 5530 5529
+ 496 11873
+ 5535 5534
+ 506 11875
= 11876 656
= 11875 1
+ 504 544
+ 502 11879
+ 505 11880
+ 571 581
+ 570 11882
+ 572 11883
= 11884 1
+ 505 11879
+ 502 11886
+ 572 11882
+ 570 11888
= 11889 677
+ 572 691
+ 571 698
= 11891 11892
spec 2156 504 2157
spec 11893 544 11894
refl 11887
law 11896
subst 11890 11886 5097 11895 11897
+ 572 677
+ 570 698
= 11899 11900
spec 2156 502 2157
spec 11901 11879 11902
subst 11885 11887 5098 11898 11903
+ 293 5529
+ 505 11905
+ 290 5534
+ 572 11907
= 11908 698
= 11907 1
+ 293 5528
+ 502 11911
+ 290 5533
+ 570 11913
= 11914 677
spec 7078 290 7079
refl 11912
law 11917
subst 11915 11911 11879 11916 11918
spec 7092 5528 7093
subst 11910 11912 11880 11919 11920
refl 11906
law 11922
subst 11909 11905 11880 11921 11923
+ 5535 1
= 11925 7068
spec 3400 293 3401
spec 11926 5529 11927
subst 11878 11906 11881 11924 11928
subst 11878 11881 5098 11904 11929
refl 11874
law 11931
subst 11877 11873 5098 11930 11932
+ 5536 1
+ 506 11925
= 11934 11935
spec 3445 5530 3446
spec 11936 5529 11937
subst 11872 11874 5099 11933 11938
+ 5531 381
+ 5536 480
= 11941 11934
refl 11940
law 11943
subst 11942 381 5529 5909 11944
+ 1 480
= 9959 11946
refl 9921
law 11948
subst 11947 386 5531 5762 11949
subst 11869 11940 11870 11945 11950
subst 11869 11870 5099 11939 11951
refl 11866
law 11953
subst 11868 9921 5099 11952 11954
+ 1 9959
= 9960 11956
= 9958 1
+ 5924 5922
+ 5929 5927
= 11960 1
+ 508 5093
+ 509 11962
+ 575 719
+ 574 726
= 11964 11965
spec 2352 508 2353
spec 11966 5093 11967
+ 5923 5922
+ 509 11969
+ 5928 5927
+ 575 11971
= 11972 726
= 11971 1
+ 511 301
+ 508 11975
+ 514 11976
+ 577 352
+ 574 11978
+ 580 11979
= 11980 1
+ 514 11975
+ 508 11982
+ 580 11978
+ 574 11984
= 11985 719
+ 580 740
= 11987 10500
spec 2607 511 2608
spec 11988 301 11989
refl 11983
law 11991
subst 11986 11982 5093 11990 11992
+ 580 719
+ 574 756
= 11994 11995
spec 2607 508 2608
spec 11996 11975 11997
subst 11981 11983 11962 11993 11998
+ 300 5922
+ 514 12000
+ 351 5927
+ 580 12002
= 12003 756
= 12002 1
+ 300 5921
+ 508 12006
+ 351 5926
+ 574 12008
= 12009 719
= 12008 1
+ 300 297
+ 511 12012
+ 351 350
+ 577 12014
= 12015 740
+ 1 351
= 1068 12017
spec 15 300 324
spec 12018 297 12019
refl 12013
law 12021
subst 12016 12012 301 12020 12022
spec 6771 297 6772
subst 12011 12013 11975 12023 12024
refl 12007
law 12026
subst 12010 12006 11975 12025 12027
spec 6794 5921 6795
subst 12005 12007 11976 12028 12029
refl 12001
law 12031
subst 12004 12000 11976 12030 12032
+ 5928 1
= 12034 6751
spec 3340 300 3341
spec 12035 5922 12036
subst 11974 12001 11977 12033 12037
subst 11974 11977 11962 11999 12038
refl 11970
law 12040
subst 11973 11969 11962 12039 12041
+ 5929 1
+ 575 12034
= 12043 12044
spec 3370 5923 3371
spec 12045 5922 12046
subst 11961 11970 11963 12042 12047
subst 11961 11963 5095 11968 12048
+ 5924 370
+ 5929 477
= 12051 12043
refl 12050
law 12053
subst 12052 370 5922 6241 12054
+ 1 477
= 9958 12056
refl 9920
law 12058
subst 12057 375 5924 6109 12059
subst 11958 12050 11959 12055 12060
subst 11958 11959 5095 12049 12061
refl 9922
law 12063
subst 11957 9920 5095 12062 12064
subst 11865 11866 5100 11955 12065
subst 11865 5100 1945 5523 12066
refl 9926
law 12068
subst 11864 9922 1945 12067 12069
subst 11597 11722 11598 11862 12070
subst 11597 11598 11154 11721 12071
refl 11594
law 12073
subst 11596 9926 11154 12072 12074
+ 1 9964
= 9965 12076
refl 9928
law 12078
subst 12077 339 1953 5076 12079
subst 9966 11594 11155 12075 12080
subst 9966 11155 538 11593 12081
subst 9966 538 9967 11147 12082
subst 9966 9967 9929 9983 12083
mp 9930 9957 12084
intro 12085
+ 52 9974
+ 9972 12087
+ 9961 3473
+ 9960 12089
= 12088 12090
= 1 408
subst 12092 303 310 324 9599
+ 3697 445
+ 9970 12094
+ 9961 9974
+ 12095 12096
+ 481 3666
+ 9958 12098
+ 12099 12096
= 12097 12100
+ 3815 435
+ 481 445
+ 12102 12103
+ 12104 12096
+ 478 4104
+ 12106 12103
+ 12107 12096
= 12105 12108
+ 375 393
+ 386 396
+ 12110 12111
+ 9923 9917
+ 12112 12113
refl 12114
law 12115
subst 12109 374 369 9637 12116
subst 12101 385 380 9627 12117
subst 12091 310 303 12093 12118
mp 9927 12086 12119
mp 343 9912 12120
intro 12121
mp 9911 324 12122
intro 12123
gen 12124
mp 313 324 12125
intro 12126
dne 12127
mp 346 9906 12128
intro 12129
mp 322 9871 12130
intro 12131
intro 12132
intro 12133
intro 12134
intro 12135
gen 12136
gen 12137
gen 12138
gen 12139
gen 12140
gen 12141
gen 12142
gen 12143
gen 12144
gen 12145
gen 12146
gen 12147
intro 12148
= 17 1
imp 12150 86
= 243 5
imp 12152 86
all 12153
imp 12154 86
imp 12151 12155
imp 118 12156
spec 195 5 324
spec 12157 1 12158
mp 105 12159 324
* 109 295
+ 12161 248
s 12162
+ 12163 1
= 12164 5
imp 12165 86
all 12166
imp 12167 86
= 249 1
imp 12169 86
imp 12168 12170
spec 174 231 324
spec 12171 234 12172
mp 275 12173 324
* 1 124
+ 12175 229
+ 251 232
= 12176 12177
= 1 17
refl 5
law 12180
subst 12179 5 1 324 12181
+ 232 230
refl 12183
law 12184
subst 12178 1 5 12182 12185
mp 235 12174 12186
intro 12187
mp 172 12160 12188
intro 12189
s 124
+ 12191 1
= 12192 295
imp 12193 86
all 12194
imp 12195 86
+ 12161 251
+ 12197 1
* 109 124
+ 5617 12199
= 12198 12200
imp 12201 86
all 12202
imp 12203 86
imp 12204 118
imp 12196 12205
s 295
+ 12207 1
= 12208 298
imp 12209 86
all 12210
imp 12211 86
+ 5730 1
= 12213 5849
imp 12214 86
all 12215
imp 12216 86
imp 12217 105
imp 12212 12218
all 12219
= 243 291
imp 12221 86
all 12222
imp 12223 86
+ 5774 229
+ 12225 1
+ 9675 252
= 12226 12227
imp 12228 86
all 12229
imp 12230 86
imp 12231 105
imp 12224 12232
all 12233
all 12234
spec 268 109 324
spec 12235 17 12236
spec 12220 5 12237
spec 12206 1 12238
mp 247 12239 324
= 250 270
imp 12241 86
all 12242
imp 12243 86
+ 12162 1
= 12245 12163
imp 12246 86
all 12247
imp 12248 86
= 12245 5
imp 12250 86
all 12251
imp 12252 86
imp 12168 12253
imp 12249 12254
* 124 298
+ 12256 12161
+ 12257 1
= 12258 17
imp 12259 86
all 12260
imp 12261 86
= 12258 5
imp 12263 86
all 12264
imp 12265 86
imp 105 12266
imp 12262 12267
all 12268
s 231
spec 122 231 324
spec 12269 12270 12271
spec 12255 234 12272
spec 99 231 324
mp 12244 12273 12274
mp 275 12275 324
mp 257 12240 12276
mp 105 12190 12277
intro 12278
intro 12279
gen 12280
gen 12281
gen 12282
gen 12283
mp 287 12149 12284
intro 12285
imp 235 86
imp 12170 12168
imp 12253 12288
spec 195 231 324
spec 12289 234 12290
mp 257 12291 324
imp 12155 12151
spec 174 5 324
spec 12293 1 12294
mp 171 12295 324
= 124 109
imp 12297 86
+ 248 232
+ 12175 252
= 12299 12300
imp 12301 12150
imp 12298 12302
= 295 124
imp 12304 86
+ 5617 12175
* 1 295
+ 12307 251
= 12306 12308
imp 12309 101
imp 12305 12310
all 12311
= 298 17
imp 12313 86
+ 5769 230
+ 4104 233
= 12315 12316
imp 12317 101
imp 12314 12318
all 12319
all 12320
spec 240 109 324
spec 12321 17 12322
spec 12312 5 12323
spec 12303 1 12324
mp 228 12325 324
mp 235 12326 324
mp 101 12296 12327
intro 12328
mp 12287 12292 12329
intro 12330
imp 118 12204
imp 12196 12332
imp 105 12217
imp 12212 12334
all 12335
imp 105 12231
imp 12224 12337
all 12338
all 12339
spec 262 109 324
spec 12340 17 12341
spec 12336 5 12342
spec 12333 1 12343
mp 247 12344 324
= 25 153
imp 12346 86
all 12347
imp 12348 86
= 110 242
imp 12350 86
all 12351
imp 12352 86
imp 12155 118
imp 12353 12354
= 125 17
imp 12356 86
all 12357
imp 12358 86
= 125 5
imp 12360 86
all 12361
imp 12362 86
imp 105 12363
imp 12359 12364
all 12365
spec 122 5 324
spec 12366 6 12367
spec 12355 1 12368
spec 99 5 324
mp 12349 12369 12370
mp 171 12371 324
mp 105 12345 12372
mp 257 12331 12373
intro 12374
= 17 109
= 12192 5
imp 12377 86
all 12378
imp 12379 86
= 109 1
imp 12381 86
imp 12380 12382
spec 174 17 324
spec 12383 109 12384
mp 247 12385 324
= 1 124
refl 109
law 12388
subst 12387 109 17 324 12389
mp 12376 12386 12390
intro 12391
mp 228 12375 12392
intro 12393
intro 12394
gen 12395
gen 12396
gen 12397
gen 12398
mp 281 12286 12399
intro 12400
+ 109 178
= 12402 124
+ 252 229
+ 205 12404
= 12405 249
+ 206 12404
= 12407 253
+ 12199 248
+ 216 12409
+ 12410 1
+ 218 12409
= 12411 12412
imp 12413 86
all 12414
imp 12415 86
* 124 6
+ 12417 1
= 12418 216
imp 12419 86
all 12420
imp 12421 86
imp 12422 129
* 295 6
+ 12424 1
= 12425 218
imp 12426 86
all 12427
imp 12428 86
= 3914 17
imp 12430 86
all 12431
imp 12432 86
imp 12429 12433
all 12434
spec 225 17 324
spec 12435 5 12436
spec 12423 1 12437
mp 222 12438 324
intro 12439
* 124 153
+ 12441 5
+ 12442 1
* 109 153
+ 12444 5
= 12443 12445
imp 12446 86
all 12447
imp 12448 86
+ 12441 1
= 12450 12444
imp 12451 86
all 12452
imp 12453 86
imp 12449 12454
* 295 242
+ 12456 5
+ 12457 1
= 12458 18
imp 12459 86
all 12460
imp 12461 86
+ 12456 1
= 12463 17
imp 12464 86
all 12465
imp 12466 86
imp 12462 12467
all 12468
spec 151 205 324
spec 12469 206 12470
spec 12455 12404 12471
mp 12416 12472 324
mp 222 12440 12473
intro 12474
* 124 295
+ 12476 12161
+ 12444 12477
= 8 12478
imp 12479 86
all 12480
imp 12481 86
= 1 12410
refl 12405
law 12484
subst 12483 12405 249 324 12485
= 1 12412
refl 12407
law 12488
subst 12487 12407 253 324 12489
subst 12266 253 12407 12490 324
subst 12482 249 12405 12486 12491
mp 12416 12475 12492
intro 12493
+ 67 12199
= 12412 12495
+ 124 6
= 1 12497
refl 12402
law 12499
subst 12498 12402 124 324 12500
subst 9752 124 12402 12501 9760
= 12412 1
+ 229 252
+ 5 12504
+ 61 12505
* 5 12402
+ 12507 252
* 17 12497
+ 12509 12199
= 1 12510
= 12510 1
+ 5 229
+ 61 12513
+ 12514 252
+ 17 248
+ 233 12516
+ 12517 12199
= 12518 1
+ 12513 252
+ 61 12520
+ 12516 12199
+ 233 12522
+ 233 1
= 12523 12524
+ 12516 1
+ 248 1
+ 17 12527
= 12526 12528
+ 109 8
= 144 12530
all 12531
spec 23 5 324
spec 12532 229 12533
spec 12529 252 12534
refl 12521
law 12536
subst 12525 12520 12505 12535 12537
+ 12517 1
+ 233 12526
= 12539 12540
+ 252 5
+ 12542 1
+ 252 8
= 12543 12544
all 12545
spec 23 61 324
spec 12546 12513 12547
spec 12541 252 12548
subst 12519 12521 12506 12538 12549
+ 1 12199
= 12510 12551
= 12509 1
+ 1 109
+ 51 12554
* 5 12555
+ 51 3900
* 17 12557
= 12558 1
+ 61 229
+ 5 12560
+ 17 12524
+ 233 25
= 12562 12563
+ 5 110
= 12530 12565
all 12566
spec 34 5 324
spec 12567 61 12568
spec 12564 229 12569
* 5 12554
+ 4213 12571
* 17 51
* 17 3900
+ 12573 12574
= 12575 1
+ 5 12571
+ 17 12574
= 12578 25
= 12574 1
+ 56 229
+ 66 248
+ 1 248
= 12582 12583
= 67 230
spec 63 5 324
spec 12585 1 12586
refl 12581
law 12588
subst 12584 56 61 12587 12589
* 109 8
+ 132 3739
= 12591 12592
all 12593
spec 71 5 324
spec 12594 1 12595
spec 69 109 12596
subst 12580 12581 12560 12590 12597
refl 12577
law 12599
subst 12579 12571 12560 12598 12600
+ 1 12574
= 12575 12602
spec 53 5 324
refl 12572
law 12605
subst 12603 4213 5 12604 12606
subst 12576 12577 12561 12601 12607
+ 51 1
* 17 12609
+ 12573 67
= 12610 12611
spec 12594 51 12595
spec 12612 12554 12613
subst 12559 12572 12561 12608 12614
subst 12559 12561 12514 12570 12615
= 12509 67
= 12497 1
+ 109 12609
+ 51 5
+ 124 12620
= 12621 1
+ 51 110
+ 51 315
= 12624 12609
spec 3887 1 3888
refl 12623
law 12627
subst 12625 110 12554 12626 12628
+ 124 12609
+ 51 125
= 12630 12631
+ 295 8
+ 5 3914
= 12633 12634
all 12635
spec 34 109 324
spec 12636 51 12637
spec 12632 1 12638
subst 12622 12623 12555 12629 12639
= 12497 125
= 6 1
+ 1 51
spec 15 1 324
spec 14 51 12644
+ 5 51
= 1 12646
= 12646 1
+ 1 0
s 12649
+ 5 0
s 12651
= 12652 178
add0 1
law 12654
refl 12650
law 12656
subst 12653 12649 1 12655 12657
addS 1 0
law 12659
subst 12648 12650 178 12658 12660
refl 12643
law 12662
subst 12647 12643 178 12661 12663
subst 12642 12643 12609 12645 12664
subst 12641 178 12609 12665 12500
subst 12618 12619 12555 12640 12666
refl 12507
law 12668
subst 12617 12402 12555 12667 12669
subst 12553 12556 12514 12616 12670
refl 12508
law 12672
subst 12552 12507 12514 12671 12673
subst 12512 12515 12506 12550 12674
subst 12511 12508 12506 12675 12673
+ 61 5
+ 12677 12504
+ 233 17
+ 12679 1
= 12680 12563
spec 12546 5 12547
spec 12681 12504 12682
+ 12677 12404
+ 12679 12409
= 12685 12680
+ 12199 1
= 12687 12551
spec 15 252 324
spec 12688 229 12689
refl 12684
law 12691
subst 12686 12404 12504 12690 12692
+ 1 12409
= 12412 12694
= 218 1
* 5 12609
* 17 12620
= 12698 1
+ 5 61
= 25 42
spec 15 5 324
spec 12701 61 12702
+ 4213 56
+ 12573 66
= 12705 1
+ 5 56
+ 17 66
= 12708 25
refl 12707
law 12710
subst 12709 56 61 12587 12711
+ 1 66
= 12705 12713
refl 12704
law 12715
subst 12714 4213 5 12604 12716
subst 12706 12707 12700 12712 12717
spec 12612 1 12613
subst 12699 12704 12700 12718 12719
subst 12699 12700 12677 12703 12720
= 218 67
refl 206
law 12723
subst 12722 178 12609 12665 12724
subst 12696 12697 12677 12721 12725
subst 12695 206 12677 12726 12489
subst 12503 12684 12678 12693 12727
subst 12503 12678 12506 12683 12728
subst 12503 12506 12508 12676 12729
subst 12496 12402 124 12502 12730
mp 12408 12494 12731
intro 12732
+ 3739 248
= 12410 12734
= 12410 1
+ 17 252
+ 229 12737
+ 230 12738
* 17 12402
+ 12740 229
* 109 12497
+ 12742 248
= 1 12743
= 12743 1
+ 230 12737
+ 12746 229
+ 109 12199
+ 229 12748
+ 12749 248
= 12750 1
+ 12737 229
+ 230 12752
+ 12748 248
+ 229 12754
+ 229 1
= 12755 12756
= 12754 1
+ 17 12504
+ 109 12527
+ 248 110
= 12760 12761
+ 124 8
+ 5 125
= 12763 12764
all 12765
spec 34 17 324
spec 12766 229 12767
spec 12762 252 12768
+ 17 12404
+ 109 12409
= 12771 110
refl 12770
law 12773
subst 12772 12404 12504 12690 12774
+ 12748 1
+ 109 12687
= 12776 12777
= 316 12763
all 12779
spec 23 17 324
spec 12780 252 12781
spec 12778 229 12782
subst 12758 12770 12759 12775 12783
subst 12758 12759 12738 12769 12784
refl 12753
law 12786
subst 12757 12752 12738 12785 12787
+ 12749 1
+ 229 12776
= 12789 12790
+ 248 5
+ 12792 1
+ 248 8
= 12793 12794
all 12795
spec 23 230 324
spec 12796 12737 12797
spec 12791 229 12798
subst 12751 12753 12739 12788 12799
= 12743 12583
= 12742 1
* 17 12555
* 109 12557
= 12804 1
+ 230 252
+ 17 12806
+ 109 12756
+ 229 110
= 12808 12809
spec 12766 230 12767
spec 12810 252 12811
* 17 12554
+ 12573 12813
* 109 51
* 109 3900
+ 12815 12816
= 12817 1
+ 17 12813
+ 109 12816
= 12820 110
= 12816 1
+ 67 252
+ 132 12199
= 12824 12551
= 3739 232
spec 63 17 324
spec 12826 1 12827
refl 12823
law 12829
subst 12825 67 230 12828 12830
* 124 8
+ 3747 3694
= 12832 12833
all 12834
spec 71 17 324
spec 12835 1 12836
spec 12593 109 12837
subst 12822 12823 12806 12831 12838
refl 12819
law 12840
subst 12821 12813 12806 12839 12841
+ 1 12816
= 12817 12843
spec 53 17 324
refl 12814
law 12846
subst 12844 12573 17 12845 12847
subst 12818 12819 12807 12842 12848
* 109 12609
+ 12815 3739
= 12850 12851
spec 12835 51 12836
spec 12852 12554 12853
subst 12805 12814 12807 12849 12854
subst 12805 12807 12746 12812 12855
= 12742 3739
refl 12740
law 12858
subst 12857 12402 12555 12667 12859
subst 12802 12803 12746 12856 12860
refl 12741
law 12862
subst 12801 12740 12746 12861 12863
subst 12745 12747 12739 12800 12864
subst 12744 12741 12739 12865 12863
+ 230 17
+ 12867 12504
+ 229 109
+ 248 12199
+ 12869 12870
= 12871 1
+ 230 12759
+ 109 12870
+ 229 12874
= 12875 12756
refl 12873
law 12877
subst 12876 12759 12738 12769 12878
+ 12869 1
= 12880 12809
spec 12796 17 12797
spec 12881 12504 12882
subst 12872 12873 12739 12879 12883
+ 12867 12404
+ 12869 12409
= 12886 12880
refl 12885
law 12888
subst 12887 12404 12504 12690 12889
= 12410 12694
= 216 1
* 109 12620
= 12893 1
+ 17 230
= 110 12554
spec 15 17 324
spec 12896 230 12897
+ 12815 132
= 12899 1
+ 17 67
+ 109 132
= 12902 110
refl 12901
law 12904
subst 12903 67 230 12828 12905
+ 1 132
= 12899 12907
refl 12611
law 12909
subst 12908 12573 17 12845 12910
subst 12900 12901 12895 12906 12911
spec 12852 1 12853
subst 12894 12611 12895 12912 12913
subst 12894 12895 12867 12898 12914
= 216 3739
refl 205
law 12917
subst 12916 178 12609 12665 12918
subst 12892 12610 12867 12915 12919
subst 12891 205 12867 12920 12485
subst 12736 12885 12868 12890 12921
subst 12736 12868 12739 12884 12922
subst 12736 12739 12741 12866 12923
subst 12735 12402 124 12502 12924
mp 12406 12733 12925
intro 12926
+ 12191 5
= 1 12928
= 12928 1
+ 51 109
+ 12931 1
+ 51 124
+ 12933 5
= 12934 1
+ 12933 1
= 12936 12631
+ 12620 1
+ 51 8
= 12938 12939
all 12940
spec 23 51 324
spec 12941 109 12942
spec 12937 1 12943
subst 12935 12623 12555 12629 12944
= 12928 13
= 12191 1
+ 109 51
spec 3887 51 3888
+ 124 51
= 1 12950
= 12950 1
+ 109 0
s 12953
s 9751
= 12955 178
add0 109
law 12957
refl 12954
law 12959
subst 12956 12953 109 12958 12960
addS 109 0
law 12962
subst 12952 12954 242 12961 12963
refl 12948
law 12965
subst 12951 12948 242 12964 12966
subst 12947 12948 12931 12949 12967
refl 243
law 12969
subst 12946 242 12931 12968 12970
subst 12930 12932 12555 12945 12971
subst 12929 243 12555 12972 12970
subst 12618 12555 243 12973 12667
subst 12618 243 124 324 12974
mp 12403 12927 12975
mp 114 324 12976
intro 12977
gen 12978
mp 246 324 12979
intro 12980
dne 12981
intro 12982
intro 12983
gen 12984
gen 12985
gen 12986
gen 12987
mp 269 12401 12988
intro 12989
+ 5770 12199
= 12245 12991
imp 12992 86
all 12993
imp 12994 86
+ 5775 12476
= 12258 12996
imp 12997 86
all 12998
imp 12999 86
* 1 6
+ 12162 13001
= 13002 12991
spec 12998 13001 324
+ 3694 12161
* 5 153
+ 13005 13006
+ 3739 12476
= 13007 13008
+ 295 153
= 1 13010
refl 12497
law 13012
subst 13011 12497 295 324 13013
subst 9733 295 12497 13014 9742
* 124 13010
+ 13016 12307
+ 13017 13006
* 1 13010
+ 13019 12476
= 13018 13020
= 1 109
= 1 315
refl 110
law 13024
subst 13023 110 17 324 13025
refl 17
law 13027
subst 13022 17 110 13026 13028
* 315 295
+ 13016 13030
+ 13031 13006
= 13032 1
+ 12199 12199
+ 109 13034
+ 229 13035
+ 12175 13036
+ 61 13037
+ 1 13038
* 110 12497
+ 13040 12199
* 315 13010
+ 13042 12476
= 1 13043
= 13043 1
+ 12175 12749
+ 61 13046
+ 1 13047
+ 13048 12199
+ 124 12476
+ 248 13050
+ 5617 13051
+ 233 13052
+ 5 13053
+ 13054 12476
= 13055 1
+ 13047 12199
+ 1 13057
+ 13053 12476
+ 5 13059
= 13060 8
= 13059 1
+ 13046 12199
+ 61 13063
+ 13052 12476
+ 233 13065
= 13066 12524
= 13065 1
+ 12749 12199
+ 12175 13069
+ 13051 12476
+ 5617 13071
+ 5617 1
= 13072 13073
= 13071 1
+ 12748 12199
+ 229 13076
+ 13050 12476
+ 248 13078
= 13079 12527
+ 13050 1
+ 12476 1
+ 124 13082
= 13081 13083
+ 295 5
+ 13085 1
= 13086 12633
all 13087
spec 23 109 324
spec 13088 12199 13089
spec 13084 12199 13090
refl 13077
law 13092
subst 13080 13076 13035 13091 13093
+ 13051 1
+ 248 13081
= 13095 13096
+ 12161 5
+ 13098 1
+ 12161 8
= 13099 13100
all 13101
spec 23 229 324
spec 13102 12748 13103
spec 13097 12199 13104
subst 13075 13077 13036 13094 13105
refl 13070
law 13107
subst 13074 13069 13036 13106 13108
+ 13052 1
+ 5617 13095
= 13110 13111
+ 5618 5
+ 13113 1
+ 5618 8
= 13114 13115
all 13116
spec 23 12175 324
spec 13117 12749 13118
spec 13112 12199 13119
subst 13068 13070 13037 13109 13120
refl 13064
law 13122
subst 13067 13063 13037 13121 13123
+ 13053 1
+ 233 13110
= 13125 13126
spec 12546 13046 12547
spec 13127 12199 13128
subst 13062 13064 13038 13124 13129
refl 13058
law 13131
subst 13061 13057 13038 13130 13132
+ 13054 1
+ 5 13125
= 13134 13135
spec 22 13047 7393
spec 13136 12199 13137
subst 13056 13058 13039 13133 13138
+ 1 12476
= 13043 13140
= 13042 1
* 12554 12557
+ 51 3902
* 3900 13144
= 13145 1
+ 61 12175
+ 1 13147
+ 13148 12749
+ 233 5617
+ 5 13150
+ 13151 13051
= 13152 1
+ 13147 12749
+ 1 13154
+ 13150 13051
+ 5 13156
= 13157 8
+ 13150 1
+ 233 13073
= 13159 13160
spec 12546 12175 12547
spec 13161 12749 13162
refl 13155
law 13164
subst 13158 13154 13047 13163 13165
+ 13151 1
+ 5 13159
= 13167 13168
spec 22 13147 7393
spec 13169 12749 13170
subst 13153 13155 13048 13166 13171
* 1 12557
+ 13173 12804
* 5 13144
* 124 13144
+ 13175 13176
= 13177 1
+ 13148 12804
+ 13151 13176
= 13180 13167
= 13176 1
+ 229 12199
+ 109 13183
+ 124 12527
+ 248 125
= 13185 13186
spec 12636 229 12637
spec 13187 12199 13188
* 124 51
* 124 3902
+ 13190 13191
= 13192 1
+ 124 13191
= 13194 125
= 13191 1
+ 130 12476
= 13197 13140
= 3694 12175
spec 63 109 324
spec 13199 5 13200
refl 12824
law 13202
subst 13198 132 229 13201 13203
* 124 25
+ 130 3694
= 13205 13206
* 295 8
+ 383 3663
= 13208 13209
all 13210
spec 71 109 324
spec 13211 5 13212
spec 13207 124 13213
subst 13196 12824 13183 13204 13214
refl 12820
law 13216
subst 13195 12816 13183 13215 13217
+ 1 13191
= 13192 13219
spec 53 109 324
refl 12817
law 13222
subst 13220 12815 109 13221 13223
subst 13193 12820 13184 13218 13224
* 124 12609
+ 13190 3694
= 13226 13227
spec 13211 51 13212
spec 13228 3900 13229
subst 13182 12817 13184 13225 13230
subst 13182 13184 12749 13189 13231
refl 13179
law 13233
subst 13181 12804 12749 13232 13234
+ 1 13176
= 13177 13236
= 13175 1
* 1 3900
+ 52 13239
* 5 3902
+ 4213 13241
= 13242 1
+ 1 13239
+ 5 13241
= 13245 8
* 5 25
+ 233 56
= 13247 13248
spec 71 1 324
spec 70 5 13250
spec 13249 124 13251
refl 13244
law 13253
subst 13246 13239 13147 13252 13254
+ 1 13241
= 13242 13256
refl 13240
law 13258
subst 13257 52 1 4475 13259
subst 13243 13244 13148 13255 13260
= 12697 12704
spec 70 51 13250
spec 13262 3900 13263
subst 13238 13240 13148 13261 13264
refl 13174
law 13266
subst 13237 13173 13148 13265 13267
subst 13178 13179 13149 13235 13268
* 3900 1
+ 56 3694
= 13270 13271
spec 76 109 4483
spec 13272 12557 13273
subst 13146 13174 13149 13269 13274
subst 13146 13149 13048 13172 13275
* 12554 12497
* 3900 13010
= 13278 13270
= 13010 1
+ 51 17
+ 295 13281
= 13282 1
+ 51 455
= 13284 12609
refl 12624
law 13286
subst 13285 315 3900 3918 13287
+ 295 12609
+ 51 3914
= 13289 13290
+ 298 8
+ 298 1
+ 5 13293
= 13292 13294
all 13295
spec 34 124 324
spec 13296 51 13297
spec 13291 5 13298
subst 13283 12624 12557 13288 13299
= 13010 3914
= 153 1
spec 12701 51 12702
+ 17 51
= 1 13304
= 13304 1
+ 17 0
s 13307
= 13308 178
add0 5
law 13310
refl 12652
law 13312
subst 13309 12651 5 13311 13313
addS 5 0
law 13315
subst 13306 12652 6 13314 13316
refl 12646
law 13318
subst 13305 12646 6 13317 13319
subst 13302 12646 12620 13303 13320
subst 13301 6 12620 13321 13013
subst 13280 12621 12557 13300 13322
refl 13277
law 13324
subst 13279 12497 12557 13323 13325
= 13042 13019
refl 13040
law 13328
subst 13327 110 12554 12626 13329
subst 13142 13277 13143 13326 13330
subst 13142 13143 13048 13276 13331
refl 13041
law 13333
subst 13141 13040 13048 13332 13334
subst 13045 13049 13039 13139 13335
subst 13044 13041 13039 13336 13334
+ 1 61
+ 13037 13338
+ 12476 12476
+ 124 13340
+ 248 13341
+ 5617 13342
+ 5 233
+ 13343 13344
= 13345 1
+ 61 13036
+ 1 13347
+ 12175 13348
+ 233 13342
+ 5 13350
+ 5617 13351
= 13352 1
+ 12175 13347
+ 1 13354
+ 5617 13350
+ 5 13356
= 13357 8
+ 5617 12524
= 13359 13160
+ 5 5706
= 13115 13361
all 13362
spec 34 12175 324
spec 13363 61 13364
spec 13360 13036 13365
refl 13355
law 13367
subst 13358 13354 13038 13366 13368
+ 5617 8
+ 5 13073
= 13370 13371
spec 13363 1 13364
spec 13372 13347 13373
subst 13353 13355 13039 13369 13374
+ 13036 13338
+ 12175 13376
+ 13342 13344
+ 5617 13378
= 13379 13073
= 13378 1
+ 61 13035
+ 1 13382
+ 229 13383
+ 233 13341
+ 5 13385
+ 248 13386
= 13387 1
+ 229 13382
+ 1 13389
+ 248 13385
+ 5 13391
= 13392 8
+ 248 12524
+ 233 12527
= 13394 13395
+ 12161 1
+ 5 13397
= 13100 13398
all 13399
spec 34 229 324
spec 13400 61 13401
spec 13396 13035 13402
refl 13390
law 13404
subst 13393 13389 13347 13403 13405
+ 5 12527
= 12794 13407
spec 13400 1 13401
spec 13408 13382 13409
subst 13388 13390 13348 13406 13410
+ 13035 13338
+ 229 13412
+ 13341 13344
+ 248 13414
= 13415 12527
= 13414 1
+ 61 13034
+ 1 13418
+ 109 13419
+ 233 13340
+ 5 13421
+ 124 13422
= 13423 1
+ 109 13418
+ 1 13425
+ 124 13421
+ 5 13427
= 13428 8
+ 124 12524
+ 233 125
= 13430 13431
spec 12636 61 12637
spec 13432 13034 13433
refl 13426
law 13435
subst 13429 13425 13382 13434 13436
spec 12636 1 12637
spec 12765 13418 13438
subst 13424 13426 13383 13437 13439
+ 13034 13338
+ 109 13441
+ 13340 13344
+ 124 13443
= 13444 125
= 13443 1
+ 61 12199
+ 1 13447
+ 12199 13448
+ 233 12476
+ 5 13450
+ 12476 13451
= 13452 1
+ 12199 13447
+ 1 13454
+ 12476 13450
+ 5 13456
= 13457 8
+ 12476 12524
+ 233 13082
= 13459 13460
* 295 298
+ 13462 8
+ 13462 1
+ 5 13464
= 13463 13465
all 13466
spec 34 12199 324
spec 13467 61 13468
spec 13461 12199 13469
refl 13455
law 13471
subst 13458 13454 13418 13470 13472
+ 12476 8
+ 5 13082
= 13474 13475
spec 13467 1 13468
spec 13476 13447 13477
subst 13453 13455 13419 13473 13478
+ 12199 13338
+ 12199 13480
+ 12476 13344
+ 12476 13482
= 13483 13082
= 13482 1
+ 12199 61
+ 1 13486
+ 12476 233
+ 5 13488
= 13489 8
= 13082 13140
spec 15 12199 324
spec 13491 61 13492
refl 13487
law 13494
subst 13490 13486 13447 13493 13495
spec 13476 61 13477
subst 13485 13487 13448 13496 13497
refl 13481
law 13499
subst 13484 13480 13448 13498 13500
+ 13340 1
+ 12476 13082
= 13502 13503
+ 13462 5
+ 13505 1
= 13506 13463
all 13507
spec 23 12199 324
spec 13508 12199 13509
spec 13504 13338 13510
subst 13446 13481 13449 13501 13511
subst 13446 13449 13419 13479 13512
refl 13442
law 13514
subst 13445 13441 13419 13513 13515
+ 13341 1
+ 124 13502
= 13517 13518
spec 13088 13034 13089
spec 13519 13338 13520
subst 13417 13442 13420 13516 13521
subst 13417 13420 13383 13440 13522
refl 13413
law 13524
subst 13416 13412 13383 13523 13525
+ 13342 1
+ 248 13517
= 13527 13528
spec 13102 13035 13103
spec 13529 13338 13530
subst 13381 13413 13384 13526 13531
subst 13381 13384 13348 13411 13532
refl 13377
law 13534
subst 13380 13376 13348 13533 13535
+ 13343 1
+ 5617 13527
= 13537 13538
spec 13117 13036 13118
spec 13539 13338 13540
subst 13346 13377 13349 13536 13541
subst 13346 13349 13039 13375 13542
+ 13037 13001
+ 13343 13006
= 13545 13537
= 13006 1
* 1 12620
* 5 13281
= 13549 1
+ 52 61
+ 4213 233
+ 1 233
= 13552 13553
refl 13551
law 13555
subst 13554 52 1 4475 13556
spec 13262 5 13263
subst 13550 13551 13338 13557 13558
= 13006 56
refl 13001
law 13561
subst 13560 6 12620 13321 13562
subst 13547 13548 13338 13559 13563
refl 13544
law 13565
subst 13546 13001 13338 13564 13566
+ 1 13006
= 13032 13568
* 110 124
+ 12742 13570
= 13031 1
+ 12175 12199
+ 12749 13573
+ 5617 12476
+ 13051 13575
= 13576 1
+ 12175 13035
+ 229 13578
+ 248 13073
+ 5617 12527
= 13580 13581
spec 13400 12175 13401
spec 13582 13035 13583
+ 12748 13573
+ 229 13585
+ 13050 13575
+ 248 13587
= 13588 12527
= 13587 1
+ 12175 13034
+ 109 13591
+ 124 13073
+ 5617 125
= 13593 13594
spec 12636 12175 12637
spec 13595 13034 13596
+ 12199 13573
+ 109 13598
+ 12476 13575
+ 124 13600
= 13601 125
+ 12476 13073
+ 5617 13082
= 13603 13604
spec 13467 12175 13468
spec 13605 12199 13606
refl 13599
law 13608
subst 13602 13598 13591 13607 13609
spec 13084 13573 13090
subst 13590 13599 13592 13610 13611
subst 13590 13592 13578 13597 13612
refl 13586
law 13614
subst 13589 13585 13578 13613 13615
spec 13097 13573 13104
subst 13577 13586 13579 13616 13617
subst 13577 13579 13037 13584 13618
+ 12749 13570
+ 13051 13030
= 13621 13095
= 13030 1
* 12554 124
spec 13272 124 13273
= 13030 12307
refl 13570
law 13627
subst 13626 110 12554 12626 13628
subst 13623 13624 13573 13625 13629
refl 13620
law 13631
subst 13622 13570 13573 13630 13632
+ 1 13030
= 13031 13634
= 13016 1
= 13016 3694
refl 12742
law 13638
subst 13637 12497 12557 13323 13639
subst 13636 12804 12749 13232 13640
refl 13571
law 13642
subst 13635 12742 12749 13641 13643
subst 13572 13620 13574 13633 13644
subst 13572 13574 13037 13619 13645
+ 13571 13001
refl 13647
law 13648
subst 13569 13571 13037 13646 13649
subst 13033 13544 13339 13567 13650
subst 13033 13339 13039 13543 13651
subst 13033 13039 13041 13337 13652
subst 13021 110 17 13029 13653
subst 13009 12497 295 13015 13654
mp 13003 13004 13655
intro 13656
mp 13000 324 13657
intro 13658
gen 13659
mp 113 324 13660
intro 13661
dne 13662
intro 13663
mp 12403 13664 12975
mp 12995 324 13665
intro 13666
gen 13667
mp 246 324 13668
intro 13669
dne 13670
intro 13671
intro 13672
gen 13673
gen 13674
gen 13675
gen 13676
mp 263 12990 13677
intro 13678
imp 129 86
= 110 124
imp 13681 86
all 13682
imp 13683 86
imp 12376 86
+ 230 229
+ 233 232
= 13686 13687
spec 183 1 324
mp 177 13689 324
+ 124 178
= 13691 295
* 109 178
+ 13693 12870
+ 205 12870
= 13694 13695
= 13693 205
* 124 178
= 13698 13693
imp 13699 12297
* 295 178
= 13701 206
= 295 5
imp 13702 13703
all 13704
spec 214 109 324
spec 13705 17 13706
spec 13700 1 13707
= 12418 217
= 12417 216
imp 13709 13710
* 295 153
+ 13712 1
= 13713 8
= 13712 5
imp 13714 13715
all 13716
spec 40 13693 324
spec 13717 205 13718
spec 13711 12870 13719
mp 13696 13720 324
mp 13697 13708 13721
intro 13722
+ 12161 12476
+ 12417 13724
= 13725 1
* 109 13691
+ 248 13727
+ 295 6
* 124 13729
+ 12161 13730
= 13731 1
* 17 13691
+ 12199 13733
* 109 13729
+ 12476 13735
= 13736 1
+ 17 12870
+ 230 13738
+ 216 13724
= 1 13740
= 13740 1
+ 12867 12870
spec 12881 12870 12882
+ 1 13724
= 13740 13745
refl 13695
law 13747
subst 13746 205 12867 12920 13748
subst 13742 13743 13739 13744 13749
subst 13741 13695 13739 13750 13748
+ 230 12516
+ 12199 13752
+ 109 12161
+ 229 13754
+ 12476 13755
= 13756 1
+ 12199 12516
+ 230 13758
+ 12476 13754
+ 229 13760
= 13761 12756
= 13760 1
+ 17 12409
+ 109 12477
= 13765 110
spec 13491 248 13492
refl 13764
law 13768
subst 13766 12409 12870 13767 13769
+ 12476 110
+ 109 13082
= 13771 13772
spec 13467 17 13468
spec 13773 248 13774
subst 13763 13764 13738 13770 13775
refl 13759
law 13777
subst 13762 13758 13738 13776 13778
+ 12476 12756
+ 229 13082
= 13780 13781
spec 13467 230 13468
spec 13782 12516 13783
subst 13757 13759 13739 13779 13784
= 13736 13082
= 13735 1
+ 51 3886
* 17 13788
+ 5 295
+ 51 13790
* 109 13791
= 13792 1
+ 230 248
+ 17 13794
spec 12810 248 12811
* 17 3886
+ 12573 13797
* 109 13790
+ 12815 13799
= 13800 1
+ 17 13797
+ 109 13799
= 13803 110
= 13799 1
+ 67 248
+ 132 12161
+ 1 12161
= 13807 13808
refl 13806
law 13810
subst 13809 67 230 12828 13811
spec 12593 124 12837
subst 13805 13806 13794 13812 13813
refl 13802
law 13815
subst 13804 13797 13794 13814 13816
+ 1 13799
= 13800 13818
refl 13798
law 13820
subst 13819 12573 17 12845 13821
subst 13801 13802 13795 13817 13822
spec 12852 3886 12853
subst 13793 13798 13795 13823 13824
subst 13793 13795 13752 13796 13825
= 13735 3739
= 13729 1
+ 295 12620
= 13829 1
+ 51 13085
= 13831 12609
spec 3916 1 3917
refl 12631
law 13834
subst 13832 125 3886 13833 13835
spec 13291 1 13298
subst 13830 12631 13788 13836 13837
= 13729 3914
refl 13691
law 13840
subst 13839 178 12609 12665 13841
subst 13828 12630 13788 13838 13842
refl 13733
law 13844
subst 13827 13691 13788 13843 13845
subst 13787 13789 13752 13826 13846
refl 13734
law 13848
subst 13786 13733 13752 13847 13849
subst 13737 13753 13739 13785 13850
subst 13737 13739 13695 13751 13851
+ 12161 3694
+ 12476 3739
= 13853 13854
= 1 13729
subst 13856 13691 295 324 13841
subst 13855 295 13691 13857 324
subst 13732 13734 13695 13852 13858
+ 248 12748
+ 232 13860
= 1 13731
+ 232 12748
+ 248 13863
+ 251 1
+ 12161 13865
+ 251 13397
= 13866 13867
+ 12256 8
+ 12256 1
+ 5 13870
= 13869 13871
all 13872
spec 34 248 324
spec 13873 232 13874
spec 13868 12748 13875
= 13731 13397
= 13730 1
* 109 13788
* 124 13791
= 13880 1
+ 232 12199
+ 109 13882
+ 124 13865
+ 251 125
= 13884 13885
spec 12636 232 12637
spec 13886 12199 13887
* 109 3886
+ 12815 13889
* 124 13790
+ 13190 13891
= 13892 1
+ 109 13889
+ 124 13891
= 13895 125
= 13891 1
+ 3739 12199
+ 3747 12476
= 13899 13140
spec 13199 1 13200
refl 13898
law 13902
subst 13900 3739 232 13901 13903
spec 13211 1 13212
spec 12834 124 13905
subst 13897 13898 13882 13904 13906
refl 13894
law 13908
subst 13896 13889 13882 13907 13909
+ 1 13891
= 13892 13911
refl 13890
law 13913
subst 13912 12815 109 13221 13914
subst 13893 13894 13883 13910 13915
spec 13228 3886 13229
subst 13881 13890 13883 13916 13917
subst 13881 13883 13863 13888 13918
= 13730 3694
refl 13727
law 13921
subst 13920 13691 13788 13843 13922
subst 13878 13879 13863 13919 13923
refl 13728
law 13925
subst 13877 13727 13863 13924 13926
subst 13732 13864 13861 13876 13927
subst 13862 13728 13861 13928 13926
+ 232 109
+ 13930 12870
+ 251 124
+ 13932 13724
= 13933 1
+ 232 12874
+ 124 13724
+ 251 13936
= 13937 13865
+ 124 13397
+ 12161 125
= 13939 13940
spec 12636 248 12637
spec 13941 12199 13942
refl 13935
law 13944
subst 13938 12874 13860 13943 13945
+ 13932 1
= 13947 13885
+ 5770 5
+ 13949 1
+ 5770 8
= 13950 13951
all 13952
spec 23 232 324
spec 13953 109 13954
spec 13948 12870 13955
subst 13934 13935 13861 13946 13956
= 13725 13745
= 12417 1
* 124 12620
= 13960 1
+ 109 232
spec 3887 232 3888
+ 13190 3747
= 13964 1
+ 109 3739
+ 124 3747
= 13967 125
refl 13966
law 13969
subst 13968 3739 232 13901 13970
+ 1 3747
= 13964 13972
refl 12851
law 13974
subst 13973 12815 109 13221 13975
subst 13965 13966 13962 13971 13976
spec 13228 1 13229
subst 13961 12851 13962 13977 13978
subst 13961 13962 13930 13963 13979
= 12417 3694
refl 13693
law 13982
subst 13981 178 12609 12665 13983
subst 13959 12850 13930 13980 13984
refl 13694
law 13986
subst 13958 13693 13930 13985 13987
subst 13726 13931 13861 13957 13988
subst 13726 13861 13728 13929 13989
subst 13726 13728 13695 13859 13990
mp 13696 13723 13991
intro 13992
= 3914 298
= 1 6
subst 12179 5 178 324 12181
refl 178
law 13997
subst 13995 178 5 13996 13998
subst 13994 5 178 13999 324
mp 13692 13993 14000
mp 227 324 14001
intro 14002
gen 14003
mp 181 13690 14004
intro 14005
dne 14006
intro 14007
= 109 124
= 124 1
= 124 125
= 1 5
refl 1
law 14013
subst 14012 1 0 324 14014
= 1 9751
refl 12953
law 14017
subst 14016 12953 109 12958 14018
subst 14011 0 1 14015 14019
subst 14010 110 124 324 14020
mp 14009 324 14021
intro 14022
mp 177 14008 14023
mp 37 324 14024
intro 14025
gen 14026
mp 13683 324 14027
intro 14028
dne 14029
intro 14030
+ 229 248
= 14032 1
+ 252 251
= 1 14034
+ 252 1
+ 1 252
= 14036 14037
spec 15 233 324
spec 14038 232 14039
refl 13687
law 14041
subst 14035 13687 234 14040 14042
subst 12169 234 13687 14043 324
= 1 249
= 12527 12583
spec 15 229 324
spec 14046 230 14047
refl 231
law 14049
subst 14045 231 13686 14048 14050
subst 14033 231 13687 14044 14051
mp 13688 14031 14052
intro 14053
subst 13022 17 109 324 13028
mp 227 324 14055
intro 14056
mp 13685 14054 14057
intro 14058
= 3914 5
imp 14060 86
all 14061
imp 14062 86
imp 14063 86
= 8 295
imp 14065 86
all 14066
imp 14067 86
imp 14064 14068
spec 191 109 324
spec 14069 17 14070
mp 13680 14071 324
mp 13684 14059 14072
mp 101 324 14073
intro 14074
+ 295 178
= 14076 124
+ 12161 5770
+ 205 14078
+ 13693 14078
= 14079 14080
= 205 13693
= 13693 13698
imp 14083 14009
= 13698 206
= 124 5
imp 14085 14086
all 14087
spec 214 17 324
spec 14088 109 14089
spec 14084 1 14090
= 217 12418
= 216 12417
imp 14092 14093
= 12450 8
= 12441 5
imp 14095 14096
all 14097
spec 40 205 324
spec 14098 13693 14099
spec 14094 14078 14100
mp 14081 14101 324
mp 14082 14091 14102
subst 13022 17 109 14103 13028
intro 14104
+ 12256 5775
+ 216 14106
= 14107 1
* 17 14076
+ 12161 14109
+ 298 6
* 109 14111
+ 12256 14112
= 14113 1
* 109 14076
+ 5770 14115
* 124 14111
+ 5775 14117
= 14118 1
+ 5770 13754
+ 232 14120
+ 12417 14106
= 1 14122
= 14122 1
+ 5770 12161
+ 13930 14125
+ 5775 12256
+ 13932 14127
= 14128 1
+ 109 14125
+ 232 14130
+ 124 14127
+ 251 14132
= 14133 13865
+ 124 5882
+ 5775 125
= 14135 14136
spec 12636 5770 12637
spec 14137 12161 14138
refl 14131
law 14140
subst 14134 14130 14120 14139 14141
spec 13948 14125 13955
subst 14129 14131 14121 14142 14143
+ 13930 14078
+ 13932 14106
= 14146 13947
+ 1 12256
= 13870 14148
spec 15 12161 324
spec 14149 5770 14150
refl 14145
law 14152
subst 14147 14078 14125 14151 14153
+ 1 14106
= 14122 14155
refl 14080
law 14157
subst 14156 13693 13930 13985 14158
subst 14124 14145 14126 14154 14159
subst 14124 14126 14121 14144 14160
subst 14123 14080 14121 14161 14158
+ 232 13754
+ 5770 14163
+ 5775 13865
+ 251 5882
= 14165 14166
+ 5808 8
+ 5808 1
+ 5 14169
= 14168 14170
all 14171
spec 34 5770 324
spec 14172 232 14173
spec 14167 13754 14174
= 14118 5882
= 14117 1
+ 51 3915
* 109 14178
+ 5 298
+ 51 14180
* 124 14181
= 14182 1
+ 232 12161
+ 109 14184
spec 13886 12161 13887
* 109 3915
+ 12815 14187
* 124 14180
+ 13190 14189
= 14190 1
+ 109 14187
+ 124 14189
= 14193 125
= 14189 1
+ 3739 12161
+ 3747 12256
= 14197 14148
refl 14196
law 14199
subst 14198 3739 232 13901 14200
spec 12834 295 13905
subst 14195 14196 14184 14201 14202
refl 14192
law 14204
subst 14194 14187 14184 14203 14205
+ 1 14189
= 14190 14207
refl 14188
law 14209
subst 14208 12815 109 13221 14210
subst 14191 14192 14185 14206 14211
spec 13228 3915 13229
subst 14183 14188 14185 14212 14213
subst 14183 14185 14163 14186 14214
= 14117 3694
= 14111 1
+ 298 12620
= 14218 1
+ 298 5
+ 51 14220
= 14221 12609
+ 1 298
= 13293 14223
spec 15 295 324
spec 14224 1 14225
refl 13290
law 14227
subst 14222 3914 3915 14226 14228
+ 298 12609
+ 51 13293
= 14230 14231
+ 291 8
+ 291 1
+ 5 14234
= 14233 14235
all 14236
spec 34 295 324
spec 14237 51 14238
spec 14232 1 14239
subst 14219 13290 14178 14229 14240
= 14111 13293
refl 14076
law 14243
subst 14242 178 12609 12665 14244
subst 14217 13289 14178 14241 14245
refl 14115
law 14247
subst 14216 14076 14178 14246 14248
subst 14177 14179 14163 14215 14249
refl 14116
law 14251
subst 14176 14115 14163 14250 14252
subst 14119 14164 14121 14175 14253
subst 14119 14121 14080 14162 14254
+ 12256 3739
+ 5775 3694
= 14256 14257
= 1 14111
subst 14259 14076 124 324 14244
subst 14258 124 14076 14260 324
subst 14114 14116 14080 14255 14261
+ 17 14125
+ 230 14263
= 1 14113
+ 17 5770
+ 230 14266
+ 12161 14267
+ 109 5775
+ 229 14269
+ 12256 14270
= 14271 1
+ 12161 14266
+ 230 14273
+ 12256 14269
+ 229 14275
= 14276 12756
= 14275 1
+ 17 14078
+ 109 14106
= 14280 110
refl 14279
law 14282
subst 14281 14078 14125 14151 14283
+ 12256 110
+ 109 13870
= 14285 14286
* 295 291
+ 14288 8
+ 14288 1
+ 5 14290
= 14289 14291
all 14292
spec 34 12161 324
spec 14293 17 14294
spec 14287 5770 14295
subst 14278 14279 14263 14284 14296
refl 14274
law 14298
subst 14277 14273 14263 14297 14299
+ 12256 12756
+ 229 13870
= 14301 14302
spec 14293 230 14294
spec 14303 14266 14304
subst 14272 14274 14264 14300 14305
= 14113 13870
= 14112 1
* 17 14178
* 109 14181
= 14310 1
+ 230 5770
+ 17 14312
spec 12810 5770 12811
* 17 3915
+ 12573 14315
* 109 14180
+ 12815 14317
= 14318 1
+ 17 14315
+ 109 14317
= 14321 110
= 14317 1
+ 67 5770
+ 132 5775
= 14325 5883
refl 14324
law 14327
subst 14326 67 230 12828 14328
spec 12593 295 12837
subst 14323 14324 14312 14329 14330
refl 14320
law 14332
subst 14322 14315 14312 14331 14333
+ 1 14317
= 14318 14335
refl 14316
law 14337
subst 14336 12573 17 12845 14338
subst 14319 14320 14313 14334 14339
spec 12852 3915 12853
subst 14311 14316 14313 14340 14341
subst 14311 14313 14267 14314 14342
= 14112 3739
refl 14109
law 14345
subst 14344 14076 14178 14246 14346
subst 14308 14309 14267 14343 14347
refl 14110
law 14349
subst 14307 14109 14267 14348 14350
subst 14114 14268 14264 14306 14351
subst 14265 14110 14264 14352 14350
+ 12867 14125
spec 12881 14125 12882
+ 12867 14078
+ 12869 14106
= 14357 12880
refl 14356
law 14359
subst 14358 14078 14125 14151 14360
= 14107 14155
refl 14079
law 14363
subst 14362 205 12867 12920 14364
subst 14108 14356 14354 14361 14365
subst 14108 14354 14264 14355 14366
subst 14108 14264 14110 14353 14367
subst 14108 14110 14080 14262 14368
mp 14081 14105 14369
intro 14370
= 13293 295
subst 14372 5 178 13999 324
mp 14077 14371 14373
mp 227 324 14374
intro 14375
gen 14376
mp 181 13690 14377
intro 14378
dne 14379
intro 14380
= 295 1
= 295 3914
subst 14383 0 1 14015 9758
subst 14382 125 109 324 14384
mp 12297 324 14385
intro 14386
mp 177 14381 14387
mp 37 324 14388
intro 14389
gen 14390
mp 128 324 14391
intro 14392
dne 14393
mp 101 324 14394
intro 14395
mp 13680 14075 14396
intro 14397
dne 14398
intro 14399
intro 14400
gen 14401
gen 14402
gen 14403
gen 14404
mp 241 13679 14405
intro 14406
imp 114 86
imp 12381 12363
spec 107 17 324
spec 14409 5 14410
imp 13697 227
spec 14088 5 14089
spec 14412 1 14413
+ 218 1
= 14415 216
imp 14416 86
all 14417
imp 14418 86
= 12450 5
imp 14420 86
all 14421
imp 14422 86
= 8 12441
imp 14424 86
all 14425
imp 14426 86
imp 14427 12892
imp 14423 14428
spec 199 205 324
spec 14429 206 14430
mp 222 14431 324
= 7 6
imp 14433 86
all 14434
imp 14435 86
= 25 109
imp 14437 86
all 14438
imp 14439 86
+ 12444 1
= 14441 3747
imp 14442 86
all 14443
imp 14444 86
imp 171 14445
imp 13684 14446
= 125 295
imp 14448 86
all 14449
imp 14450 86
= 131 383
imp 14452 86
all 14453
imp 14454 86
imp 105 14455
imp 14451 14456
all 14457
= 3914 109
imp 14459 86
all 14460
imp 14461 86
+ 377 1
= 14463 132
imp 14464 86
all 14465
imp 14466 86
imp 105 14467
imp 14462 14468
all 14469
all 14470
spec 141 5 324
spec 14471 17 14472
spec 14458 178 14473
spec 14447 178 14474
imp 12363 86
= 8 124
imp 14477 86
all 14478
imp 14479 86
imp 14476 14480
spec 191 17 324
spec 14481 5 14482
mp 14408 14483 324
mp 14440 14475 14484
spec 89 178 324
mp 14436 14485 14486
mp 14419 14432 14487
mp 207 14414 14488
mp 37 14411 14489
mp 114 324 14490
intro 14491
mp 114 324 324
intro 14493
mp 14408 14492 14494
intro 14495
dne 14496
intro 14497
gen 14498
gen 14499
gen 14500
mp 226 14407 14501
intro 14502
= 206 205
imp 14082 12376
imp 13684 14505
= 13693 206
= 109 5
imp 14507 14508
imp 12359 14509
all 14510
spec 211 5 324
spec 14511 17 14512
spec 14506 1 14513
mp 14440 14514 14484
= 1 216
subst 14516 205 206 324 12918
mp 14504 14515 14517
subst 12179 5 17 14518 12181
mp 37 324 14519
intro 14520
imp 129 14412
imp 12433 14087
all 14523
spec 211 17 324
spec 14524 5 14525
spec 14522 1 14526
mp 114 14527 324
mp 207 14528 324
mp 37 324 14529
intro 14530
mp 14408 14521 14531
intro 14532
dne 14533
intro 14534
gen 14535
gen 14536
gen 14537
mp 215 14503 14538
intro 14539
= 13001 0
subst 14010 110 17 324 14020
intro 14542
+ 61 1
= 14544 0
= 12524 0
imp 14546 176
spec 203 61 324
spec 14547 1 14548
+ 233 5
= 14550 1
= 1 13006
mulS 1 5
law 14553
subst 14552 13001 14544 14554 13562
subst 14551 13001 0 324 14555
mp 14545 14549 14556
mp 176 14543 14557
intro 14558
+ 216 13001
+ 216 0
= 14560 14561
= 13568 12649
= 13006 0
imp 14563 14564
* 17 242
+ 1 14566
= 14567 13
= 14566 5
imp 14568 14569
all 14570
spec 46 13001 324
spec 14571 0 14572
spec 14565 216 14573
+ 12441 13006
= 14575 1
* 110 6
* 315 153
= 14578 1
= 12444 1
+ 12441 0
= 1 14581
add0 216
law 14583
refl 14561
law 14585
subst 14582 14561 216 14584 14586
= 1 12441
refl 216
law 14589
subst 14588 216 218 324 14590
subst 14580 216 14561 14587 14591
* 1 153
= 14578 14593
refl 14577
law 14595
subst 14594 110 17 324 14596
subst 14579 218 14561 14592 14597
+ 61 12869
+ 1 14599
= 1 14578
* 12554 12620
* 3900 13281
= 14603 1
+ 13338 12869
+ 13344 1
+ 5 12524
= 14606 14607
spec 22 61 7393
spec 14608 12869 14609
+ 13548 12893
* 124 13281
+ 13549 14612
= 14613 1
+ 13338 12893
+ 13344 14612
= 14616 14606
= 14612 1
+ 109 229
spec 3887 229 3888
+ 13190 130
= 14621 1
+ 124 130
= 14623 125
refl 12902
law 14625
subst 14624 132 229 13201 14626
+ 1 130
= 14621 14628
refl 12899
law 14630
subst 14629 12815 109 13221 14631
subst 14622 12902 14619 14627 14632
spec 13228 5 13229
subst 14618 12899 14619 14633 14634
subst 14618 14619 12869 14620 14635
refl 14615
law 14637
subst 14617 12893 12869 14636 14638
+ 1 14612
= 14613 14640
refl 14611
law 14642
subst 14641 13548 13338 13559 14643
subst 14614 14615 14605 14639 14644
spec 13272 12620 13273
subst 14604 14611 14605 14645 14646
subst 14604 14605 14600 14610 14647
* 12554 6
* 3900 153
= 14650 13270
refl 14649
law 14652
subst 14651 6 12620 13321 14653
subst 14594 110 12554 12626 14596
subst 14579 14649 14602 14654 14655
subst 14579 14602 14600 14648 14656
subst 14601 14577 14600 14657 14596
+ 12869 13338
+ 248 124
+ 14660 13344
= 14661 1
+ 61 109
+ 1 14663
+ 229 14664
+ 233 124
+ 5 14666
+ 248 14667
= 14668 1
+ 229 14663
+ 1 14670
+ 248 14666
+ 5 14672
= 14673 8
spec 13396 109 13402
refl 14671
law 14676
subst 14674 14670 14599 14675 14677
spec 13408 14663 13409
subst 14669 14671 14600 14678 14679
+ 109 13338
+ 229 14681
+ 124 13344
+ 248 14683
= 14684 12527
= 14683 1
+ 109 61
+ 1 14687
+ 124 233
+ 5 14689
= 14690 8
spec 3887 61 3888
refl 14688
law 14693
subst 14691 14687 14663 14692 14694
spec 12765 61 13438
subst 14686 14688 14664 14695 14696
refl 14682
law 14698
subst 14685 14681 14664 14697 14699
+ 14660 1
= 14701 13186
spec 13102 109 13103
spec 14702 13338 14703
subst 14662 14682 14665 14700 14704
subst 14662 14665 14600 14680 14705
+ 12869 13001
+ 14660 13006
= 14708 14701
refl 14707
law 14710
subst 14709 13001 13338 13564 14711
= 14575 13568
= 12441 1
= 12441 3694
subst 14715 6 12620 13321 14590
subst 14714 12893 12869 14636 14716
refl 14560
law 14718
subst 14713 216 12869 14717 14719
subst 14576 14707 14659 14712 14720
subst 14576 14659 14600 14706 14721
subst 14576 14600 14577 14658 14722
subst 14576 14577 14561 14598 14723
mp 14562 14574 14724
mp 14541 14559 14725
mp 227 324 14726
intro 14727
gen 14728
mp 113 324 14729
intro 14730
dne 14731
intro 14732
intro 14733
gen 14734
gen 14735
gen 14736
mp 212 14540 14737
intro 14738
+ 5 178
= 14740 0
= 178 0
imp 14741 14742
imp 202 14743
all 14744
= 12649 0
= 0 0
imp 14746 14747
ind 202
refl 0
law 14750
intro 14751
mp 14748 14749 14752
= 9 0
nz 8
law 14755
s 18
= 14757 1
+ 17 6
= 1 14759
addS 5 1
law 14761
refl 14740
law 14763
subst 14760 14740 9 14762 14764
subst 14758 14740 0 324 14765
mp 14754 14756 14766
intro 14767
dne 14768
intro 14769
intro 14770
gen 14771
mp 14745 14753 14772
gen 14773
mp 204 14739 14774
intro 14775
= 154 17
imp 14777 86
all 14778
imp 14779 86
spec 166 5 324
= 243 17
imp 14782 86
all 14783
imp 14784 86
imp 105 12155
imp 14785 14786
= 12192 17
imp 14788 86
all 14789
imp 14790 86
imp 105 12380
imp 14791 14792
all 14793
spec 122 6 324
spec 14794 1 14795
spec 14787 5 14796
mp 172 12160 324
mp 171 14797 14798
mp 189 14799 324
mp 14780 14781 14800
intro 14801
dne 14802
intro 14803
intro 14804
gen 14805
gen 14806
mp 200 14776 14807
intro 14808
= 12192 109
imp 14810 86
all 14811
imp 14812 86
spec 14811 1 324
+ 124 17
= 1 14815
refl 143
law 14817
subst 14816 143 17 324 14818
subst 13022 17 143 14819 13028
= 12928 125
subst 12498 12402 12555 12667 12500
subst 12930 12555 12402 14822 12972
subst 14821 178 5 13996 14823
subst 12930 143 17 14820 14824
mp 14782 14814 14825
intro 14826
mp 14813 324 14827
intro 14828
gen 14829
mp 181 13690 14830
intro 14831
dne 14832
mp 14785 324 14833
intro 14834
= 109 110
= 1 12953
add0 17
law 14838
refl 13307
law 14840
subst 14837 13307 17 14839 14841
subst 14836 0 1 14015 14842
subst 12381 25 5 324 14843
mp 37 324 14844
intro 14845
dne 14846
mp 14785 324 14847
intro 14848
mp 177 14835 14849
intro 14850
dne 14851
mp 14785 324 14852
intro 14853
gen 14854
mp 104 324 14855
intro 14856
dne 14857
intro 14858
intro 14859
gen 14860
gen 14861
mp 196 14809 14862
intro 14863
imp 171 86
= 8 153
imp 14866 86
all 14867
imp 14868 86
imp 14865 14869
all 14870
imp 191 14871
all 14872
imp 94 86
imp 201 86
all 14875
imp 14876 86
imp 14874 14877
all 14878
ind 191
spec 94 1 324
mp 94 324 14881
intro 14882
dne 14883
intro 14884
gen 14885
mp 14879 14880 14886
= 25 242
imp 14888 86
all 14889
imp 14890 86
= 8 12191
imp 14892 86
all 14893
imp 14894 86
= 8 109
imp 14896 86
all 14897
imp 14898 86
spec 160 1 324
spec 159 17 14900
imp 118 86
spec 14481 1 324
= 12192 6
imp 14904 86
all 14905
imp 14906 86
imp 12363 14907
spec 160 17 324
spec 14908 1 14909
mp 118 14910 324
subst 12380 178 5 13996 14911
mp 14785 324 14912
intro 14913
mp 14902 14903 14914
mp 14899 14901 14915
subst 14895 178 5 13996 14916
mp 14891 324 14917
intro 14918
gen 14919
mp 181 13690 14920
intro 14921
dne 14922
mp 14869 324 14923
intro 14924
= 8 242
imp 14926 86
all 14927
imp 14928 86
spec 94 6 324
subst 14929 0 1 14015 14930
mp 14869 324 14931
intro 14932
mp 177 14925 14933
intro 14934
dne 14935
intro 14936
gen 14937
intro 14938
gen 14939
mp 14873 14887 14940
mp 192 14864 14941
intro 14942
imp 14742 86
= 6 178
imp 14945 86
all 14946
imp 14947 86
imp 14944 14948
imp 183 14949
all 14950
imp 14747 86
= 0 178
imp 14953 86
all 14954
imp 14955 86
imp 14952 14956
ind 183
mp 14747 324 14751
intro 14959
dne 14960
intro 14961
mp 14957 14958 14962
= 178 178
spec 14946 1 324
mp 14964 14965 13998
intro 14966
intro 14967
intro 14968
gen 14969
mp 14951 14963 14970
mp 184 14943 14971
intro 14972
mp 171 14797 324
spec 107 1 324
spec 106 5 14975
mp 14012 14976 12182
mp 189 14974 14977
mp 14780 14781 14978
intro 14979
intro 14980
gen 14981
gen 14982
mp 175 14973 14983
intro 14984
nz 1
law 14986
= 14740 12651
+ 1 6
= 14989 12649
= 6 0
imp 14990 14991
+ 1 153
= 14993 13
= 153 5
imp 14994 14995
all 14996
spec 46 178 324
spec 14997 0 14998
spec 14992 5 14999
= 14759 1
+ 153 5
= 15002 1
= 1 13307
refl 12651
law 15005
subst 15004 12651 5 13311 15006
subst 15003 5 12651 15007 324
+ 51 13
= 1 15002
+ 13281 5
= 15011 1
+ 51 18
= 15013 12609
spec 12701 1 12702
refl 12939
law 15016
subst 15014 8 13 15015 15017
+ 13281 1
+ 51 25
= 15019 15020
spec 12941 5 12942
spec 15021 1 15022
subst 15012 12939 15009 15018 15023
= 15002 13
refl 7
law 15026
subst 15025 6 12620 13321 15027
subst 15003 12938 15009 15024 15028
subst 15010 7 15009 15029 15027
+ 5 12609
+ 17 12620
= 15032 1
+ 17 12609
= 15034 15020
spec 12567 51 12568
spec 15035 1 15036
subst 15033 12939 15009 15018 15037
= 14759 25
subst 15039 178 12609 12665 14764
subst 15001 15031 15009 15038 15040
subst 15001 15009 7 15030 15041
subst 15001 7 12651 15008 15042
mp 14988 15000 15043
mp 14742 14987 15044
mp 86 324 15045
intro 15046
gen 15047
mp 164 324 15048
intro 15049
dne 15050
intro 15051
gen 15052
mp 167 14985 15053
intro 15054
= 243 153
imp 15056 86
all 15057
imp 15058 86
spec 15057 1 324
+ 242 5
= 15061 178
= 1 143
refl 25
law 15064
subst 15063 25 5 324 15065
subst 12179 5 25 15066 12181
= 15061 1
+ 51 42
s 25
s 143
= 1 15071
= 15071 1
+ 42 51
+ 5 109
+ 15075 51
= 15076 1
+ 1 13281
= 15031 12939
spec 34 1 324
spec 33 51 15080
spec 15079 17 15081
+ 1 13304
+ 5 12948
= 15084 8
spec 12896 51 12897
refl 15083
law 15087
subst 15085 13304 13281 15086 15088
+ 15075 1
= 15090 12565
spec 22 17 7393
spec 15091 51 15092
subst 15077 15083 15078 15089 15093
subst 15077 15078 15069 15082 15094
s 42
= 1 15076
+ 42 0
s 15098
+ 15075 0
s 15100
= 15101 178
add0 42
law 15103
refl 15099
law 15105
subst 15102 15098 42 15104 15106
addS 42 0
law 15108
subst 15077 15099 15096 15107 15109
refl 15074
law 15111
subst 15097 15074 15096 15110 15112
= 15071 178
spec 12896 1 12897
refl 15070
law 15116
subst 15114 25 42 15115 15117
subst 15073 15096 15074 15113 15118
subst 15073 15074 15069 15095 15119
subst 15072 15070 15069 15120 15117
+ 12931 5
= 15122 1
+ 51 143
= 15124 12609
refl 15020
law 15126
subst 15125 25 42 15115 15127
= 12932 12623
spec 12941 17 12942
spec 15129 1 15130
subst 15123 15020 15069 15128 15131
= 15061 13
= 242 1
= 1 12948
= 12948 1
= 12954 178
refl 13308
law 15138
subst 15137 13307 17 14839 15139
addS 17 0
law 15141
subst 15136 13308 153 15140 15142
refl 13304
law 15144
subst 15135 13304 153 15143 15145
subst 15134 13304 13281 15086 15146
refl 154
law 15148
subst 15133 153 13281 15147 15149
subst 15068 15019 15069 15132 15150
subst 15068 15069 15070 15121 15151
subst 15062 25 5 15067 15152
mp 155 15060 15153
intro 15154
mp 15059 324 15155
intro 15156
gen 15157
mp 104 324 15158
intro 15159
dne 15160
intro 15161
gen 15162
gen 15163
mp 161 15055 15164
intro 15165
spec 127 1 324
+ 110 5
= 15168 18
= 316 110
= 315 109
imp 15170 15171
= 9780 8
= 455 5
imp 15173 15174
all 15175
spec 40 110 324
spec 15176 17 15177
spec 15172 5 15178
+ 315 17
= 15180 1
+ 1 15075
+ 14815 5
= 1 15183
= 15183 1
+ 17 124
+ 15186 5
= 15187 1
+ 5 12554
spec 12567 1 12568
spec 32 109 15190
+ 17 315
= 15192 25
refl 12565
law 15194
subst 15193 110 12554 12626 15195
+ 15186 1
+ 17 125
= 15197 15198
spec 12532 109 12533
spec 15199 1 15200
subst 15188 12565 15189 15196 15201
subst 15188 15189 15182 15191 15202
= 15183 13
spec 3887 5 3888
refl 144
law 15206
subst 15204 143 15075 15205 15207
subst 15185 15090 15182 15203 15208
subst 15184 144 15182 15209 15207
+ 12554 5
+ 3900 17
= 15212 1
+ 1 143
+ 5 14815
= 15215 8
refl 15214
law 15217
subst 15216 143 15075 15205 15218
+ 3900 1
= 15220 12764
spec 22 109 7393
spec 15221 5 15222
subst 15213 15214 15182 15219 15223
= 15180 42
refl 15168
law 15226
subst 15225 110 12554 12626 15227
subst 15181 15211 15182 15224 15228
subst 15181 15182 144 15210 15229
subst 15181 144 18 324 15230
mp 15169 15179 15231
mp 111 15167 15232
intro 15233
mp 129 324 15234
intro 15235
gen 15236
mp 147 324 15237
intro 15238
dne 15239
intro 15240
gen 15241
gen 15242
gen 15243
mp 152 15166 15244
intro 15245
* 295 109
+ 15247 1
= 15248 130
imp 15249 86
all 15250
imp 15251 86
* 298 124
+ 15253 1
= 15254 15247
imp 15255 86
all 15256
imp 15257 86
+ 229 3694
+ 15247 15259
= 15260 130
spec 15256 15259 324
+ 248 61
+ 15253 15263
= 15264 232
+ 298 17
= 1 15266
refl 13085
law 15268
subst 15267 13085 124 324 15269
subst 9752 124 13085 15270 9760
* 15266 5
+ 248 15272
+ 15253 15273
* 15266 1
= 15274 15275
= 15274 1
+ 229 12161
+ 12307 15278
+ 61 15279
* 13085 110
* 15266 315
= 1 15282
= 15282 1
* 13790 12554
+ 17 298
* 15286 3900
= 15287 1
+ 12307 12161
+ 12560 15289
+ 233 248
+ 5769 12256
+ 15291 15292
= 15293 1
+ 229 15289
+ 61 15295
+ 248 15292
+ 233 15297
= 15298 12524
+ 5769 1
+ 248 15300
+ 5769 12527
= 15301 15302
spec 13400 12307 13401
spec 15303 12161 15304
refl 15296
law 15306
subst 15299 15295 15279 15305 15307
+ 15291 1
= 15309 13395
spec 12546 229 12547
spec 15310 15289 15311
subst 15294 15296 15280 15308 15312
* 295 12554
+ 12571 15314
* 298 3900
+ 12574 15316
= 15317 1
+ 12560 15314
+ 15291 15316
= 15320 15309
= 15316 1
+ 3663 15247
+ 378 15253
= 15324 1
+ 12307 15247
+ 5769 15253
= 15327 15300
spec 5739 109 5740
refl 15326
law 15330
subst 15328 15247 12161 15329 15331
+ 1 15253
= 15324 15333
spec 5739 1 5740
refl 15323
law 15336
subst 15334 3663 12307 15335 15337
subst 15325 15326 15289 15332 15338
* 298 8
+ 378 5674
= 15340 15341
* 291 8
* 291 5
+ 15344 5645
= 15343 15345
all 15346
spec 71 295 324
spec 15347 1 15348
spec 15342 109 15349
subst 15322 15323 15289 15339 15350
refl 15319
law 15352
subst 15321 15314 15289 15351 15353
+ 1 15316
= 15317 15355
refl 15315
law 15357
subst 15356 12571 12560 12598 15358
subst 15318 15319 15290 15354 15359
* 15286 1
+ 67 5674
= 15361 15362
spec 3909 295 3910
spec 15363 12554 15364
subst 15288 15315 15290 15360 15365
subst 15288 15290 15280 15313 15366
* 13790 110
* 15286 315
= 15369 15361
refl 15368
law 15371
subst 15370 110 12554 12626 15372
* 1 315
= 15282 15374
spec 14224 5 14225
refl 15281
law 15377
subst 15375 13085 13790 15376 15378
subst 15284 15368 15285 15373 15379
subst 15284 15285 15280 15367 15380
subst 15283 15281 15280 15381 15378
+ 12307 229
+ 61 15383
+ 12161 15384
+ 5769 248
+ 233 15386
+ 12256 15387
= 15388 1
+ 12161 15383
+ 61 15390
+ 12256 15386
+ 233 15392
= 15393 12524
= 15392 1
+ 12161 229
+ 12307 15396
+ 12256 248
+ 5769 15398
= 15399 15300
spec 14149 229 14150
refl 15397
law 15402
subst 15400 15396 15278 15401 15403
+ 12256 15300
+ 5769 13870
= 15405 15406
spec 14293 12307 14294
spec 15407 229 15408
subst 15395 15397 15279 15404 15409
refl 15391
law 15411
subst 15394 15390 15279 15410 15412
+ 12256 12524
+ 233 13870
= 15414 15415
spec 14293 61 14294
spec 15416 15383 15417
subst 15389 15391 15280 15413 15418
* 13085 1
+ 229 15420
+ 12161 15421
+ 12256 15273
= 15423 13870
= 15273 1
+ 61 12307
+ 229 15426
+ 233 5769
+ 248 15428
= 15429 1
+ 229 12307
+ 61 15431
+ 248 5769
+ 233 15433
= 15434 12524
spec 14046 12307 14047
refl 15432
law 15437
subst 15435 15431 15383 15436 15438
spec 13396 12307 13402
subst 15430 15432 15384 15439 15440
= 15273 12527
= 15272 1
* 13790 1
* 15286 5
= 15445 1
+ 56 3663
+ 66 378
= 15448 1
+ 61 3663
+ 233 378
= 15451 12524
refl 15450
law 15453
subst 15452 3663 12307 15335 15454
+ 1 378
= 15448 15456
refl 15447
law 15458
subst 15457 56 61 12587 15459
subst 15449 15450 15426 15455 15460
spec 15363 1 15364
subst 15446 15447 15426 15461 15462
= 15272 61
refl 15420
law 15465
subst 15464 13085 13790 15376 15466
subst 15443 15444 15426 15463 15467
refl 15421
law 15469
subst 15442 15420 15426 15468 15470
subst 15425 15427 15384 15441 15471
refl 15422
law 15473
subst 15424 15421 15384 15472 15474
+ 1 15273
= 15274 15476
+ 15247 15421
refl 15478
law 15479
subst 15477 15247 12161 15329 15480
subst 15277 15422 15385 15475 15481
subst 15277 15385 15280 15419 15482
subst 15277 15280 15281 15382 15483
subst 15276 110 17 13029 15484
subst 15265 13085 124 15271 15485
mp 15261 15262 15486
intro 15487
mp 15258 324 15488
intro 15489
gen 15490
mp 113 324 15491
intro 15492
dne 15493
mp 15252 324 15494
intro 15495
gen 15496
mp 128 324 15497
intro 15498
dne 15499
intro 15500
intro 15501
gen 15502
gen 15503
gen 15504
gen 15505
mp 142 15246 15506
intro 15507
= 12763 17
spec 14460 8 324
+ 295 18
= 15511 1
= 15511 13
= 1 455
refl 315
law 15515
subst 15514 315 109 324 15516
subst 12387 109 315 15517 12389
+ 1 3900
+ 455 5
= 1 15520
= 15520 1
+ 3902 5
= 15523 1
+ 5 3886
spec 32 124 15190
+ 17 13085
= 15527 25
refl 12764
law 15529
subst 15528 125 3886 13833 15530
+ 3902 1
+ 17 3914
= 15532 15533
spec 12532 124 12533
spec 15534 1 15535
subst 15524 12764 15525 15531 15536
subst 15524 15525 15519 15526 15537
= 15520 13
refl 316
law 15540
subst 15539 315 3900 3918 15541
subst 15522 15220 15519 15538 15542
subst 15521 316 15519 15543 15541
+ 124 13
+ 5 17
+ 295 15546
= 15547 1
+ 1 315
+ 5 455
= 15550 8
refl 15549
law 15552
subst 15551 315 3900 3918 15553
spec 13296 1 13297
spec 12635 5 15555
subst 15548 15549 15519 15554 15556
= 15511 3914
refl 12763
law 15559
subst 15558 8 13 15015 15560
subst 15512 15545 15519 15557 15561
subst 15512 15519 316 15544 15562
subst 15513 315 109 15518 15563
subst 15512 110 17 13029 15564
mp 15509 15510 15565
intro 15566
mp 14462 324 15567
intro 15568
gen 15569
mp 113 324 15570
intro 15571
dne 15572
mp 12359 324 15573
intro 15574
gen 15575
mp 113 324 15576
intro 15577
dne 15578
intro 15579
intro 15580
gen 15581
gen 15582
gen 15583
mp 123 15508 15584
intro 15585
= 12651 1
spec 103 0 324
= 13307 1
subst 15589 5 1 324 13311
mp 15587 15588 15590
intro 15591
intro 15592
gen 15593
gen 15594
mp 108 15586 15595
intro 15596
= 12643 178
spec 97 51 324
subst 13995 178 12609 12665 13998
subst 12648 12609 178 15600 12645
mp 15598 15599 15601
intro 15602
gen 15603
mp 100 15597 15604
intro 15605
spec 92 1 324
spec 3 1 324
mp 3 15607 15608
intro 15609
gen 15610
mp 95 15606 15611
intro 15612
= 12649 1
spec 87 0 324
mp 15614 15615 12655
intro 15616
gen 15617
mp 90 15613 15618
intro 15619
* 66 178
* 17 206
= 15621 15622
imp 81 15623
all 15624
* 56 0
* 5 3473
= 15626 15627
ind 81
* 66 0
= 15630 1
= 0 1
* 5 0
* 17 0
= 15634 67
= 1 15633
mul0 1
law 15637
refl 3473
law 15639
subst 15636 3473 0 15638 15640
refl 15633
law 15642
subst 15635 0 3473 15641 15643
= 1 15634
mul0 5
law 15646
subst 15645 15633 0 15647 15643
subst 15632 15633 15627 15644 15648
mul0 56
law 15650
subst 15631 0 15627 15649 15651
mp 15628 15629 15652
* 109 17
* 15654 6
= 15655 1
+ 79 66
* 15654 5
+ 15658 15654
= 15659 1
+ 80 66
* 109 66
+ 15662 15654
= 15663 1
+ 56 5
* 17 15665
+ 66 17
* 109 15667
= 15668 3739
= 1 218
mulS 5 1
law 15671
subst 15670 206 15665 15672 12724
refl 15666
law 15674
subst 15669 15665 206 15673 15675
= 1 15668
+ 66 1
* 109 15678
+ 15662 3739
= 15679 15680
spec 12835 56 12836
spec 15681 5 15682
subst 15677 15666 15661 15683 15675
subst 15664 15666 15622 15676 15684
+ 1 15654
= 15659 15686
refl 15657
law 15688
subst 15687 79 80 324 15689
subst 15660 15661 15622 15685 15690
mulS 66 1
law 15692
subst 15656 15657 15622 15691 15693
intro 15694
gen 15695
mp 15625 15653 15696
gen 15697
gen 15698
mp 84 15620 15699
intro 15700
* 317 5
= 15702 1
* 1 18
* 5 317
= 15705 1
+ 230 61
+ 229 233
= 15708 1
+ 67 61
+ 132 233
+ 132 1
= 15711 15712
spec 63 1 324
spec 62 5 15714
refl 15710
law 15716
subst 15713 61 56 15715 15717
= 15708 13553
spec 62 17 15714
refl 15707
law 15721
subst 15719 230 67 15720 15722
subst 15709 15710 74 15718 15723
* 5 110
+ 229 56
= 15725 15726
spec 70 17 13250
spec 15727 5 15728
subst 15706 15707 74 15724 15729
* 317 1
* 1 317
= 15731 15732
spec 63 18 324
spec 15733 1 15734
subst 15703 15704 74 15730 15735
gen 15736
gen 15737
gen 15738
mp 78 15701 15739
intro 15740
* 17 14740
+ 66 205
= 15742 15743
imp 69 15744
all 15745
* 5 12649
+ 56 15633
= 15747 15748
ind 69
* 17 12651
= 15751 1
= 66 1
+ 56 0
+ 66 0
= 15755 15678
refl 15754
law 15757
subst 15756 0 15633 15648 15758
= 1 15755
add0 56
law 15761
subst 15760 15754 56 15762 15758
subst 15753 15754 15748 15759 15763
= 15751 67
refl 15747
law 15766
subst 15765 12649 1 12655 15767
subst 15752 56 15748 15764 15768
mp 15749 15750 15769
* 109 14759
= 15771 1
* 17 9
* 109 14757
= 15774 1
+ 65 17
* 109 18
+ 15777 109
= 15778 1
+ 68 17
+ 15654 132
+ 15781 109
= 15782 1
+ 67 17
+ 66 15784
+ 132 109
+ 15654 15786
+ 15654 1
= 15787 15788
mulS 17 1
law 15790
subst 14516 205 15784 15791 12918
refl 15785
law 15793
subst 15789 15784 205 15792 15794
+ 15781 1
+ 15654 15712
= 15796 15797
* 124 109
+ 15799 5
+ 15800 1
+ 15799 8
= 15801 15802
all 15803
spec 23 66 324
spec 15804 67 15805
spec 15798 17 15806
subst 15783 15785 15743 15795 15807
= 15778 12554
refl 15776
law 15810
subst 15809 65 68 324 15811
subst 15779 15780 15743 15808 15812
mulS 17 8
law 15814
subst 15775 15776 15743 15813 15815
= 15771 3739
refl 15742
law 15818
subst 15817 14740 9 14762 15819
subst 15772 15773 15743 15816 15820
intro 15821
gen 15822
mp 15746 15770 15823
gen 15824
gen 15825
mp 72 15741 15826
intro 15827
* 178 5
= 206 15829
imp 62 15830
all 15831
= 3473 48
ind 62
= 15633 1
* 0 5
= 1 15836
spec 49 1 324
refl 48
law 15839
subst 15837 48 0 15838 15840
subst 15835 0 48 15841 15638
mp 15833 15834 15842
= 15667 1
* 6 17
= 1 15845
spec 59 1 324
spec 58 5 15847
refl 15829
law 15849
subst 15846 15829 12677 15848 15850
= 15667 42
refl 15665
law 15853
subst 15852 56 61 324 15854
subst 15844 12677 15829 15851 15855
subst 12696 15665 15829 15856 15672
intro 15857
gen 15858
mp 15832 15843 15859
gen 15860
mp 64 15828 15861
intro 15862
* 6 178
+ 206 178
= 15864 15865
imp 58 15866
all 15867
* 178 0
+ 3473 0
= 15869 15870
ind 58
* 6 0
= 15873 1
+ 15633 0
= 1 15875
add0 3473
law 15877
refl 15870
law 15879
subst 15876 15870 3473 15878 15880
subst 15632 3473 15870 15881 15641
mul0 178
law 15883
subst 15874 0 15870 15882 15884
mp 15871 15872 15885
* 153 6
= 15887 1
+ 55 6
* 153 5
+ 15890 153
= 15891 1
+ 57 6
+ 66 5
+ 15894 153
= 15895 1
+ 57 5
s 15897
+ 15894 17
s 15899
= 15900 1
+ 15665 1
s 15902
+ 15667 5
s 15904
= 15905 1
+ 15665 178
+ 15667 6
= 15908 14989
refl 15907
law 15910
subst 15909 15665 206 15673 15911
= 1 15908
addS 15665 1
law 15914
subst 15913 15907 15903 15915 15911
subst 15906 15907 15865 15912 15916
= 15900 178
+ 15894 1
+ 15678 5
= 15919 15920
+ 15654 5
+ 15922 1
+ 15788 5
= 15923 15924
all 15925
spec 29 56 324
spec 15926 1 15927
spec 15921 5 15928
refl 15898
law 15930
subst 15918 15897 15902 15929 15931
subst 15901 15903 15865 15917 15932
addS 57 5
law 15934
subst 15896 15898 15865 15933 15935
= 15891 14993
refl 15889
law 15938
subst 15937 55 57 324 15939
subst 15892 15893 15865 15936 15940
mulS 6 1
law 15942
subst 15888 15889 15865 15941 15943
intro 15944
gen 15945
mp 15868 15886 15946
gen 15947
mp 60 15863 15948
intro 15949
= 4213 1
+ 3473 1
+ 15633 5
= 15953 1
= 15953 13
refl 15952
law 15956
subst 15955 3473 0 15638 15957
subst 15954 2 1 15608 15958
mulS 1 0
law 15960
subst 15951 15952 1 15959 15961
gen 15962
mp 54 15950 15963
intro 15964
* 0 178
= 15966 0
imp 49 15967
all 15968
* 0 0
= 15970 0
ind 49
mul0 0
law 15973
mp 15971 15972 15974
* 0 6
= 15976 1
+ 48 0
+ 15836 0
= 15979 1
add0 48
law 15981
subst 15980 48 0 324 15982
mulS 0 1
law 15984
subst 15977 15978 0 15983 15985
intro 15986
gen 15987
mp 15969 15975 15988
mp 50 15965 15989
intro 15990
= 110 25
imp 15992 227
= 125 8
imp 15994 14086
all 15995
spec 40 17 324
spec 15996 5 15997
spec 15993 1 15998
= 143 1
= 15075 1
spec 14 5 12644
subst 16001 13 8 16002 324
subst 16000 42 8 16003 15115
mp 36 15999 16004
intro 16005
gen 16006
gen 16007
gen 16008
mp 47 15991 16009
intro 16010
+ 17 178
= 16012 14740
imp 16013 37
imp 38 16014
all 16015
= 12651 12649
imp 16017 101
ind 38
subst 15589 12649 1 12655 324
subst 12150 12651 1 16020 15007
intro 16021
mp 16018 16019 16022
= 15070 9
inj 25 8
law 16025
+ 109 6
= 16027 1
subst 16028 14740 9 14762 324
= 1 16027
addS 17 1
law 16031
refl 16012
law 16033
subst 16030 16012 15070 16032 16034
subst 15073 16012 9 16029 16035
mp 16024 16026 16036
mp 36 324 16037
intro 16038
intro 16039
gen 16040
mp 16016 16023 16041
gen 16042
gen 16043
mp 41 16011 16044
intro 16045
+ 109 18
= 16047 1
+ 317 5
= 16049 1
+ 15546 1
+ 3872 1
+ 17 110
= 16052 16053
spec 12532 17 12533
spec 16054 1 16055
= 16049 13
spec 12896 5 12897
refl 19
law 16059
subst 16057 18 15546 16058 16060
subst 16050 16051 31 16056 16061
= 1 16049
+ 317 1
+ 109 25
= 16064 16065
spec 12780 5 12781
spec 16066 1 16067
subst 16063 19 20 16068 16060
subst 16048 19 31 16062 16069
gen 16070
gen 16071
gen 16072
mp 35 16046 16073
intro 16074
+ 17 13
+ 143 17
= 1 16077
spec 12780 1 12781
spec 12531 5 16079
refl 26
law 16081
subst 16078 26 16076 16080 16082
= 16047 110
refl 20
law 16085
subst 16084 8 13 15015 16086
subst 16048 16076 26 16083 16087
subst 16050 20 26 16088 16068
gen 16089
gen 16090
gen 16091
mp 30 16075 16092
intro 16093
+ 18 178
+ 17 14740
= 16095 16096
imp 21 16097
all 16098
+ 8 0
+ 5 12649
= 16100 16101
ind 21
+ 18 0
= 16104 1
= 18 25
= 1 12651
refl 12649
law 16108
subst 16107 12649 1 12655 16109
refl 8
law 16111
subst 16106 1 12649 16110 16112
add0 8
law 16114
subst 16105 8 16101 16113 16115
mp 16102 16103 16116
+ 317 6
= 16118 1
s 19
s 16049
= 16121 1
s 20
s 16047
= 16124 1
+ 17 9
+ 109 14757
= 16127 110
refl 16126
law 16129
subst 16128 9 14740 14765 16130
= 1 16127
addS 17 8
law 16133
subst 16132 16126 16123 16134 16130
subst 16125 16126 16096 16131 16135
= 16121 178
refl 16120
law 16138
subst 16137 19 20 324 16139
subst 16122 16123 16096 16136 16140
addS 18 1
law 16142
subst 16119 16120 16096 16141 16143
intro 16144
gen 16145
mp 16099 16117 16146
gen 16147
gen 16148
mp 24 16094 16149
intro 16150
+ 178 5
= 14740 16152
imp 14 16153
all 16154
= 12649 2
ind 14
+ 0 5
= 1 16158
refl 2
law 16160
subst 16159 2 1 15608 16161
subst 15587 1 2 16162 12655
mp 16156 16157 16163
s 13
+ 6 17
= 1 16166
spec 11 1 324
spec 10 5 16168
refl 16152
law 16170
subst 16167 16152 16165 16169 16171
= 14757 178
refl 9
law 16174
subst 16173 8 13 324 16175
subst 14758 16165 16152 16172 16176
subst 15001 9 16152 16177 14762
intro 16178
gen 16179
mp 16155 16164 16180
gen 16181
mp 16 16151 16182
intro 16183
+ 6 178
s 14740
= 16185 16186
imp 10 16187
all 16188
+ 178 0
= 16190 12650
ind 10
+ 6 0
= 16193 1
subst 14945 1 12649 16110 13998
add0 178
law 16196
subst 16194 178 12650 16195 16197
mp 16191 16192 16198
+ 153 6
= 16200 1
s 7
s 15002
= 16203 1
s 9
s 14757
= 16206 178
refl 16205
law 16208
subst 16207 9 14740 14765 16209
= 16203 178
refl 16202
law 16212
subst 16211 7 9 324 16213
subst 16204 16205 16186 16210 16214
addS 6 1
law 16216
subst 16201 16202 16186 16215 16217
intro 16218
gen 16219
mp 16189 16199 16220
gen 16221
mp 12 16184 16222
intro 16223
+ 0 178
= 16225 178
imp 3 16226
all 16227
+ 0 0
= 16229 0
ind 3
add0 0
law 16232
mp 16230 16231 16233
+ 0 6
= 16235 1
s 2
s 16158
= 16238 178
refl 16237
law 16240
subst 16239 2 1 324 16241
addS 0 1
law 16243
subst 16236 16237 178 16242 16244
intro 16245
gen 16246
mp 16228 16234 16247
mp 4 16224 16248"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 1 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 3 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (0 + n3)) + n12) = (0 + n2)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ (n6 + 0)) + n12) = (n7 + 0)) → False)) → False) → (((n0 + ((n3 * n8) + (n2 * n9))) = (n1 + ((n2 * n8) + (n3 * n9)))) → (((n4 + ((n7 * n10) + (n6 * n11))) = (n5 + ((n6 * n10) + (n7 * n11)))) → (((((∀ n12 : Nat, ((((n8 + n11) + n12) = (n9 + n10)) → False)) → False) → ((∀ n12 : Nat, ((((((n4 * n2) + (n5 * n3)) + ((n7 * n0) + (n6 * n1))) + n12) = (((n5 * n2) + (n4 * n3)) + ((n6 * n0) + (n7 * n1)))) → False)) → False)) → ((((∀ n12 : Nat, ((((((n4 * n2) + (n5 * n3)) + ((n7 * n0) + (n6 * n1))) + n12) = (((n5 * n2) + (n4 * n3)) + ((n6 * n0) + (n7 * n1)))) → False)) → False) → ((∀ n12 : Nat, ((((n8 + n11) + n12) = (n9 + n10)) → False)) → False)) → False)) → False))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (0 + n3)) + n12) = (0 + n2))) → ((∃ n12 : Nat, (((Nat.succ (n6 + 0)) + n12) = (n7 + 0))) → (((n0 + ((n3 * n8) + (n2 * n9))) = (n1 + ((n2 * n8) + (n3 * n9)))) → (((n4 + ((n7 * n10) + (n6 * n11))) = (n5 + ((n6 * n10) + (n7 * n11)))) → (((∃ n12 : Nat, (((n8 + n11) + n12) = (n9 + n10))) → (∃ n12 : Nat, (((((n4 * n2) + (n5 * n3)) + ((n7 * n0) + (n6 * n1))) + n12) = (((n5 * n2) + (n4 * n3)) + ((n6 * n0) + (n7 * n1)))))) ∧ ((∃ n12 : Nat, (((((n4 * n2) + (n5 * n3)) + ((n7 * n0) + (n6 * n1))) + n12) = (((n5 * n2) + (n4 * n3)) + ((n6 * n0) + (n7 * n1))))) → (∃ n12 : Nat, (((n8 + n11) + n12) = (n9 + n10))))))))))))))))))))) :=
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
