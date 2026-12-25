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
  peanis_table% "v n10
z
+ 0 1
s 2
v n0
+ 3 4
v n9
+ 6 1
= 5 7
bot
imp 8 9
all 10
imp 11 9
v n5
+ 1 13
s 14
+ 15 4
v n6
+ 1 17
= 16 18
imp 19 9
all 20
imp 21 9
v n11
v n8
v n3
* 24 25
v n2
* 6 27
+ 26 28
+ 23 29
* 6 25
* 24 27
+ 31 32
+ 0 33
= 30 34
v n7
v n4
v n1
* 37 38
* 13 4
+ 39 40
+ 36 41
* 13 38
* 37 4
+ 43 44
+ 17 45
= 42 46
+ 37 38
+ 48 4
+ 25 27
= 49 50
imp 51 9
all 52
imp 53 9
* 24 0
* 36 6
+ 55 56
v n12
* 13 58
* 17 23
+ 59 60
+ 57 61
+ 62 4
* 36 0
* 24 6
+ 64 65
* 17 58
* 13 23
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
* 315 292
* 317 289
+ 325 326
+ 327 1
* 317 292
* 315 289
+ 329 330
= 328 331
imp 332 86
all 333
imp 334 86
* 327 298
* 331 295
+ 336 337
+ 338 1
* 331 298
* 327 295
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
* 453 289
+ 295 17
* 455 299
+ 454 456
* 457 291
* 455 289
* 453 299
+ 459 460
* 461 298
+ 458 462
* 463 51
* 461 291
* 457 298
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
+ 509 514
+ 505 3476
+ 502 3477
+ 508 511
+ 504 3479
+ 496 3480
+ 3478 3481
+ 575 580
+ 572 3483
+ 570 3484
+ 574 577
+ 571 3486
+ 506 3487
+ 3485 3488
= 3489 1
+ 496 3467
+ 502 3491
+ 570 656
+ 506 677
= 3493 3494
spec 2019 496 2020
spec 3495 3467 3496
+ 3477 3481
+ 502 3498
+ 3484 3488
+ 570 3500
= 3501 677
= 3500 1
+ 504 3465
+ 496 3504
+ 505 3505
+ 577 580
+ 575 3507
+ 574 3508
+ 571 3509
+ 506 3510
+ 572 3511
= 3512 1
+ 505 3504
+ 496 3514
+ 572 3510
+ 506 3516
= 3517 656
+ 572 691
+ 571 698
= 3519 3520
spec 2156 504 2157
spec 3521 3465 3522
refl 3515
law 3524
subst 3518 3514 3467 3523 3525
+ 572 656
+ 506 698
= 3527 3528
spec 2156 496 2157
spec 3529 3504 3530
subst 3513 3515 3491 3526 3531
+ 3476 3481
+ 505 3533
+ 3483 3488
+ 572 3535
= 3536 698
= 3535 1
+ 508 3463
+ 504 3539
+ 496 3540
+ 509 3541
+ 574 3507
+ 571 3543
+ 506 3544
+ 575 3545
= 3546 1
+ 509 3540
+ 496 3548
+ 575 3544
+ 506 3550
= 3551 656
= 3550 1
+ 509 3539
+ 504 3554
+ 575 3543
+ 571 3556
= 3557 691
+ 575 719
+ 574 726
= 3559 3560
spec 2352 508 2353
spec 3561 3463 3562
refl 3555
law 3564
subst 3558 3554 3465 3563 3565
+ 575 691
+ 571 726
= 3567 3568
spec 2352 504 2353
spec 3569 3539 3570
subst 3553 3555 3504 3566 3571
refl 3549
law 3573
subst 3552 3548 3504 3572 3574
+ 575 656
+ 506 726
= 3576 3577
spec 2352 496 2353
spec 3578 3540 3579
subst 3547 3549 3505 3575 3580
+ 514 3481
+ 509 3582
+ 580 3488
+ 575 3584
= 3585 726
= 3584 1
+ 514 3480
+ 496 3588
+ 580 3487
+ 506 3590
= 3591 656
= 3590 1
+ 514 3479
+ 504 3594
+ 580 3486
+ 571 3596
= 3597 691
= 3596 1
+ 514 511
+ 508 3600
+ 580 577
+ 574 3602
= 3603 719
+ 1 580
= 756 3605
spec 15 514 324
spec 3606 511 3607
refl 3601
law 3609
subst 3604 3600 3463 3608 3610
+ 580 719
+ 574 756
= 3612 3613
spec 2607 508 2608
spec 3614 511 3615
subst 3599 3601 3539 3611 3616
refl 3595
law 3618
subst 3598 3594 3539 3617 3619
+ 580 691
+ 571 756
= 3621 3622
spec 2607 504 2608
spec 3623 3479 3624
subst 3593 3595 3540 3620 3625
refl 3589
law 3627
subst 3592 3588 3540 3626 3628
+ 580 656
+ 506 756
= 3630 3631
spec 2607 496 2608
spec 3632 3480 3633
subst 3587 3589 3541 3629 3634
refl 3583
law 3636
subst 3586 3582 3541 3635 3637
+ 3483 1
+ 575 756
= 3639 3640
spec 3370 514 3371
spec 3641 3481 3642
subst 3538 3583 3542 3638 3643
subst 3538 3542 3505 3581 3644
refl 3534
law 3646
subst 3537 3533 3505 3645 3647
+ 3484 1
+ 572 3639
= 3649 3650
spec 3400 3476 3401
spec 3651 3481 3652
subst 3503 3534 3506 3648 3653
subst 3503 3506 3491 3532 3654
refl 3499
law 3656
subst 3502 3498 3491 3655 3657
+ 3485 1
+ 570 3649
= 3659 3660
spec 3430 3477 3431
spec 3661 3481 3662
subst 3490 3499 3492 3658 3663
subst 3490 3492 3469 3497 3664
+ 3478 341
+ 3485 462
= 3667 3659
= 462 1
* 5 292
* 17 289
* 109 289
* 124 292
+ 3672 3673
+ 3671 3674
+ 3670 3675
* 3676 295
* 109 299
* 124 299
+ 3679 497
+ 3678 3680
+ 3671 3681
* 3682 298
= 3683 1
* 3670 295
* 3675 295
+ 3685 3686
* 3671 298
* 3681 298
+ 3688 3689
= 3690 1
+ 496 3686
+ 506 3689
= 3693 656
= 3689 1
* 3671 295
* 3674 295
+ 3696 3697
* 3678 298
* 3680 298
+ 3699 3700
= 3701 1
+ 504 3697
+ 571 3700
= 3704 691
= 3700 1
* 3672 295
* 3673 295
+ 3707 3708
* 3679 298
* 497 298
+ 3710 3711
= 3712 1
+ 508 3708
+ 574 3711
= 3715 719
= 3711 1
* 292 295
* 124 3718
* 289 298
* 295 3720
* 295 1
= 3721 3722
* 289 1
* 1 289
= 3724 3725
spec 63 292 324
spec 3726 295 3727
refl 3719
law 3729
subst 3723 3718 495 3728 3730
* 497 1
* 295 3724
= 3732 3733
* 378 1
* 298 56
= 3735 3736
all 3737
spec 83 124 324
spec 3738 292 3739
spec 3734 295 3740
subst 3717 3719 511 3731 3741
refl 3714
law 3743
subst 3716 3708 511 3742 3744
+ 1 3711
= 3712 3746
= 3710 1
* 109 436
* 299 298
* 124 3750
* 124 1
= 3751 3752
* 299 1
* 1 299
= 3754 3755
spec 63 289 324
spec 3756 295 3757
refl 3749
law 3759
subst 3753 436 497 3758 3760
* 3679 1
* 124 3754
= 3762 3763
* 383 1
* 295 56
= 3765 3766
all 3767
spec 83 109 324
spec 3768 289 3769
spec 3764 295 3770
subst 3748 3749 508 3761 3771
refl 3709
law 3773
subst 3747 3707 508 3772 3774
subst 3713 3714 3479 3745 3775
* 3680 1
+ 3762 3732
= 3777 3778
+ 297 5
* 3780 1
* 297 1
+ 3782 56
= 3781 3783
all 3784
spec 77 3672 324
spec 3785 3673 3786
spec 3779 295 3787
subst 3706 3709 3479 3776 3788
refl 3703
law 3790
subst 3705 3697 3479 3789 3791
+ 1 3700
= 3701 3793
= 3699 1
* 17 436
* 109 3750
* 109 1
= 3797 3798
refl 3796
law 3800
subst 3799 436 497 3758 3801
* 3678 1
* 109 3754
= 3803 3804
* 124 5
* 3806 1
* 124 56
= 3807 3808
all 3809
spec 83 17 324
spec 3810 289 3811
spec 3805 295 3812
subst 3795 3796 504 3802 3813
refl 3698
law 3815
subst 3794 3696 504 3814 3816
subst 3702 3703 3480 3792 3817
* 3681 1
+ 3803 3777
= 3819 3820
* 124 296
+ 3822 5
* 3823 1
* 3822 1
+ 3825 56
= 3824 3826
all 3827
spec 77 3671 324
spec 3828 3674 3829
spec 3821 295 3830
subst 3695 3698 3480 3818 3831
refl 3692
law 3833
subst 3694 3686 3480 3832 3834
+ 1 3689
= 3690 3836
= 3688 1
* 5 3718
* 17 3720
= 3840 67
refl 3839
law 3842
subst 3841 3718 495 3728 3843
* 3671 1
* 17 3724
= 3845 3846
* 132 1
* 109 56
= 3848 3849
all 3850
spec 83 5 324
spec 3851 292 3852
spec 3847 295 3853
subst 3838 3839 496 3844 3854
refl 3687
law 3856
subst 3837 3685 496 3855 3857
subst 3691 3692 3481 3835 3858
* 3682 1
+ 3845 3819
= 3860 3861
+ 3678 5
* 3863 1
+ 3803 56
= 3864 3865
all 3866
spec 77 3670 324
spec 3867 3675 3868
spec 3862 295 3869
subst 3684 3687 3481 3859 3870
* 1 298
= 462 3872
= 461 1
+ 3670 3673
+ 3671 3672
+ 3875 3876
+ 3671 497
+ 3678 3679
+ 3878 3879
= 3880 1
+ 3673 3876
+ 3670 3882
+ 497 3879
+ 3671 3884
+ 3671 1
= 3885 3886
= 3884 1
+ 3673 3672
+ 3671 3889
+ 497 3679
+ 3678 3891
+ 3678 1
= 3892 3893
+ 497 1
+ 1 497
= 3895 3896
spec 15 3673 324
spec 3897 3672 3898
refl 3890
law 3900
subst 3894 3889 3674 3899 3901
+ 497 3893
+ 3678 3895
= 3903 3904
+ 300 8
+ 300 1
+ 5 3907
= 3906 3908
all 3909
spec 34 3673 324
spec 3910 3671 3911
spec 3905 3672 3912
subst 3888 3890 3675 3902 3913
refl 3883
law 3915
subst 3887 3882 3675 3914 3916
+ 3878 1
+ 3671 3895
= 3918 3919
+ 3863 1
+ 3678 8
= 3921 3922
all 3923
spec 23 3670 324
spec 3924 3673 3925
spec 3920 3876 3926
subst 3881 3883 3676 3917 3927
+ 3875 326
+ 3878 460
= 3930 3918
= 460 1
+ 17 109
* 3933 289
+ 109 124
* 3935 1
+ 3798 3752
= 3936 3937
* 315 1
+ 3752 56
= 3939 3940
all 3941
spec 77 17 324
spec 3942 109 3943
spec 3938 289 3944
= 460 3755
+ 1 124
= 125 3947
spec 15 109 324
spec 3948 17 3949
refl 326
law 3951
subst 3946 317 3933 3950 3952
subst 3932 3934 3876 3945 3953
refl 3929
law 3955
subst 3931 326 3876 3954 3956
+ 1 460
= 461 3958
= 459 1
+ 5 124
* 3961 292
+ 17 295
* 3963 1
+ 67 3722
= 3964 3965
* 143 1
+ 3798 56
= 3967 3968
all 3969
spec 77 5 324
spec 3970 124 3971
spec 3966 292 3972
= 459 3725
+ 295 1
+ 1 295
= 3975 3976
spec 15 124 324
spec 3977 5 3978
refl 325
law 3980
subst 3974 315 3961 3979 3981
subst 3960 3962 3875 3973 3982
refl 327
law 3984
subst 3959 325 3875 3983 3985
subst 3874 3929 3877 3957 3986
subst 3874 3877 3676 3928 3987
refl 341
law 3989
subst 3873 327 3676 3988 3990
subst 3669 3677 3481 3871 3991
refl 3666
law 3993
subst 3668 341 3481 3992 3994
+ 1 462
= 463 3996
= 458 1
* 5 289
* 17 292
* 109 292
* 124 289
+ 4001 4002
+ 4000 4003
+ 3999 4004
* 4005 298
* 17 299
+ 4002 308
+ 3672 4008
+ 4007 4009
* 4010 291
= 4011 1
* 3999 298
* 4004 298
+ 4013 4014
* 4007 291
* 4009 291
+ 4016 4017
= 4018 1
+ 502 4014
+ 570 4017
= 4021 677
= 4017 1
* 4000 298
* 4003 298
+ 4024 4025
* 3672 291
* 4008 291
+ 4027 4028
= 4029 1
+ 505 4025
+ 572 4028
= 4032 698
= 4028 1
* 4001 298
* 4002 298
+ 4035 4036
* 4002 291
* 308 291
+ 4038 4039
= 4040 1
+ 509 4036
+ 575 4039
= 4043 726
= 4039 1
* 124 3720
* 299 291
* 295 4047
= 4048 3722
spec 3756 298 3757
refl 4046
law 4051
subst 4049 3720 501 4050 4052
* 308 1
* 295 3754
= 4054 4055
spec 3738 289 3739
spec 4056 298 4057
subst 4045 4046 514 4053 4058
refl 4042
law 4060
subst 4044 4036 514 4059 4061
+ 1 4039
= 4040 4063
= 4038 1
* 292 298
* 109 4066
* 289 291
* 124 4068
= 4069 3752
spec 3726 298 3727
refl 4067
law 4072
subst 4070 4066 499 4071 4073
* 4002 1
* 124 3724
= 4075 4076
spec 3768 292 3769
spec 4077 298 4078
subst 4065 4067 509 4074 4079
refl 4037
law 4081
subst 4064 4035 509 4080 4082
subst 4041 4042 3476 4062 4083
* 4008 1
+ 4075 4054
= 4085 4086
+ 308 5
* 4088 1
+ 4054 56
= 4089 4090
all 4091
spec 77 4001 324
spec 4092 4002 4093
spec 4087 298 4094
subst 4034 4037 3476 4084 4095
refl 4031
law 4097
subst 4033 4025 3476 4096 4098
+ 1 4028
= 4029 4100
= 4027 1
* 17 4066
* 109 4068
= 4104 3798
refl 4103
law 4106
subst 4105 4066 499 4071 4107
* 3672 1
* 109 3724
= 4109 4110
spec 3810 292 3811
spec 4111 298 4112
subst 4102 4103 505 4108 4113
refl 4026
law 4115
subst 4101 4024 505 4114 4116
subst 4030 4031 3477 4099 4117
* 4009 1
+ 4109 4085
= 4119 4120
+ 3679 5
* 4122 1
+ 3762 56
= 4123 4124
all 4125
spec 77 4000 324
spec 4126 4003 4127
spec 4121 298 4128
subst 4023 4026 3477 4118 4129
refl 4020
law 4131
subst 4022 4014 3477 4130 4132
+ 1 4017
= 4018 4134
= 4016 1
* 5 3720
* 17 4047
= 4138 67
refl 4137
law 4140
subst 4139 3720 501 4050 4141
* 4007 1
* 17 3754
= 4143 4144
spec 3851 289 3852
spec 4145 298 4146
subst 4136 4137 502 4142 4147
refl 4015
law 4149
subst 4135 4013 502 4148 4150
subst 4019 4020 3478 4133 4151
* 4010 1
+ 4143 4119
= 4153 4154
* 109 296
+ 4156 5
* 4157 1
* 4156 1
+ 4159 56
= 4158 4160
all 4161
spec 77 3999 324
spec 4162 4004 4163
spec 4155 298 4164
subst 4012 4015 3478 4152 4165
* 1 291
= 458 4167
= 457 1
+ 4000 4001
+ 3999 4002
+ 4170 4171
+ 3672 4002
+ 4007 308
+ 4173 4174
= 4175 1
+ 3999 4003
+ 4000 4177
+ 4007 1
+ 3672 4179
+ 3672 1
+ 4007 4181
= 4180 4182
+ 3679 8
+ 3679 1
+ 5 4185
= 4184 4186
all 4187
spec 34 4000 324
spec 4188 3999 4189
spec 4183 4003 4190
+ 4001 4171
+ 4000 4192
+ 4002 4174
+ 3672 4194
= 4195 4181
+ 4002 4179
+ 4002 1
+ 4007 4198
= 4197 4199
+ 308 8
+ 308 1
+ 5 4202
= 4201 4203
all 4204
spec 34 4001 324
spec 4205 3999 4206
spec 4200 4002 4207
refl 4193
law 4209
subst 4196 4192 4177 4208 4210
+ 4173 1
+ 3672 4198
= 4212 4213
+ 4122 1
= 4215 4184
all 4216
spec 23 4000 324
spec 4217 4001 4218
spec 4214 4171 4219
subst 4176 4193 4178 4211 4220
subst 4176 4178 4005 4191 4221
+ 4170 330
+ 4173 456
= 4224 4212
= 456 1
* 3961 289
spec 3966 289 3972
= 456 3755
refl 330
law 4230
subst 4229 315 3961 3979 4231
subst 4226 4227 4171 4228 4232
refl 4223
law 4234
subst 4225 330 4171 4233 4235
+ 1 456
= 457 4237
= 454 1
* 3933 292
spec 3938 292 3944
= 454 3725
refl 329
law 4243
subst 4242 317 3933 3950 4244
subst 4239 4240 4170 4241 4245
refl 331
law 4247
subst 4238 329 4170 4246 4248
subst 4169 4223 4172 4236 4249
subst 4169 4172 4005 4222 4250
refl 340
law 4252
subst 4168 331 4005 4251 4253
subst 3998 4006 3478 4166 4254
refl 342
law 4256
subst 3997 340 3478 4255 4257
subst 3475 3666 3482 3995 4258
subst 3475 3482 3469 3665 4259
refl 390
law 4261
subst 3474 342 3469 4260 4262
subst 3462 3470 0 3472 4263
refl 3458
law 4265
subst 3461 390 0 4264 4266
+ 1 485
= 486 4268
= 484 1
* 1953 51
* 1969 51
= 4272 1
* 1952 51
+ 52 4274
* 5 51
* 1968 51
+ 4276 4277
= 4278 1
+ 1 4274
+ 5 4277
= 4281 8
= 4277 1
* 498 51
* 1951 51
+ 4284 4285
* 567 51
* 1967 51
+ 4287 4288
= 4289 1
+ 498 4285
+ 567 4288
= 4292 663
= 4288 1
* 500 51
* 1950 51
+ 4295 4296
* 568 51
* 1966 51
+ 4298 4299
= 4300 1
+ 500 4296
+ 568 4299
= 4303 670
= 4299 1
* 503 51
* 1949 51
+ 4306 4307
* 510 51
* 1965 51
+ 4309 4310
= 4311 1
+ 503 4307
+ 510 4310
= 4314 684
= 4310 1
* 506 51
* 1948 51
+ 4317 4318
* 573 51
* 1964 51
+ 4320 4321
= 4322 1
+ 506 4318
+ 573 4321
= 4325 705
= 4321 1
* 507 51
* 1947 51
+ 4328 4329
* 514 51
* 1963 51
+ 4331 4332
= 4333 1
+ 507 4329
+ 514 4332
= 4336 712
= 4332 1
* 1946 51
+ 4309 4339
* 576 51
* 1962 51
+ 4341 4342
= 4343 1
+ 510 4339
+ 576 4342
= 4346 733
= 4342 1
* 512 51
* 513 51
+ 4349 4350
* 578 51
* 579 51
+ 4352 4353
= 4354 1
+ 512 4350
+ 578 4353
= 4357 747
spec 53 513 324
refl 4356
law 4360
subst 4358 4350 513 4359 4361
+ 1 4353
= 4354 4363
spec 53 512 324
refl 4351
law 4366
subst 4364 4349 512 4365 4367
subst 4355 4356 1946 4362 4368
* 1962 1
* 578 1
* 579 1
+ 4371 4372
= 4370 4373
* 298 351
+ 4375 5
* 4376 1
* 4375 1
+ 4378 56
= 4377 4379
all 4380
spec 77 512 324
spec 4381 513 4382
spec 4374 51 4383
subst 4348 4351 1946 4369 4384
refl 4345
law 4386
subst 4347 4339 1946 4385 4387
+ 1 4342
= 4343 4389
spec 53 510 324
refl 4340
law 4392
subst 4390 4309 510 4391 4393
subst 4344 4345 1947 4388 4394
* 1963 1
* 576 1
+ 4397 4370
= 4396 4398
* 295 2013
+ 4400 5
* 4401 1
* 4400 1
+ 4403 56
= 4402 4404
all 4405
spec 77 510 324
spec 4406 1946 4407
spec 4399 51 4408
subst 4338 4340 1947 4395 4409
refl 4335
law 4411
subst 4337 4329 1947 4410 4412
+ 1 4332
= 4333 4414
spec 53 507 324
refl 4330
law 4417
subst 4415 4328 507 4416 4418
subst 4334 4335 1948 4413 4419
* 1964 1
* 514 1
+ 4422 4396
= 4421 4423
+ 580 5
* 4425 1
* 580 1
+ 4427 56
= 4426 4428
all 4429
spec 77 507 324
spec 4430 1947 4431
spec 4424 51 4432
subst 4327 4330 1948 4420 4433
refl 4324
law 4435
subst 4326 4318 1948 4434 4436
+ 1 4321
= 4322 4438
spec 53 506 324
refl 4319
law 4441
subst 4439 4317 506 4440 4442
subst 4323 4324 1949 4437 4443
* 1965 1
* 573 1
+ 4446 4421
= 4445 4447
* 124 2013
+ 4449 5
* 4450 1
* 4449 1
+ 4452 56
= 4451 4453
all 4454
spec 77 506 324
spec 4455 1948 4456
spec 4448 51 4457
subst 4316 4319 1949 4444 4458
refl 4313
law 4460
subst 4315 4307 1949 4459 4461
+ 1 4310
= 4311 4463
spec 53 503 324
refl 4308
law 4466
subst 4464 4306 503 4465 4467
subst 4312 4313 1950 4462 4468
* 1966 1
* 510 1
+ 4471 4445
= 4470 4472
+ 576 5
* 4474 1
+ 4397 56
= 4475 4476
all 4477
spec 77 503 324
spec 4478 1949 4479
spec 4473 51 4480
subst 4305 4308 1950 4469 4481
refl 4302
law 4483
subst 4304 4296 1950 4482 4484
+ 1 4299
= 4300 4486
spec 53 500 324
refl 4297
law 4489
subst 4487 4295 500 4488 4490
subst 4301 4302 1951 4485 4491
* 1967 1
* 568 1
+ 4494 4470
= 4493 4495
* 109 355
+ 4497 5
* 4498 1
* 4497 1
+ 4500 56
= 4499 4501
all 4502
spec 77 500 324
spec 4503 1950 4504
spec 4496 51 4505
subst 4294 4297 1951 4492 4506
refl 4291
law 4508
subst 4293 4285 1951 4507 4509
+ 1 4288
= 4289 4511
spec 53 498 324
refl 4286
law 4514
subst 4512 4284 498 4513 4515
subst 4290 4291 1952 4510 4516
* 1968 1
* 567 1
+ 4519 4493
= 4518 4520
* 109 351
+ 4522 5
* 4523 1
* 4522 1
+ 4525 56
= 4524 4526
all 4527
spec 77 498 324
spec 4528 1951 4529
spec 4521 51 4530
subst 4283 4286 1952 4517 4531
refl 4280
law 4533
subst 4282 4274 1952 4532 4534
+ 1 4277
= 4278 4536
spec 53 1 324
refl 4275
law 4539
subst 4537 52 1 4538 4540
subst 4279 4280 1953 4535 4541
* 1969 1
+ 56 4518
= 4543 4544
spec 77 1 324
spec 76 1952 4546
spec 4545 51 4547
subst 4273 4275 1953 4542 4548
= 484 52
= 468 1
+ 1952 1
+ 1968 5
= 4553 1
+ 1 1951
+ 498 4555
+ 567 8
+ 5 663
= 4557 4558
+ 4522 8
+ 4522 1
+ 5 4561
= 4560 4562
all 4563
spec 34 498 324
spec 4564 1 4565
spec 4559 1951 4566
+ 1951 1
+ 498 4568
+ 1967 5
+ 567 4570
= 4571 663
= 4570 1
+ 1 1950
+ 500 4574
+ 568 8
+ 5 670
= 4576 4577
+ 4497 8
+ 4497 1
+ 5 4580
= 4579 4581
all 4582
spec 34 500 324
spec 4583 1 4584
spec 4578 1950 4585
+ 1950 1
+ 500 4587
+ 1966 5
+ 568 4589
= 4590 670
= 4589 1
+ 1 1949
+ 503 4593
+ 510 8
+ 5 684
= 4595 4596
+ 576 8
+ 5 733
= 4598 4599
all 4600
spec 34 503 324
spec 4601 1 4602
spec 4597 1949 4603
+ 1949 1
+ 503 4605
+ 1965 5
+ 510 4607
= 4608 684
= 4607 1
+ 1 1948
+ 506 4611
+ 4449 8
+ 4449 1
+ 5 4614
= 4613 4615
all 4616
spec 34 506 324
spec 4617 1 4618
spec 1979 1948 4619
+ 1948 1
+ 506 4621
+ 1964 5
+ 573 4623
= 4624 705
= 4623 1
+ 1 1947
+ 507 4627
+ 514 8
+ 5 712
= 4629 4630
all 2679
spec 34 507 324
spec 4632 1 4633
spec 4631 1947 4634
+ 1947 1
+ 507 4636
+ 1963 5
+ 514 4638
= 4639 712
= 4638 1
+ 1 1946
+ 510 4642
+ 4400 8
+ 4400 1
+ 5 4645
= 4644 4646
all 4647
spec 34 510 324
spec 4648 1 4649
spec 4600 1946 4650
+ 1946 1
+ 510 4652
+ 1962 5
+ 576 4654
= 4655 733
= 4654 1
+ 1 513
+ 512 4658
+ 578 8
+ 5 747
= 4660 4661
+ 4375 8
+ 4375 1
+ 5 4664
= 4663 4665
all 4666
spec 34 512 324
spec 4667 1 4668
spec 4662 513 4669
+ 513 1
+ 512 4671
+ 579 5
+ 578 4673
= 4674 747
+ 1 579
= 754 4676
spec 15 513 324
spec 4677 1 4678
refl 4672
law 4680
subst 4675 4671 4658 4679 4681
+ 1962 1
+ 578 754
= 4683 4684
+ 4376 1
= 4686 4663
all 4687
spec 23 512 324
spec 4688 513 4689
spec 4685 1 4690
subst 4657 4672 4659 4682 4691
subst 4657 4659 4642 4670 4692
refl 4653
law 4694
subst 4656 4652 4642 4693 4695
+ 1963 1
+ 576 4683
= 4697 4698
+ 4401 1
= 4700 4644
all 4701
spec 23 510 324
spec 4702 1946 4703
spec 4699 1 4704
subst 4641 4653 4643 4696 4705
subst 4641 4643 4627 4651 4706
refl 4637
law 4708
subst 4640 4636 4627 4707 4709
+ 1964 1
+ 514 4697
= 4711 4712
+ 4425 1
= 4714 2677
all 4715
spec 23 507 324
spec 4716 1947 4717
spec 4713 1 4718
subst 4626 4637 4628 4710 4719
subst 4626 4628 4611 4635 4720
refl 4622
law 4722
subst 4625 4621 4611 4721 4723
+ 1965 1
+ 573 4711
= 4725 4726
+ 4450 1
= 4728 4613
all 4729
spec 23 506 324
spec 4730 1948 4731
spec 4727 1 4732
subst 4610 4622 4612 4724 4733
subst 4610 4612 4593 4620 4734
refl 4606
law 4736
subst 4609 4605 4593 4735 4737
+ 1966 1
+ 510 4725
= 4739 4740
+ 4474 1
= 4742 4598
all 4743
spec 23 503 324
spec 4744 1949 4745
spec 4741 1 4746
subst 4592 4606 4594 4738 4747
subst 4592 4594 4574 4604 4748
refl 4588
law 4750
subst 4591 4587 4574 4749 4751
+ 1967 1
+ 568 4739
= 4753 4754
+ 4498 1
= 4756 4579
all 4757
spec 23 500 324
spec 4758 1950 4759
spec 4755 1 4760
subst 4573 4588 4575 4752 4761
subst 4573 4575 4555 4586 4762
refl 4569
law 4764
subst 4572 4568 4555 4763 4765
+ 1968 1
+ 567 4753
= 4767 4768
+ 4523 1
= 4770 4560
all 4771
spec 23 498 324
spec 4772 1951 4773
spec 4769 1 4774
subst 4554 4569 4556 4766 4775
subst 4554 4556 1953 4567 4776
= 468 13
= 467 1
+ 510 513
+ 506 4780
+ 500 4781
+ 507 512
+ 503 4783
+ 498 4784
+ 4782 4785
+ 576 579
+ 573 4787
+ 568 4788
+ 514 578
+ 510 4790
+ 567 4791
+ 4789 4792
= 4793 1
+ 498 1950
+ 500 4795
+ 568 663
+ 567 670
= 4797 4798
spec 4583 498 4584
spec 4799 1950 4800
+ 4781 4785
+ 500 4802
+ 4788 4792
+ 568 4804
= 4805 670
= 4804 1
+ 503 1948
+ 498 4808
+ 506 4809
+ 510 1964
+ 567 4811
+ 573 4812
= 4813 1
+ 506 4808
+ 498 4815
+ 573 4811
+ 567 4817
= 4818 663
+ 573 684
+ 510 705
= 4820 4821
spec 4617 503 4618
spec 4822 1948 4823
refl 4816
law 4825
subst 4819 4815 1950 4824 4826
+ 573 663
+ 567 705
= 4828 4829
spec 4617 498 4618
spec 4830 4808 4831
subst 4814 4816 4795 4827 4832
+ 4780 4785
+ 506 4834
+ 4787 4792
+ 573 4836
= 4837 705
= 4836 1
+ 507 1946
+ 503 4840
+ 498 4841
+ 510 4842
+ 514 1962
+ 510 4844
+ 567 4845
+ 576 4846
= 4847 1
+ 510 4841
+ 498 4849
+ 576 4845
+ 567 4851
= 4852 663
= 4851 1
+ 510 4840
+ 503 4855
+ 576 4844
+ 510 4857
= 4858 684
+ 576 712
+ 514 733
= 4860 4861
spec 4648 507 4649
spec 4862 1946 4863
refl 4856
law 4865
subst 4859 4855 1948 4864 4866
+ 576 684
+ 510 733
= 4868 4869
spec 4648 503 4649
spec 4870 4840 4871
subst 4854 4856 4808 4867 4872
refl 4850
law 4874
subst 4853 4849 4808 4873 4875
+ 576 663
+ 567 733
= 4877 4878
spec 4648 498 4649
spec 4879 4841 4880
subst 4848 4850 4809 4876 4881
+ 513 4785
+ 510 4883
+ 579 4792
+ 576 4885
= 4886 733
= 4885 1
+ 513 4784
+ 498 4889
+ 579 4791
+ 567 4891
= 4892 663
= 4891 1
+ 513 4783
+ 503 4895
+ 579 4790
+ 510 4897
= 4898 684
= 4897 1
+ 513 512
+ 507 4901
+ 579 578
+ 514 4903
= 4904 712
spec 4677 512 4678
refl 4902
law 4907
subst 4905 4901 1946 4906 4908
+ 579 712
+ 514 754
= 4910 4911
* 298 355
+ 4913 8
+ 4913 1
+ 5 4915
= 4914 4916
all 4917
spec 34 513 324
spec 4918 507 4919
spec 4912 512 4920
subst 4900 4902 4840 4909 4921
refl 4896
law 4923
subst 4899 4895 4840 4922 4924
+ 579 684
+ 510 754
= 4926 4927
spec 4918 503 4919
spec 4928 4783 4929
subst 4894 4896 4841 4925 4930
refl 4890
law 4932
subst 4893 4889 4841 4931 4933
+ 579 663
+ 567 754
= 4935 4936
spec 4918 498 4919
spec 4937 4784 4938
subst 4888 4890 4842 4934 4939
refl 4884
law 4941
subst 4887 4883 4842 4940 4942
+ 4787 1
+ 576 754
= 4944 4945
spec 4702 513 4703
spec 4946 4785 4947
subst 4839 4884 4843 4943 4948
subst 4839 4843 4809 4882 4949
refl 4835
law 4951
subst 4838 4834 4809 4950 4952
+ 4788 1
+ 573 4944
= 4954 4955
spec 4730 4780 4731
spec 4956 4785 4957
subst 4807 4835 4810 4953 4958
subst 4807 4810 4795 4833 4959
refl 4803
law 4961
subst 4806 4802 4795 4960 4962
+ 4789 1
+ 568 4954
= 4964 4965
spec 4758 4781 4759
spec 4966 4785 4967
subst 4794 4803 4796 4963 4968
subst 4794 4796 1952 4801 4969
+ 4782 337
+ 4789 466
= 4972 4964
= 466 1
* 4005 295
* 4010 298
= 4976 1
* 3999 295
* 4004 295
+ 4978 4979
* 4007 298
* 4009 298
+ 4981 4982
= 4983 1
+ 498 4979
+ 567 4982
= 4986 663
= 4982 1
* 4000 295
* 4003 295
+ 4989 4990
* 3672 298
* 4008 298
+ 4992 4993
= 4994 1
+ 503 4990
+ 510 4993
= 4997 684
= 4993 1
* 4001 295
* 4002 295
+ 5000 5001
* 308 298
+ 4036 5003
= 5004 1
+ 507 5001
+ 514 5003
= 5007 712
= 5003 1
* 124 436
* 295 3750
= 5011 3722
refl 5010
law 5013
subst 5012 436 497 3758 5014
spec 4056 295 4057
subst 5009 5010 512 5015 5016
refl 5006
law 5018
subst 5008 5001 512 5017 5019
+ 1 5003
= 5004 5021
= 4036 1
* 109 3718
= 4046 3752
refl 5024
law 5026
subst 5025 3718 495 3728 5027
spec 4077 295 4078
subst 5023 5024 507 5028 5029
refl 5002
law 5031
subst 5022 5000 507 5030 5032
subst 5005 5006 4783 5020 5033
spec 4087 295 4094
subst 4999 5002 4783 5034 5035
refl 4996
law 5037
subst 4998 4990 4783 5036 5038
+ 1 4993
= 4994 5040
= 4992 1
* 17 3718
* 109 3720
= 5044 3798
refl 5043
law 5046
subst 5045 3718 495 3728 5047
spec 4111 295 4112
subst 5042 5043 503 5048 5049
refl 4991
law 5051
subst 5041 4989 503 5050 5052
subst 4995 4996 4784 5039 5053
spec 4121 295 4128
subst 4988 4991 4784 5054 5055
refl 4985
law 5057
subst 4987 4979 4784 5056 5058
+ 1 4982
= 4983 5060
= 4981 1
* 5 436
* 17 3750
= 5064 67
refl 5063
law 5066
subst 5065 436 497 3758 5067
spec 4145 295 4146
subst 5062 5063 498 5068 5069
refl 4980
law 5071
subst 5061 4978 498 5070 5072
subst 4984 4985 4785 5059 5073
spec 4155 295 4164
subst 4977 4980 4785 5074 5075
= 466 3872
refl 337
law 5078
subst 5077 331 4005 4251 5079
subst 4974 4975 4785 5076 5080
refl 4971
law 5082
subst 4973 337 4785 5081 5083
+ 1 466
= 467 5085
= 465 1
* 3676 298
* 3682 291
= 5089 1
* 3670 298
* 3675 298
+ 5091 5092
* 3671 291
* 3681 291
+ 5094 5095
= 5096 1
+ 500 5092
+ 568 5095
= 5099 670
= 5095 1
* 3674 298
+ 3688 5102
* 3678 291
* 3680 291
+ 5104 5105
= 5106 1
+ 506 5102
+ 573 5105
= 5109 705
= 5105 1
* 3673 298
+ 4992 5112
* 3679 291
* 497 291
+ 5114 5115
= 5116 1
+ 510 5112
+ 576 5115
= 5119 733
= 5115 1
* 124 4066
* 295 4068
= 5123 3722
refl 5122
law 5125
subst 5124 4066 499 4071 5126
spec 3734 298 3740
subst 5121 5122 513 5127 5128
refl 5118
law 5130
subst 5120 5112 513 5129 5131
+ 1 5115
= 5116 5133
= 5114 1
* 124 4047
= 5136 3752
refl 5044
law 5138
subst 5137 3720 501 4050 5139
spec 3764 298 3770
subst 5135 5044 510 5140 5141
refl 5113
law 5143
subst 5134 4992 510 5142 5144
subst 5117 5118 4780 5132 5145
spec 3779 298 3787
subst 5111 5113 4780 5146 5147
refl 5108
law 5149
subst 5110 5102 4780 5148 5150
+ 1 5105
= 5106 5152
= 5104 1
* 109 4047
= 5155 3798
refl 3840
law 5157
subst 5156 3720 501 4050 5158
spec 3805 298 3812
subst 5154 3840 506 5159 5160
refl 5103
law 5162
subst 5153 3688 506 5161 5163
subst 5107 5108 4781 5151 5164
spec 3821 298 3830
subst 5101 5103 4781 5165 5166
refl 5098
law 5168
subst 5100 5092 4781 5167 5169
+ 1 5095
= 5096 5171
= 5094 1
* 5 4066
* 17 4068
= 5175 67
refl 5174
law 5177
subst 5176 4066 499 4071 5178
spec 3847 298 3853
subst 5173 5174 500 5179 5180
refl 5093
law 5182
subst 5172 5091 500 5181 5183
subst 5097 5098 4782 5170 5184
spec 3862 298 3869
subst 5090 5093 4782 5185 5186
= 465 4167
refl 336
law 5189
subst 5188 327 3676 3988 5190
subst 5087 5088 4782 5187 5191
refl 338
law 5193
subst 5086 336 4782 5192 5194
subst 4779 4971 4786 5084 5195
subst 4779 4786 1952 4970 5196
refl 339
law 5198
subst 4778 338 1952 5197 5199
subst 4551 4552 1953 4777 5200
refl 389
law 5202
subst 4550 339 1953 5201 5203
subst 4270 4271 1953 4549 5204
refl 391
law 5206
subst 4269 389 1953 5205 5207
subst 3454 3458 3455 4267 5208
subst 3454 3455 1953 3457 5209
refl 3451
law 5211
subst 3453 391 1953 5210 5212
+ 1 486
= 487 5214
= 483 1
+ 514 301
+ 511 5217
+ 509 5218
+ 508 5219
+ 505 544
+ 504 5221
+ 502 5222
+ 496 5223
+ 5220 5224
+ 580 352
+ 577 5226
+ 575 5227
+ 574 5228
+ 572 581
+ 571 5230
+ 570 5231
+ 506 5232
+ 5229 5233
= 5234 1
+ 505 1940
+ 504 5236
+ 502 5237
+ 496 5238
+ 508 5239
+ 572 1956
+ 571 5241
+ 570 5242
+ 506 5243
+ 574 5244
= 5245 1
+ 508 5238
+ 496 5247
+ 574 5243
+ 506 5249
= 5250 656
= 5249 1
+ 508 5237
+ 502 5253
+ 574 5242
+ 570 5255
= 5256 677
= 5255 1
+ 508 5236
+ 504 5259
+ 574 5241
+ 571 5261
= 5262 691
+ 574 698
+ 572 719
= 5264 5265
spec 2245 505 2246
spec 5266 1940 5267
refl 5260
law 5269
subst 5263 5259 1942 5268 5270
+ 574 691
+ 571 719
= 5272 5273
spec 2245 504 2246
spec 5274 5236 5275
subst 5258 5260 1943 5271 5276
refl 5254
law 5278
subst 5257 5253 1943 5277 5279
+ 574 677
+ 570 719
= 5281 5282
spec 2245 502 2246
spec 5283 5237 5284
subst 5252 5254 1944 5280 5285
refl 5248
law 5287
subst 5251 5247 1944 5286 5288
+ 574 656
+ 506 719
= 5290 5291
spec 2245 496 2246
spec 5292 5238 5293
subst 5246 5248 1945 5289 5294
+ 5219 5224
+ 508 5296
+ 5228 5233
+ 574 5298
= 5299 719
= 5298 1
+ 505 1939
+ 504 5302
+ 502 5303
+ 496 5304
+ 509 5305
+ 572 1955
+ 571 5307
+ 570 5308
+ 506 5309
+ 575 5310
= 5311 1
+ 509 5304
+ 496 5313
+ 575 5309
+ 506 5315
= 5316 656
= 5315 1
+ 509 5303
+ 502 5319
+ 575 5308
+ 570 5321
= 5322 677
= 5321 1
+ 509 5302
+ 504 5325
+ 575 5307
+ 571 5327
= 5328 691
+ 575 698
+ 572 726
= 5330 5331
spec 2352 505 2353
spec 5332 1939 5333
refl 5326
law 5335
subst 5329 5325 5236 5334 5336
spec 3569 5302 3570
subst 5324 5326 5237 5337 5338
refl 5320
law 5340
subst 5323 5319 5237 5339 5341
+ 575 677
+ 570 726
= 5343 5344
spec 2352 502 2353
spec 5345 5303 5346
subst 5318 5320 5238 5342 5347
refl 5314
law 5349
subst 5317 5313 5238 5348 5350
spec 3578 5304 3579
subst 5312 5314 5239 5351 5352
+ 5218 5224
+ 509 5354
+ 5227 5233
+ 575 5356
= 5357 726
= 5356 1
+ 505 547
+ 504 5360
+ 502 5361
+ 496 5362
+ 511 5363
+ 572 584
+ 571 5365
+ 570 5366
+ 506 5367
+ 577 5368
= 5369 1
+ 511 5362
+ 496 5371
+ 577 5367
+ 506 5373
= 5374 656
= 5373 1
+ 511 5361
+ 502 5377
+ 577 5366
+ 570 5379
= 5380 677
= 5379 1
+ 511 5360
+ 504 5383
+ 577 5365
+ 571 5385
= 5386 691
+ 577 698
+ 572 740
= 5388 5389
spec 2467 505 2468
spec 5390 547 5391
refl 5384
law 5393
subst 5387 5383 5302 5392 5394
+ 577 691
+ 571 740
= 5396 5397
spec 2467 504 2468
spec 5398 5360 5399
subst 5382 5384 5303 5395 5400
refl 5378
law 5402
subst 5381 5377 5303 5401 5403
+ 577 677
+ 570 740
= 5405 5406
spec 2467 502 2468
spec 5407 5361 5408
subst 5376 5378 5304 5404 5409
refl 5372
law 5411
subst 5375 5371 5304 5410 5412
+ 577 656
+ 506 740
= 5414 5415
spec 2467 496 2468
spec 5416 5362 5417
subst 5370 5372 5305 5413 5418
+ 5217 5224
+ 511 5420
+ 5226 5233
+ 577 5422
= 5423 740
= 5422 1
+ 505 546
+ 504 5426
+ 502 5427
+ 496 5428
+ 514 5429
+ 572 583
+ 571 5431
+ 570 5432
+ 506 5433
+ 580 5434
= 5435 1
+ 514 5428
+ 496 5437
+ 580 5433
+ 506 5439
= 5440 656
= 5439 1
+ 514 5427
+ 502 5443
+ 580 5432
+ 570 5445
= 5446 677
= 5445 1
+ 514 5426
+ 504 5449
+ 580 5431
+ 571 5451
= 5452 691
+ 580 698
+ 572 756
= 5454 5455
spec 2607 505 2608
spec 5456 546 5457
refl 5450
law 5459
subst 5453 5449 5360 5458 5460
spec 3623 5426 3624
subst 5448 5450 5361 5461 5462
refl 5444
law 5464
subst 5447 5443 5361 5463 5465
+ 580 677
+ 570 756
= 5467 5468
spec 2607 502 2608
spec 5469 5427 5470
subst 5442 5444 5362 5466 5471
refl 5438
law 5473
subst 5441 5437 5362 5472 5474
spec 3632 5428 3633
subst 5436 5438 5363 5475 5476
+ 301 5224
+ 514 5478
+ 352 5233
+ 580 5480
= 5481 756
= 5480 1
+ 505 545
+ 504 5484
+ 502 5485
+ 496 5486
+ 297 5487
+ 572 582
+ 571 5489
+ 570 5490
+ 506 5491
+ 350 5492
= 5493 1
+ 297 5486
+ 496 5495
+ 350 5491
+ 506 5497
= 5498 656
= 5497 1
+ 297 5485
+ 502 5501
+ 350 5490
+ 570 5503
= 5504 677
= 5503 1
+ 297 5484
+ 504 5507
+ 350 5489
+ 571 5509
= 5510 691
+ 350 698
+ 572 1066
= 5512 5513
spec 2764 505 2765
spec 5514 545 5515
refl 5508
law 5517
subst 5511 5507 5426 5516 5518
+ 350 691
+ 571 1066
= 5520 5521
spec 2764 504 2765
spec 5522 5484 5523
subst 5506 5508 5427 5519 5524
refl 5502
law 5526
subst 5505 5501 5427 5525 5527
+ 350 677
+ 570 1066
= 5529 5530
spec 2764 502 2765
spec 5531 5485 5532
subst 5500 5502 5428 5528 5533
refl 5496
law 5535
subst 5499 5495 5428 5534 5536
+ 350 656
+ 506 1066
= 5538 5539
spec 2764 496 2765
spec 5540 5486 5541
subst 5494 5496 5429 5537 5542
+ 300 5224
+ 297 5544
+ 351 5233
+ 350 5546
= 5547 1066
= 5546 1
+ 300 5223
+ 496 5550
+ 351 5232
+ 506 5552
= 5553 656
= 5552 1
+ 300 5222
+ 502 5556
+ 351 5231
+ 570 5558
= 5559 677
= 5558 1
+ 300 5221
+ 504 5562
+ 351 5230
+ 571 5564
= 5565 691
+ 351 698
+ 572 1068
= 5567 5568
spec 2921 505 2922
spec 5569 544 5570
refl 5563
law 5572
subst 5566 5562 5484 5571 5573
+ 351 691
+ 571 1068
= 5575 5576
spec 2921 504 2922
spec 5577 5221 5578
subst 5561 5563 5485 5574 5579
refl 5557
law 5581
subst 5560 5556 5485 5580 5582
+ 351 677
+ 570 1068
= 5584 5585
spec 2921 502 2922
spec 5586 5222 5587
subst 5555 5557 5486 5583 5588
refl 5551
law 5590
subst 5554 5550 5486 5589 5591
+ 351 656
+ 506 1068
= 5593 5594
spec 2921 496 2922
spec 5595 5223 5596
subst 5549 5551 5487 5592 5597
refl 5545
law 5599
subst 5548 5544 5487 5598 5600
+ 352 1
+ 350 1068
= 5602 5603
spec 3325 300 3326
spec 5604 5224 5605
subst 5483 5545 5488 5601 5606
subst 5483 5488 5429 5543 5607
refl 5479
law 5609
subst 5482 5478 5429 5608 5610
+ 5226 1
+ 580 5602
= 5612 5613
spec 3340 301 3341
spec 5614 5224 5615
subst 5425 5479 5430 5611 5616
subst 5425 5430 5363 5477 5617
refl 5421
law 5619
subst 5424 5420 5363 5618 5620
+ 5227 1
+ 577 5612
= 5622 5623
spec 3355 5217 3356
spec 5624 5224 5625
subst 5359 5421 5364 5621 5626
subst 5359 5364 5305 5419 5627
refl 5355
law 5629
subst 5358 5354 5305 5628 5630
+ 5228 1
+ 575 5622
= 5632 5633
spec 3370 5218 3371
spec 5634 5224 5635
subst 5301 5355 5306 5631 5636
subst 5301 5306 5239 5353 5637
refl 5297
law 5639
subst 5300 5296 5239 5638 5640
+ 5229 1
+ 574 5632
= 5642 5643
spec 3385 5219 3386
spec 5644 5224 5645
subst 5235 5297 5240 5641 5646
subst 5235 5240 1945 5295 5647
+ 5220 387
+ 5229 482
= 5650 5642
= 482 1
+ 504 290
+ 502 5653
+ 505 293
+ 496 5655
+ 5654 5656
+ 571 347
+ 570 5658
+ 572 290
+ 506 5660
+ 5659 5661
= 5662 1
+ 496 5222
+ 502 5664
spec 3495 5222 3496
+ 5653 5656
+ 502 5667
+ 5658 5661
+ 570 5669
= 5670 677
= 5669 1
+ 496 5221
+ 504 5673
+ 571 656
+ 506 691
= 5675 5676
spec 2083 496 2084
spec 5677 5221 5678
+ 290 5656
+ 504 5680
+ 347 5661
+ 571 5682
= 5683 691
= 5682 1
+ 290 5655
+ 496 5686
+ 347 5660
+ 506 5688
= 5689 656
= 5688 1
+ 505 294
+ 572 348
= 5693 698
spec 3208 293 3209
refl 5692
law 5696
subst 5694 294 544 5695 5697
+ 347 698
+ 572 3075
= 5699 5700
spec 3221 505 3222
spec 5701 293 5702
subst 5691 5692 5221 5698 5703
refl 5687
law 5705
subst 5690 5686 5221 5704 5706
+ 347 656
+ 506 3075
= 5708 5709
spec 3221 496 3222
spec 5710 5655 5711
subst 5685 5687 5673 5707 5712
refl 5681
law 5714
subst 5684 5680 5673 5713 5715
+ 5658 1
+ 571 3075
= 5717 5718
spec 3415 290 3416
spec 5719 5656 5720
subst 5672 5681 5674 5716 5721
subst 5672 5674 5664 5679 5722
refl 5668
law 5724
subst 5671 5667 5664 5723 5725
+ 5659 1
+ 570 5717
= 5727 5728
spec 3430 5653 3431
spec 5729 5656 5730
subst 5663 5668 5665 5726 5731
subst 5663 5665 5224 5666 5732
+ 5654 386
+ 5659 481
= 5735 5727
= 481 1
* 5 295
* 17 298
+ 5739 291
+ 5738 5740
* 5741 292
* 109 291
+ 5743 288
+ 5739 5744
* 5745 289
= 5746 1
* 5738 292
* 5740 292
+ 5748 5749
* 5739 289
* 5744 289
+ 5751 5752
= 5753 1
+ 496 5749
+ 506 5752
= 5756 656
= 5752 1
* 5739 292
+ 5759 293
* 5743 289
+ 5761 290
+ 1 290
= 5762 5763
* 5743 1
* 291 1
* 109 5766
= 5765 5767
spec 3810 298 3811
spec 5768 292 5769
refl 5760
law 5771
subst 5764 5759 505 5770 5772
* 5744 1
* 288 1
+ 5765 5775
= 5774 5776
* 124 288
+ 5778 5
* 5779 1
* 5778 1
+ 5781 56
= 5780 5782
all 5783
spec 77 5739 324
spec 5784 291 5785
spec 5777 292 5786
subst 5758 5760 5655 5773 5787
refl 5755
law 5789
subst 5757 5749 5655 5788 5790
+ 1 5752
= 5753 5792
* 5739 1
* 298 1
* 17 5795
= 5794 5796
spec 3851 295 3852
spec 5797 292 5798
refl 5750
law 5800
subst 5793 5748 496 5799 5801
subst 5754 5755 5656 5791 5802
* 5745 1
+ 5794 5774
= 5804 5805
+ 5743 5
* 5807 1
+ 5765 56
= 5808 5809
all 5810
spec 77 5738 324
spec 5811 5740 5812
spec 5806 292 5813
subst 5747 5750 5656 5803 5814
= 481 3725
= 444 1
+ 5738 5739
+ 291 5818
+ 5739 5743
+ 288 5820
= 5821 1
+ 291 5739
+ 5738 5823
+ 288 5743
+ 5739 5825
+ 5739 1
= 5826 5827
+ 288 1
+ 1 288
= 5829 5830
spec 15 291 324
spec 5831 5739 5832
refl 5824
law 5834
subst 5828 5823 5740 5833 5835
+ 288 5827
+ 5739 5829
= 5837 5838
+ 292 8
+ 292 1
+ 5 5841
= 5840 5842
all 5843
spec 34 291 324
spec 5844 5738 5845
spec 5839 5739 5846
subst 5822 5824 5741 5836 5847
= 444 5829
= 443 1
+ 5739 5738
+ 5743 1
+ 1 5743
= 5852 5853
spec 15 5739 324
spec 5854 5738 5855
+ 5739 383
+ 5743 382
= 5858 5852
= 5795 3872
spec 63 295 324
spec 5860 5 5861
refl 5857
law 5863
subst 5859 383 5738 5862 5864
+ 1 382
= 443 5866
= 5766 4167
spec 63 298 324
spec 5868 17 5869
refl 384
law 5871
subst 5867 382 5739 5870 5872
subst 5850 5857 5851 5865 5873
subst 5850 5851 5818 5856 5874
refl 385
law 5876
subst 5849 384 5818 5875 5877
subst 5817 5819 5741 5848 5878
refl 386
law 5880
subst 5816 385 5741 5879 5881
subst 5737 5742 5656 5815 5882
refl 5734
law 5884
subst 5736 386 5656 5883 5885
+ 1 481
= 482 5887
= 480 1
* 5 298
* 17 295
+ 5891 288
+ 5890 5892
* 5893 289
* 17 291
* 109 298
+ 5896 292
+ 5895 5897
* 5898 299
= 5899 1
* 5890 289
* 5892 289
+ 5901 5902
* 5895 299
* 5897 299
+ 5904 5905
= 5906 1
+ 502 5902
+ 570 5905
= 5909 677
= 5905 1
* 5891 289
+ 5912 290
* 5896 299
+ 5914 347
= 5915 3207
* 5896 1
* 109 5795
= 5917 5918
spec 3810 295 3811
spec 5919 289 5920
refl 5913
law 5922
subst 5916 5912 504 5921 5923
* 5897 1
* 292 1
+ 5917 5926
= 5925 5927
* 124 291
+ 5929 5
* 5930 1
* 5929 1
+ 5932 56
= 5931 5933
all 5934
spec 77 5891 324
spec 5935 288 5936
spec 5928 289 5937
subst 5911 5913 5653 5924 5938
refl 5908
law 5940
subst 5910 5902 5653 5939 5941
+ 1 5905
= 5906 5943
* 5895 1
* 17 5766
= 5945 5946
spec 3851 298 3852
spec 5947 289 5948
refl 5903
law 5950
subst 5944 5901 502 5949 5951
subst 5907 5908 5654 5942 5952
* 5898 1
+ 5945 5925
= 5954 5955
* 109 288
+ 5957 5
* 5958 1
* 5957 1
+ 5960 56
= 5959 5961
all 5962
spec 77 5890 324
spec 5963 5892 5964
spec 5956 289 5965
subst 5900 5903 5654 5953 5966
= 480 3755
= 449 1
+ 5890 5891
+ 288 5970
+ 5895 5896
+ 292 5972
= 5973 1
+ 288 5891
+ 5890 5975
+ 292 5896
+ 5895 5977
+ 5895 1
= 5978 5979
+ 1 292
= 5841 5981
spec 15 288 324
spec 5982 5891 5983
refl 5976
law 5985
subst 5980 5975 5892 5984 5986
+ 292 5979
+ 5895 5841
= 5988 5989
+ 289 8
+ 289 1
+ 5 5992
= 5991 5993
all 5994
spec 34 288 324
spec 5995 5890 5996
spec 5990 5891 5997
subst 5974 5976 5893 5987 5998
= 449 5841
= 448 1
+ 5891 5890
+ 5896 1
+ 1 5896
= 6003 6004
spec 15 5891 324
spec 6005 5890 6006
+ 5891 378
+ 5896 447
= 6009 6003
spec 5868 5 5869
refl 6008
law 6012
subst 6010 378 5890 6011 6013
+ 1 447
= 448 6015
spec 5860 17 5861
refl 379
law 6018
subst 6016 377 5891 6017 6019
subst 6001 6008 6002 6014 6020
subst 6001 6002 5970 6007 6021
refl 380
law 6023
subst 6000 379 5970 6022 6024
subst 5969 5971 5893 5999 6025
refl 381
law 6027
subst 5968 380 5893 6026 6028
subst 5889 5894 5654 5967 6029
refl 387
law 6031
subst 5888 381 5654 6030 6032
subst 5652 5734 5657 5886 6033
subst 5652 5657 5224 5733 6034
refl 5649
law 6036
subst 5651 387 5224 6035 6037
+ 1 482
= 483 6039
= 479 1
+ 511 297
+ 508 6042
+ 514 300
+ 509 6044
+ 6043 6045
+ 577 350
+ 574 6047
+ 580 351
+ 575 6049
+ 6048 6050
= 6051 1
+ 6042 6045
+ 508 6053
+ 6047 6050
+ 574 6055
= 6056 719
= 6055 1
+ 509 5217
+ 511 6059
+ 577 726
+ 575 740
= 6061 6062
spec 2467 509 2468
spec 6063 5217 6064
+ 297 6045
+ 511 6066
+ 350 6050
+ 577 6068
= 6069 740
= 6068 1
+ 297 6044
+ 509 6072
+ 350 6049
+ 575 6074
= 6075 726
+ 350 756
+ 580 1066
= 6077 6078
spec 2764 514 2765
spec 6079 300 6080
refl 6073
law 6082
subst 6076 6072 5217 6081 6083
+ 350 726
+ 575 1066
= 6085 6086
spec 2764 509 2765
spec 6087 6044 6088
subst 6071 6073 6059 6084 6089
refl 6067
law 6091
subst 6070 6066 6059 6090 6092
+ 6047 1
+ 577 1066
= 6094 6095
spec 3355 297 3356
spec 6096 6045 6097
subst 6058 6067 6060 6093 6098
subst 6058 6060 5219 6065 6099
refl 6054
law 6101
subst 6057 6053 5219 6100 6102
+ 6048 1
+ 574 6094
= 6104 6105
spec 3385 6042 3386
spec 6106 6045 6107
subst 6052 6054 5220 6103 6108
+ 6043 375
+ 6048 478
= 6111 6104
= 478 1
+ 4002 299
+ 4001 6114
* 6115 298
+ 308 296
+ 4002 6117
* 6118 291
= 6119 1
* 6114 298
+ 4035 6121
* 6117 291
+ 4038 6123
= 6124 1
+ 509 6121
+ 575 6123
= 6127 726
= 6123 1
+ 4036 3750
* 296 291
+ 4039 6131
= 6132 1
+ 514 3750
+ 580 6131
= 6135 756
* 296 1
* 1 296
= 6137 6138
spec 63 299 324
spec 6139 298 6140
refl 6134
law 6142
subst 6136 3750 300 6141 6143
+ 1 6131
= 6132 6145
refl 6130
law 6147
subst 6146 4036 514 4059 6148
subst 6133 6134 6044 6144 6149
* 6117 1
+ 4054 6137
= 6151 6152
+ 307 5
* 6154 1
* 307 1
+ 6156 56
= 6155 6157
all 6158
spec 77 4002 324
spec 6159 299 6160
spec 6153 298 6161
subst 6129 6130 6044 6150 6162
refl 6126
law 6164
subst 6128 6121 6044 6163 6165
+ 1 6123
= 6124 6167
refl 6122
law 6169
subst 6168 4035 509 4080 6170
subst 6125 6126 6045 6166 6171
* 6118 1
+ 4075 6151
= 6173 6174
spec 4092 6114 4093
spec 6175 298 6176
subst 6120 6122 6045 6172 6177
= 478 4167
= 434 1
+ 299 4003
+ 296 4008
= 6182 1
+ 299 4002
+ 4001 6184
+ 296 308
+ 4002 6186
= 6187 4198
+ 296 1
+ 1 296
= 6189 6190
spec 15 299 324
spec 6191 4002 6192
refl 6185
law 6194
subst 6188 6184 6114 6193 6195
+ 296 4198
+ 4002 6189
= 6197 6198
+ 349 8
+ 349 1
+ 5 6201
= 6200 6202
all 6203
spec 34 299 324
spec 6204 4001 6205
spec 6199 4002 6206
subst 6183 6185 6115 6196 6207
= 434 6189
= 433 1
+ 4002 4001
+ 1 308
= 4202 6212
spec 15 4002 324
spec 6213 4001 6214
+ 4002 372
+ 308 371
= 6217 4202
spec 3726 109 3727
refl 6216
law 6220
subst 6218 372 4001 6219 6221
+ 1 371
= 433 6223
spec 3756 124 3757
refl 373
law 6226
subst 6224 371 4002 6225 6227
subst 6210 6216 6211 6222 6228
subst 6210 6211 4003 6215 6229
refl 374
law 6231
subst 6209 373 4003 6230 6232
subst 6180 6181 6115 6208 6233
refl 375
law 6235
subst 6179 374 6115 6234 6236
subst 6113 6116 6045 6178 6237
refl 6110
law 6239
subst 6112 375 6045 6238 6240
+ 1 478
= 479 6242
= 477 1
+ 3673 296
+ 3672 6245
* 6246 295
+ 497 349
+ 3679 6248
* 6249 298
= 6250 1
* 6245 295
+ 3707 6252
* 6248 298
+ 3710 6254
= 6255 1
+ 508 6252
+ 574 6254
= 6258 719
= 6254 1
* 296 295
+ 3708 6261
* 349 298
+ 3711 6263
= 6264 1
+ 511 6261
+ 577 6263
= 6267 740
* 349 1
* 1 349
= 6269 6270
spec 63 296 324
spec 6271 295 6272
refl 6266
law 6274
subst 6268 6261 297 6273 6275
+ 1 6263
= 6264 6277
refl 6262
law 6279
subst 6278 3708 511 3742 6280
subst 6265 6266 6042 6276 6281
* 6248 1
+ 3732 6269
= 6283 6284
+ 300 5
* 6286 1
* 300 1
+ 6288 56
= 6287 6289
all 6290
spec 77 3673 324
spec 6291 296 6292
spec 6285 295 6293
subst 6260 6262 6042 6282 6294
refl 6257
law 6296
subst 6259 6252 6042 6295 6297
+ 1 6254
= 6255 6299
refl 6253
law 6301
subst 6300 3707 508 3772 6302
subst 6256 6257 6043 6298 6303
* 6249 1
+ 3762 6283
= 6305 6306
spec 3785 6245 3786
spec 6307 295 6308
subst 6251 6253 6043 6304 6309
= 477 3872
= 439 1
+ 296 3674
+ 349 3680
= 6314 1
+ 296 3673
+ 3672 6316
+ 349 497
+ 3679 6318
= 6319 4185
+ 1 349
= 6201 6321
spec 15 296 324
spec 6322 3673 6323
refl 6317
law 6325
subst 6320 6316 6245 6324 6326
+ 349 4185
+ 3679 6201
= 6328 6329
+ 416 8
+ 416 1
+ 5 6332
= 6331 6333
all 6334
spec 34 296 324
spec 6335 3672 6336
spec 6330 3673 6337
subst 6315 6317 6246 6327 6338
= 439 6201
= 438 1
+ 3673 367
+ 497 437
= 6343 3895
spec 3756 109 3757
refl 6342
law 6346
subst 6344 367 3672 6345 6347
+ 1 437
= 438 6349
spec 3726 124 3727
refl 368
law 6352
subst 6350 366 3673 6351 6353
subst 6341 6342 3889 6348 6354
subst 6341 3889 3674 3899 6355
refl 369
law 6357
subst 6340 368 3674 6356 6358
subst 6312 6313 6246 6339 6359
refl 370
law 6361
subst 6311 369 6246 6360 6362
subst 6244 6247 6043 6310 6363
refl 376
law 6365
subst 6243 370 6043 6364 6366
subst 6041 6110 6046 6241 6367
subst 6041 6046 5220 6109 6368
refl 388
law 6370
subst 6040 376 5220 6369 6371
subst 5216 5649 5225 6038 6372
subst 5216 5225 1945 5648 6373
subst 5215 388 1945 6374 490
subst 1938 3451 1954 5213 6375
subst 1938 1954 563 3450 6376
refl 1935
law 6378
subst 1937 392 563 6377 6379
+ 1 487
= 539 6381
= 360 1
+ 308 307
+ 306 6384
+ 307 358
+ 357 6386
= 6387 1
+ 307 305
+ 308 6389
+ 304 6390
+ 358 356
+ 307 6392
+ 355 6393
= 6394 1
+ 304 6389
+ 308 6396
+ 355 6392
+ 307 6398
= 6399 758
+ 355 762
+ 358 1404
= 6401 6402
spec 1412 307 1413
spec 6403 305 6404
refl 6397
law 6406
subst 6400 6396 542 6405 6407
+ 355 758
+ 307 1404
= 6409 6410
spec 1412 308 1413
spec 6411 6389 6412
subst 6395 6397 543 6408 6413
+ 305 6384
+ 304 6415
+ 356 6386
+ 355 6417
= 6418 1404
= 6417 1
+ 305 307
+ 308 6421
+ 356 358
+ 307 6423
= 6424 758
+ 1 356
= 1707 6426
spec 15 305 324
spec 6427 307 6428
refl 6422
law 6430
subst 6425 6421 6389 6429 6431
+ 356 758
+ 307 1707
= 6433 6434
spec 1715 308 1716
spec 6435 307 6436
subst 6420 6422 6390 6432 6437
refl 6416
law 6439
subst 6419 6415 6390 6438 6440
spec 1895 6384 1901
subst 6388 6416 6391 6441 6442
subst 6388 6391 543 6414 6443
= 360 1893
+ 1 358
= 762 6446
spec 15 307 324
spec 6447 308 6448
refl 310
law 6450
subst 6445 309 6384 6449 6451
subst 6383 6385 543 6444 6452
refl 474
law 6454
subst 6382 310 543 6453 6455
subst 541 1935 564 6380 6456
subst 541 564 538 1934 6457
subst 540 474 538 6458 6455
+ 1 546
+ 514 543
+ 513 6461
+ 512 6462
+ 511 6463
+ 510 6464
+ 509 6465
+ 508 6466
+ 507 6467
+ 506 6468
+ 505 6469
+ 504 6470
+ 503 6471
+ 502 6472
+ 500 6473
+ 498 6474
+ 496 6475
+ 6460 6476
+ 5 583
+ 580 566
+ 579 6479
+ 578 6480
+ 577 6481
+ 576 6482
+ 575 6483
+ 574 6484
+ 514 6485
+ 573 6486
+ 572 6487
+ 571 6488
+ 510 6489
+ 570 6490
+ 568 6491
+ 567 6492
+ 506 6493
+ 6478 6494
= 6495 1
+ 546 6476
+ 1 6497
+ 583 6494
+ 5 6499
= 6500 8
= 6499 1
+ 308 519
+ 514 6503
+ 513 6504
+ 512 6505
+ 511 6506
+ 510 6507
+ 509 6508
+ 508 6509
+ 507 6510
+ 506 6511
+ 505 6512
+ 504 6513
+ 503 6514
+ 502 6515
+ 500 6516
+ 498 6517
+ 496 6518
+ 297 6519
+ 307 625
+ 580 6521
+ 579 6522
+ 578 6523
+ 577 6524
+ 576 6525
+ 575 6526
+ 574 6527
+ 514 6528
+ 573 6529
+ 572 6530
+ 571 6531
+ 510 6532
+ 570 6533
+ 568 6534
+ 567 6535
+ 506 6536
+ 350 6537
= 6538 1
+ 297 6518
+ 496 6540
+ 350 6536
+ 506 6542
= 6543 656
= 6542 1
+ 297 6517
+ 498 6546
+ 350 6535
+ 567 6548
= 6549 663
= 6548 1
+ 297 6516
+ 500 6552
+ 350 6534
+ 568 6554
= 6555 670
= 6554 1
+ 297 6515
+ 502 6558
+ 350 6533
+ 570 6560
= 6561 677
= 6560 1
+ 297 6514
+ 503 6564
+ 350 6532
+ 510 6566
= 6567 684
= 6566 1
+ 297 6513
+ 504 6570
+ 350 6531
+ 571 6572
= 6573 691
= 6572 1
+ 297 6512
+ 505 6576
+ 350 6530
+ 572 6578
= 6579 698
= 6578 1
+ 297 6511
+ 506 6582
+ 350 6529
+ 573 6584
= 6585 705
= 6584 1
+ 297 6510
+ 507 6588
+ 350 6528
+ 514 6590
= 6591 712
= 6590 1
+ 297 6509
+ 508 6594
+ 350 6527
+ 574 6596
= 6597 719
= 6596 1
+ 297 6508
+ 509 6600
+ 350 6526
+ 575 6602
= 6603 726
= 6602 1
+ 297 6507
+ 510 6606
+ 350 6525
+ 576 6608
= 6609 733
= 6608 1
+ 297 6506
+ 511 6612
+ 350 6524
+ 577 6614
= 6615 740
= 6614 1
+ 297 6505
+ 512 6618
+ 350 6523
+ 578 6620
= 6621 747
= 6620 1
+ 297 6504
+ 513 6624
+ 350 6522
+ 579 6626
= 6627 754
= 6626 1
+ 297 6503
+ 514 6630
+ 350 6521
+ 580 6632
= 6633 756
+ 350 758
+ 307 1066
= 6635 6636
spec 2764 308 2765
spec 6637 519 6638
refl 6631
law 6640
subst 6634 6630 521 6639 6641
spec 6079 6503 6080
subst 6629 6631 522 6642 6643
refl 6625
law 6645
subst 6628 6624 522 6644 6646
spec 2759 6504 2766
subst 6623 6625 523 6647 6648
refl 6619
law 6650
subst 6622 6618 523 6649 6651
spec 2773 6505 2774
subst 6617 6619 524 6652 6653
refl 6613
law 6655
subst 6616 6612 524 6654 6656
+ 350 740
= 6658 6095
spec 2764 511 2765
spec 6659 6506 6660
subst 6611 6613 525 6657 6661
refl 6607
law 6663
subst 6610 6606 525 6662 6664
spec 2782 6507 2783
subst 6605 6607 526 6665 6666
refl 6601
law 6668
subst 6604 6600 526 6667 6669
spec 6087 6508 6088
subst 6599 6601 527 6670 6671
refl 6595
law 6673
subst 6598 6594 527 6672 6674
+ 350 719
+ 574 1066
= 6676 6677
spec 2764 508 2765
spec 6678 6509 6679
subst 6593 6595 528 6675 6680
refl 6589
law 6682
subst 6592 6588 528 6681 6683
spec 2791 6510 2792
subst 6587 6589 529 6684 6685
refl 6583
law 6687
subst 6586 6582 529 6686 6688
spec 2800 6511 2801
subst 6581 6583 530 6689 6690
refl 6577
law 6692
subst 6580 6576 530 6691 6693
spec 5514 6512 5515
subst 6575 6577 531 6694 6695
refl 6571
law 6697
subst 6574 6570 531 6696 6698
spec 5522 6513 5523
subst 6569 6571 532 6699 6700
refl 6565
law 6702
subst 6568 6564 532 6701 6703
spec 2809 6514 2810
subst 6563 6565 533 6704 6705
refl 6559
law 6707
subst 6562 6558 533 6706 6708
spec 5531 6515 5532
subst 6557 6559 534 6709 6710
refl 6553
law 6712
subst 6556 6552 534 6711 6713
spec 2818 6516 2819
subst 6551 6553 535 6714 6715
refl 6547
law 6717
subst 6550 6546 535 6716 6718
spec 2827 6517 2828
subst 6545 6547 536 6719 6720
refl 6541
law 6722
subst 6544 6540 536 6721 6723
spec 5540 6518 5541
subst 6539 6541 537 6724 6725
+ 545 6476
+ 297 6727
+ 582 6494
+ 350 6729
= 6730 1066
= 6729 1
+ 308 518
+ 514 6733
+ 513 6734
+ 512 6735
+ 511 6736
+ 510 6737
+ 509 6738
+ 508 6739
+ 507 6740
+ 506 6741
+ 505 6742
+ 504 6743
+ 503 6744
+ 502 6745
+ 500 6746
+ 498 6747
+ 496 6748
+ 300 6749
+ 307 624
+ 580 6751
+ 579 6752
+ 578 6753
+ 577 6754
+ 576 6755
+ 575 6756
+ 574 6757
+ 514 6758
+ 573 6759
+ 572 6760
+ 571 6761
+ 510 6762
+ 570 6763
+ 568 6764
+ 567 6765
+ 506 6766
+ 351 6767
= 6768 1
+ 300 6748
+ 496 6770
+ 351 6766
+ 506 6772
= 6773 656
= 6772 1
+ 300 6747
+ 498 6776
+ 351 6765
+ 567 6778
= 6779 663
= 6778 1
+ 300 6746
+ 500 6782
+ 351 6764
+ 568 6784
= 6785 670
= 6784 1
+ 300 6745
+ 502 6788
+ 351 6763
+ 570 6790
= 6791 677
= 6790 1
+ 300 6744
+ 503 6794
+ 351 6762
+ 510 6796
= 6797 684
= 6796 1
+ 300 6743
+ 504 6800
+ 351 6761
+ 571 6802
= 6803 691
= 6802 1
+ 300 6742
+ 505 6806
+ 351 6760
+ 572 6808
= 6809 698
= 6808 1
+ 300 6741
+ 506 6812
+ 351 6759
+ 573 6814
= 6815 705
= 6814 1
+ 300 6740
+ 507 6818
+ 351 6758
+ 514 6820
= 6821 712
= 6820 1
+ 300 6739
+ 508 6824
+ 351 6757
+ 574 6826
= 6827 719
= 6826 1
+ 300 6738
+ 509 6830
+ 351 6756
+ 575 6832
= 6833 726
= 6832 1
+ 300 6737
+ 510 6836
+ 351 6755
+ 576 6838
= 6839 733
= 6838 1
+ 300 6736
+ 511 6842
+ 351 6754
+ 577 6844
= 6845 740
= 6844 1
+ 300 6735
+ 512 6848
+ 351 6753
+ 578 6850
= 6851 747
= 6850 1
+ 300 6734
+ 513 6854
+ 351 6752
+ 579 6856
= 6857 754
= 6856 1
+ 300 6733
+ 514 6860
+ 351 6751
+ 580 6862
= 6863 756
+ 351 758
+ 307 1068
= 6865 6866
spec 2921 308 2922
spec 6867 518 6868
refl 6861
law 6870
subst 6864 6860 6503 6869 6871
+ 351 756
+ 580 1068
= 6873 6874
spec 2921 514 2922
spec 6875 6733 6876
subst 6859 6861 6504 6872 6877
refl 6855
law 6879
subst 6858 6854 6504 6878 6880
spec 2916 6734 2923
subst 6853 6855 6505 6881 6882
refl 6849
law 6884
subst 6852 6848 6505 6883 6885
spec 2930 6735 2931
subst 6847 6849 6506 6886 6887
refl 6843
law 6889
subst 6846 6842 6506 6888 6890
+ 351 740
+ 577 1068
= 6892 6893
spec 2921 511 2922
spec 6894 6736 6895
subst 6841 6843 6507 6891 6896
refl 6837
law 6898
subst 6840 6836 6507 6897 6899
spec 2939 6737 2940
subst 6835 6837 6508 6900 6901
refl 6831
law 6903
subst 6834 6830 6508 6902 6904
+ 351 726
+ 575 1068
= 6906 6907
spec 2921 509 2922
spec 6908 6738 6909
subst 6829 6831 6509 6905 6910
refl 6825
law 6912
subst 6828 6824 6509 6911 6913
+ 351 719
+ 574 1068
= 6915 6916
spec 2921 508 2922
spec 6917 6739 6918
subst 6823 6825 6510 6914 6919
refl 6819
law 6921
subst 6822 6818 6510 6920 6922
spec 2948 6740 2949
subst 6817 6819 6511 6923 6924
refl 6813
law 6926
subst 6816 6812 6511 6925 6927
spec 2957 6741 2958
subst 6811 6813 6512 6928 6929
refl 6807
law 6931
subst 6810 6806 6512 6930 6932
spec 5569 6742 5570
subst 6805 6807 6513 6933 6934
refl 6801
law 6936
subst 6804 6800 6513 6935 6937
spec 5577 6743 5578
subst 6799 6801 6514 6938 6939
refl 6795
law 6941
subst 6798 6794 6514 6940 6942
spec 2966 6744 2967
subst 6793 6795 6515 6943 6944
refl 6789
law 6946
subst 6792 6788 6515 6945 6947
spec 5586 6745 5587
subst 6787 6789 6516 6948 6949
refl 6783
law 6951
subst 6786 6782 6516 6950 6952
spec 2975 6746 2976
subst 6781 6783 6517 6953 6954
refl 6777
law 6956
subst 6780 6776 6517 6955 6957
spec 2984 6747 2985
subst 6775 6777 6518 6958 6959
refl 6771
law 6961
subst 6774 6770 6518 6960 6962
spec 5595 6748 5596
subst 6769 6771 6519 6963 6964
+ 544 6476
+ 300 6966
+ 581 6494
+ 351 6968
= 6969 1068
= 6968 1
+ 307 516
+ 308 6972
+ 514 6973
+ 513 6974
+ 512 6975
+ 511 6976
+ 510 6977
+ 509 6978
+ 508 6979
+ 507 6980
+ 506 6981
+ 505 6982
+ 504 6983
+ 503 6984
+ 502 6985
+ 500 6986
+ 498 6987
+ 496 6988
+ 293 6989
+ 358 622
+ 307 6991
+ 580 6992
+ 579 6993
+ 578 6994
+ 577 6995
+ 576 6996
+ 575 6997
+ 574 6998
+ 514 6999
+ 573 7000
+ 572 7001
+ 571 7002
+ 510 7003
+ 570 7004
+ 568 7005
+ 567 7006
+ 506 7007
+ 290 7008
= 7009 1
+ 293 6988
+ 496 7011
+ 290 7007
+ 506 7013
= 7014 656
= 7013 1
+ 293 6987
+ 498 7017
+ 290 7006
+ 567 7019
= 7020 663
= 7019 1
+ 293 6986
+ 500 7023
+ 290 7005
+ 568 7025
= 7026 670
= 7025 1
+ 293 6985
+ 502 7029
+ 290 7004
+ 570 7031
= 7032 677
= 7031 1
+ 293 6984
+ 503 7035
+ 290 7003
+ 510 7037
= 7038 684
= 7037 1
+ 293 6983
+ 504 7041
+ 290 7002
+ 571 7043
= 7044 691
= 7043 1
+ 293 6982
+ 505 7047
+ 290 7001
+ 572 7049
= 7050 698
= 7049 1
+ 293 6981
+ 506 7053
+ 290 7000
+ 573 7055
= 7056 705
= 7055 1
+ 293 6980
+ 507 7059
+ 290 6999
+ 514 7061
= 7062 712
= 7061 1
+ 293 6979
+ 508 7065
+ 290 6998
+ 574 7067
= 7068 719
= 7067 1
+ 293 6978
+ 509 7071
+ 290 6997
+ 575 7073
= 7074 726
= 7073 1
+ 293 6977
+ 510 7077
+ 290 6996
+ 576 7079
= 7080 733
= 7079 1
+ 293 6976
+ 511 7083
+ 290 6995
+ 577 7085
= 7086 740
= 7085 1
+ 293 6975
+ 512 7089
+ 290 6994
+ 578 7091
= 7092 747
= 7091 1
+ 293 6974
+ 513 7095
+ 290 6993
+ 579 7097
= 7098 754
= 7097 1
+ 293 6973
+ 514 7101
+ 290 6992
+ 580 7103
= 7104 756
= 7103 1
+ 293 6972
+ 308 7107
+ 290 6991
+ 307 7109
= 7110 758
+ 290 762
+ 358 1402
= 7112 7113
spec 3078 307 3079
spec 7114 516 7115
refl 7108
law 7117
subst 7111 7107 518 7116 7118
+ 290 758
+ 307 1402
= 7120 7121
spec 3078 308 3079
spec 7122 6972 7123
subst 7106 7108 6733 7119 7124
refl 7102
law 7126
subst 7105 7101 6733 7125 7127
+ 290 756
+ 580 1402
= 7129 7130
spec 3078 514 3079
spec 7131 6973 7132
subst 7100 7102 6734 7128 7133
refl 7096
law 7135
subst 7099 7095 6734 7134 7136
spec 3073 6974 3080
subst 7094 7096 6735 7137 7138
refl 7090
law 7140
subst 7093 7089 6735 7139 7141
spec 3087 6975 3088
subst 7088 7090 6736 7142 7143
refl 7084
law 7145
subst 7087 7083 6736 7144 7146
+ 290 740
+ 577 1402
= 7148 7149
spec 3078 511 3079
spec 7150 6976 7151
subst 7082 7084 6737 7147 7152
refl 7078
law 7154
subst 7081 7077 6737 7153 7155
spec 3096 6977 3097
subst 7076 7078 6738 7156 7157
refl 7072
law 7159
subst 7075 7071 6738 7158 7160
+ 290 726
+ 575 1402
= 7162 7163
spec 3078 509 3079
spec 7164 6978 7165
subst 7070 7072 6739 7161 7166
refl 7066
law 7168
subst 7069 7065 6739 7167 7169
+ 290 719
+ 574 1402
= 7171 7172
spec 3078 508 3079
spec 7173 6979 7174
subst 7064 7066 6740 7170 7175
refl 7060
law 7177
subst 7063 7059 6740 7176 7178
spec 3105 6980 3106
subst 7058 7060 6741 7179 7180
refl 7054
law 7182
subst 7057 7053 6741 7181 7183
spec 3114 6981 3115
subst 7052 7054 6742 7184 7185
refl 7048
law 7187
subst 7051 7047 6742 7186 7188
+ 290 698
+ 572 1402
= 7190 7191
spec 3078 505 3079
spec 7192 6982 7193
subst 7046 7048 6743 7189 7194
refl 7042
law 7196
subst 7045 7041 6743 7195 7197
+ 290 691
+ 571 1402
= 7199 7200
spec 3078 504 3079
spec 7201 6983 7202
subst 7040 7042 6744 7198 7203
refl 7036
law 7205
subst 7039 7035 6744 7204 7206
spec 3123 6984 3124
subst 7034 7036 6745 7207 7208
refl 7030
law 7210
subst 7033 7029 6745 7209 7211
+ 290 677
+ 570 1402
= 7213 7214
spec 3078 502 3079
spec 7215 6985 7216
subst 7028 7030 6746 7212 7217
refl 7024
law 7219
subst 7027 7023 6746 7218 7220
spec 3132 6986 3133
subst 7022 7024 6747 7221 7222
refl 7018
law 7224
subst 7021 7017 6747 7223 7225
spec 3141 6987 3142
subst 7016 7018 6748 7226 7227
refl 7012
law 7229
subst 7015 7011 6748 7228 7230
+ 290 656
+ 506 1402
= 7232 7233
spec 3078 496 3079
spec 7234 6988 7235
subst 7010 7012 6749 7231 7236
+ 290 6476
+ 293 7238
+ 347 6494
+ 290 7240
= 7241 1402
= 7240 1
+ 290 6475
+ 496 7244
+ 347 6493
+ 506 7246
= 7247 656
= 7246 1
+ 290 6474
+ 498 7250
+ 347 6492
+ 567 7252
= 7253 663
= 7252 1
+ 290 6473
+ 500 7256
+ 347 6491
+ 568 7258
= 7259 670
= 7258 1
+ 290 6472
+ 502 7262
+ 347 6490
+ 570 7264
= 7265 677
= 7264 1
+ 290 6471
+ 503 7268
+ 347 6489
+ 510 7270
= 7271 684
= 7270 1
+ 290 6470
+ 504 7274
+ 347 6488
+ 571 7276
= 7277 691
= 7276 1
+ 290 6469
+ 505 7280
+ 347 6487
+ 572 7282
= 7283 698
= 7282 1
+ 290 6468
+ 506 7286
+ 347 6486
+ 573 7288
= 7289 705
= 7288 1
+ 290 6467
+ 507 7292
+ 347 6485
+ 514 7294
= 7295 712
= 7294 1
+ 290 6466
+ 508 7298
+ 347 6484
+ 574 7300
= 7301 719
= 7300 1
+ 290 6465
+ 509 7304
+ 347 6483
+ 575 7306
= 7307 726
= 7306 1
+ 290 6464
+ 510 7310
+ 347 6482
+ 576 7312
= 7313 733
= 7312 1
+ 290 6463
+ 511 7316
+ 347 6481
+ 577 7318
= 7319 740
= 7318 1
+ 290 6462
+ 512 7322
+ 347 6480
+ 578 7324
= 7325 747
= 7324 1
+ 290 6461
+ 513 7328
+ 347 6479
+ 579 7330
= 7331 754
= 7330 1
+ 290 543
+ 514 7334
+ 347 566
+ 580 7336
= 7337 756
= 7336 1
+ 290 542
+ 308 7340
+ 347 565
+ 307 7342
= 7343 758
= 7342 1
+ 290 306
+ 307 7346
+ 347 357
+ 358 7348
= 7349 762
= 7348 1
+ 290 305
+ 304 7352
+ 347 356
+ 355 7354
= 7355 1404
spec 3208 305 3209
refl 7353
law 7358
subst 7356 7352 515 7357 7359
+ 347 1404
+ 355 3075
= 7361 7362
spec 3221 304 3222
spec 7363 305 7364
subst 7351 7353 516 7360 7365
refl 7347
law 7367
subst 7350 7346 516 7366 7368
+ 347 762
+ 358 3075
= 7370 7371
spec 3221 307 3222
spec 7372 306 7373
subst 7345 7347 6972 7369 7374
refl 7341
law 7376
subst 7344 7340 6972 7375 7377
+ 347 758
+ 307 3075
= 7379 7380
spec 3221 308 3222
spec 7381 542 7382
subst 7339 7341 6973 7378 7383
refl 7335
law 7385
subst 7338 7334 6973 7384 7386
+ 347 756
+ 580 3075
= 7388 7389
spec 3221 514 3222
spec 7390 543 7391
subst 7333 7335 6974 7387 7392
refl 7329
law 7394
subst 7332 7328 6974 7393 7395
+ 347 754
+ 579 3075
= 7397 7398
spec 3221 513 3222
spec 7399 6461 7400
subst 7327 7329 6975 7396 7401
refl 7323
law 7403
subst 7326 7322 6975 7402 7404
spec 3216 6462 3223
subst 7321 7323 6976 7405 7406
refl 7317
law 7408
subst 7320 7316 6976 7407 7409
+ 347 740
+ 577 3075
= 7411 7412
spec 3221 511 3222
spec 7413 6463 7414
subst 7315 7317 6977 7410 7415
refl 7311
law 7417
subst 7314 7310 6977 7416 7418
spec 3231 6464 3232
subst 7309 7311 6978 7419 7420
refl 7305
law 7422
subst 7308 7304 6978 7421 7423
+ 347 726
+ 575 3075
= 7425 7426
spec 3221 509 3222
spec 7427 6465 7428
subst 7303 7305 6979 7424 7429
refl 7299
law 7431
subst 7302 7298 6979 7430 7432
+ 347 719
+ 574 3075
= 7434 7435
spec 3221 508 3222
spec 7436 6466 7437
subst 7297 7299 6980 7433 7438
refl 7293
law 7440
subst 7296 7292 6980 7439 7441
spec 3240 6467 3241
subst 7291 7293 6981 7442 7443
refl 7287
law 7445
subst 7290 7286 6981 7444 7446
spec 3249 6468 3250
subst 7285 7287 6982 7447 7448
refl 7281
law 7450
subst 7284 7280 6982 7449 7451
spec 5701 6469 5702
subst 7279 7281 6983 7452 7453
refl 7275
law 7455
subst 7278 7274 6983 7454 7456
+ 347 691
= 7458 5718
spec 3221 504 3222
spec 7459 6470 7460
subst 7273 7275 6984 7457 7461
refl 7269
law 7463
subst 7272 7268 6984 7462 7464
spec 3258 6471 3259
subst 7267 7269 6985 7465 7466
refl 7263
law 7468
subst 7266 7262 6985 7467 7469
+ 347 677
+ 570 3075
= 7471 7472
spec 3221 502 3222
spec 7473 6472 7474
subst 7261 7263 6986 7470 7475
refl 7257
law 7477
subst 7260 7256 6986 7476 7478
spec 3267 6473 3268
subst 7255 7257 6987 7479 7480
refl 7251
law 7482
subst 7254 7250 6987 7481 7483
spec 3276 6474 3277
subst 7249 7251 6988 7484 7485
refl 7245
law 7487
subst 7248 7244 6988 7486 7488
spec 5710 6475 5711
subst 7243 7245 6989 7489 7490
refl 7239
law 7492
subst 7242 7238 6989 7491 7493
spec 3291 6476 3297
subst 6971 7239 6990 7494 7495
subst 6971 6990 6749 7237 7496
refl 6967
law 7498
subst 6970 6966 6749 7497 7499
spec 3306 6476 3312
subst 6732 6967 6750 7500 7501
subst 6732 6750 6519 6965 7502
refl 6728
law 7504
subst 6731 6727 6519 7503 7505
spec 3321 6476 3327
subst 6502 6728 6520 7506 7507
subst 6502 6520 537 6726 7508
refl 6498
law 7510
subst 6501 6497 537 7509 7511
+ 6478 1
+ 5 3319
= 7513 7514
spec 23 1 324
spec 22 546 7516
spec 7515 6476 7517
subst 6496 6498 538 7512 7518
+ 6460 403
+ 6478 471
= 7521 7513
= 471 1
+ 513 543
+ 512 7524
+ 510 7525
+ 507 7526
+ 506 7527
+ 503 7528
+ 500 7529
+ 498 7530
+ 7531 3469
+ 579 566
+ 578 7533
+ 576 7534
+ 514 7535
+ 573 7536
+ 510 7537
+ 568 7538
+ 567 7539
+ 572 3509
+ 571 7541
+ 570 7542
+ 506 7543
+ 7540 7544
= 7545 1
+ 496 6474
+ 498 7547
+ 567 656
+ 506 663
= 7549 7550
spec 4564 496 4565
spec 7551 6474 7552
+ 7530 3469
+ 498 7554
+ 7539 7544
+ 567 7556
= 7557 663
= 7556 1
+ 496 6473
+ 500 7560
+ 568 656
+ 506 670
= 7562 7563
spec 4583 496 4584
spec 7564 6473 7565
+ 7529 3469
+ 500 7567
+ 7538 7544
+ 568 7569
= 7570 670
= 7569 1
+ 502 6471
+ 496 7573
+ 503 7574
+ 570 6489
+ 506 7576
+ 510 7577
= 7578 1
+ 503 7573
+ 496 7580
+ 510 7576
+ 506 7582
= 7583 656
+ 510 677
+ 570 684
= 7585 7586
spec 4601 502 4602
spec 7587 6471 7588
refl 7581
law 7590
subst 7584 7580 6473 7589 7591
+ 510 656
+ 506 684
= 7593 7594
spec 4601 496 4602
spec 7595 7573 7596
subst 7579 7581 7560 7592 7597
+ 7528 3469
+ 503 7599
+ 7537 7544
+ 510 7601
= 7602 684
= 7601 1
+ 505 6468
+ 504 7605
+ 502 7606
+ 496 7607
+ 506 7608
+ 572 6486
+ 571 7610
+ 570 7611
+ 506 7612
+ 573 7613
= 7614 1
+ 506 7607
+ 496 7616
+ 573 7612
+ 506 7618
= 7619 656
= 7618 1
+ 506 7606
+ 502 7622
+ 573 7611
+ 570 7624
= 7625 677
= 7624 1
+ 506 7605
+ 504 7628
+ 573 7610
+ 571 7630
= 7631 691
+ 573 698
+ 572 705
= 7633 7634
spec 4617 505 4618
spec 7635 6468 7636
refl 7629
law 7638
subst 7632 7628 6470 7637 7639
+ 573 691
+ 571 705
= 7641 7642
spec 4617 504 4618
spec 7643 7605 7644
subst 7627 7629 6471 7640 7645
refl 7623
law 7647
subst 7626 7622 6471 7646 7648
+ 573 677
+ 570 705
= 7650 7651
spec 4617 502 4618
spec 7652 7606 7653
subst 7621 7623 7573 7649 7654
refl 7617
law 7656
subst 7620 7616 7573 7655 7657
+ 573 656
+ 506 705
= 7659 7660
spec 4617 496 4618
spec 7661 7607 7662
subst 7615 7617 7574 7658 7663
+ 7527 3469
+ 506 7665
+ 7536 7544
+ 573 7667
= 7668 705
= 7667 1
+ 505 6467
+ 504 7671
+ 502 7672
+ 496 7673
+ 507 7674
+ 572 6485
+ 571 7676
+ 570 7677
+ 506 7678
+ 514 7679
= 7680 1
+ 507 7673
+ 496 7682
+ 514 7678
+ 506 7684
= 7685 656
= 7684 1
+ 507 7672
+ 502 7688
+ 514 7677
+ 570 7690
= 7691 677
= 7690 1
+ 507 7671
+ 504 7694
+ 514 7676
+ 571 7696
= 7697 691
+ 514 698
+ 572 712
= 7699 7700
spec 4632 505 4633
spec 7701 6467 7702
refl 7695
law 7704
subst 7698 7694 7605 7703 7705
+ 514 691
+ 571 712
= 7707 7708
spec 4632 504 4633
spec 7709 7671 7710
subst 7693 7695 7606 7706 7711
refl 7689
law 7713
subst 7692 7688 7606 7712 7714
+ 514 677
+ 570 712
= 7716 7717
spec 4632 502 4633
spec 7718 7672 7719
subst 7687 7689 7607 7715 7720
refl 7683
law 7722
subst 7686 7682 7607 7721 7723
+ 514 656
+ 506 712
= 7725 7726
spec 4632 496 4633
spec 7727 7673 7728
subst 7681 7683 7608 7724 7729
+ 7526 3469
+ 507 7731
+ 7535 7544
+ 514 7733
= 7734 712
= 7733 1
+ 509 6464
+ 508 7737
+ 505 7738
+ 504 7739
+ 502 7740
+ 496 7741
+ 510 7742
+ 575 6482
+ 574 7744
+ 572 7745
+ 571 7746
+ 570 7747
+ 506 7748
+ 576 7749
= 7750 1
+ 510 7741
+ 496 7752
+ 576 7748
+ 506 7754
= 7755 656
= 7754 1
+ 510 7740
+ 502 7758
+ 576 7747
+ 570 7760
= 7761 677
= 7760 1
+ 510 7739
+ 504 7764
+ 576 7746
+ 571 7766
= 7767 691
= 7766 1
+ 510 7738
+ 505 7770
+ 576 7745
+ 572 7772
= 7773 698
= 7772 1
+ 510 7737
+ 508 7776
+ 576 7744
+ 574 7778
= 7779 719
+ 576 726
+ 575 733
= 7781 7782
spec 4648 509 4649
spec 7783 6464 7784
refl 7777
law 7786
subst 7780 7776 6466 7785 7787
+ 576 719
+ 574 733
= 7789 7790
spec 4648 508 4649
spec 7791 7737 7792
subst 7775 7777 6467 7788 7793
refl 7771
law 7795
subst 7774 7770 6467 7794 7796
+ 576 698
+ 572 733
= 7798 7799
spec 4648 505 4649
spec 7800 7738 7801
subst 7769 7771 7671 7797 7802
refl 7765
law 7804
subst 7768 7764 7671 7803 7805
+ 576 691
+ 571 733
= 7807 7808
spec 4648 504 4649
spec 7809 7739 7810
subst 7763 7765 7672 7806 7811
refl 7759
law 7813
subst 7762 7758 7672 7812 7814
+ 576 677
+ 570 733
= 7816 7817
spec 4648 502 4649
spec 7818 7740 7819
subst 7757 7759 7673 7815 7820
refl 7753
law 7822
subst 7756 7752 7673 7821 7823
+ 576 656
+ 506 733
= 7825 7826
spec 4648 496 4649
spec 7827 7741 7828
subst 7751 7753 7674 7824 7829
+ 7525 3469
+ 510 7831
+ 7534 7544
+ 576 7833
= 7834 733
= 7833 1
+ 511 6462
+ 509 7837
+ 508 7838
+ 505 7839
+ 504 7840
+ 502 7841
+ 496 7842
+ 512 7843
+ 577 6480
+ 575 7845
+ 574 7846
+ 572 7847
+ 571 7848
+ 570 7849
+ 506 7850
+ 578 7851
= 7852 1
+ 512 7842
+ 496 7854
+ 578 7850
+ 506 7856
= 7857 656
= 7856 1
+ 512 7841
+ 502 7860
+ 578 7849
+ 570 7862
= 7863 677
= 7862 1
+ 512 7840
+ 504 7866
+ 578 7848
+ 571 7868
= 7869 691
= 7868 1
+ 512 7839
+ 505 7872
+ 578 7847
+ 572 7874
= 7875 698
= 7874 1
+ 512 7838
+ 508 7878
+ 578 7846
+ 574 7880
= 7881 719
= 7880 1
+ 512 7837
+ 509 7884
+ 578 7845
+ 575 7886
= 7887 726
+ 578 740
+ 577 747
= 7889 7890
spec 4667 511 4668
spec 7891 6462 7892
refl 7885
law 7894
subst 7888 7884 6464 7893 7895
+ 578 726
+ 575 747
= 7897 7898
spec 4667 509 4668
spec 7899 7837 7900
subst 7883 7885 7737 7896 7901
refl 7879
law 7903
subst 7882 7878 7737 7902 7904
+ 578 719
+ 574 747
= 7906 7907
spec 4667 508 4668
spec 7908 7838 7909
subst 7877 7879 7738 7905 7910
refl 7873
law 7912
subst 7876 7872 7738 7911 7913
+ 578 698
+ 572 747
= 7915 7916
spec 4667 505 4668
spec 7917 7839 7918
subst 7871 7873 7739 7914 7919
refl 7867
law 7921
subst 7870 7866 7739 7920 7922
+ 578 691
+ 571 747
= 7924 7925
spec 4667 504 4668
spec 7926 7840 7927
subst 7865 7867 7740 7923 7928
refl 7861
law 7930
subst 7864 7860 7740 7929 7931
+ 578 677
+ 570 747
= 7933 7934
spec 4667 502 4668
spec 7935 7841 7936
subst 7859 7861 7741 7932 7937
refl 7855
law 7939
subst 7858 7854 7741 7938 7940
+ 578 656
+ 506 747
= 7942 7943
spec 4667 496 4668
spec 7944 7842 7945
subst 7853 7855 7742 7941 7946
+ 7524 3469
+ 512 7948
+ 7533 7544
+ 578 7950
= 7951 747
= 7950 1
+ 511 6461
+ 509 7954
+ 508 7955
+ 505 7956
+ 504 7957
+ 502 7958
+ 496 7959
+ 513 7960
+ 577 6479
+ 575 7962
+ 574 7963
+ 572 7964
+ 571 7965
+ 570 7966
+ 506 7967
+ 579 7968
= 7969 1
+ 513 7959
+ 496 7971
+ 579 7967
+ 506 7973
= 7974 656
= 7973 1
+ 513 7958
+ 502 7977
+ 579 7966
+ 570 7979
= 7980 677
= 7979 1
+ 513 7957
+ 504 7983
+ 579 7965
+ 571 7985
= 7986 691
= 7985 1
+ 513 7956
+ 505 7989
+ 579 7964
+ 572 7991
= 7992 698
= 7991 1
+ 513 7955
+ 508 7995
+ 579 7963
+ 574 7997
= 7998 719
= 7997 1
+ 513 7954
+ 509 8001
+ 579 7962
+ 575 8003
= 8004 726
+ 579 740
+ 577 754
= 8006 8007
spec 4918 511 4919
spec 8008 6461 8009
refl 8002
law 8011
subst 8005 8001 7837 8010 8012
+ 579 726
+ 575 754
= 8014 8015
spec 4918 509 4919
spec 8016 7954 8017
subst 8000 8002 7838 8013 8018
refl 7996
law 8020
subst 7999 7995 7838 8019 8021
+ 579 719
+ 574 754
= 8023 8024
spec 4918 508 4919
spec 8025 7955 8026
subst 7994 7996 7839 8022 8027
refl 7990
law 8029
subst 7993 7989 7839 8028 8030
+ 579 698
+ 572 754
= 8032 8033
spec 4918 505 4919
spec 8034 7956 8035
subst 7988 7990 7840 8031 8036
refl 7984
law 8038
subst 7987 7983 7840 8037 8039
+ 579 691
+ 571 754
= 8041 8042
spec 4918 504 4919
spec 8043 7957 8044
subst 7982 7984 7841 8040 8045
refl 7978
law 8047
subst 7981 7977 7841 8046 8048
+ 579 677
+ 570 754
= 8050 8051
spec 4918 502 4919
spec 8052 7958 8053
subst 7976 7978 7842 8049 8054
refl 7972
law 8056
subst 7975 7971 7842 8055 8057
+ 579 656
+ 506 754
= 8059 8060
spec 4918 496 4919
spec 8061 7959 8062
subst 7970 7972 7843 8058 8063
+ 543 3469
+ 513 8065
+ 566 7544
+ 579 8067
= 8068 754
= 8067 1
+ 514 542
+ 511 8071
+ 509 8072
+ 508 8073
+ 505 8074
+ 504 8075
+ 502 8076
+ 496 8077
+ 308 8078
+ 580 565
+ 577 8080
+ 575 8081
+ 574 8082
+ 572 8083
+ 571 8084
+ 570 8085
+ 506 8086
+ 307 8087
= 8088 1
+ 308 8077
+ 496 8090
+ 307 8086
+ 506 8092
= 8093 656
= 8092 1
+ 308 8076
+ 502 8096
+ 307 8085
+ 570 8098
= 8099 677
= 8098 1
+ 308 8075
+ 504 8102
+ 307 8084
+ 571 8104
= 8105 691
= 8104 1
+ 308 8074
+ 505 8108
+ 307 8083
+ 572 8110
= 8111 698
= 8110 1
+ 308 8073
+ 508 8114
+ 307 8082
+ 574 8116
= 8117 719
= 8116 1
+ 308 8072
+ 509 8120
+ 307 8081
+ 575 8122
= 8123 726
= 8122 1
+ 308 8071
+ 511 8126
+ 307 8080
+ 577 8128
= 8129 740
spec 760 542 767
refl 8127
law 8132
subst 8130 8126 6461 8131 8133
spec 792 8071 793
subst 8125 8127 7954 8134 8135
refl 8121
law 8137
subst 8124 8120 7954 8136 8138
spec 810 8072 811
subst 8119 8121 7955 8139 8140
refl 8115
law 8142
subst 8118 8114 7955 8141 8143
spec 819 8073 820
subst 8113 8115 7956 8144 8145
refl 8109
law 8147
subst 8112 8108 7956 8146 8148
spec 846 8074 847
subst 8107 8109 7957 8149 8150
refl 8103
law 8152
subst 8106 8102 7957 8151 8153
spec 855 8075 856
subst 8101 8103 7958 8154 8155
refl 8097
law 8157
subst 8100 8096 7958 8156 8158
spec 873 8076 874
subst 8095 8097 7959 8159 8160
refl 8091
law 8162
subst 8094 8090 7959 8161 8163
spec 900 8077 901
subst 8089 8091 7960 8164 8165
+ 542 3469
+ 308 8167
+ 565 7544
+ 307 8169
= 8170 758
= 8169 1
+ 514 306
+ 511 8173
+ 509 8174
+ 508 8175
+ 505 8176
+ 504 8177
+ 502 8178
+ 496 8179
+ 307 8180
+ 580 357
+ 577 8182
+ 575 8183
+ 574 8184
+ 572 8185
+ 571 8186
+ 570 8187
+ 506 8188
+ 358 8189
= 8190 1
+ 307 8179
+ 496 8192
+ 358 8188
+ 506 8194
= 8195 656
= 8194 1
+ 307 8178
+ 502 8198
+ 358 8187
+ 570 8200
= 8201 677
= 8200 1
+ 307 8177
+ 504 8204
+ 358 8186
+ 571 8206
= 8207 691
= 8206 1
+ 307 8176
+ 505 8210
+ 358 8185
+ 572 8212
= 8213 698
= 8212 1
+ 307 8175
+ 508 8216
+ 358 8184
+ 574 8218
= 8219 719
= 8218 1
+ 307 8174
+ 509 8222
+ 358 8183
+ 575 8224
= 8225 726
= 8224 1
+ 307 8173
+ 511 8228
+ 358 8182
+ 577 8230
= 8231 740
spec 1095 306 1096
refl 8229
law 8234
subst 8232 8228 8071 8233 8235
spec 1122 8173 1123
subst 8227 8229 8072 8236 8237
refl 8223
law 8239
subst 8226 8222 8072 8238 8240
spec 1140 8174 1141
subst 8221 8223 8073 8241 8242
refl 8217
law 8244
subst 8220 8216 8073 8243 8245
spec 1149 8175 1150
subst 8215 8217 8074 8246 8247
refl 8211
law 8249
subst 8214 8210 8074 8248 8250
spec 1176 8176 1177
subst 8209 8211 8075 8251 8252
refl 8205
law 8254
subst 8208 8204 8075 8253 8255
spec 1185 8177 1186
subst 8203 8205 8076 8256 8257
refl 8199
law 8259
subst 8202 8198 8076 8258 8260
spec 1203 8178 1204
subst 8197 8199 8077 8261 8262
refl 8193
law 8264
subst 8196 8192 8077 8263 8265
spec 1230 8179 1231
subst 8191 8193 8078 8266 8267
+ 306 3469
+ 307 8269
+ 357 7544
+ 358 8271
= 8272 762
= 8271 1
+ 514 305
+ 511 8275
+ 509 8276
+ 508 8277
+ 505 8278
+ 504 8279
+ 502 8280
+ 496 8281
+ 304 8282
+ 580 356
+ 577 8284
+ 575 8285
+ 574 8286
+ 572 8287
+ 571 8288
+ 570 8289
+ 506 8290
+ 355 8291
= 8292 1
+ 304 8281
+ 496 8294
+ 355 8290
+ 506 8296
= 8297 656
= 8296 1
+ 304 8280
+ 502 8300
+ 355 8289
+ 570 8302
= 8303 677
= 8302 1
+ 304 8279
+ 504 8306
+ 355 8288
+ 571 8308
= 8309 691
= 8308 1
+ 304 8278
+ 505 8312
+ 355 8287
+ 572 8314
= 8315 698
= 8314 1
+ 304 8277
+ 508 8318
+ 355 8286
+ 574 8320
= 8321 719
= 8320 1
+ 304 8276
+ 509 8324
+ 355 8285
+ 575 8326
= 8327 726
= 8326 1
+ 304 8275
+ 511 8330
+ 355 8284
+ 577 8332
= 8333 740
spec 1439 305 1440
refl 8331
law 8336
subst 8334 8330 8173 8335 8337
spec 1466 8275 1467
subst 8329 8331 8174 8338 8339
refl 8325
law 8341
subst 8328 8324 8174 8340 8342
spec 1484 8276 1485
subst 8323 8325 8175 8343 8344
refl 8319
law 8346
subst 8322 8318 8175 8345 8347
spec 1493 8277 1494
subst 8317 8319 8176 8348 8349
refl 8313
law 8351
subst 8316 8312 8176 8350 8352
spec 1520 8278 1521
subst 8311 8313 8177 8353 8354
refl 8307
law 8356
subst 8310 8306 8177 8355 8357
spec 1529 8279 1530
subst 8305 8307 8178 8358 8359
refl 8301
law 8361
subst 8304 8300 8178 8360 8362
spec 1547 8280 1548
subst 8299 8301 8179 8363 8364
refl 8295
law 8366
subst 8298 8294 8179 8365 8367
spec 1574 8281 1575
subst 8293 8295 8180 8368 8369
+ 305 3469
+ 304 8371
+ 356 7544
+ 355 8373
= 8374 1404
= 8373 1
+ 305 3468
+ 496 8377
+ 356 7543
+ 506 8379
= 8380 656
= 8379 1
+ 305 3467
+ 502 8383
+ 356 7542
+ 570 8385
= 8386 677
= 8385 1
+ 305 3466
+ 504 8389
+ 356 7541
+ 571 8391
= 8392 691
= 8391 1
+ 305 3465
+ 505 8395
+ 356 3509
+ 572 8397
= 8398 698
= 8397 1
+ 305 3464
+ 508 8401
+ 356 3508
+ 574 8403
= 8404 719
= 8403 1
+ 305 3463
+ 509 8407
+ 356 3507
+ 575 8409
= 8410 726
= 8409 1
+ 305 514
+ 511 8413
+ 356 580
+ 577 8415
= 8416 740
spec 6427 514 6428
refl 8414
law 8419
subst 8417 8413 8275 8418 8420
spec 1769 514 1770
subst 8412 8414 8276 8421 8422
refl 8408
law 8424
subst 8411 8407 8276 8423 8425
spec 1787 3463 1788
subst 8406 8408 8277 8426 8427
refl 8402
law 8429
subst 8405 8401 8277 8428 8430
spec 1796 3464 1797
subst 8400 8402 8278 8431 8432
refl 8396
law 8434
subst 8399 8395 8278 8433 8435
spec 1823 3465 1824
subst 8394 8396 8279 8436 8437
refl 8390
law 8439
subst 8393 8389 8279 8438 8440
spec 1832 3466 1833
subst 8388 8390 8280 8441 8442
refl 8384
law 8444
subst 8387 8383 8280 8443 8445
spec 1850 3467 1851
subst 8382 8384 8281 8446 8447
refl 8378
law 8449
subst 8381 8377 8281 8448 8450
spec 1877 3468 1878
subst 8376 8378 8282 8451 8452
refl 8372
law 8454
subst 8375 8371 8282 8453 8455
spec 1895 3469 1901
subst 8274 8372 8283 8456 8457
subst 8274 8283 8180 8370 8458
refl 8270
law 8460
subst 8273 8269 8180 8459 8461
spec 1910 3469 1916
subst 8172 8270 8181 8462 8463
subst 8172 8181 8078 8268 8464
refl 8168
law 8466
subst 8171 8167 8078 8465 8467
spec 1925 3469 1931
subst 8070 8168 8079 8468 8469
subst 8070 8079 7960 8166 8470
refl 8066
law 8472
subst 8069 8065 7960 8471 8473
+ 7533 1
+ 579 1923
= 8475 8476
+ 4913 5
+ 8478 1
= 8479 4914
all 8480
spec 23 513 324
spec 8481 543 8482
spec 8477 3469 8483
subst 7953 8066 7961 8474 8484
subst 7953 7961 7843 8064 8485
refl 7949
law 8487
subst 7952 7948 7843 8486 8488
+ 7534 1
+ 578 8475
= 8490 8491
spec 4688 7524 4689
spec 8492 3469 8493
subst 7836 7949 7844 8489 8494
subst 7836 7844 7742 7947 8495
refl 7832
law 8497
subst 7835 7831 7742 8496 8498
+ 7535 1
+ 576 8490
= 8500 8501
spec 4702 7525 4703
spec 8502 3469 8503
subst 7736 7832 7743 8499 8504
subst 7736 7743 7674 7830 8505
refl 7732
law 8507
subst 7735 7731 7674 8506 8508
+ 7536 1
+ 514 8500
= 8510 8511
spec 4716 7526 4717
spec 8512 3469 8513
subst 7670 7732 7675 8509 8514
subst 7670 7675 7608 7730 8515
refl 7666
law 8517
subst 7669 7665 7608 8516 8518
+ 7537 1
+ 573 8510
= 8520 8521
spec 4730 7527 4731
spec 8522 3469 8523
subst 7604 7666 7609 8519 8524
subst 7604 7609 7574 7664 8525
refl 7600
law 8527
subst 7603 7599 7574 8526 8528
+ 7538 1
+ 510 8520
= 8530 8531
spec 4744 7528 4745
spec 8532 3469 8533
subst 7572 7600 7575 8529 8534
subst 7572 7575 7560 7598 8535
refl 7568
law 8537
subst 7571 7567 7560 8536 8538
+ 7539 1
+ 568 8530
= 8540 8541
spec 4758 7529 4759
spec 8542 3469 8543
subst 7559 7568 7561 8539 8544
subst 7559 7561 7547 7566 8545
refl 7555
law 8547
subst 7558 7554 7547 8546 8548
+ 7540 1
+ 567 8540
= 8550 8551
spec 4772 7530 4773
spec 8552 3469 8553
subst 7546 7555 7548 8549 8554
subst 7546 7548 6476 7553 8555
+ 7531 402
+ 7540 470
= 8558 8550
= 470 1
+ 3469 0
add0 3469
law 8562
+ 3469 401
+ 7544 469
+ 7544 1
= 8565 8566
= 469 1
* 1953 0
mul0 1953
law 8570
= 469 3473
refl 401
law 8573
subst 8572 339 1953 5201 8574
subst 8568 8569 0 8571 8575
refl 8564
law 8577
subst 8567 401 0 8576 8578
+ 1 469
= 470 8580
= 464 1
* 3469 51
* 7544 51
= 8584 1
* 496 51
* 3468 51
+ 8586 8587
* 7543 51
+ 4317 8589
= 8590 1
+ 496 8587
+ 506 8589
= 8593 656
= 8589 1
* 502 51
* 3467 51
+ 8596 8597
* 570 51
* 7542 51
+ 8599 8600
= 8601 1
+ 502 8597
+ 570 8600
= 8604 677
= 8600 1
* 504 51
* 3466 51
+ 8607 8608
* 571 51
* 7541 51
+ 8610 8611
= 8612 1
+ 504 8608
+ 571 8611
= 8615 691
= 8611 1
* 505 51
* 3465 51
+ 8618 8619
* 572 51
* 3509 51
+ 8621 8622
= 8623 1
+ 505 8619
+ 572 8622
= 8626 698
= 8622 1
* 508 51
* 3464 51
+ 8629 8630
* 574 51
* 3508 51
+ 8632 8633
= 8634 1
+ 508 8630
+ 574 8633
= 8637 719
= 8633 1
* 509 51
* 3463 51
+ 8640 8641
* 575 51
* 3507 51
+ 8643 8644
= 8645 1
+ 509 8641
+ 575 8644
= 8648 726
= 8644 1
* 511 51
+ 8651 4331
* 577 51
* 580 51
+ 8653 8654
= 8655 1
+ 511 4331
+ 577 8654
= 8658 740
spec 53 514 324
refl 8657
law 8661
subst 8659 4331 514 8660 8662
+ 1 8654
= 8655 8664
spec 53 511 324
refl 8652
law 8667
subst 8665 8651 511 8666 8668
subst 8656 8657 3463 8663 8669
* 3507 1
* 577 1
+ 8672 4427
= 8671 8673
* 3352 1
* 2462 1
+ 8676 56
= 8675 8677
all 8678
spec 77 511 324
spec 8679 514 8680
spec 8674 51 8681
subst 8650 8652 3463 8670 8682
refl 8647
law 8684
subst 8649 8641 3463 8683 8685
+ 1 8644
= 8645 8687
spec 53 509 324
refl 8642
law 8690
subst 8688 8640 509 8689 8691
subst 8646 8647 3464 8686 8692
* 3508 1
* 575 1
+ 8695 8671
= 8694 8696
* 3367 1
* 2347 1
+ 8699 56
= 8698 8700
all 8701
spec 77 509 324
spec 8702 3463 8703
spec 8697 51 8704
subst 8639 8642 3464 8693 8705
refl 8636
law 8707
subst 8638 8630 3464 8706 8708
+ 1 8633
= 8634 8710
spec 53 508 324
refl 8631
law 8713
subst 8711 8629 508 8712 8714
subst 8635 8636 3465 8709 8715
* 3509 1
* 574 1
+ 8718 8694
= 8717 8719
* 3382 1
* 2240 1
+ 8722 56
= 8721 8723
all 8724
spec 77 508 324
spec 8725 3464 8726
spec 8720 51 8727
subst 8628 8631 3465 8716 8728
refl 8625
law 8730
subst 8627 8619 3465 8729 8731
+ 1 8622
= 8623 8733
spec 53 505 324
refl 8620
law 8736
subst 8734 8618 505 8735 8737
subst 8624 8625 3466 8732 8738
* 7541 1
* 572 1
+ 8741 8717
= 8740 8742
* 3397 1
* 2151 1
+ 8745 56
= 8744 8746
all 8747
spec 77 505 324
spec 8748 3465 8749
spec 8743 51 8750
subst 8617 8620 3466 8739 8751
refl 8614
law 8753
subst 8616 8608 3466 8752 8754
+ 1 8611
= 8612 8756
spec 53 504 324
refl 8609
law 8759
subst 8757 8607 504 8758 8760
subst 8613 8614 3467 8755 8761
* 7542 1
* 571 1
+ 8764 8740
= 8763 8765
* 3412 1
* 2078 1
+ 8768 56
= 8767 8769
all 8770
spec 77 504 324
spec 8771 3466 8772
spec 8766 51 8773
subst 8606 8609 3467 8762 8774
refl 8603
law 8776
subst 8605 8597 3467 8775 8777
+ 1 8600
= 8601 8779
spec 53 502 324
refl 8598
law 8782
subst 8780 8596 502 8781 8783
subst 8602 8603 3468 8778 8784
* 7543 1
* 570 1
+ 8787 8763
= 8786 8788
* 3427 1
* 2014 1
+ 8791 56
= 8790 8792
all 8793
spec 77 502 324
spec 8794 3467 8795
spec 8789 51 8796
subst 8595 8598 3468 8785 8797
refl 8592
law 8799
subst 8594 8587 3468 8798 8800
+ 1 8589
= 8590 8802
spec 53 496 324
refl 8588
law 8805
subst 8803 8586 496 8804 8806
subst 8591 8592 3469 8801 8807
* 7544 1
* 506 1
+ 8810 8786
= 8809 8811
* 3442 1
+ 4446 56
= 8813 8814
all 8815
spec 77 496 324
spec 8816 3468 8817
spec 8812 51 8818
subst 8585 8588 3469 8808 8819
= 464 52
refl 400
law 8822
subst 8821 342 3469 4260 8823
subst 8582 8583 3469 8820 8824
refl 402
law 8826
subst 8581 400 3469 8825 8827
subst 8560 8564 8561 8579 8828
subst 8560 8561 3469 8563 8829
refl 8557
law 8831
subst 8559 402 3469 8830 8832
+ 1 470
= 471 8834
= 452 1
+ 513 6384
+ 512 8837
+ 510 8838
+ 507 8839
+ 506 306
+ 503 8841
+ 500 8842
+ 498 8843
+ 8840 8844
+ 579 6386
+ 578 8846
+ 576 8847
+ 514 8848
+ 573 357
+ 510 8850
+ 568 8851
+ 567 8852
+ 8849 8853
= 8854 1
+ 506 7526
+ 503 8856
+ 500 8857
+ 498 8858
+ 507 8859
+ 573 7535
+ 510 8861
+ 568 8862
+ 567 8863
+ 514 8864
= 8865 1
+ 507 8858
+ 498 8867
+ 514 8863
+ 567 8869
= 8870 663
= 8869 1
+ 507 8857
+ 500 8873
+ 514 8862
+ 568 8875
= 8876 670
= 8875 1
+ 507 8856
+ 503 8879
+ 514 8861
+ 510 8881
= 8882 684
+ 514 705
+ 573 712
= 8884 8885
spec 4632 506 4633
spec 8886 7526 8887
refl 8880
law 8889
subst 8883 8879 7528 8888 8890
+ 514 684
+ 510 712
= 8892 8893
spec 4632 503 4633
spec 8894 8856 8895
subst 8878 8880 7529 8891 8896
refl 8874
law 8898
subst 8877 8873 7529 8897 8899
+ 514 670
+ 568 712
= 8901 8902
spec 4632 500 4633
spec 8903 8857 8904
subst 8872 8874 7530 8900 8905
refl 8868
law 8907
subst 8871 8867 7530 8906 8908
+ 514 663
+ 567 712
= 8910 8911
spec 4632 498 4633
spec 8912 8858 8913
subst 8866 8868 7531 8909 8914
+ 8839 8844
+ 507 8916
+ 8848 8853
+ 514 8918
= 8919 712
= 8918 1
+ 506 7525
+ 503 8922
+ 500 8923
+ 498 8924
+ 510 8925
+ 573 7534
+ 510 8927
+ 568 8928
+ 567 8929
+ 576 8930
= 8931 1
+ 510 8924
+ 498 8933
+ 576 8929
+ 567 8935
= 8936 663
= 8935 1
+ 510 8923
+ 500 8939
+ 576 8928
+ 568 8941
= 8942 670
= 8941 1
+ 510 8922
+ 503 8945
+ 576 8927
+ 510 8947
= 8948 684
+ 576 705
+ 573 733
= 8950 8951
spec 4648 506 4649
spec 8952 7525 8953
refl 8946
law 8955
subst 8949 8945 8856 8954 8956
spec 4870 8922 4871
subst 8944 8946 8857 8957 8958
refl 8940
law 8960
subst 8943 8939 8857 8959 8961
+ 576 670
+ 568 733
= 8963 8964
spec 4648 500 4649
spec 8965 8923 8966
subst 8938 8940 8858 8962 8967
refl 8934
law 8969
subst 8937 8933 8858 8968 8970
spec 4879 8924 4880
subst 8932 8934 8859 8971 8972
+ 8838 8844
+ 510 8974
+ 8847 8853
+ 576 8976
= 8977 733
= 8976 1
+ 506 7524
+ 503 8980
+ 500 8981
+ 498 8982
+ 512 8983
+ 573 7533
+ 510 8985
+ 568 8986
+ 567 8987
+ 578 8988
= 8989 1
+ 512 8982
+ 498 8991
+ 578 8987
+ 567 8993
= 8994 663
= 8993 1
+ 512 8981
+ 500 8997
+ 578 8986
+ 568 8999
= 9000 670
= 8999 1
+ 512 8980
+ 503 9003
+ 578 8985
+ 510 9005
= 9006 684
+ 578 705
+ 573 747
= 9008 9009
spec 4667 506 4668
spec 9010 7524 9011
refl 9004
law 9013
subst 9007 9003 8922 9012 9014
+ 578 684
+ 510 747
= 9016 9017
spec 4667 503 4668
spec 9018 8980 9019
subst 9002 9004 8923 9015 9020
refl 8998
law 9022
subst 9001 8997 8923 9021 9023
+ 578 670
+ 568 747
= 9025 9026
spec 4667 500 4668
spec 9027 8981 9028
subst 8996 8998 8924 9024 9029
refl 8992
law 9031
subst 8995 8991 8924 9030 9032
+ 578 663
+ 567 747
= 9034 9035
spec 4667 498 4668
spec 9036 8982 9037
subst 8990 8992 8925 9033 9038
+ 8837 8844
+ 512 9040
+ 8846 8853
+ 578 9042
= 9043 747
= 9042 1
+ 506 543
+ 503 9046
+ 500 9047
+ 498 9048
+ 513 9049
+ 573 566
+ 510 9051
+ 568 9052
+ 567 9053
+ 579 9054
= 9055 1
+ 513 9048
+ 498 9057
+ 579 9053
+ 567 9059
= 9060 663
= 9059 1
+ 513 9047
+ 500 9063
+ 579 9052
+ 568 9065
= 9066 670
= 9065 1
+ 513 9046
+ 503 9069
+ 579 9051
+ 510 9071
= 9072 684
+ 579 705
+ 573 754
= 9074 9075
spec 4918 506 4919
spec 9076 543 9077
refl 9070
law 9079
subst 9073 9069 8980 9078 9080
spec 4928 9046 4929
subst 9068 9070 8981 9081 9082
refl 9064
law 9084
subst 9067 9063 8981 9083 9085
+ 579 670
+ 568 754
= 9087 9088
spec 4918 500 4919
spec 9089 9047 9090
subst 9062 9064 8982 9086 9091
refl 9058
law 9093
subst 9061 9057 8982 9092 9094
spec 4937 9048 4938
subst 9056 9058 8983 9095 9096
+ 6384 8844
+ 513 9098
+ 6386 8853
+ 579 9100
= 9101 754
= 9100 1
+ 506 542
+ 503 9104
+ 500 9105
+ 498 9106
+ 308 9107
+ 573 565
+ 510 9109
+ 568 9110
+ 567 9111
+ 307 9112
= 9113 1
+ 308 9106
+ 498 9115
+ 307 9111
+ 567 9117
= 9118 663
= 9117 1
+ 308 9105
+ 500 9121
+ 307 9110
+ 568 9123
= 9124 670
= 9123 1
+ 308 9104
+ 503 9127
+ 307 9109
+ 510 9129
= 9130 684
spec 837 542 838
refl 9128
law 9133
subst 9131 9127 9046 9132 9134
spec 864 9104 865
subst 9126 9128 9047 9135 9136
refl 9122
law 9138
subst 9125 9121 9047 9137 9139
spec 882 9105 883
subst 9120 9122 9048 9140 9141
refl 9116
law 9143
subst 9119 9115 9048 9142 9144
spec 891 9106 892
subst 9114 9116 9049 9145 9146
+ 307 8844
+ 308 9148
+ 358 8853
+ 307 9150
= 9151 758
= 9150 1
+ 307 8843
+ 498 9154
+ 358 8852
+ 567 9156
= 9157 663
= 9156 1
+ 307 8842
+ 500 9160
+ 358 8851
+ 568 9162
= 9163 670
= 9162 1
+ 307 8841
+ 503 9166
+ 358 8850
+ 510 9168
= 9169 684
spec 1167 306 1168
refl 9167
law 9172
subst 9170 9166 9104 9171 9173
spec 1194 8841 1195
subst 9165 9167 9105 9174 9175
refl 9161
law 9177
subst 9164 9160 9105 9176 9178
spec 1212 8842 1213
subst 9159 9161 9106 9179 9180
refl 9155
law 9182
subst 9158 9154 9106 9181 9183
spec 1221 8843 1222
subst 9153 9155 9107 9184 9185
refl 9149
law 9187
subst 9152 9148 9107 9186 9188
+ 6386 1
+ 307 762
= 9190 9191
spec 1929 307 1930
spec 9192 8844 9193
subst 9103 9149 9108 9189 9194
subst 9103 9108 9049 9147 9195
refl 9099
law 9197
subst 9102 9098 9049 9196 9198
+ 8846 1
+ 579 9190
= 9200 9201
spec 8481 6384 8482
spec 9202 8844 9203
subst 9045 9099 9050 9199 9204
subst 9045 9050 8983 9097 9205
refl 9041
law 9207
subst 9044 9040 8983 9206 9208
+ 8847 1
+ 578 9200
= 9210 9211
spec 4688 8837 4689
spec 9212 8844 9213
subst 8979 9041 8984 9209 9214
subst 8979 8984 8925 9039 9215
refl 8975
law 9217
subst 8978 8974 8925 9216 9218
+ 8848 1
+ 576 9210
= 9220 9221
spec 4702 8838 4703
spec 9222 8844 9223
subst 8921 8975 8926 9219 9224
subst 8921 8926 8859 8973 9225
refl 8917
law 9227
subst 8920 8916 8859 9226 9228
+ 8849 1
+ 514 9220
= 9230 9231
spec 4716 8839 4717
spec 9232 8844 9233
subst 8855 8917 8860 9229 9234
subst 8855 8860 7531 8915 9235
+ 8840 398
+ 8849 451
= 9238 9230
= 451 1
+ 506 304
+ 498 9241
+ 503 305
+ 500 9243
+ 9242 9244
+ 573 355
+ 567 9246
+ 510 356
+ 568 9248
+ 9247 9249
= 9250 1
+ 9241 9244
+ 498 9252
+ 9246 9249
+ 567 9254
= 9255 663
= 9254 1
+ 503 306
+ 500 9258
+ 506 9259
+ 510 357
+ 568 9261
+ 573 9262
= 9263 1
+ 506 9258
+ 500 9265
+ 573 9261
+ 568 9267
= 9268 670
spec 4822 306 4823
refl 9266
law 9271
subst 9269 9265 8842 9270 9272
+ 573 670
+ 568 705
= 9274 9275
spec 4617 500 4618
spec 9276 9258 9277
subst 9264 9266 8843 9273 9278
+ 304 9244
+ 506 9280
+ 355 9249
+ 573 9282
= 9283 705
= 9282 1
+ 304 9243
+ 500 9286
+ 355 9248
+ 568 9288
= 9289 670
spec 1538 305 1539
refl 9287
law 9292
subst 9290 9286 9258 9291 9293
spec 1556 9243 1557
subst 9285 9287 9259 9294 9295
refl 9281
law 9297
subst 9284 9280 9259 9296 9298
+ 9246 1
= 9300 1510
spec 4730 304 4731
spec 9301 9244 9302
subst 9257 9281 9260 9299 9303
subst 9257 9260 8843 9279 9304
refl 9253
law 9306
subst 9256 9252 8843 9305 9307
+ 9247 1
+ 567 9300
= 9309 9310
spec 4772 9241 4773
spec 9311 9244 9312
subst 9251 9253 8844 9308 9313
+ 9242 397
+ 9247 450
= 9316 9309
= 450 1
* 5893 292
* 5898 289
= 9320 1
* 5890 292
* 5892 292
+ 9322 9323
* 5895 289
* 5897 289
+ 9325 9326
= 9327 1
+ 500 9323
+ 568 9326
= 9330 670
= 9326 1
* 5891 292
+ 9333 305
* 5896 289
+ 9335 356
= 9336 6426
spec 5919 292 5920
refl 9334
law 9339
subst 9337 9333 503 9338 9340
spec 5928 292 5937
subst 9332 9334 9243 9341 9342
refl 9329
law 9344
subst 9331 9323 9243 9343 9345
+ 1 9326
= 9327 9347
spec 5947 292 5948
refl 9324
law 9350
subst 9348 9322 500 9349 9351
subst 9328 9329 9244 9346 9352
spec 5956 292 5965
subst 9321 9324 9244 9353 9354
= 450 3725
refl 397
law 9357
subst 9356 380 5893 6026 9358
subst 9318 9319 9244 9355 9359
refl 9315
law 9361
subst 9317 397 9244 9360 9362
+ 1 450
= 451 9364
= 445 1
* 5741 289
* 5745 299
= 9368 1
* 5738 289
* 5740 289
+ 9370 9371
* 5739 299
* 5744 299
+ 9373 9374
= 9375 1
+ 498 9371
+ 567 9374
= 9378 663
= 9374 1
+ 5751 304
* 5743 299
+ 9382 355
+ 1 355
= 9383 9384
spec 5768 289 5769
refl 9381
law 9387
subst 9385 5751 506 9386 9388
spec 5777 289 5786
subst 9380 9381 9241 9389 9390
refl 9377
law 9392
subst 9379 9371 9241 9391 9393
+ 1 9374
= 9375 9395
spec 5797 289 5798
refl 9372
law 9398
subst 9396 9370 498 9397 9399
subst 9376 9377 9242 9394 9400
spec 5806 289 5813
subst 9369 9372 9242 9401 9402
= 445 3755
refl 396
law 9405
subst 9404 385 5741 5879 9406
subst 9366 9367 9242 9403 9407
refl 398
law 9409
subst 9365 396 9242 9408 9410
subst 9240 9315 9245 9363 9411
subst 9240 9245 8844 9314 9412
refl 9237
law 9414
subst 9239 398 8844 9413 9415
+ 1 451
= 452 9417
= 441 1
+ 512 308
+ 507 9420
+ 513 307
+ 510 9422
+ 9421 9423
+ 578 307
+ 514 9425
+ 579 358
+ 576 9427
+ 9426 9428
= 9429 1
+ 9420 9423
+ 507 9431
+ 9425 9428
+ 514 9433
= 9434 712
= 9433 1
+ 510 8837
+ 512 9437
+ 578 733
+ 576 747
= 9439 9440
spec 4667 510 4668
spec 9441 8837 9442
+ 308 9423
+ 512 9444
+ 307 9428
+ 578 9446
= 9447 747
= 9446 1
+ 308 9422
+ 510 9450
+ 307 9427
+ 576 9452
= 9453 733
spec 774 307 775
refl 9451
law 9456
subst 9454 9450 8837 9455 9457
spec 801 9422 802
subst 9449 9451 9437 9458 9459
refl 9445
law 9461
subst 9448 9444 9437 9460 9462
+ 9425 1
= 9464 782
spec 4688 308 4689
spec 9465 9423 9466
subst 9436 9445 9438 9463 9467
subst 9436 9438 8839 9443 9468
refl 9432
law 9470
subst 9435 9431 8839 9469 9471
+ 9426 1
+ 514 9464
= 9473 9474
spec 4716 9420 4717
spec 9475 9423 9476
subst 9430 9432 8840 9472 9477
+ 9421 394
+ 9426 440
= 9480 9473
= 440 1
* 6246 298
* 6249 291
= 9484 1
* 6245 298
+ 4992 9486
* 6248 291
+ 5114 9488
= 9489 1
+ 510 9486
+ 576 9488
= 9492 733
= 9488 1
* 296 298
+ 5112 9495
* 349 291
+ 5115 9497
= 9498 1
+ 513 9495
+ 579 9497
= 9501 754
spec 6271 298 6272
refl 9500
law 9504
subst 9502 9495 307 9503 9505
+ 1 9497
= 9498 9507
refl 9496
law 9509
subst 9508 5112 513 5129 9510
subst 9499 9500 9422 9506 9511
spec 6285 298 6293
subst 9494 9496 9422 9512 9513
refl 9491
law 9515
subst 9493 9486 9422 9514 9516
+ 1 9488
= 9489 9518
refl 9487
law 9520
subst 9519 4992 510 5142 9521
subst 9490 9491 9423 9517 9522
spec 6307 298 6308
subst 9485 9487 9423 9523 9524
= 440 4167
refl 394
law 9527
subst 9526 369 6246 6360 9528
subst 9482 9483 9423 9525 9529
refl 9479
law 9531
subst 9481 394 9423 9530 9532
+ 1 440
= 441 9534
= 435 1
* 6115 295
* 6118 298
= 9538 1
* 6114 295
+ 5000 9540
* 6117 298
+ 4036 9542
= 9543 1
+ 507 9540
+ 514 9542
= 9546 712
= 9542 1
+ 5001 432
+ 5003 9495
= 9550 1
+ 512 432
+ 578 9495
= 9553 747
spec 6139 295 6140
refl 9552
law 9556
subst 9554 432 308 9555 9557
+ 1 9495
= 9550 9559
refl 9549
law 9561
subst 9560 5001 512 5017 9562
subst 9551 9552 9420 9558 9563
spec 6153 295 6161
subst 9548 9549 9420 9564 9565
refl 9545
law 9567
subst 9547 9540 9420 9566 9568
+ 1 9542
= 9543 9570
refl 9541
law 9572
subst 9571 5000 507 5030 9573
subst 9544 9545 9421 9569 9574
spec 6175 295 6176
subst 9539 9541 9421 9575 9576
= 435 3872
refl 393
law 9579
subst 9578 374 6115 6234 9580
subst 9536 9537 9421 9577 9581
refl 395
law 9583
subst 9535 393 9421 9582 9584
subst 9419 9479 9424 9533 9585
subst 9419 9424 8840 9478 9586
refl 399
law 9588
subst 9418 395 8840 9587 9589
subst 8836 9237 8845 9416 9590
subst 8836 8845 7531 9236 9591
refl 403
law 9593
subst 8835 399 7531 9592 9594
subst 7523 8557 7532 8833 9595
subst 7523 7532 6476 8556 9596
refl 7520
law 9598
subst 7522 403 6476 9597 9599
+ 1 471
= 472 9601
= 408 1
+ 546 1
+ 583 5
= 9605 1
+ 1 545
+ 297 9607
spec 2836 545 2837
+ 545 1
+ 297 9610
+ 582 5
+ 350 9612
= 9613 1066
= 9612 1
+ 1 544
+ 300 9616
spec 2993 544 2994
+ 544 1
+ 300 9619
+ 581 5
+ 351 9621
= 9622 1068
= 9621 1
+ 293 5763
spec 3150 290 3151
+ 293 1402
+ 290 3292
= 9628 1402
spec 3208 1 3209
refl 9627
law 9631
subst 9629 1402 5763 9630 9632
spec 3291 1 3297
subst 9624 9627 9625 9633 9634
subst 9624 9625 9616 9626 9635
refl 9620
law 9637
subst 9623 9619 9616 9636 9638
spec 3306 1 3312
subst 9615 9620 9617 9639 9640
subst 9615 9617 9607 9618 9641
refl 9611
law 9643
subst 9614 9610 9607 9642 9644
spec 3321 1 3327
subst 9606 9611 9608 9645 9646
subst 9606 9608 6460 9609 9647
= 408 13
= 353 1
+ 544 301
+ 581 352
= 9652 1
+ 300 290
+ 297 9654
+ 293 9655
+ 351 347
+ 350 9657
+ 290 9658
= 9659 1
+ 293 9654
+ 297 9661
+ 290 9657
+ 350 9663
= 9664 1066
+ 290 1068
+ 351 1402
= 9666 9667
spec 3078 300 3079
spec 9668 290 9669
refl 9662
law 9671
subst 9665 9661 545 9670 9672
+ 290 1066
+ 350 1402
= 9674 9675
spec 3078 297 3079
spec 9676 9654 9677
subst 9660 9662 546 9673 9678
+ 290 301
+ 293 9680
+ 347 352
+ 290 9682
= 9683 1402
= 9682 1
+ 290 300
+ 297 9686
+ 347 351
+ 350 9688
= 9689 1066
spec 3208 300 3209
refl 9687
law 9692
subst 9690 9686 9654 9691 9693
+ 347 1066
+ 350 3075
= 9695 9696
spec 3221 297 3222
spec 9697 300 9698
subst 9685 9687 9655 9694 9699
refl 9681
law 9701
subst 9684 9680 9655 9700 9702
spec 3291 301 3297
subst 9653 9681 9656 9703 9704
subst 9653 9656 546 9679 9705
+ 1 352
= 353 9707
refl 302
law 9709
subst 9708 294 544 5695 9710
subst 9650 9651 546 9706 9711
refl 303
law 9713
subst 9649 302 546 9712 9714
subst 9603 9604 6460 9648 9715
refl 405
law 9717
subst 9602 303 6460 9716 9718
subst 473 7520 6477 9600 9719
subst 473 6477 538 7519 9720
subst 473 538 474 6459 9721
subst 473 474 406 494 9722
mp 407 431 9723
intro 9724
+ 52 485
+ 483 9726
+ 464 3473
+ 452 9728
= 9727 9729
= 1 468
subst 9731 339 342 324 5199
+ 3755 481
+ 479 9733
+ 464 485
+ 9734 9735
+ 445 3725
+ 441 9737
+ 9738 9735
= 9736 9739
= 1 449
subst 9741 380 385 324 6024
+ 3872 478
+ 445 481
+ 9743 9744
+ 9745 9735
+ 435 4167
+ 9747 9744
+ 9748 9735
= 9746 9749
= 1 439
subst 9751 369 374 324 6358
+ 393 375
+ 396 386
+ 9753 9754
+ 400 390
+ 9755 9756
refl 9757
law 9758
subst 9750 374 369 9752 9759
subst 9740 385 380 9742 9760
subst 9730 342 339 9732 9761
mp 404 9725 9762
mp 311 365 9763
intro 9764
mp 364 324 9765
intro 9766
gen 9767
mp 345 324 9768
intro 9769
dne 9770
intro 9771
s 295
+ 9773 1
= 9774 298
imp 9775 86
all 9776
imp 9777 86
s 298
+ 9779 1
= 9780 291
imp 9781 86
all 9782
imp 9783 86
+ 461 1
= 9785 5
imp 9786 86
all 9787
imp 9788 86
+ 465 5890
+ 9790 1
* 5 291
+ 9792 462
= 9791 9793
imp 9794 86
all 9795
imp 9796 86
imp 9789 9797
imp 9784 9798
* 18 288
* 110 292
+ 9800 9801
s 291
+ 9803 1
= 9804 288
imp 9805 86
all 9806
imp 9807 86
* 17 288
+ 9809 9792
+ 9810 1
* 5 288
+ 9812 5895
= 9811 9813
imp 9814 86
all 9815
imp 9816 86
imp 105 9817
imp 9808 9818
all 9819
* 110 288
* 18 292
+ 9821 9822
= 243 292
imp 9824 86
all 9825
imp 9826 86
+ 4000 229
+ 9828 1
+ 3670 252
= 9829 9830
imp 9831 86
all 9832
imp 9833 86
imp 105 9834
imp 9827 9835
all 9836
all 9837
spec 262 295 324
spec 9838 124 9839
spec 9820 9823 9840
spec 9799 9802 9841
= 7 291
imp 9843 86
all 9844
imp 9845 86
+ 0 124
= 1 295
+ 0 295
= 1 9849
spec 3 124 324
refl 9847
law 9852
subst 9850 9847 124 9851 9853
refl 124
law 9855
subst 9848 124 9847 9854 9856
+ 0 298
s 9858
+ 9859 1
= 9860 5
imp 9861 86
all 9862
imp 9863 86
= 1 298
= 1 9858
spec 3 295 324
refl 9849
law 9868
subst 9866 9849 295 9867 9869
refl 295
law 9871
subst 9865 295 9849 9870 9872
subst 9864 9849 295 9873 324
subst 9846 9847 124 9857 9874
mp 9778 9842 9875
mp 335 9876 324
mp 346 9772 9877
intro 9878
s 289
+ 9880 1
= 9881 292
imp 9882 86
all 9883
imp 9884 86
s 299
+ 9886 1
= 9887 289
imp 9888 86
all 9889
imp 9890 86
+ 455 1
= 9892 5
imp 9893 86
all 9894
imp 9895 86
* 5 299
+ 459 9897
+ 9898 1
+ 3999 456
= 9899 9900
imp 9901 86
all 9902
imp 9903 86
imp 9896 9904
imp 9891 9905
s 296
+ 9907 1
= 9908 299
imp 9909 86
all 9910
imp 9911 86
* 5 296
+ 4007 9913
+ 9914 1
* 17 296
+ 9897 9916
= 9915 9917
imp 9918 86
all 9919
imp 9920 86
imp 105 9921
imp 9912 9922
all 9923
= 243 296
imp 9925 86
all 9926
imp 9927 86
+ 9916 229
+ 9929 1
+ 9913 252
= 9930 9931
imp 9932 86
all 9933
imp 9934 86
imp 105 9935
imp 9928 9936
all 9937
all 9938
spec 262 288 324
spec 9939 292 9940
spec 9924 110 9941
spec 9906 18 9942
= 7 289
imp 9944 86
all 9945
imp 9946 86
+ 292 0
= 1 289
+ 289 0
= 1 9950
add0 292
law 9952
refl 9948
law 9954
subst 9951 9948 292 9953 9955
refl 292
law 9957
subst 9949 292 9948 9956 9958
+ 299 0
s 9960
+ 9961 1
= 9962 5
imp 9963 86
all 9964
imp 9965 86
+ 288 0
= 1 292
= 1 9948
add0 288
law 9970
refl 9967
law 9972
subst 9969 9967 288 9971 9973
refl 288
law 9975
subst 9968 288 9967 9974 9976
subst 9966 9967 288 9977 324
subst 9947 9948 292 9959 9978
mp 9885 9943 9979
mp 321 9980 324
mp 335 9879 9981
intro 9982
mp 323 324 9983
intro 324
imp 9904 9896
imp 9891 9986
imp 9921 105
imp 9912 9988
all 9989
imp 9935 105
imp 9928 9991
all 9992
all 9993
spec 268 288 324
spec 9994 292 9995
spec 9990 110 9996
spec 9987 18 9997
mp 9885 9998 9979
mp 335 9999 324
mp 321 9985 10000
intro 10001
imp 9797 9789
imp 9784 10003
imp 9817 105
imp 9808 10005
all 10006
imp 9834 105
imp 9827 10008
all 10009
all 10010
spec 268 295 324
spec 10011 124 10012
spec 10007 9823 10013
spec 10004 9802 10014
mp 9778 10015 9875
mp 346 10016 324
mp 335 10002 10017
intro 10018
+ 467 1
= 10020 463
imp 10021 86
all 10022
imp 10023 86
spec 10022 1 324
+ 394 393
+ 397 396
+ 10026 10027
* 303 51
* 310 0
+ 10029 10030
+ 10028 10031
+ 375 370
+ 386 381
+ 10033 10034
* 310 51
* 303 0
+ 10036 10037
+ 10035 10038
= 10032 10039
+ 339 10039
+ 342 10039
= 10041 10042
+ 468 1
+ 463 1
= 10044 10045
= 468 463
imp 10046 10047
+ 298 109
* 10049 299
+ 295 124
* 10051 296
+ 10050 10052
* 10053 288
* 10051 299
* 10049 296
+ 10055 10056
* 10057 291
+ 10054 10058
+ 10059 17
+ 10060 1
= 10061 8
= 10060 5
imp 10062 10063
all 10064
spec 40 339 324
spec 10065 342 10066
spec 10048 10039 10067
mp 10043 10068 324
intro 10069
+ 478 477
+ 481 480
+ 10071 10072
* 360 51
* 408 0
+ 10074 10075
+ 10073 10076
+ 468 10077
= 10078 1
+ 342 10032
+ 463 10077
= 10045 10081
+ 440 435
+ 450 445
+ 10083 10084
* 408 51
* 360 0
+ 10086 10087
+ 10085 10088
= 1 10089
refl 10032
law 10091
subst 10090 10032 10039 324 10092
refl 10042
law 10094
subst 10082 10039 10032 10093 10095
+ 463 10089
= 1 10097
= 10097 1
+ 513 521
+ 512 10100
+ 510 10101
+ 507 10102
+ 506 10103
+ 503 10104
+ 500 10105
+ 498 10106
+ 1 10107
+ 3469 10108
+ 307 626
+ 579 10110
+ 578 10111
+ 576 10112
+ 514 10113
+ 573 10114
+ 510 10115
+ 568 10116
+ 567 10117
+ 5 10118
+ 7544 10119
= 10120 1
+ 1 536
+ 496 10122
spec 1976 536 1982
+ 3468 10108
+ 496 10125
+ 7543 10119
+ 506 10127
= 10128 656
= 10127 1
+ 500 533
+ 498 10131
+ 1 10132
+ 502 10133
+ 580 10110
+ 579 10135
+ 578 10136
+ 577 10137
+ 576 10138
+ 575 10139
+ 574 10140
+ 514 10141
+ 573 10142
+ 572 10143
+ 571 10144
+ 510 10145
+ 568 10146
+ 567 10147
+ 5 10148
+ 570 10149
= 10150 1
+ 502 10132
+ 1 10152
+ 570 10148
+ 5 10154
= 10155 8
= 10154 1
+ 502 10131
+ 498 10158
+ 570 10147
+ 567 10160
= 10161 663
spec 2012 533 2021
refl 10159
law 10164
subst 10162 10158 535 10163 10165
spec 2028 10131 2029
subst 10157 10159 536 10166 10167
refl 10153
law 10169
subst 10156 10152 536 10168 10170
spec 2037 10132 2038
subst 10151 10153 10122 10171 10172
+ 3467 10108
+ 502 10174
+ 7542 10119
+ 570 10176
= 10177 677
= 10176 1
+ 503 531
+ 500 10180
+ 498 10181
+ 1 10182
+ 504 10183
+ 510 10144
+ 568 10185
+ 567 10186
+ 5 10187
+ 571 10188
= 10189 1
+ 504 10182
+ 1 10191
+ 571 10187
+ 5 10193
= 10194 8
= 10193 1
+ 504 10181
+ 498 10197
+ 571 10186
+ 567 10199
= 10200 663
= 10199 1
+ 504 10180
+ 500 10203
+ 571 10185
+ 568 10205
= 10206 670
spec 2077 531 2085
refl 10204
law 10209
subst 10207 10203 533 10208 10210
spec 2092 10180 2093
subst 10202 10204 10131 10211 10212
refl 10198
law 10214
subst 10201 10197 10131 10213 10215
spec 2101 10181 2102
subst 10196 10198 10132 10216 10217
refl 10192
law 10219
subst 10195 10191 10132 10218 10220
spec 2110 10182 2111
subst 10190 10192 10133 10221 10222
+ 3466 10108
+ 504 10224
+ 7541 10119
+ 571 10226
= 10227 691
= 10226 1
+ 503 530
+ 500 10230
+ 498 10231
+ 1 10232
+ 505 10233
+ 510 10143
+ 568 10235
+ 567 10236
+ 5 10237
+ 572 10238
= 10239 1
+ 505 10232
+ 1 10241
+ 572 10237
+ 5 10243
= 10244 8
= 10243 1
+ 505 10231
+ 498 10247
+ 572 10236
+ 567 10249
= 10250 663
= 10249 1
+ 505 10230
+ 500 10253
+ 572 10235
+ 568 10255
= 10256 670
spec 2150 530 2158
refl 10254
law 10259
subst 10257 10253 10180 10258 10260
spec 2165 10230 2166
subst 10252 10254 10181 10261 10262
refl 10248
law 10264
subst 10251 10247 10181 10263 10265
spec 2174 10231 2175
subst 10246 10248 10182 10266 10267
refl 10242
law 10269
subst 10245 10241 10182 10268 10270
spec 2183 10232 2184
subst 10240 10242 10183 10271 10272
+ 3465 10108
+ 505 10274
+ 3509 10119
+ 572 10276
= 10277 698
= 10276 1
+ 507 527
+ 506 10280
+ 503 10281
+ 500 10282
+ 498 10283
+ 1 10284
+ 508 10285
+ 514 10140
+ 573 10287
+ 510 10288
+ 568 10289
+ 567 10290
+ 5 10291
+ 574 10292
= 10293 1
+ 508 10284
+ 1 10295
+ 574 10291
+ 5 10297
= 10298 8
= 10297 1
+ 508 10283
+ 498 10301
+ 574 10290
+ 567 10303
= 10304 663
= 10303 1
+ 508 10282
+ 500 10307
+ 574 10289
+ 568 10309
= 10310 670
= 10309 1
+ 508 10281
+ 503 10313
+ 574 10288
+ 510 10315
= 10316 684
= 10315 1
+ 508 10280
+ 506 10319
+ 574 10287
+ 573 10321
= 10322 705
spec 2239 527 2247
refl 10320
law 10325
subst 10323 10319 529 10324 10326
spec 2254 10280 2255
subst 10318 10320 530 10327 10328
refl 10314
law 10330
subst 10317 10313 530 10329 10331
spec 2263 10281 2264
subst 10312 10314 10230 10332 10333
refl 10308
law 10335
subst 10311 10307 10230 10334 10336
spec 2272 10282 2273
subst 10306 10308 10231 10337 10338
refl 10302
law 10340
subst 10305 10301 10231 10339 10341
spec 2281 10283 2282
subst 10300 10302 10232 10342 10343
refl 10296
law 10345
subst 10299 10295 10232 10344 10346
spec 2290 10284 2291
subst 10294 10296 10233 10347 10348
+ 3464 10108
+ 508 10350
+ 3508 10119
+ 574 10352
= 10353 719
= 10352 1
+ 507 526
+ 506 10356
+ 503 10357
+ 500 10358
+ 498 10359
+ 1 10360
+ 509 10361
+ 514 10139
+ 573 10363
+ 510 10364
+ 568 10365
+ 567 10366
+ 5 10367
+ 575 10368
= 10369 1
+ 509 10360
+ 1 10371
+ 575 10367
+ 5 10373
= 10374 8
= 10373 1
+ 509 10359
+ 498 10377
+ 575 10366
+ 567 10379
= 10380 663
= 10379 1
+ 509 10358
+ 500 10383
+ 575 10365
+ 568 10385
= 10386 670
= 10385 1
+ 509 10357
+ 503 10389
+ 575 10364
+ 510 10391
= 10392 684
= 10391 1
+ 509 10356
+ 506 10395
+ 575 10363
+ 573 10397
= 10398 705
spec 2346 526 2354
refl 10396
law 10401
subst 10399 10395 10280 10400 10402
spec 2361 10356 2362
subst 10394 10396 10281 10403 10404
refl 10390
law 10406
subst 10393 10389 10281 10405 10407
spec 2370 10357 2371
subst 10388 10390 10282 10408 10409
refl 10384
law 10411
subst 10387 10383 10282 10410 10412
spec 2379 10358 2380
subst 10382 10384 10283 10413 10414
refl 10378
law 10416
subst 10381 10377 10283 10415 10417
spec 2388 10359 2389
subst 10376 10378 10284 10418 10419
refl 10372
law 10421
subst 10375 10371 10284 10420 10422
spec 2397 10360 2398
subst 10370 10372 10285 10423 10424
+ 3463 10108
+ 509 10426
+ 3507 10119
+ 575 10428
= 10429 726
= 10428 1
+ 510 524
+ 507 10432
+ 506 10433
+ 503 10434
+ 500 10435
+ 498 10436
+ 1 10437
+ 511 10438
+ 576 10137
+ 514 10440
+ 573 10441
+ 510 10442
+ 568 10443
+ 567 10444
+ 5 10445
+ 577 10446
= 10447 1
+ 511 10437
+ 1 10449
+ 577 10445
+ 5 10451
= 10452 8
= 10451 1
+ 511 10436
+ 498 10455
+ 577 10444
+ 567 10457
= 10458 663
= 10457 1
+ 511 10435
+ 500 10461
+ 577 10443
+ 568 10463
= 10464 670
= 10463 1
+ 511 10434
+ 503 10467
+ 577 10442
+ 510 10469
= 10470 684
= 10469 1
+ 511 10433
+ 506 10473
+ 577 10441
+ 573 10475
= 10476 705
= 10475 1
+ 511 10432
+ 507 10479
+ 577 10440
+ 514 10481
= 10482 712
spec 2461 524 2469
refl 10480
law 10485
subst 10483 10479 526 10484 10486
spec 2476 10432 2477
subst 10478 10480 10356 10487 10488
refl 10474
law 10490
subst 10477 10473 10356 10489 10491
spec 2485 10433 2486
subst 10472 10474 10357 10492 10493
refl 10468
law 10495
subst 10471 10467 10357 10494 10496
spec 2494 10434 2495
subst 10466 10468 10358 10497 10498
refl 10462
law 10500
subst 10465 10461 10358 10499 10501
spec 2503 10435 2504
subst 10460 10462 10359 10502 10503
refl 10456
law 10505
subst 10459 10455 10359 10504 10506
spec 2512 10436 2513
subst 10454 10456 10360 10507 10508
refl 10450
law 10510
subst 10453 10449 10360 10509 10511
spec 2521 10437 2522
subst 10448 10450 10361 10512 10513
+ 514 10108
+ 511 10515
+ 580 10119
+ 577 10517
= 10518 740
= 10517 1
+ 514 10107
+ 1 10521
+ 580 10118
+ 5 10523
= 10524 8
= 10523 1
+ 514 10106
+ 498 10527
+ 580 10117
+ 567 10529
= 10530 663
= 10529 1
+ 514 10105
+ 500 10533
+ 580 10116
+ 568 10535
= 10536 670
= 10535 1
+ 514 10104
+ 503 10539
+ 580 10115
+ 510 10541
= 10542 684
= 10541 1
+ 514 10103
+ 506 10545
+ 580 10114
+ 573 10547
= 10548 705
= 10547 1
+ 514 10102
+ 507 10551
+ 580 10113
+ 514 10553
= 10554 712
= 10553 1
+ 514 10101
+ 510 10557
+ 580 10112
+ 576 10559
= 10560 733
= 10559 1
+ 514 10100
+ 512 10563
+ 580 10111
+ 578 10565
= 10566 747
spec 2601 521 2609
refl 10564
law 10569
subst 10567 10563 523 10568 10570
spec 2616 10100 2617
subst 10562 10564 524 10571 10572
refl 10558
law 10574
subst 10561 10557 524 10573 10575
spec 2625 10101 2626
subst 10556 10558 10432 10576 10577
refl 10552
law 10579
subst 10555 10551 10432 10578 10580
spec 2634 10102 2635
subst 10550 10552 10433 10581 10582
refl 10546
law 10584
subst 10549 10545 10433 10583 10585
spec 2643 10103 2644
subst 10544 10546 10434 10586 10587
refl 10540
law 10589
subst 10543 10539 10434 10588 10590
spec 2652 10104 2653
subst 10538 10540 10435 10591 10592
refl 10534
law 10594
subst 10537 10533 10435 10593 10595
spec 2661 10105 2662
subst 10532 10534 10436 10596 10597
refl 10528
law 10599
subst 10531 10527 10436 10598 10600
spec 2670 10106 2671
subst 10526 10528 10437 10601 10602
refl 10522
law 10604
subst 10525 10521 10437 10603 10605
spec 2679 10107 2680
subst 10520 10522 10438 10606 10607
refl 10516
law 10609
subst 10519 10515 10438 10608 10610
+ 3507 1
+ 577 756
= 10612 10613
spec 3355 514 3356
spec 10614 10108 10615
subst 10431 10516 10439 10611 10616
subst 10431 10439 10361 10514 10617
refl 10427
law 10619
subst 10430 10426 10361 10618 10620
+ 3508 1
+ 575 10612
= 10622 10623
spec 3370 3463 3371
spec 10624 10108 10625
subst 10355 10427 10362 10621 10626
subst 10355 10362 10285 10425 10627
refl 10351
law 10629
subst 10354 10350 10285 10628 10630
+ 3509 1
+ 574 10622
= 10632 10633
spec 3385 3464 3386
spec 10634 10108 10635
subst 10279 10351 10286 10631 10636
subst 10279 10286 10233 10349 10637
refl 10275
law 10639
subst 10278 10274 10233 10638 10640
+ 7541 1
+ 572 10632
= 10642 10643
spec 3400 3465 3401
spec 10644 10108 10645
subst 10229 10275 10234 10641 10646
subst 10229 10234 10183 10273 10647
refl 10225
law 10649
subst 10228 10224 10183 10648 10650
+ 7542 1
+ 571 10642
= 10652 10653
spec 3415 3466 3416
spec 10654 10108 10655
subst 10179 10225 10184 10651 10656
subst 10179 10184 10133 10223 10657
refl 10175
law 10659
subst 10178 10174 10133 10658 10660
+ 7543 1
+ 570 10652
= 10662 10663
spec 3430 3467 3431
spec 10664 10108 10665
subst 10130 10175 10134 10661 10666
subst 10130 10134 10122 10173 10667
refl 10126
law 10669
subst 10129 10125 10122 10668 10670
+ 506 10662
= 8566 10672
spec 3445 3468 3446
spec 10673 10108 10674
subst 10121 10126 10123 10671 10675
subst 10121 10123 538 10124 10676
+ 3469 10032
+ 7544 10089
= 10679 8566
= 10089 1
+ 7531 6460
+ 7540 6478
= 10683 1
+ 1 10106
+ 498 10685
spec 4559 10106 4566
+ 7530 6460
+ 498 10688
+ 7539 6478
+ 567 10690
= 10691 663
= 10690 1
+ 1 10105
+ 500 10694
spec 4578 10105 4585
+ 7529 6460
+ 500 10697
+ 7538 6478
+ 568 10699
= 10700 670
= 10699 1
+ 1 10104
+ 503 10703
spec 4597 10104 4603
+ 7528 6460
+ 503 10706
+ 7537 6478
+ 510 10708
= 10709 684
= 10708 1
+ 1 10103
+ 506 10712
spec 1979 10103 4619
+ 7527 6460
+ 506 10715
+ 7536 6478
+ 573 10717
= 10718 705
= 10717 1
+ 1 10102
+ 507 10721
spec 4631 10102 4634
+ 7526 6460
+ 507 10724
+ 7535 6478
+ 514 10726
= 10727 712
= 10726 1
+ 1 10101
+ 510 10730
spec 4600 10101 4650
+ 7525 6460
+ 510 10733
+ 7534 6478
+ 576 10735
= 10736 733
= 10735 1
+ 1 10100
+ 512 10739
spec 4662 10100 4669
+ 7524 6460
+ 512 10742
+ 7533 6478
+ 578 10744
= 10745 747
= 10744 1
+ 1 521
+ 513 10748
+ 579 8
+ 5 754
= 10750 10751
spec 4918 1 4919
spec 10752 521 10753
+ 543 6460
+ 513 10755
+ 566 6478
+ 579 10757
= 10758 754
= 10757 1
+ 1 520
+ 308 10761
spec 909 520 910
+ 542 6460
+ 308 10764
+ 565 6478
+ 307 10766
= 10767 758
= 10766 1
+ 1 920
+ 307 10770
+ 5 940
+ 358 10772
= 10773 1
+ 1 1056
+ 5 1058
= 10776 8
refl 10775
law 10778
subst 10777 1056 520 1089 10779
spec 764 920 1237
subst 10774 10775 10761 10780 10781
+ 306 6460
+ 307 10783
+ 357 6478
+ 358 10785
= 10786 762
= 10785 1
+ 1 1248
+ 304 10789
+ 5 1269
+ 355 10791
= 10792 1
+ 1 1385
+ 5 1387
= 10795 8
refl 10794
law 10797
subst 10796 1385 920 1433 10798
spec 1583 1248 1584
subst 10793 10794 10770 10799 10800
+ 305 6460
+ 304 10802
+ 356 6478
+ 355 10804
= 10805 1404
= 10804 1
+ 1 1689
+ 5 1691
= 10809 8
refl 10808
law 10811
subst 10810 1689 1248 1736 10812
spec 1886 546 1887
subst 10807 10808 10789 10813 10814
refl 10803
law 10816
subst 10806 10802 10789 10815 10817
spec 1895 6460 1901
subst 10788 10803 10790 10818 10819
subst 10788 10790 10770 10801 10820
refl 10784
law 10822
subst 10787 10783 10770 10821 10823
spec 1910 6460 1916
subst 10769 10784 10771 10824 10825
subst 10769 10771 10761 10782 10826
refl 10765
law 10828
subst 10768 10764 10761 10827 10829
spec 1925 6460 1931
subst 10760 10765 10762 10830 10831
subst 10760 10762 10748 10763 10832
refl 10756
law 10834
subst 10759 10755 10748 10833 10835
spec 8477 6460 8483
subst 10747 10756 10749 10836 10837
subst 10747 10749 10739 10754 10838
refl 10743
law 10840
subst 10746 10742 10739 10839 10841
spec 8492 6460 8493
subst 10738 10743 10740 10842 10843
subst 10738 10740 10730 10741 10844
refl 10734
law 10846
subst 10737 10733 10730 10845 10847
spec 8502 6460 8503
subst 10729 10734 10731 10848 10849
subst 10729 10731 10721 10732 10850
refl 10725
law 10852
subst 10728 10724 10721 10851 10853
spec 8512 6460 8513
subst 10720 10725 10722 10854 10855
subst 10720 10722 10712 10723 10856
refl 10716
law 10858
subst 10719 10715 10712 10857 10859
spec 8522 6460 8523
subst 10711 10716 10713 10860 10861
subst 10711 10713 10703 10714 10862
refl 10707
law 10864
subst 10710 10706 10703 10863 10865
spec 8532 6460 8533
subst 10702 10707 10704 10866 10867
subst 10702 10704 10694 10705 10868
refl 10698
law 10870
subst 10701 10697 10694 10869 10871
spec 8542 6460 8543
subst 10693 10698 10695 10872 10873
subst 10693 10695 10685 10696 10874
refl 10689
law 10876
subst 10692 10688 10685 10875 10877
spec 8552 6460 8553
subst 10684 10689 10686 10878 10879
subst 10684 10686 10108 10687 10880
+ 7531 10031
+ 7540 10088
= 10883 8550
= 10088 1
+ 6460 0
add0 6460
law 10887
+ 6460 10030
+ 6478 10087
= 10890 7513
= 10087 1
* 543 0
mul0 543
law 10894
= 10087 3473
refl 10030
law 10897
subst 10896 310 543 6453 10898
subst 10892 10893 0 10895 10899
refl 10889
law 10901
subst 10891 10030 0 10900 10902
+ 1 10087
= 10088 10904
= 10086 1
* 6460 51
* 6478 51
= 10908 1
* 546 51
+ 52 10910
* 583 51
+ 4276 10912
= 10913 1
+ 1 10910
+ 5 10912
= 10916 8
= 10912 1
* 297 51
* 545 51
+ 10919 10920
* 350 51
* 582 51
+ 10922 10923
= 10924 1
+ 297 10920
+ 350 10923
= 10927 1066
= 10923 1
* 300 51
* 544 51
+ 10930 10931
* 351 51
* 581 51
+ 10933 10934
= 10935 1
+ 300 10931
+ 351 10934
= 10938 1068
= 10934 1
* 293 51
* 290 51
+ 10941 10942
* 347 51
+ 10942 10944
= 10945 1
+ 293 10942
+ 290 10944
= 10948 1402
spec 53 290 324
refl 10947
law 10951
subst 10949 10942 290 10950 10952
+ 1 10944
= 10945 10954
spec 53 293 324
refl 10943
law 10957
subst 10955 10941 293 10956 10958
subst 10946 10947 544 10953 10959
* 581 1
* 290 1
* 347 1
+ 10962 10963
= 10961 10964
* 3292 1
+ 10963 56
= 10966 10967
all 10968
spec 77 293 324
spec 10969 290 10970
spec 10965 51 10971
subst 10940 10943 544 10960 10972
refl 10937
law 10974
subst 10939 10931 544 10973 10975
+ 1 10934
= 10935 10977
spec 53 300 324
refl 10932
law 10980
subst 10978 10930 300 10979 10981
subst 10936 10937 545 10976 10982
* 582 1
* 351 1
+ 10985 10961
= 10984 10986
* 3307 1
* 418 1
+ 10989 56
= 10988 10990
all 10991
spec 77 300 324
spec 10992 544 10993
spec 10987 51 10994
subst 10929 10932 545 10983 10995
refl 10926
law 10997
subst 10928 10920 545 10996 10998
+ 1 10923
= 10924 11000
spec 53 297 324
refl 10921
law 11003
subst 11001 10919 297 11002 11004
subst 10925 10926 546 10999 11005
* 583 1
* 350 1
+ 11008 10984
= 11007 11009
* 3322 1
* 417 1
+ 11012 56
= 11011 11013
all 11014
spec 77 297 324
spec 11015 545 11016
spec 11010 51 11017
subst 10918 10921 546 11006 11018
refl 10915
law 11020
subst 10917 10910 546 11019 11021
+ 1 10912
= 10913 11023
refl 10911
law 11025
subst 11024 52 1 4538 11026
subst 10914 10915 6460 11022 11027
* 6478 1
+ 56 11007
= 11029 11030
spec 76 546 4546
spec 11031 51 11032
subst 10909 10911 6460 11028 11033
= 10086 52
refl 10029
law 11036
subst 11035 303 6460 9716 11037
subst 10906 10907 6460 11034 11038
refl 10031
law 11040
subst 10905 10029 6460 11039 11041
subst 10885 10889 10886 10903 11042
subst 10885 10886 6460 10888 11043
refl 10882
law 11045
subst 10884 10031 6460 11044 11046
+ 1 10088
= 10089 11048
= 10085 1
+ 8840 10027
+ 8849 10084
= 11052 9230
= 10084 1
+ 9244 9242
+ 9249 9247
= 11056 1
+ 498 8842
+ 500 11058
spec 4799 8842 4800
+ 9243 9242
+ 500 11061
+ 9248 9247
+ 568 11063
= 11064 670
= 11063 1
+ 498 8841
+ 503 11067
+ 510 663
+ 567 684
= 11069 11070
spec 4601 498 4602
spec 11071 8841 11072
+ 305 9242
+ 503 11074
+ 356 9247
+ 510 11076
= 11077 684
= 11076 1
+ 305 9241
+ 498 11080
+ 356 9246
+ 567 11082
= 11083 663
= 11082 1
+ 305 304
+ 506 11086
+ 356 355
+ 573 11088
= 11089 705
spec 6427 304 6428
refl 11087
law 11092
subst 11090 11086 306 11091 11093
spec 1814 304 1815
subst 11085 11087 8841 11094 11095
refl 11081
law 11097
subst 11084 11080 8841 11096 11098
spec 1868 9241 1869
subst 11079 11081 11067 11099 11100
refl 11075
law 11102
subst 11078 11074 11067 11101 11103
+ 9248 1
= 11105 1840
spec 4744 305 4745
spec 11106 9242 11107
subst 11066 11075 11068 11104 11108
subst 11066 11068 11058 11073 11109
refl 11062
law 11111
subst 11065 11061 11058 11110 11112
+ 9249 1
+ 568 11105
= 11114 11115
spec 4758 9243 4759
spec 11116 9242 11117
subst 11057 11062 11059 11113 11118
subst 11057 11059 8844 11060 11119
+ 9244 396
+ 9249 445
= 11122 11114
refl 11121
law 11124
subst 11123 396 9242 9408 11125
+ 1 445
= 10084 11127
refl 10027
law 11129
subst 11128 397 9244 9360 11130
subst 11054 11121 11055 11126 11131
subst 11054 11055 8844 11120 11132
refl 11051
law 11134
subst 11053 10027 8844 11133 11135
+ 1 10084
= 10085 11137
= 10083 1
+ 9423 9421
+ 9428 9426
= 11141 1
+ 507 8838
+ 510 11143
spec 4862 8838 4863
+ 9422 9421
+ 510 11146
+ 9427 9426
+ 576 11148
= 11149 733
= 11148 1
+ 512 6384
+ 507 11152
+ 513 11153
+ 578 6386
+ 514 11155
+ 579 11156
= 11157 1
+ 513 11152
+ 507 11159
+ 579 11155
+ 514 11161
= 11162 712
+ 579 747
= 11164 4684
spec 4918 512 4919
spec 11165 6384 11166
refl 11160
law 11168
subst 11163 11159 8838 11167 11169
spec 4912 11152 4920
subst 11158 11160 11143 11170 11171
+ 307 9421
+ 513 11173
+ 358 9426
+ 579 11175
= 11176 754
= 11175 1
+ 307 9420
+ 507 11179
+ 358 9425
+ 514 11181
= 11182 712
= 11181 1
+ 512 309
+ 578 359
= 11186 747
refl 11185
law 11188
subst 11187 309 6384 6449 11189
spec 1113 308 1114
subst 11184 11185 11152 11190 11191
refl 11180
law 11193
subst 11183 11179 11152 11192 11194
spec 1158 9420 1159
subst 11178 11180 11153 11195 11196
refl 11174
law 11198
subst 11177 11173 11153 11197 11199
+ 9427 1
= 11201 1103
spec 8481 307 8482
spec 11202 9421 11203
subst 11151 11174 11154 11200 11204
subst 11151 11154 11143 11172 11205
refl 11147
law 11207
subst 11150 11146 11143 11206 11208
+ 9428 1
+ 576 11201
= 11210 11211
spec 4702 9422 4703
spec 11212 9421 11213
subst 11142 11147 11144 11209 11214
subst 11142 11144 8840 11145 11215
+ 9423 393
+ 9428 435
= 11218 11210
refl 11217
law 11220
subst 11219 393 9421 9582 11221
+ 1 435
= 10083 11223
refl 10026
law 11225
subst 11224 394 9423 9530 11226
subst 11139 11217 11140 11222 11227
subst 11139 11140 8840 11216 11228
refl 10028
law 11230
subst 11138 10026 8840 11229 11231
subst 11050 11051 8845 11136 11232
subst 11050 8845 7531 9236 11233
subst 11049 10028 7531 11234 10092
subst 10681 10882 10682 11047 11235
subst 10681 10682 10108 10881 11236
refl 10678
law 11238
subst 10680 10032 10108 11237 11239
+ 1 10089
= 10097 11241
refl 10080
law 11243
subst 11242 342 3469 4260 11244
subst 10099 10678 10109 11240 11245
subst 10099 10109 538 10677 11246
subst 10098 10080 538 11247 11244
+ 511 522
+ 509 11249
+ 508 11250
+ 505 11251
+ 504 11252
+ 502 11253
+ 496 11254
+ 1953 11255
+ 577 10135
+ 575 11257
+ 574 11258
+ 572 11259
+ 571 11260
+ 570 11261
+ 506 11262
+ 1969 11263
= 11264 1
+ 1952 11255
+ 1 11266
+ 1968 11263
+ 5 11268
= 11269 8
= 11268 1
+ 496 535
+ 498 11272
spec 7551 535 7552
+ 1951 11255
+ 498 11275
+ 1967 11263
+ 567 11277
= 11278 663
= 11277 1
+ 496 534
+ 500 11281
spec 7564 534 7565
+ 1950 11255
+ 500 11284
+ 1966 11263
+ 568 11286
= 11287 670
= 11286 1
+ 502 532
+ 496 11290
+ 503 11291
+ 570 10145
+ 506 11293
+ 510 11294
= 11295 1
+ 503 11290
+ 496 11297
+ 510 11293
+ 506 11299
= 11300 656
spec 7587 532 7588
refl 11298
law 11303
subst 11301 11297 534 11302 11304
spec 7595 11290 7596
subst 11296 11298 11281 11305 11306
+ 1949 11255
+ 503 11308
+ 1965 11263
+ 510 11310
= 11311 684
= 11310 1
+ 505 529
+ 504 11314
+ 502 11315
+ 496 11316
+ 506 11317
+ 572 10142
+ 571 11319
+ 570 11320
+ 506 11321
+ 573 11322
= 11323 1
+ 506 11316
+ 496 11325
+ 573 11321
+ 506 11327
= 11328 656
= 11327 1
+ 506 11315
+ 502 11331
+ 573 11320
+ 570 11333
= 11334 677
= 11333 1
+ 506 11314
+ 504 11337
+ 573 11319
+ 571 11339
= 11340 691
spec 7635 529 7636
refl 11338
law 11343
subst 11341 11337 531 11342 11344
spec 7643 11314 7644
subst 11336 11338 532 11345 11346
refl 11332
law 11348
subst 11335 11331 532 11347 11349
spec 7652 11315 7653
subst 11330 11332 11290 11350 11351
refl 11326
law 11353
subst 11329 11325 11290 11352 11354
spec 7661 11316 7662
subst 11324 11326 11291 11355 11356
+ 1948 11255
+ 506 11358
+ 1964 11263
+ 573 11360
= 11361 705
= 11360 1
+ 505 528
+ 504 11364
+ 502 11365
+ 496 11366
+ 507 11367
+ 572 10141
+ 571 11369
+ 570 11370
+ 506 11371
+ 514 11372
= 11373 1
+ 507 11366
+ 496 11375
+ 514 11371
+ 506 11377
= 11378 656
= 11377 1
+ 507 11365
+ 502 11381
+ 514 11370
+ 570 11383
= 11384 677
= 11383 1
+ 507 11364
+ 504 11387
+ 514 11369
+ 571 11389
= 11390 691
spec 7701 528 7702
refl 11388
law 11393
subst 11391 11387 11314 11392 11394
spec 7709 11364 7710
subst 11386 11388 11315 11395 11396
refl 11382
law 11398
subst 11385 11381 11315 11397 11399
spec 7718 11365 7719
subst 11380 11382 11316 11400 11401
refl 11376
law 11403
subst 11379 11375 11316 11402 11404
spec 7727 11366 7728
subst 11374 11376 11317 11405 11406
+ 1947 11255
+ 507 11408
+ 1963 11263
+ 514 11410
= 11411 712
= 11410 1
+ 509 525
+ 508 11414
+ 505 11415
+ 504 11416
+ 502 11417
+ 496 11418
+ 510 11419
+ 575 10138
+ 574 11421
+ 572 11422
+ 571 11423
+ 570 11424
+ 506 11425
+ 576 11426
= 11427 1
+ 510 11418
+ 496 11429
+ 576 11425
+ 506 11431
= 11432 656
= 11431 1
+ 510 11417
+ 502 11435
+ 576 11424
+ 570 11437
= 11438 677
= 11437 1
+ 510 11416
+ 504 11441
+ 576 11423
+ 571 11443
= 11444 691
= 11443 1
+ 510 11415
+ 505 11447
+ 576 11422
+ 572 11449
= 11450 698
= 11449 1
+ 510 11414
+ 508 11453
+ 576 11421
+ 574 11455
= 11456 719
spec 7783 525 7784
refl 11454
law 11459
subst 11457 11453 527 11458 11460
spec 7791 11414 7792
subst 11452 11454 528 11461 11462
refl 11448
law 11464
subst 11451 11447 528 11463 11465
spec 7800 11415 7801
subst 11446 11448 11364 11466 11467
refl 11442
law 11469
subst 11445 11441 11364 11468 11470
spec 7809 11416 7810
subst 11440 11442 11365 11471 11472
refl 11436
law 11474
subst 11439 11435 11365 11473 11475
spec 7818 11417 7819
subst 11434 11436 11366 11476 11477
refl 11430
law 11479
subst 11433 11429 11366 11478 11480
spec 7827 11418 7828
subst 11428 11430 11367 11481 11482
+ 1946 11255
+ 510 11484
+ 1962 11263
+ 576 11486
= 11487 733
= 11486 1
+ 511 523
+ 509 11490
+ 508 11491
+ 505 11492
+ 504 11493
+ 502 11494
+ 496 11495
+ 512 11496
+ 577 10136
+ 575 11498
+ 574 11499
+ 572 11500
+ 571 11501
+ 570 11502
+ 506 11503
+ 578 11504
= 11505 1
+ 512 11495
+ 496 11507
+ 578 11503
+ 506 11509
= 11510 656
= 11509 1
+ 512 11494
+ 502 11513
+ 578 11502
+ 570 11515
= 11516 677
= 11515 1
+ 512 11493
+ 504 11519
+ 578 11501
+ 571 11521
= 11522 691
= 11521 1
+ 512 11492
+ 505 11525
+ 578 11500
+ 572 11527
= 11528 698
= 11527 1
+ 512 11491
+ 508 11531
+ 578 11499
+ 574 11533
= 11534 719
= 11533 1
+ 512 11490
+ 509 11537
+ 578 11498
+ 575 11539
= 11540 726
spec 7891 523 7892
refl 11538
law 11543
subst 11541 11537 525 11542 11544
spec 7899 11490 7900
subst 11536 11538 11414 11545 11546
refl 11532
law 11548
subst 11535 11531 11414 11547 11549
spec 7908 11491 7909
subst 11530 11532 11415 11550 11551
refl 11526
law 11553
subst 11529 11525 11415 11552 11554
spec 7917 11492 7918
subst 11524 11526 11416 11555 11556
refl 11520
law 11558
subst 11523 11519 11416 11557 11559
spec 7926 11493 7927
subst 11518 11520 11417 11560 11561
refl 11514
law 11563
subst 11517 11513 11417 11562 11564
spec 7935 11494 7936
subst 11512 11514 11418 11565 11566
refl 11508
law 11568
subst 11511 11507 11418 11567 11569
spec 7944 11495 7945
subst 11506 11508 11419 11570 11571
+ 513 11255
+ 512 11573
+ 579 11263
+ 578 11575
= 11576 747
= 11575 1
+ 513 11254
+ 496 11579
+ 579 11262
+ 506 11581
= 11582 656
= 11581 1
+ 513 11253
+ 502 11585
+ 579 11261
+ 570 11587
= 11588 677
= 11587 1
+ 513 11252
+ 504 11591
+ 579 11260
+ 571 11593
= 11594 691
= 11593 1
+ 513 11251
+ 505 11597
+ 579 11259
+ 572 11599
= 11600 698
= 11599 1
+ 513 11250
+ 508 11603
+ 579 11258
+ 574 11605
= 11606 719
= 11605 1
+ 513 11249
+ 509 11609
+ 579 11257
+ 575 11611
= 11612 726
spec 8008 522 8009
refl 11610
law 11615
subst 11613 11609 11490 11614 11616
spec 8016 11249 8017
subst 11608 11610 11491 11617 11618
refl 11604
law 11620
subst 11607 11603 11491 11619 11621
spec 8025 11250 8026
subst 11602 11604 11492 11622 11623
refl 11598
law 11625
subst 11601 11597 11492 11624 11626
spec 8034 11251 8035
subst 11596 11598 11493 11627 11628
refl 11592
law 11630
subst 11595 11591 11493 11629 11631
spec 8043 11252 8044
subst 11590 11592 11494 11632 11633
refl 11586
law 11635
subst 11589 11585 11494 11634 11636
spec 8052 11253 8053
subst 11584 11586 11495 11637 11638
refl 11580
law 11640
subst 11583 11579 11495 11639 11641
spec 8061 11254 8062
subst 11578 11580 11496 11642 11643
refl 11574
law 11645
subst 11577 11573 11496 11644 11646
spec 4685 11255 4690
subst 11489 11574 11497 11647 11648
subst 11489 11497 11419 11572 11649
refl 11485
law 11651
subst 11488 11484 11419 11650 11652
spec 4699 11255 4704
subst 11413 11485 11420 11653 11654
subst 11413 11420 11367 11483 11655
refl 11409
law 11657
subst 11412 11408 11367 11656 11658
spec 4713 11255 4718
subst 11363 11409 11368 11659 11660
subst 11363 11368 11317 11407 11661
refl 11359
law 11663
subst 11362 11358 11317 11662 11664
spec 4727 11255 4732
subst 11313 11359 11318 11665 11666
subst 11313 11318 11291 11357 11667
refl 11309
law 11669
subst 11312 11308 11291 11668 11670
spec 4741 11255 4746
subst 11289 11309 11292 11671 11672
subst 11289 11292 11281 11307 11673
refl 11285
law 11675
subst 11288 11284 11281 11674 11676
spec 4755 11255 4760
subst 11280 11285 11282 11677 11678
subst 11280 11282 11272 11283 11679
refl 11276
law 11681
subst 11279 11275 11272 11680 11682
spec 4769 11255 4774
subst 11271 11276 11273 11683 11684
subst 11271 11273 537 11274 11685
refl 11267
law 11687
subst 11270 11266 537 11686 11688
+ 5 4767
= 3460 11690
spec 22 1952 7516
spec 11691 11255 11692
subst 11265 11267 538 11689 11693
+ 1953 10039
+ 1969 10077
= 11696 3460
= 10077 1
+ 1945 543
+ 1961 566
= 11700 1
+ 1944 543
+ 496 11702
+ 1960 566
+ 506 11704
= 11705 656
= 11704 1
+ 1943 543
+ 502 11708
+ 1959 566
+ 570 11710
= 11711 677
= 11710 1
+ 1942 543
+ 504 11714
+ 1958 566
+ 571 11716
= 11717 691
= 11716 1
+ 1941 543
+ 505 11720
+ 1957 566
+ 572 11722
= 11723 698
= 11722 1
+ 1940 543
+ 508 11726
+ 1956 566
+ 574 11728
= 11729 719
= 11728 1
+ 1939 543
+ 509 11732
+ 1955 566
+ 575 11734
= 11735 726
= 11734 1
+ 547 543
+ 511 11738
+ 584 566
+ 577 11740
= 11741 740
= 11740 1
+ 546 543
+ 514 11744
+ 583 566
+ 580 11746
= 11747 756
= 11746 1
+ 545 543
+ 297 11750
+ 582 566
+ 350 11752
= 11753 1066
= 11752 1
+ 544 543
+ 300 11756
+ 581 566
+ 351 11758
= 11759 1068
= 11758 1
+ 293 7334
+ 290 7336
= 11763 1402
refl 11762
law 11765
subst 11764 7334 6973 7384 11766
spec 3291 543 3297
subst 11761 11762 7101 11767 11768
subst 11761 7101 6733 7125 11769
refl 11757
law 11771
subst 11760 11756 6733 11770 11772
spec 3306 543 3312
subst 11755 11757 6860 11773 11774
subst 11755 6860 6503 6869 11775
refl 11751
law 11777
subst 11754 11750 6503 11776 11778
spec 3321 543 3327
subst 11749 11751 6630 11779 11780
subst 11749 6630 521 6639 11781
refl 11745
law 11783
subst 11748 11744 521 11782 11784
spec 3336 543 3342
subst 11743 11745 522 11785 11786
refl 11739
law 11788
subst 11742 11738 522 11787 11789
spec 3351 543 3357
subst 11737 11739 11249 11790 11791
refl 11733
law 11793
subst 11736 11732 11249 11792 11794
spec 3366 543 3372
subst 11731 11733 11250 11795 11796
refl 11727
law 11798
subst 11730 11726 11250 11797 11799
spec 3381 543 3387
subst 11725 11727 11251 11800 11801
refl 11721
law 11803
subst 11724 11720 11251 11802 11804
spec 3396 543 3402
subst 11719 11721 11252 11805 11806
refl 11715
law 11808
subst 11718 11714 11252 11807 11809
spec 3411 543 3417
subst 11713 11715 11253 11810 11811
refl 11709
law 11813
subst 11712 11708 11253 11812 11814
spec 3426 543 3432
subst 11707 11709 11254 11815 11816
refl 11703
law 11818
subst 11706 11702 11254 11817 11819
spec 3441 543 3447
subst 11701 11703 11255 11820 11821
+ 1945 10038
+ 1961 10076
= 11824 3439
= 10076 1
+ 543 0
add0 543
law 11828
+ 543 10037
+ 566 10075
= 11831 1923
= 10075 1
* 6460 0
mul0 6460
law 11835
= 10075 3473
refl 10037
law 11838
subst 11837 303 6460 9716 11839
subst 11833 11834 0 11836 11840
refl 11830
law 11842
subst 11832 10037 0 11841 11843
+ 1 10075
= 10076 11845
= 10074 1
* 543 51
* 566 51
= 11849 1
* 308 51
* 542 51
+ 11851 11852
* 307 51
* 565 51
+ 11854 11855
= 11856 1
+ 308 11852
+ 307 11855
= 11859 758
= 11855 1
* 306 51
+ 11854 11862
* 358 51
* 357 51
+ 11864 11865
= 11866 1
+ 307 11862
+ 358 11865
= 11869 762
= 11865 1
* 304 51
* 305 51
+ 11872 11873
* 355 51
* 356 51
+ 11875 11876
= 11877 1
+ 304 11873
+ 355 11876
= 11880 1404
spec 53 305 324
refl 11879
law 11883
subst 11881 11873 305 11882 11884
+ 1 11876
= 11877 11886
spec 53 304 324
refl 11874
law 11889
subst 11887 11872 304 11888 11890
subst 11878 11879 306 11885 11891
* 357 1
* 355 1
* 356 1
+ 11894 11895
= 11893 11896
* 1896 1
* 1407 1
+ 11899 56
= 11898 11900
all 11901
spec 77 304 324
spec 11902 305 11903
spec 11897 51 11904
subst 11871 11874 306 11892 11905
refl 11868
law 11907
subst 11870 11862 306 11906 11908
+ 1 11865
= 11866 11910
spec 53 307 324
refl 11863
law 11913
subst 11911 11854 307 11912 11914
subst 11867 11868 542 11909 11915
* 565 1
* 358 1
+ 11918 11893
= 11917 11919
* 1911 1
* 1072 1
+ 11922 56
= 11921 11923
all 11924
spec 77 307 324
spec 11925 306 11926
spec 11920 51 11927
subst 11861 11863 542 11916 11928
refl 11858
law 11930
subst 11860 11852 542 11929 11931
+ 1 11855
= 11856 11933
spec 53 308 324
refl 11853
law 11936
subst 11934 11851 308 11935 11937
subst 11857 11858 543 11932 11938
* 566 1
+ 6156 11917
= 11940 11941
* 1926 1
+ 11918 56
= 11943 11944
all 11945
spec 77 308 324
spec 11946 542 11947
spec 11942 51 11948
subst 11850 11853 543 11939 11949
= 10074 52
refl 10036
law 11952
subst 11951 310 543 6453 11953
subst 11847 11848 543 11950 11954
refl 10038
law 11956
subst 11846 10036 543 11955 11957
subst 11826 11830 11827 11844 11958
subst 11826 11827 543 11829 11959
refl 11823
law 11961
subst 11825 10038 543 11960 11962
+ 1 10076
= 10077 11964
= 10073 1
+ 5220 10034
+ 5229 10072
= 11968 5642
= 10072 1
+ 5656 5654
+ 5661 5659
= 11972 1
+ 5655 5654
+ 496 11974
+ 5660 5659
+ 506 11976
= 11977 656
= 11976 1
+ 504 544
+ 502 11980
+ 505 11981
+ 571 581
+ 570 11983
+ 572 11984
= 11985 1
+ 505 11980
+ 502 11987
+ 572 11983
+ 570 11989
= 11990 677
spec 3521 544 3522
refl 11988
law 11993
subst 11991 11987 5222 11992 11994
+ 572 677
+ 570 698
= 11996 11997
spec 2156 502 2157
spec 11998 11980 11999
subst 11986 11988 5223 11995 12000
+ 293 5654
+ 505 12002
+ 290 5659
+ 572 12004
= 12005 698
= 12004 1
+ 293 5653
+ 502 12008
+ 290 5658
+ 570 12010
= 12011 677
spec 7201 290 7202
refl 12009
law 12014
subst 12012 12008 11980 12013 12015
spec 7215 5653 7216
subst 12007 12009 11981 12016 12017
refl 12003
law 12019
subst 12006 12002 11981 12018 12020
+ 5660 1
= 12022 7191
spec 3400 293 3401
spec 12023 5654 12024
subst 11979 12003 11982 12021 12025
subst 11979 11982 5223 12001 12026
refl 11975
law 12028
subst 11978 11974 5223 12027 12029
+ 5661 1
+ 506 12022
= 12031 12032
spec 3445 5655 3446
spec 12033 5654 12034
subst 11973 11975 5224 12030 12035
+ 5656 381
+ 5661 480
= 12038 12031
refl 12037
law 12040
subst 12039 381 5654 6030 12041
+ 1 480
= 10072 12043
refl 10034
law 12045
subst 12044 386 5656 5883 12046
subst 11970 12037 11971 12042 12047
subst 11970 11971 5224 12036 12048
refl 11967
law 12050
subst 11969 10034 5224 12049 12051
+ 1 10072
= 10073 12053
= 10071 1
+ 6045 6043
+ 6050 6048
= 12057 1
+ 508 5218
+ 509 12059
spec 3561 5218 3562
+ 6044 6043
+ 509 12062
+ 6049 6048
+ 575 12064
= 12065 726
= 12064 1
+ 511 301
+ 508 12068
+ 514 12069
+ 577 352
+ 574 12071
+ 580 12072
= 12073 1
+ 514 12068
+ 508 12075
+ 580 12071
+ 574 12077
= 12078 719
+ 580 740
= 12080 10613
spec 2607 511 2608
spec 12081 301 12082
refl 12076
law 12084
subst 12079 12075 5218 12083 12085
spec 3614 12068 3615
subst 12074 12076 12059 12086 12087
+ 300 6043
+ 514 12089
+ 351 6048
+ 580 12091
= 12092 756
= 12091 1
+ 300 6042
+ 508 12095
+ 351 6047
+ 574 12097
= 12098 719
= 12097 1
+ 300 297
+ 511 12101
+ 351 350
+ 577 12103
= 12104 740
+ 1 351
= 1068 12106
spec 15 300 324
spec 12107 297 12108
refl 12102
law 12110
subst 12105 12101 301 12109 12111
spec 6894 297 6895
subst 12100 12102 12068 12112 12113
refl 12096
law 12115
subst 12099 12095 12068 12114 12116
spec 6917 6042 6918
subst 12094 12096 12069 12117 12118
refl 12090
law 12120
subst 12093 12089 12069 12119 12121
+ 6049 1
= 12123 6874
spec 3340 300 3341
spec 12124 6043 12125
subst 12067 12090 12070 12122 12126
subst 12067 12070 12059 12088 12127
refl 12063
law 12129
subst 12066 12062 12059 12128 12130
+ 6050 1
+ 575 12123
= 12132 12133
spec 3370 6044 3371
spec 12134 6043 12135
subst 12058 12063 12060 12131 12136
subst 12058 12060 5220 12061 12137
+ 6045 370
+ 6050 477
= 12140 12132
refl 12139
law 12142
subst 12141 370 6043 6364 12143
+ 1 477
= 10071 12145
refl 10033
law 12147
subst 12146 375 6045 6238 12148
subst 12055 12139 12056 12144 12149
subst 12055 12056 5220 12138 12150
refl 10035
law 12152
subst 12054 10033 5220 12151 12153
subst 11966 11967 5225 12052 12154
subst 11966 5225 1945 5648 12155
refl 10039
law 12157
subst 11965 10035 1945 12156 12158
subst 11698 11823 11699 11963 12159
subst 11698 11699 11255 11822 12160
refl 11695
law 12162
subst 11697 10039 11255 12161 12163
+ 1 10077
= 10078 12165
refl 10041
law 12167
subst 12166 339 1953 5201 12168
subst 10079 11695 11256 12164 12169
subst 10079 11256 538 11694 12170
subst 10079 538 10080 11248 12171
subst 10079 10080 10042 10096 12172
mp 10043 10070 12173
intro 12174
+ 52 10087
+ 10085 12176
+ 10074 3473
+ 10073 12178
= 12177 12179
= 1 408
subst 12181 303 310 324 9714
+ 3725 445
+ 10083 12183
+ 10074 10087
+ 12184 12185
+ 481 3755
+ 10071 12187
+ 12188 12185
= 12186 12189
+ 4167 435
+ 481 445
+ 12191 12192
+ 12193 12185
+ 478 3872
+ 12195 12192
+ 12196 12185
= 12194 12197
+ 375 393
+ 386 396
+ 12199 12200
+ 10036 10030
+ 12201 12202
refl 12203
law 12204
subst 12198 374 369 9752 12205
subst 12190 385 380 9742 12206
subst 12180 310 303 12182 12207
mp 10040 12175 12208
mp 343 10025 12209
intro 12210
mp 10024 324 12211
intro 12212
gen 12213
mp 313 324 12214
intro 12215
dne 12216
mp 346 10019 12217
intro 12218
mp 322 9984 12219
intro 12220
intro 12221
intro 12222
intro 12223
intro 12224
gen 12225
gen 12226
gen 12227
gen 12228
gen 12229
gen 12230
gen 12231
gen 12232
gen 12233
gen 12234
gen 12235
gen 12236
intro 12237
= 17 1
imp 12239 86
= 243 5
imp 12241 86
all 12242
imp 12243 86
imp 12240 12244
imp 118 12245
spec 195 5 324
spec 12246 1 12247
mp 105 12248 324
* 109 295
+ 12250 248
s 12251
+ 12252 1
= 12253 5
imp 12254 86
all 12255
imp 12256 86
= 249 1
imp 12258 86
imp 12257 12259
spec 174 231 324
spec 12260 234 12261
mp 275 12262 324
* 1 124
+ 12264 229
+ 251 232
= 12265 12266
= 1 17
refl 5
law 12269
subst 12268 5 1 324 12270
+ 232 230
refl 12272
law 12273
subst 12267 1 5 12271 12274
mp 235 12263 12275
intro 12276
mp 172 12249 12277
intro 12278
s 124
+ 12280 1
= 12281 295
imp 12282 86
all 12283
imp 12284 86
+ 12250 251
+ 12286 1
* 109 124
+ 5738 12288
= 12287 12289
imp 12290 86
all 12291
imp 12292 86
imp 12293 118
imp 12285 12294
+ 5851 1
= 12296 5970
imp 12297 86
all 12298
imp 12299 86
imp 12300 105
imp 9778 12301
all 12302
= 243 291
imp 12304 86
all 12305
imp 12306 86
+ 5895 229
+ 12308 1
+ 9792 252
= 12309 12310
imp 12311 86
all 12312
imp 12313 86
imp 12314 105
imp 12307 12315
all 12316
all 12317
spec 268 109 324
spec 12318 17 12319
spec 12303 5 12320
spec 12295 1 12321
mp 247 12322 324
= 250 270
imp 12324 86
all 12325
imp 12326 86
+ 12251 1
= 12328 12252
imp 12329 86
all 12330
imp 12331 86
= 12328 5
imp 12333 86
all 12334
imp 12335 86
imp 12257 12336
imp 12332 12337
* 124 298
+ 12339 12250
+ 12340 1
= 12341 17
imp 12342 86
all 12343
imp 12344 86
= 12341 5
imp 12346 86
all 12347
imp 12348 86
imp 105 12349
imp 12345 12350
all 12351
s 231
spec 122 231 324
spec 12352 12353 12354
spec 12338 234 12355
spec 99 231 324
mp 12327 12356 12357
mp 275 12358 324
mp 257 12323 12359
mp 105 12279 12360
intro 12361
intro 12362
gen 12363
gen 12364
gen 12365
gen 12366
mp 287 12238 12367
intro 12368
imp 235 86
imp 12259 12257
imp 12336 12371
spec 195 231 324
spec 12372 234 12373
mp 257 12374 324
imp 12244 12240
spec 174 5 324
spec 12376 1 12377
mp 171 12378 324
= 124 109
imp 12380 86
+ 248 232
+ 12264 252
= 12382 12383
imp 12384 12239
imp 12381 12385
= 295 124
imp 12387 86
+ 5738 12264
* 1 295
+ 12390 251
= 12389 12391
imp 12392 101
imp 12388 12393
all 12394
= 298 17
imp 12396 86
+ 5890 230
+ 3872 233
= 12398 12399
imp 12400 101
imp 12397 12401
all 12402
all 12403
spec 240 109 324
spec 12404 17 12405
spec 12395 5 12406
spec 12386 1 12407
mp 228 12408 324
mp 235 12409 324
mp 101 12379 12410
intro 12411
mp 12370 12375 12412
intro 12413
imp 118 12293
imp 12285 12415
imp 105 12300
imp 9778 12417
all 12418
imp 105 12314
imp 12307 12420
all 12421
all 12422
spec 262 109 324
spec 12423 17 12424
spec 12419 5 12425
spec 12416 1 12426
mp 247 12427 324
= 25 153
imp 12429 86
all 12430
imp 12431 86
= 110 242
imp 12433 86
all 12434
imp 12435 86
imp 12244 118
imp 12436 12437
= 125 17
imp 12439 86
all 12440
imp 12441 86
= 125 5
imp 12443 86
all 12444
imp 12445 86
imp 105 12446
imp 12442 12447
all 12448
spec 122 5 324
spec 12449 6 12450
spec 12438 1 12451
spec 99 5 324
mp 12432 12452 12453
mp 171 12454 324
mp 105 12428 12455
mp 257 12414 12456
intro 12457
= 17 109
= 12281 5
imp 12460 86
all 12461
imp 12462 86
= 109 1
imp 12464 86
imp 12463 12465
spec 174 17 324
spec 12466 109 12467
mp 247 12468 324
= 1 124
refl 109
law 12471
subst 12470 109 17 324 12472
mp 12459 12469 12473
intro 12474
mp 228 12458 12475
intro 12476
intro 12477
gen 12478
gen 12479
gen 12480
gen 12481
mp 281 12369 12482
intro 12483
+ 109 178
= 12485 124
+ 252 229
+ 205 12487
= 12488 249
+ 206 12487
= 12490 253
+ 12288 248
+ 216 12492
+ 12493 1
+ 218 12492
= 12494 12495
imp 12496 86
all 12497
imp 12498 86
* 124 6
+ 12500 1
= 12501 216
imp 12502 86
all 12503
imp 12504 86
imp 12505 129
* 295 6
+ 12507 1
= 12508 218
imp 12509 86
all 12510
imp 12511 86
= 3975 17
imp 12513 86
all 12514
imp 12515 86
imp 12512 12516
all 12517
spec 225 17 324
spec 12518 5 12519
spec 12506 1 12520
mp 222 12521 324
intro 12522
* 124 153
+ 12524 5
+ 12525 1
* 109 153
+ 12527 5
= 12526 12528
imp 12529 86
all 12530
imp 12531 86
+ 12524 1
= 12533 12527
imp 12534 86
all 12535
imp 12536 86
imp 12532 12537
* 295 242
+ 12539 5
+ 12540 1
= 12541 18
imp 12542 86
all 12543
imp 12544 86
+ 12539 1
= 12546 17
imp 12547 86
all 12548
imp 12549 86
imp 12545 12550
all 12551
spec 151 205 324
spec 12552 206 12553
spec 12538 12487 12554
mp 12499 12555 324
mp 222 12523 12556
intro 12557
* 124 295
+ 12559 12250
+ 12527 12560
= 8 12561
imp 12562 86
all 12563
imp 12564 86
= 1 12493
refl 12488
law 12567
subst 12566 12488 249 324 12568
= 1 12495
refl 12490
law 12571
subst 12570 12490 253 324 12572
subst 12349 253 12490 12573 324
subst 12565 249 12488 12569 12574
mp 12499 12558 12575
intro 12576
+ 67 12288
= 12495 12578
+ 124 6
= 1 12580
refl 12485
law 12582
subst 12581 12485 124 324 12583
subst 9848 124 12485 12584 9856
= 12495 1
+ 229 252
+ 5 12587
+ 61 12588
* 5 12485
+ 12590 252
* 17 12580
+ 12592 12288
= 1 12593
= 12593 1
+ 5 229
+ 61 12596
+ 12597 252
+ 17 248
+ 233 12599
+ 12600 12288
= 12601 1
+ 12596 252
+ 61 12603
+ 12599 12288
+ 233 12605
+ 233 1
= 12606 12607
+ 12599 1
+ 248 1
+ 17 12610
= 12609 12611
+ 109 8
= 144 12613
all 12614
spec 23 5 324
spec 12615 229 12616
spec 12612 252 12617
refl 12604
law 12619
subst 12608 12603 12588 12618 12620
+ 12600 1
+ 233 12609
= 12622 12623
+ 252 5
+ 12625 1
+ 252 8
= 12626 12627
all 12628
spec 23 61 324
spec 12629 12596 12630
spec 12624 252 12631
subst 12602 12604 12589 12621 12632
+ 1 12288
= 12593 12634
= 12592 1
+ 1 109
+ 51 12637
* 5 12638
+ 51 3961
* 17 12640
= 12641 1
+ 61 229
+ 5 12643
+ 17 12607
+ 233 25
= 12645 12646
+ 5 110
= 12613 12648
all 12649
spec 34 5 324
spec 12650 61 12651
spec 12647 229 12652
* 5 12637
+ 4276 12654
* 17 51
* 17 3961
+ 12656 12657
= 12658 1
+ 5 12654
+ 17 12657
= 12661 25
= 12657 1
+ 56 229
+ 66 248
+ 1 248
= 12665 12666
= 67 230
spec 63 5 324
spec 12668 1 12669
refl 12664
law 12671
subst 12667 56 61 12670 12672
* 109 8
+ 132 3798
= 12674 12675
all 12676
spec 71 5 324
spec 12677 1 12678
spec 69 109 12679
subst 12663 12664 12643 12673 12680
refl 12660
law 12682
subst 12662 12654 12643 12681 12683
+ 1 12657
= 12658 12685
spec 53 5 324
refl 12655
law 12688
subst 12686 4276 5 12687 12689
subst 12659 12660 12644 12684 12690
+ 51 1
* 17 12692
+ 12656 67
= 12693 12694
spec 12677 51 12678
spec 12695 12637 12696
subst 12642 12655 12644 12691 12697
subst 12642 12644 12597 12653 12698
= 12592 67
= 12580 1
+ 109 12692
+ 51 5
+ 124 12703
= 12704 1
+ 51 110
+ 51 315
= 12707 12692
spec 3948 1 3949
refl 12706
law 12710
subst 12708 110 12637 12709 12711
+ 124 12692
+ 51 125
= 12713 12714
+ 295 8
+ 5 3975
= 12716 12717
all 12718
spec 34 109 324
spec 12719 51 12720
spec 12715 1 12721
subst 12705 12706 12638 12712 12722
= 12580 125
= 6 1
+ 1 51
spec 15 1 324
spec 14 51 12727
+ 5 51
= 1 12729
= 12729 1
+ 1 0
s 12732
+ 5 0
s 12734
= 12735 178
add0 1
law 12737
refl 12733
law 12739
subst 12736 12732 1 12738 12740
addS 1 0
law 12742
subst 12731 12733 178 12741 12743
refl 12726
law 12745
subst 12730 12726 178 12744 12746
subst 12725 12726 12692 12728 12747
subst 12724 178 12692 12748 12583
subst 12701 12702 12638 12723 12749
refl 12590
law 12751
subst 12700 12485 12638 12750 12752
subst 12636 12639 12597 12699 12753
refl 12591
law 12755
subst 12635 12590 12597 12754 12756
subst 12595 12598 12589 12633 12757
subst 12594 12591 12589 12758 12756
+ 61 5
+ 12760 12587
+ 233 17
+ 12762 1
= 12763 12646
spec 12629 5 12630
spec 12764 12587 12765
+ 12760 12487
+ 12762 12492
= 12768 12763
+ 12288 1
= 12770 12634
spec 15 252 324
spec 12771 229 12772
refl 12767
law 12774
subst 12769 12487 12587 12773 12775
+ 1 12492
= 12495 12777
= 218 1
* 5 12692
* 17 12703
= 12781 1
+ 5 61
= 25 42
spec 15 5 324
spec 12784 61 12785
+ 4276 56
+ 12656 66
= 12788 1
+ 5 56
+ 17 66
= 12791 25
refl 12790
law 12793
subst 12792 56 61 12670 12794
+ 1 66
= 12788 12796
refl 12787
law 12798
subst 12797 4276 5 12687 12799
subst 12789 12790 12783 12795 12800
spec 12695 1 12696
subst 12782 12787 12783 12801 12802
subst 12782 12783 12760 12786 12803
= 218 67
refl 206
law 12806
subst 12805 178 12692 12748 12807
subst 12779 12780 12760 12804 12808
subst 12778 206 12760 12809 12572
subst 12586 12767 12761 12776 12810
subst 12586 12761 12589 12766 12811
subst 12586 12589 12591 12759 12812
subst 12579 12485 124 12585 12813
mp 12491 12577 12814
intro 12815
+ 3798 248
= 12493 12817
= 12493 1
+ 17 252
+ 229 12820
+ 230 12821
* 17 12485
+ 12823 229
* 109 12580
+ 12825 248
= 1 12826
= 12826 1
+ 230 12820
+ 12829 229
+ 109 12288
+ 229 12831
+ 12832 248
= 12833 1
+ 12820 229
+ 230 12835
+ 12831 248
+ 229 12837
+ 229 1
= 12838 12839
= 12837 1
+ 17 12587
+ 109 12610
+ 248 110
= 12843 12844
+ 124 8
+ 5 125
= 12846 12847
all 12848
spec 34 17 324
spec 12849 229 12850
spec 12845 252 12851
+ 17 12487
+ 109 12492
= 12854 110
refl 12853
law 12856
subst 12855 12487 12587 12773 12857
+ 12831 1
+ 109 12770
= 12859 12860
= 316 12846
all 12862
spec 23 17 324
spec 12863 252 12864
spec 12861 229 12865
subst 12841 12853 12842 12858 12866
subst 12841 12842 12821 12852 12867
refl 12836
law 12869
subst 12840 12835 12821 12868 12870
+ 12832 1
+ 229 12859
= 12872 12873
+ 248 5
+ 12875 1
+ 248 8
= 12876 12877
all 12878
spec 23 230 324
spec 12879 12820 12880
spec 12874 229 12881
subst 12834 12836 12822 12871 12882
= 12826 12666
= 12825 1
* 17 12638
* 109 12640
= 12887 1
+ 230 252
+ 17 12889
+ 109 12839
+ 229 110
= 12891 12892
spec 12849 230 12850
spec 12893 252 12894
* 17 12637
+ 12656 12896
* 109 51
* 109 3961
+ 12898 12899
= 12900 1
+ 17 12896
+ 109 12899
= 12903 110
= 12899 1
+ 67 252
+ 132 12288
= 12907 12634
= 3798 232
spec 63 17 324
spec 12909 1 12910
refl 12906
law 12912
subst 12908 67 230 12911 12913
* 124 8
+ 3806 3752
= 12915 12916
all 12917
spec 71 17 324
spec 12918 1 12919
spec 12676 109 12920
subst 12905 12906 12889 12914 12921
refl 12902
law 12923
subst 12904 12896 12889 12922 12924
+ 1 12899
= 12900 12926
spec 53 17 324
refl 12897
law 12929
subst 12927 12656 17 12928 12930
subst 12901 12902 12890 12925 12931
* 109 12692
+ 12898 3798
= 12933 12934
spec 12918 51 12919
spec 12935 12637 12936
subst 12888 12897 12890 12932 12937
subst 12888 12890 12829 12895 12938
= 12825 3798
refl 12823
law 12941
subst 12940 12485 12638 12750 12942
subst 12885 12886 12829 12939 12943
refl 12824
law 12945
subst 12884 12823 12829 12944 12946
subst 12828 12830 12822 12883 12947
subst 12827 12824 12822 12948 12946
+ 230 17
+ 12950 12587
+ 229 109
+ 248 12288
+ 12952 12953
= 12954 1
+ 230 12842
+ 109 12953
+ 229 12957
= 12958 12839
refl 12956
law 12960
subst 12959 12842 12821 12852 12961
+ 12952 1
= 12963 12892
spec 12879 17 12880
spec 12964 12587 12965
subst 12955 12956 12822 12962 12966
+ 12950 12487
+ 12952 12492
= 12969 12963
refl 12968
law 12971
subst 12970 12487 12587 12773 12972
= 12493 12777
= 216 1
* 109 12703
= 12976 1
+ 17 230
= 110 12637
spec 15 17 324
spec 12979 230 12980
+ 12898 132
= 12982 1
+ 17 67
+ 109 132
= 12985 110
refl 12984
law 12987
subst 12986 67 230 12911 12988
+ 1 132
= 12982 12990
refl 12694
law 12992
subst 12991 12656 17 12928 12993
subst 12983 12984 12978 12989 12994
spec 12935 1 12936
subst 12977 12694 12978 12995 12996
subst 12977 12978 12950 12981 12997
= 216 3798
refl 205
law 13000
subst 12999 178 12692 12748 13001
subst 12975 12693 12950 12998 13002
subst 12974 205 12950 13003 12568
subst 12819 12968 12951 12973 13004
subst 12819 12951 12822 12967 13005
subst 12819 12822 12824 12949 13006
subst 12818 12485 124 12585 13007
mp 12489 12816 13008
intro 13009
+ 12280 5
= 1 13011
= 13011 1
+ 51 109
+ 13014 1
+ 51 124
+ 13016 5
= 13017 1
+ 13016 1
= 13019 12714
+ 12703 1
+ 51 8
= 13021 13022
all 13023
spec 23 51 324
spec 13024 109 13025
spec 13020 1 13026
subst 13018 12706 12638 12712 13027
= 13011 13
= 12280 1
+ 109 51
spec 3948 51 3949
+ 124 51
= 1 13033
= 13033 1
+ 109 0
s 13036
+ 124 0
s 13038
= 13039 178
add0 109
law 13041
refl 13037
law 13043
subst 13040 13036 109 13042 13044
addS 109 0
law 13046
subst 13035 13037 242 13045 13047
refl 13031
law 13049
subst 13034 13031 242 13048 13050
subst 13030 13031 13014 13032 13051
refl 243
law 13053
subst 13029 242 13014 13052 13054
subst 13013 13015 12638 13028 13055
subst 13012 243 12638 13056 13054
subst 12701 12638 243 13057 12750
subst 12701 243 124 324 13058
mp 12486 13010 13059
mp 114 324 13060
intro 13061
gen 13062
mp 246 324 13063
intro 13064
dne 13065
intro 13066
intro 13067
gen 13068
gen 13069
gen 13070
gen 13071
mp 269 12484 13072
intro 13073
+ 5891 12288
= 12328 13075
imp 13076 86
all 13077
imp 13078 86
+ 5896 12559
= 12341 13080
imp 13081 86
all 13082
imp 13083 86
* 1 6
+ 12251 13085
= 13086 13075
spec 13082 13085 324
+ 3752 12250
* 5 153
+ 13089 13090
+ 3798 12559
= 13091 13092
+ 295 153
= 1 13094
refl 12580
law 13096
subst 13095 12580 295 324 13097
subst 9865 295 12580 13098 9872
* 124 13094
+ 13100 12390
+ 13101 13090
* 1 13094
+ 13103 12559
= 13102 13104
= 1 109
= 1 315
refl 110
law 13108
subst 13107 110 17 324 13109
refl 17
law 13111
subst 13106 17 110 13110 13112
* 315 295
+ 13100 13114
+ 13115 13090
= 13116 1
+ 12288 12288
+ 109 13118
+ 229 13119
+ 12264 13120
+ 61 13121
+ 1 13122
* 110 12580
+ 13124 12288
* 315 13094
+ 13126 12559
= 1 13127
= 13127 1
+ 12264 12832
+ 61 13130
+ 1 13131
+ 13132 12288
+ 124 12559
+ 248 13134
+ 5738 13135
+ 233 13136
+ 5 13137
+ 13138 12559
= 13139 1
+ 13131 12288
+ 1 13141
+ 13137 12559
+ 5 13143
= 13144 8
= 13143 1
+ 13130 12288
+ 61 13147
+ 13136 12559
+ 233 13149
= 13150 12607
= 13149 1
+ 12832 12288
+ 12264 13153
+ 13135 12559
+ 5738 13155
+ 5738 1
= 13156 13157
= 13155 1
+ 12831 12288
+ 229 13160
+ 13134 12559
+ 248 13162
= 13163 12610
+ 13134 1
+ 12559 1
+ 124 13166
= 13165 13167
+ 295 5
+ 13169 1
= 13170 12716
all 13171
spec 23 109 324
spec 13172 12288 13173
spec 13168 12288 13174
refl 13161
law 13176
subst 13164 13160 13119 13175 13177
+ 13135 1
+ 248 13165
= 13179 13180
+ 12250 5
+ 13182 1
+ 12250 8
= 13183 13184
all 13185
spec 23 229 324
spec 13186 12831 13187
spec 13181 12288 13188
subst 13159 13161 13120 13178 13189
refl 13154
law 13191
subst 13158 13153 13120 13190 13192
+ 13136 1
+ 5738 13179
= 13194 13195
+ 5739 5
+ 13197 1
+ 5739 8
= 13198 13199
all 13200
spec 23 12264 324
spec 13201 12832 13202
spec 13196 12288 13203
subst 13152 13154 13121 13193 13204
refl 13148
law 13206
subst 13151 13147 13121 13205 13207
+ 13137 1
+ 233 13194
= 13209 13210
spec 12629 13130 12630
spec 13211 12288 13212
subst 13146 13148 13122 13208 13213
refl 13142
law 13215
subst 13145 13141 13122 13214 13216
+ 13138 1
+ 5 13209
= 13218 13219
spec 22 13131 7516
spec 13220 12288 13221
subst 13140 13142 13123 13217 13222
+ 1 12559
= 13127 13224
= 13126 1
* 12637 12640
+ 51 3963
* 3961 13228
= 13229 1
+ 61 12264
+ 1 13231
+ 13232 12832
+ 233 5738
+ 5 13234
+ 13235 13135
= 13236 1
+ 13231 12832
+ 1 13238
+ 13234 13135
+ 5 13240
= 13241 8
+ 13234 1
+ 233 13157
= 13243 13244
spec 12629 12264 12630
spec 13245 12832 13246
refl 13239
law 13248
subst 13242 13238 13131 13247 13249
+ 13235 1
+ 5 13243
= 13251 13252
spec 22 13231 7516
spec 13253 12832 13254
subst 13237 13239 13132 13250 13255
* 1 12640
+ 13257 12887
* 5 13228
* 124 13228
+ 13259 13260
= 13261 1
+ 13232 12887
+ 13235 13260
= 13264 13251
= 13260 1
+ 229 12288
+ 109 13267
+ 124 12610
+ 248 125
= 13269 13270
spec 12719 229 12720
spec 13271 12288 13272
* 124 51
* 124 3963
+ 13274 13275
= 13276 1
+ 124 13275
= 13278 125
= 13275 1
+ 130 12559
= 13281 13224
= 3752 12264
spec 63 109 324
spec 13283 5 13284
refl 12907
law 13286
subst 13282 132 229 13285 13287
* 124 25
+ 130 3752
= 13289 13290
* 295 8
+ 383 3722
= 13292 13293
all 13294
spec 71 109 324
spec 13295 5 13296
spec 13291 124 13297
subst 13280 12907 13267 13288 13298
refl 12903
law 13300
subst 13279 12899 13267 13299 13301
+ 1 13275
= 13276 13303
spec 53 109 324
refl 12900
law 13306
subst 13304 12898 109 13305 13307
subst 13277 12903 13268 13302 13308
* 124 12692
+ 13274 3752
= 13310 13311
spec 13295 51 13296
spec 13312 3961 13313
subst 13266 12900 13268 13309 13314
subst 13266 13268 12832 13273 13315
refl 13263
law 13317
subst 13265 12887 12832 13316 13318
+ 1 13260
= 13261 13320
= 13259 1
* 1 3961
+ 52 13323
* 5 3963
+ 4276 13325
= 13326 1
+ 1 13323
+ 5 13325
= 13329 8
* 5 25
+ 233 56
= 13331 13332
spec 71 1 324
spec 70 5 13334
spec 13333 124 13335
refl 13328
law 13337
subst 13330 13323 13231 13336 13338
+ 1 13325
= 13326 13340
refl 13324
law 13342
subst 13341 52 1 4538 13343
subst 13327 13328 13232 13339 13344
= 12780 12787
spec 70 51 13334
spec 13346 3961 13347
subst 13322 13324 13232 13345 13348
refl 13258
law 13350
subst 13321 13257 13232 13349 13351
subst 13262 13263 13233 13319 13352
* 3961 1
+ 56 3752
= 13354 13355
spec 76 109 4546
spec 13356 12640 13357
subst 13230 13258 13233 13353 13358
subst 13230 13233 13132 13256 13359
* 12637 12580
* 3961 13094
= 13362 13354
= 13094 1
+ 51 17
+ 295 13365
= 13366 1
+ 51 455
= 13368 12692
refl 12707
law 13370
subst 13369 315 3961 3979 13371
+ 295 12692
+ 51 3975
= 13373 13374
+ 298 8
+ 298 1
+ 5 13377
= 13376 13378
all 13379
spec 34 124 324
spec 13380 51 13381
spec 13375 5 13382
subst 13367 12707 12640 13372 13383
= 13094 3975
= 153 1
spec 12784 51 12785
+ 17 51
= 1 13388
= 13388 1
+ 17 0
s 13391
= 13392 178
add0 5
law 13394
refl 12735
law 13396
subst 13393 12734 5 13395 13397
addS 5 0
law 13399
subst 13390 12735 6 13398 13400
refl 12729
law 13402
subst 13389 12729 6 13401 13403
subst 13386 12729 12703 13387 13404
subst 13385 6 12703 13405 13097
subst 13364 12704 12640 13384 13406
refl 13361
law 13408
subst 13363 12580 12640 13407 13409
= 13126 13103
refl 13124
law 13412
subst 13411 110 12637 12709 13413
subst 13226 13361 13227 13410 13414
subst 13226 13227 13132 13360 13415
refl 13125
law 13417
subst 13225 13124 13132 13416 13418
subst 13129 13133 13123 13223 13419
subst 13128 13125 13123 13420 13418
+ 1 61
+ 13121 13422
+ 12559 12559
+ 124 13424
+ 248 13425
+ 5738 13426
+ 5 233
+ 13427 13428
= 13429 1
+ 61 13120
+ 1 13431
+ 12264 13432
+ 233 13426
+ 5 13434
+ 5738 13435
= 13436 1
+ 12264 13431
+ 1 13438
+ 5738 13434
+ 5 13440
= 13441 8
+ 5738 12607
= 13443 13244
+ 5 5827
= 13199 13445
all 13446
spec 34 12264 324
spec 13447 61 13448
spec 13444 13120 13449
refl 13439
law 13451
subst 13442 13438 13122 13450 13452
+ 5738 8
+ 5 13157
= 13454 13455
spec 13447 1 13448
spec 13456 13431 13457
subst 13437 13439 13123 13453 13458
+ 13120 13422
+ 12264 13460
+ 13426 13428
+ 5738 13462
= 13463 13157
= 13462 1
+ 61 13119
+ 1 13466
+ 229 13467
+ 233 13425
+ 5 13469
+ 248 13470
= 13471 1
+ 229 13466
+ 1 13473
+ 248 13469
+ 5 13475
= 13476 8
+ 248 12607
+ 233 12610
= 13478 13479
+ 12250 1
+ 5 13481
= 13184 13482
all 13483
spec 34 229 324
spec 13484 61 13485
spec 13480 13119 13486
refl 13474
law 13488
subst 13477 13473 13431 13487 13489
+ 5 12610
= 12877 13491
spec 13484 1 13485
spec 13492 13466 13493
subst 13472 13474 13432 13490 13494
+ 13119 13422
+ 229 13496
+ 13425 13428
+ 248 13498
= 13499 12610
= 13498 1
+ 61 13118
+ 1 13502
+ 109 13503
+ 233 13424
+ 5 13505
+ 124 13506
= 13507 1
+ 109 13502
+ 1 13509
+ 124 13505
+ 5 13511
= 13512 8
+ 124 12607
+ 233 125
= 13514 13515
spec 12719 61 12720
spec 13516 13118 13517
refl 13510
law 13519
subst 13513 13509 13466 13518 13520
spec 12719 1 12720
spec 12848 13502 13522
subst 13508 13510 13467 13521 13523
+ 13118 13422
+ 109 13525
+ 13424 13428
+ 124 13527
= 13528 125
= 13527 1
+ 61 12288
+ 1 13531
+ 12288 13532
+ 233 12559
+ 5 13534
+ 12559 13535
= 13536 1
+ 12288 13531
+ 1 13538
+ 12559 13534
+ 5 13540
= 13541 8
+ 12559 12607
+ 233 13166
= 13543 13544
* 295 298
+ 13546 8
+ 13546 1
+ 5 13548
= 13547 13549
all 13550
spec 34 12288 324
spec 13551 61 13552
spec 13545 12288 13553
refl 13539
law 13555
subst 13542 13538 13502 13554 13556
+ 12559 8
+ 5 13166
= 13558 13559
spec 13551 1 13552
spec 13560 13531 13561
subst 13537 13539 13503 13557 13562
+ 12288 13422
+ 12288 13564
+ 12559 13428
+ 12559 13566
= 13567 13166
= 13566 1
+ 12288 61
+ 1 13570
+ 12559 233
+ 5 13572
= 13573 8
= 13166 13224
spec 15 12288 324
spec 13575 61 13576
refl 13571
law 13578
subst 13574 13570 13531 13577 13579
spec 13560 61 13561
subst 13569 13571 13532 13580 13581
refl 13565
law 13583
subst 13568 13564 13532 13582 13584
+ 13424 1
+ 12559 13166
= 13586 13587
+ 13546 5
+ 13589 1
= 13590 13547
all 13591
spec 23 12288 324
spec 13592 12288 13593
spec 13588 13422 13594
subst 13530 13565 13533 13585 13595
subst 13530 13533 13503 13563 13596
refl 13526
law 13598
subst 13529 13525 13503 13597 13599
+ 13425 1
+ 124 13586
= 13601 13602
spec 13172 13118 13173
spec 13603 13422 13604
subst 13501 13526 13504 13600 13605
subst 13501 13504 13467 13524 13606
refl 13497
law 13608
subst 13500 13496 13467 13607 13609
+ 13426 1
+ 248 13601
= 13611 13612
spec 13186 13119 13187
spec 13613 13422 13614
subst 13465 13497 13468 13610 13615
subst 13465 13468 13432 13495 13616
refl 13461
law 13618
subst 13464 13460 13432 13617 13619
+ 13427 1
+ 5738 13611
= 13621 13622
spec 13201 13120 13202
spec 13623 13422 13624
subst 13430 13461 13433 13620 13625
subst 13430 13433 13123 13459 13626
+ 13121 13085
+ 13427 13090
= 13629 13621
= 13090 1
* 1 12703
* 5 13365
= 13633 1
+ 52 61
+ 4276 233
+ 1 233
= 13636 13637
refl 13635
law 13639
subst 13638 52 1 4538 13640
spec 13346 5 13347
subst 13634 13635 13422 13641 13642
= 13090 56
refl 13085
law 13645
subst 13644 6 12703 13405 13646
subst 13631 13632 13422 13643 13647
refl 13628
law 13649
subst 13630 13085 13422 13648 13650
+ 1 13090
= 13116 13652
* 110 124
+ 12825 13654
= 13115 1
+ 12264 12288
+ 12832 13657
+ 5738 12559
+ 13135 13659
= 13660 1
+ 12264 13119
+ 229 13662
+ 248 13157
+ 5738 12610
= 13664 13665
spec 13484 12264 13485
spec 13666 13119 13667
+ 12831 13657
+ 229 13669
+ 13134 13659
+ 248 13671
= 13672 12610
= 13671 1
+ 12264 13118
+ 109 13675
+ 124 13157
+ 5738 125
= 13677 13678
spec 12719 12264 12720
spec 13679 13118 13680
+ 12288 13657
+ 109 13682
+ 12559 13659
+ 124 13684
= 13685 125
+ 12559 13157
+ 5738 13166
= 13687 13688
spec 13551 12264 13552
spec 13689 12288 13690
refl 13683
law 13692
subst 13686 13682 13675 13691 13693
spec 13168 13657 13174
subst 13674 13683 13676 13694 13695
subst 13674 13676 13662 13681 13696
refl 13670
law 13698
subst 13673 13669 13662 13697 13699
spec 13181 13657 13188
subst 13661 13670 13663 13700 13701
subst 13661 13663 13121 13668 13702
+ 12832 13654
+ 13135 13114
= 13705 13179
= 13114 1
* 12637 124
spec 13356 124 13357
= 13114 12390
refl 13654
law 13711
subst 13710 110 12637 12709 13712
subst 13707 13708 13657 13709 13713
refl 13704
law 13715
subst 13706 13654 13657 13714 13716
+ 1 13114
= 13115 13718
= 13100 1
= 13100 3752
refl 12825
law 13722
subst 13721 12580 12640 13407 13723
subst 13720 12887 12832 13316 13724
refl 13655
law 13726
subst 13719 12825 12832 13725 13727
subst 13656 13704 13658 13717 13728
subst 13656 13658 13121 13703 13729
+ 13655 13085
refl 13731
law 13732
subst 13653 13655 13121 13730 13733
subst 13117 13628 13423 13651 13734
subst 13117 13423 13123 13627 13735
subst 13117 13123 13125 13421 13736
subst 13105 110 17 13113 13737
subst 13093 12580 295 13099 13738
mp 13087 13088 13739
intro 13740
mp 13084 324 13741
intro 13742
gen 13743
mp 113 324 13744
intro 13745
dne 13746
intro 13747
mp 12486 13748 13059
mp 13079 324 13749
intro 13750
gen 13751
mp 246 324 13752
intro 13753
dne 13754
intro 13755
intro 13756
gen 13757
gen 13758
gen 13759
gen 13760
mp 263 13074 13761
intro 13762
imp 129 86
= 110 124
imp 13765 86
all 13766
imp 13767 86
imp 12459 86
+ 230 229
+ 233 232
= 13770 13771
spec 183 1 324
mp 177 13773 324
+ 124 178
= 13775 295
* 109 178
+ 13777 12953
+ 205 12953
= 13778 13779
= 13777 205
* 124 178
= 13782 13777
imp 13783 12380
* 295 178
= 13785 206
= 295 5
imp 13786 13787
all 13788
spec 214 109 324
spec 13789 17 13790
spec 13784 1 13791
= 12501 217
= 12500 216
imp 13793 13794
* 295 153
+ 13796 1
= 13797 8
= 13796 5
imp 13798 13799
all 13800
spec 40 13777 324
spec 13801 205 13802
spec 13795 12953 13803
mp 13780 13804 324
mp 13781 13792 13805
intro 13806
+ 12250 12559
+ 12500 13808
= 13809 1
* 109 13775
+ 248 13811
+ 295 6
* 124 13813
+ 12250 13814
= 13815 1
* 17 13775
+ 12288 13817
* 109 13813
+ 12559 13819
= 13820 1
+ 17 12953
+ 230 13822
+ 216 13808
= 1 13824
= 13824 1
+ 12950 12953
spec 12964 12953 12965
+ 1 13808
= 13824 13829
refl 13779
law 13831
subst 13830 205 12950 13003 13832
subst 13826 13827 13823 13828 13833
subst 13825 13779 13823 13834 13832
+ 230 12599
+ 12288 13836
+ 109 12250
+ 229 13838
+ 12559 13839
= 13840 1
+ 12288 12599
+ 230 13842
+ 12559 13838
+ 229 13844
= 13845 12839
= 13844 1
+ 17 12492
+ 109 12560
= 13849 110
spec 13575 248 13576
refl 13848
law 13852
subst 13850 12492 12953 13851 13853
+ 12559 110
+ 109 13166
= 13855 13856
spec 13551 17 13552
spec 13857 248 13858
subst 13847 13848 13822 13854 13859
refl 13843
law 13861
subst 13846 13842 13822 13860 13862
+ 12559 12839
+ 229 13166
= 13864 13865
spec 13551 230 13552
spec 13866 12599 13867
subst 13841 13843 13823 13863 13868
= 13820 13166
= 13819 1
+ 51 3947
* 17 13872
+ 5 295
+ 51 13874
* 109 13875
= 13876 1
+ 230 248
+ 17 13878
spec 12893 248 12894
* 17 3947
+ 12656 13881
* 109 13874
+ 12898 13883
= 13884 1
+ 17 13881
+ 109 13883
= 13887 110
= 13883 1
+ 67 248
+ 132 12250
+ 1 12250
= 13891 13892
refl 13890
law 13894
subst 13893 67 230 12911 13895
spec 12676 124 12920
subst 13889 13890 13878 13896 13897
refl 13886
law 13899
subst 13888 13881 13878 13898 13900
+ 1 13883
= 13884 13902
refl 13882
law 13904
subst 13903 12656 17 12928 13905
subst 13885 13886 13879 13901 13906
spec 12935 3947 12936
subst 13877 13882 13879 13907 13908
subst 13877 13879 13836 13880 13909
= 13819 3798
= 13813 1
+ 295 12703
= 13913 1
+ 51 13169
= 13915 12692
spec 3977 1 3978
refl 12714
law 13918
subst 13916 125 3947 13917 13919
spec 13375 1 13382
subst 13914 12714 13872 13920 13921
= 13813 3975
refl 13775
law 13924
subst 13923 178 12692 12748 13925
subst 13912 12713 13872 13922 13926
refl 13817
law 13928
subst 13911 13775 13872 13927 13929
subst 13871 13873 13836 13910 13930
refl 13818
law 13932
subst 13870 13817 13836 13931 13933
subst 13821 13837 13823 13869 13934
subst 13821 13823 13779 13835 13935
+ 12250 3752
+ 12559 3798
= 13937 13938
= 1 13813
subst 13940 13775 295 324 13925
subst 13939 295 13775 13941 324
subst 13816 13818 13779 13936 13942
+ 248 12831
+ 232 13944
= 1 13815
+ 232 12831
+ 248 13947
+ 251 1
+ 12250 13949
+ 251 13481
= 13950 13951
+ 12339 8
+ 12339 1
+ 5 13954
= 13953 13955
all 13956
spec 34 248 324
spec 13957 232 13958
spec 13952 12831 13959
= 13815 13481
= 13814 1
* 109 13872
* 124 13875
= 13964 1
+ 232 12288
+ 109 13966
+ 124 13949
+ 251 125
= 13968 13969
spec 12719 232 12720
spec 13970 12288 13971
* 109 3947
+ 12898 13973
* 124 13874
+ 13274 13975
= 13976 1
+ 109 13973
+ 124 13975
= 13979 125
= 13975 1
+ 3798 12288
+ 3806 12559
= 13983 13224
spec 13283 1 13284
refl 13982
law 13986
subst 13984 3798 232 13985 13987
spec 13295 1 13296
spec 12917 124 13989
subst 13981 13982 13966 13988 13990
refl 13978
law 13992
subst 13980 13973 13966 13991 13993
+ 1 13975
= 13976 13995
refl 13974
law 13997
subst 13996 12898 109 13305 13998
subst 13977 13978 13967 13994 13999
spec 13312 3947 13313
subst 13965 13974 13967 14000 14001
subst 13965 13967 13947 13972 14002
= 13814 3752
refl 13811
law 14005
subst 14004 13775 13872 13927 14006
subst 13962 13963 13947 14003 14007
refl 13812
law 14009
subst 13961 13811 13947 14008 14010
subst 13816 13948 13945 13960 14011
subst 13946 13812 13945 14012 14010
+ 232 109
+ 14014 12953
+ 251 124
+ 14016 13808
= 14017 1
+ 232 12957
+ 124 13808
+ 251 14020
= 14021 13949
+ 124 13481
+ 12250 125
= 14023 14024
spec 12719 248 12720
spec 14025 12288 14026
refl 14019
law 14028
subst 14022 12957 13944 14027 14029
+ 14016 1
= 14031 13969
+ 5891 5
+ 14033 1
+ 5891 8
= 14034 14035
all 14036
spec 23 232 324
spec 14037 109 14038
spec 14032 12953 14039
subst 14018 14019 13945 14030 14040
= 13809 13829
= 12500 1
* 124 12703
= 14044 1
+ 109 232
spec 3948 232 3949
+ 13274 3806
= 14048 1
+ 109 3798
+ 124 3806
= 14051 125
refl 14050
law 14053
subst 14052 3798 232 13985 14054
+ 1 3806
= 14048 14056
refl 12934
law 14058
subst 14057 12898 109 13305 14059
subst 14049 14050 14046 14055 14060
spec 13312 1 13313
subst 14045 12934 14046 14061 14062
subst 14045 14046 14014 14047 14063
= 12500 3752
refl 13777
law 14066
subst 14065 178 12692 12748 14067
subst 14043 12933 14014 14064 14068
refl 13778
law 14070
subst 14042 13777 14014 14069 14071
subst 13810 14015 13945 14041 14072
subst 13810 13945 13812 14013 14073
subst 13810 13812 13779 13943 14074
mp 13780 13807 14075
intro 14076
= 3975 298
= 1 6
subst 12268 5 178 324 12270
refl 178
law 14081
subst 14079 178 5 14080 14082
subst 14078 5 178 14083 324
mp 13776 14077 14084
mp 227 324 14085
intro 14086
gen 14087
mp 181 13774 14088
intro 14089
dne 14090
intro 14091
= 109 124
= 124 1
= 124 125
= 1 5
refl 1
law 14097
subst 14096 1 0 324 14098
= 1 13038
refl 13036
law 14101
subst 14100 13036 109 13042 14102
subst 14095 0 1 14099 14103
subst 14094 110 124 324 14104
mp 14093 324 14105
intro 14106
mp 177 14092 14107
mp 37 324 14108
intro 14109
gen 14110
mp 13767 324 14111
intro 14112
dne 14113
intro 14114
+ 229 248
= 14116 1
+ 252 251
= 1 14118
+ 252 1
+ 1 252
= 14120 14121
spec 15 233 324
spec 14122 232 14123
refl 13771
law 14125
subst 14119 13771 234 14124 14126
subst 12258 234 13771 14127 324
= 1 249
= 12610 12666
spec 15 229 324
spec 14130 230 14131
refl 231
law 14133
subst 14129 231 13770 14132 14134
subst 14117 231 13771 14128 14135
mp 13772 14115 14136
intro 14137
subst 13106 17 109 324 13112
mp 227 324 14139
intro 14140
mp 13769 14138 14141
intro 14142
= 3975 5
imp 14144 86
all 14145
imp 14146 86
imp 14147 86
= 8 295
imp 14149 86
all 14150
imp 14151 86
imp 14148 14152
spec 191 109 324
spec 14153 17 14154
mp 13764 14155 324
mp 13768 14143 14156
mp 101 324 14157
intro 14158
+ 295 178
= 14160 124
+ 12250 5891
+ 205 14162
+ 13777 14162
= 14163 14164
= 205 13777
= 13777 13782
imp 14167 14093
= 13782 206
= 124 5
imp 14169 14170
all 14171
spec 214 17 324
spec 14172 109 14173
spec 14168 1 14174
= 217 12501
= 216 12500
imp 14176 14177
= 12533 8
= 12524 5
imp 14179 14180
all 14181
spec 40 205 324
spec 14182 13777 14183
spec 14178 14162 14184
mp 14165 14185 324
mp 14166 14175 14186
subst 13106 17 109 14187 13112
intro 14188
+ 12339 5896
+ 216 14190
= 14191 1
* 17 14160
+ 12250 14193
+ 298 6
* 109 14195
+ 12339 14196
= 14197 1
* 109 14160
+ 5891 14199
* 124 14195
+ 5896 14201
= 14202 1
+ 5891 13838
+ 232 14204
+ 12500 14190
= 1 14206
= 14206 1
+ 5891 12250
+ 14014 14209
+ 5896 12339
+ 14016 14211
= 14212 1
+ 109 14209
+ 232 14214
+ 124 14211
+ 251 14216
= 14217 13949
+ 124 6003
+ 5896 125
= 14219 14220
spec 12719 5891 12720
spec 14221 12250 14222
refl 14215
law 14224
subst 14218 14214 14204 14223 14225
spec 14032 14209 14039
subst 14213 14215 14205 14226 14227
+ 14014 14162
+ 14016 14190
= 14230 14031
+ 1 12339
= 13954 14232
spec 15 12250 324
spec 14233 5891 14234
refl 14229
law 14236
subst 14231 14162 14209 14235 14237
+ 1 14190
= 14206 14239
refl 14164
law 14241
subst 14240 13777 14014 14069 14242
subst 14208 14229 14210 14238 14243
subst 14208 14210 14205 14228 14244
subst 14207 14164 14205 14245 14242
+ 232 13838
+ 5891 14247
+ 5896 13949
+ 251 6003
= 14249 14250
+ 5929 8
+ 5929 1
+ 5 14253
= 14252 14254
all 14255
spec 34 5891 324
spec 14256 232 14257
spec 14251 13838 14258
= 14202 6003
= 14201 1
+ 51 3976
* 109 14262
+ 5 298
+ 51 14264
* 124 14265
= 14266 1
+ 232 12250
+ 109 14268
spec 13970 12250 13971
* 109 3976
+ 12898 14271
* 124 14264
+ 13274 14273
= 14274 1
+ 109 14271
+ 124 14273
= 14277 125
= 14273 1
+ 3798 12250
+ 3806 12339
= 14281 14232
refl 14280
law 14283
subst 14282 3798 232 13985 14284
spec 12917 295 13989
subst 14279 14280 14268 14285 14286
refl 14276
law 14288
subst 14278 14271 14268 14287 14289
+ 1 14273
= 14274 14291
refl 14272
law 14293
subst 14292 12898 109 13305 14294
subst 14275 14276 14269 14290 14295
spec 13312 3976 13313
subst 14267 14272 14269 14296 14297
subst 14267 14269 14247 14270 14298
= 14201 3752
= 14195 1
+ 298 12703
= 14302 1
+ 298 5
+ 51 14304
= 14305 12692
+ 1 298
= 13377 14307
spec 15 295 324
spec 14308 1 14309
refl 13374
law 14311
subst 14306 3975 3976 14310 14312
+ 298 12692
+ 51 13377
= 14314 14315
+ 291 8
+ 291 1
+ 5 14318
= 14317 14319
all 14320
spec 34 295 324
spec 14321 51 14322
spec 14316 1 14323
subst 14303 13374 14262 14313 14324
= 14195 13377
refl 14160
law 14327
subst 14326 178 12692 12748 14328
subst 14301 13373 14262 14325 14329
refl 14199
law 14331
subst 14300 14160 14262 14330 14332
subst 14261 14263 14247 14299 14333
refl 14200
law 14335
subst 14260 14199 14247 14334 14336
subst 14203 14248 14205 14259 14337
subst 14203 14205 14164 14246 14338
+ 12339 3798
+ 5896 3752
= 14340 14341
= 1 14195
subst 14343 14160 124 324 14328
subst 14342 124 14160 14344 324
subst 14198 14200 14164 14339 14345
+ 17 14209
+ 230 14347
= 1 14197
+ 17 5891
+ 230 14350
+ 12250 14351
+ 109 5896
+ 229 14353
+ 12339 14354
= 14355 1
+ 12250 14350
+ 230 14357
+ 12339 14353
+ 229 14359
= 14360 12839
= 14359 1
+ 17 14162
+ 109 14190
= 14364 110
refl 14363
law 14366
subst 14365 14162 14209 14235 14367
+ 12339 110
+ 109 13954
= 14369 14370
* 295 291
+ 14372 8
+ 14372 1
+ 5 14374
= 14373 14375
all 14376
spec 34 12250 324
spec 14377 17 14378
spec 14371 5891 14379
subst 14362 14363 14347 14368 14380
refl 14358
law 14382
subst 14361 14357 14347 14381 14383
+ 12339 12839
+ 229 13954
= 14385 14386
spec 14377 230 14378
spec 14387 14350 14388
subst 14356 14358 14348 14384 14389
= 14197 13954
= 14196 1
* 17 14262
* 109 14265
= 14394 1
+ 230 5891
+ 17 14396
spec 12893 5891 12894
* 17 3976
+ 12656 14399
* 109 14264
+ 12898 14401
= 14402 1
+ 17 14399
+ 109 14401
= 14405 110
= 14401 1
+ 67 5891
+ 132 5896
= 14409 6004
refl 14408
law 14411
subst 14410 67 230 12911 14412
spec 12676 295 12920
subst 14407 14408 14396 14413 14414
refl 14404
law 14416
subst 14406 14399 14396 14415 14417
+ 1 14401
= 14402 14419
refl 14400
law 14421
subst 14420 12656 17 12928 14422
subst 14403 14404 14397 14418 14423
spec 12935 3976 12936
subst 14395 14400 14397 14424 14425
subst 14395 14397 14351 14398 14426
= 14196 3798
refl 14193
law 14429
subst 14428 14160 14262 14330 14430
subst 14392 14393 14351 14427 14431
refl 14194
law 14433
subst 14391 14193 14351 14432 14434
subst 14198 14352 14348 14390 14435
subst 14349 14194 14348 14436 14434
+ 12950 14209
spec 12964 14209 12965
+ 12950 14162
+ 12952 14190
= 14441 12963
refl 14440
law 14443
subst 14442 14162 14209 14235 14444
= 14191 14239
refl 14163
law 14447
subst 14446 205 12950 13003 14448
subst 14192 14440 14438 14445 14449
subst 14192 14438 14348 14439 14450
subst 14192 14348 14194 14437 14451
subst 14192 14194 14164 14346 14452
mp 14165 14189 14453
intro 14454
= 13377 295
subst 14456 5 178 14083 324
mp 14161 14455 14457
mp 227 324 14458
intro 14459
gen 14460
mp 181 13774 14461
intro 14462
dne 14463
intro 14464
= 295 1
= 295 3975
+ 295 0
= 1 14468
add0 124
law 14470
refl 13038
law 14472
subst 14469 13038 124 14471 14473
subst 14467 0 1 14099 14474
subst 14466 125 109 324 14475
mp 12380 324 14476
intro 14477
mp 177 14465 14478
mp 37 324 14479
intro 14480
gen 14481
mp 128 324 14482
intro 14483
dne 14484
mp 101 324 14485
intro 14486
mp 13764 14159 14487
intro 14488
dne 14489
intro 14490
intro 14491
gen 14492
gen 14493
gen 14494
gen 14495
mp 241 13763 14496
intro 14497
imp 114 86
imp 12464 12446
spec 107 17 324
spec 14500 5 14501
imp 13781 227
spec 14172 5 14173
spec 14503 1 14504
+ 218 1
= 14506 216
imp 14507 86
all 14508
imp 14509 86
= 12533 5
imp 14511 86
all 14512
imp 14513 86
= 8 12524
imp 14515 86
all 14516
imp 14517 86
imp 14518 12975
imp 14514 14519
spec 199 205 324
spec 14520 206 14521
mp 222 14522 324
= 7 6
imp 14524 86
all 14525
imp 14526 86
= 25 109
imp 14528 86
all 14529
imp 14530 86
+ 12527 1
= 14532 3806
imp 14533 86
all 14534
imp 14535 86
imp 171 14536
imp 13768 14537
= 125 295
imp 14539 86
all 14540
imp 14541 86
= 131 383
imp 14543 86
all 14544
imp 14545 86
imp 105 14546
imp 14542 14547
all 14548
= 3975 109
imp 14550 86
all 14551
imp 14552 86
+ 377 1
= 14554 132
imp 14555 86
all 14556
imp 14557 86
imp 105 14558
imp 14553 14559
all 14560
all 14561
spec 141 5 324
spec 14562 17 14563
spec 14549 178 14564
spec 14538 178 14565
imp 12446 86
= 8 124
imp 14568 86
all 14569
imp 14570 86
imp 14567 14571
spec 191 17 324
spec 14572 5 14573
mp 14499 14574 324
mp 14531 14566 14575
spec 89 178 324
mp 14527 14576 14577
mp 14510 14523 14578
mp 207 14505 14579
mp 37 14502 14580
mp 114 324 14581
intro 14582
mp 114 324 324
intro 14584
mp 14499 14583 14585
intro 14586
dne 14587
intro 14588
gen 14589
gen 14590
gen 14591
mp 226 14498 14592
intro 14593
= 206 205
imp 14166 12459
imp 13768 14596
= 13777 206
= 109 5
imp 14598 14599
imp 12442 14600
all 14601
spec 211 5 324
spec 14602 17 14603
spec 14597 1 14604
mp 14531 14605 14575
= 1 216
subst 14607 205 206 324 13001
mp 14595 14606 14608
subst 12268 5 17 14609 12270
mp 37 324 14610
intro 14611
imp 129 14503
imp 12516 14171
all 14614
spec 211 17 324
spec 14615 5 14616
spec 14613 1 14617
mp 114 14618 324
mp 207 14619 324
mp 37 324 14620
intro 14621
mp 14499 14612 14622
intro 14623
dne 14624
intro 14625
gen 14626
gen 14627
gen 14628
mp 215 14594 14629
intro 14630
= 13085 0
subst 14094 110 17 324 14104
intro 14633
+ 61 1
= 14635 0
= 12607 0
imp 14637 176
spec 203 61 324
spec 14638 1 14639
+ 233 5
= 14641 1
= 1 13090
mulS 1 5
law 14644
subst 14643 13085 14635 14645 13646
subst 14642 13085 0 324 14646
mp 14636 14640 14647
mp 176 14634 14648
intro 14649
+ 216 13085
+ 216 0
= 14651 14652
= 13652 12732
= 13090 0
imp 14654 14655
* 17 242
+ 1 14657
= 14658 13
= 14657 5
imp 14659 14660
all 14661
spec 46 13085 324
spec 14662 0 14663
spec 14656 216 14664
+ 12524 13090
= 14666 1
* 110 6
* 315 153
= 14669 1
= 12527 1
+ 12524 0
= 1 14672
add0 216
law 14674
refl 14652
law 14676
subst 14673 14652 216 14675 14677
= 1 12524
refl 216
law 14680
subst 14679 216 218 324 14681
subst 14671 216 14652 14678 14682
* 1 153
= 14669 14684
refl 14668
law 14686
subst 14685 110 17 324 14687
subst 14670 218 14652 14683 14688
+ 61 12952
+ 1 14690
= 1 14669
* 12637 12703
* 3961 13365
= 14694 1
+ 13422 12952
+ 13428 1
+ 5 12607
= 14697 14698
spec 22 61 7516
spec 14699 12952 14700
+ 13632 12976
* 124 13365
+ 13633 14703
= 14704 1
+ 13422 12976
+ 13428 14703
= 14707 14697
= 14703 1
+ 109 229
spec 3948 229 3949
+ 13274 130
= 14712 1
+ 124 130
= 14714 125
refl 12985
law 14716
subst 14715 132 229 13285 14717
+ 1 130
= 14712 14719
refl 12982
law 14721
subst 14720 12898 109 13305 14722
subst 14713 12985 14710 14718 14723
spec 13312 5 13313
subst 14709 12982 14710 14724 14725
subst 14709 14710 12952 14711 14726
refl 14706
law 14728
subst 14708 12976 12952 14727 14729
+ 1 14703
= 14704 14731
refl 14702
law 14733
subst 14732 13632 13422 13643 14734
subst 14705 14706 14696 14730 14735
spec 13356 12703 13357
subst 14695 14702 14696 14736 14737
subst 14695 14696 14691 14701 14738
* 12637 6
* 3961 153
= 14741 13354
refl 14740
law 14743
subst 14742 6 12703 13405 14744
subst 14685 110 12637 12709 14687
subst 14670 14740 14693 14745 14746
subst 14670 14693 14691 14739 14747
subst 14692 14668 14691 14748 14687
+ 12952 13422
+ 248 124
+ 14751 13428
= 14752 1
+ 61 109
+ 1 14754
+ 229 14755
+ 233 124
+ 5 14757
+ 248 14758
= 14759 1
+ 229 14754
+ 1 14761
+ 248 14757
+ 5 14763
= 14764 8
spec 13480 109 13486
refl 14762
law 14767
subst 14765 14761 14690 14766 14768
spec 13492 14754 13493
subst 14760 14762 14691 14769 14770
+ 109 13422
+ 229 14772
+ 124 13428
+ 248 14774
= 14775 12610
= 14774 1
+ 109 61
+ 1 14778
+ 124 233
+ 5 14780
= 14781 8
spec 3948 61 3949
refl 14779
law 14784
subst 14782 14778 14754 14783 14785
spec 12848 61 13522
subst 14777 14779 14755 14786 14787
refl 14773
law 14789
subst 14776 14772 14755 14788 14790
+ 14751 1
= 14792 13270
spec 13186 109 13187
spec 14793 13422 14794
subst 14753 14773 14756 14791 14795
subst 14753 14756 14691 14771 14796
+ 12952 13085
+ 14751 13090
= 14799 14792
refl 14798
law 14801
subst 14800 13085 13422 13648 14802
= 14666 13652
= 12524 1
= 12524 3752
subst 14806 6 12703 13405 14681
subst 14805 12976 12952 14727 14807
refl 14651
law 14809
subst 14804 216 12952 14808 14810
subst 14667 14798 14750 14803 14811
subst 14667 14750 14691 14797 14812
subst 14667 14691 14668 14749 14813
subst 14667 14668 14652 14689 14814
mp 14653 14665 14815
mp 14632 14650 14816
mp 227 324 14817
intro 14818
gen 14819
mp 113 324 14820
intro 14821
dne 14822
intro 14823
intro 14824
gen 14825
gen 14826
gen 14827
mp 212 14631 14828
intro 14829
+ 5 178
= 14831 0
= 178 0
imp 14832 14833
imp 202 14834
all 14835
= 12732 0
= 0 0
imp 14837 14838
ind 202
refl 0
law 14841
intro 14842
mp 14839 14840 14843
= 9 0
nz 8
law 14846
s 18
= 14848 1
+ 17 6
= 1 14850
addS 5 1
law 14852
refl 14831
law 14854
subst 14851 14831 9 14853 14855
subst 14849 14831 0 324 14856
mp 14845 14847 14857
intro 14858
dne 14859
intro 14860
intro 14861
gen 14862
mp 14836 14844 14863
gen 14864
mp 204 14830 14865
intro 14866
= 154 17
imp 14868 86
all 14869
imp 14870 86
spec 166 5 324
= 243 17
imp 14873 86
all 14874
imp 14875 86
imp 105 12244
imp 14876 14877
= 12281 17
imp 14879 86
all 14880
imp 14881 86
imp 105 12463
imp 14882 14883
all 14884
spec 122 6 324
spec 14885 1 14886
spec 14878 5 14887
mp 172 12249 324
mp 171 14888 14889
mp 189 14890 324
mp 14871 14872 14891
intro 14892
dne 14893
intro 14894
intro 14895
gen 14896
gen 14897
mp 200 14867 14898
intro 14899
= 12281 109
imp 14901 86
all 14902
imp 14903 86
spec 14902 1 324
+ 124 17
= 1 14906
refl 143
law 14908
subst 14907 143 17 324 14909
subst 13106 17 143 14910 13112
= 13011 125
subst 12581 12485 12638 12750 12583
subst 13013 12638 12485 14913 13056
subst 14912 178 5 14080 14914
subst 13013 143 17 14911 14915
mp 14873 14905 14916
intro 14917
mp 14904 324 14918
intro 14919
gen 14920
mp 181 13774 14921
intro 14922
dne 14923
mp 14876 324 14924
intro 14925
= 109 110
= 1 13036
add0 17
law 14929
refl 13391
law 14931
subst 14928 13391 17 14930 14932
subst 14927 0 1 14099 14933
subst 12464 25 5 324 14934
mp 37 324 14935
intro 14936
dne 14937
mp 14876 324 14938
intro 14939
mp 177 14926 14940
intro 14941
dne 14942
mp 14876 324 14943
intro 14944
gen 14945
mp 104 324 14946
intro 14947
dne 14948
intro 14949
intro 14950
gen 14951
gen 14952
mp 196 14900 14953
intro 14954
imp 171 86
= 8 153
imp 14957 86
all 14958
imp 14959 86
imp 14956 14960
all 14961
imp 191 14962
all 14963
imp 94 86
imp 201 86
all 14966
imp 14967 86
imp 14965 14968
all 14969
ind 191
spec 94 1 324
mp 94 324 14972
intro 14973
dne 14974
intro 14975
gen 14976
mp 14970 14971 14977
= 25 242
imp 14979 86
all 14980
imp 14981 86
= 8 12280
imp 14983 86
all 14984
imp 14985 86
= 8 109
imp 14987 86
all 14988
imp 14989 86
spec 160 1 324
spec 159 17 14991
imp 118 86
spec 14572 1 324
= 12281 6
imp 14995 86
all 14996
imp 14997 86
imp 12446 14998
spec 160 17 324
spec 14999 1 15000
mp 118 15001 324
subst 12463 178 5 14080 15002
mp 14876 324 15003
intro 15004
mp 14993 14994 15005
mp 14990 14992 15006
subst 14986 178 5 14080 15007
mp 14982 324 15008
intro 15009
gen 15010
mp 181 13774 15011
intro 15012
dne 15013
mp 14960 324 15014
intro 15015
= 8 242
imp 15017 86
all 15018
imp 15019 86
spec 94 6 324
subst 15020 0 1 14099 15021
mp 14960 324 15022
intro 15023
mp 177 15016 15024
intro 15025
dne 15026
intro 15027
gen 15028
intro 15029
gen 15030
mp 14964 14978 15031
mp 192 14955 15032
intro 15033
imp 14833 86
= 6 178
imp 15036 86
all 15037
imp 15038 86
imp 15035 15039
imp 183 15040
all 15041
imp 14838 86
= 0 178
imp 15044 86
all 15045
imp 15046 86
imp 15043 15047
ind 183
mp 14838 324 14842
intro 15050
dne 15051
intro 15052
mp 15048 15049 15053
= 178 178
spec 15037 1 324
mp 15055 15056 14082
intro 15057
intro 15058
intro 15059
gen 15060
mp 15042 15054 15061
mp 184 15034 15062
intro 15063
mp 171 14888 324
spec 107 1 324
spec 106 5 15066
mp 14096 15067 12271
mp 189 15065 15068
mp 14871 14872 15069
intro 15070
intro 15071
gen 15072
gen 15073
mp 175 15064 15074
intro 15075
nz 1
law 15077
= 14831 12734
+ 1 6
= 15080 12732
= 6 0
imp 15081 15082
+ 1 153
= 15084 13
= 153 5
imp 15085 15086
all 15087
spec 46 178 324
spec 15088 0 15089
spec 15083 5 15090
= 14850 1
+ 153 5
= 15093 1
= 1 13391
refl 12734
law 15096
subst 15095 12734 5 13395 15097
subst 15094 5 12734 15098 324
+ 51 13
= 1 15093
+ 13365 5
= 15102 1
+ 51 18
= 15104 12692
spec 12784 1 12785
refl 13022
law 15107
subst 15105 8 13 15106 15108
+ 13365 1
+ 51 25
= 15110 15111
spec 13024 5 13025
spec 15112 1 15113
subst 15103 13022 15100 15109 15114
= 15093 13
refl 7
law 15117
subst 15116 6 12703 13405 15118
subst 15094 13021 15100 15115 15119
subst 15101 7 15100 15120 15118
+ 5 12692
+ 17 12703
= 15123 1
+ 17 12692
= 15125 15111
spec 12650 51 12651
spec 15126 1 15127
subst 15124 13022 15100 15109 15128
= 14850 25
subst 15130 178 12692 12748 14855
subst 15092 15122 15100 15129 15131
subst 15092 15100 7 15121 15132
subst 15092 7 12734 15099 15133
mp 15079 15091 15134
mp 14833 15078 15135
mp 86 324 15136
intro 15137
gen 15138
mp 164 324 15139
intro 15140
dne 15141
intro 15142
gen 15143
mp 167 15076 15144
intro 15145
= 243 153
imp 15147 86
all 15148
imp 15149 86
spec 15148 1 324
+ 242 5
= 15152 178
= 1 143
refl 25
law 15155
subst 15154 25 5 324 15156
subst 12268 5 25 15157 12270
= 15152 1
+ 51 42
s 25
s 143
= 1 15162
= 15162 1
+ 42 51
+ 5 109
+ 15166 51
= 15167 1
+ 1 13365
= 15122 13022
spec 34 1 324
spec 33 51 15171
spec 15170 17 15172
+ 1 13388
+ 5 13031
= 15175 8
spec 12979 51 12980
refl 15174
law 15178
subst 15176 13388 13365 15177 15179
+ 15166 1
= 15181 12648
spec 22 17 7516
spec 15182 51 15183
subst 15168 15174 15169 15180 15184
subst 15168 15169 15160 15173 15185
s 42
= 1 15167
+ 42 0
s 15189
+ 15166 0
s 15191
= 15192 178
add0 42
law 15194
refl 15190
law 15196
subst 15193 15189 42 15195 15197
addS 42 0
law 15199
subst 15168 15190 15187 15198 15200
refl 15165
law 15202
subst 15188 15165 15187 15201 15203
= 15162 178
spec 12979 1 12980
refl 15161
law 15207
subst 15205 25 42 15206 15208
subst 15164 15187 15165 15204 15209
subst 15164 15165 15160 15186 15210
subst 15163 15161 15160 15211 15208
+ 13014 5
= 15213 1
+ 51 143
= 15215 12692
refl 15111
law 15217
subst 15216 25 42 15206 15218
= 13015 12706
spec 13024 17 13025
spec 15220 1 15221
subst 15214 15111 15160 15219 15222
= 15152 13
= 242 1
= 1 13031
= 13031 1
= 13037 178
refl 13392
law 15229
subst 15228 13391 17 14930 15230
addS 17 0
law 15232
subst 15227 13392 153 15231 15233
refl 13388
law 15235
subst 15226 13388 153 15234 15236
subst 15225 13388 13365 15177 15237
refl 154
law 15239
subst 15224 153 13365 15238 15240
subst 15159 15110 15160 15223 15241
subst 15159 15160 15161 15212 15242
subst 15153 25 5 15158 15243
mp 155 15151 15244
intro 15245
mp 15150 324 15246
intro 15247
gen 15248
mp 104 324 15249
intro 15250
dne 15251
intro 15252
gen 15253
gen 15254
mp 161 15146 15255
intro 15256
spec 127 1 324
+ 110 5
= 15259 18
= 316 110
= 315 109
imp 15261 15262
= 9892 8
= 455 5
imp 15264 15265
all 15266
spec 40 110 324
spec 15267 17 15268
spec 15263 5 15269
+ 315 17
= 15271 1
+ 1 15166
+ 14906 5
= 1 15274
= 15274 1
+ 17 124
+ 15277 5
= 15278 1
+ 5 12637
spec 12650 1 12651
spec 32 109 15281
+ 17 315
= 15283 25
refl 12648
law 15285
subst 15284 110 12637 12709 15286
+ 15277 1
+ 17 125
= 15288 15289
spec 12615 109 12616
spec 15290 1 15291
subst 15279 12648 15280 15287 15292
subst 15279 15280 15273 15282 15293
= 15274 13
spec 3948 5 3949
refl 144
law 15297
subst 15295 143 15166 15296 15298
subst 15276 15181 15273 15294 15299
subst 15275 144 15273 15300 15298
+ 12637 5
+ 3961 17
= 15303 1
+ 1 143
+ 5 14906
= 15306 8
refl 15305
law 15308
subst 15307 143 15166 15296 15309
+ 3961 1
= 15311 12847
spec 22 109 7516
spec 15312 5 15313
subst 15304 15305 15273 15310 15314
= 15271 42
refl 15259
law 15317
subst 15316 110 12637 12709 15318
subst 15272 15302 15273 15315 15319
subst 15272 15273 144 15301 15320
subst 15272 144 18 324 15321
mp 15260 15270 15322
mp 111 15258 15323
intro 15324
mp 129 324 15325
intro 15326
gen 15327
mp 147 324 15328
intro 15329
dne 15330
intro 15331
gen 15332
gen 15333
gen 15334
mp 152 15257 15335
intro 15336
* 295 109
+ 15338 1
= 15339 130
imp 15340 86
all 15341
imp 15342 86
* 298 124
+ 15344 1
= 15345 15338
imp 15346 86
all 15347
imp 15348 86
+ 229 3752
+ 15338 15350
= 15351 130
spec 15347 15350 324
+ 248 61
+ 15344 15354
= 15355 232
+ 298 17
= 1 15357
refl 13169
law 15359
subst 15358 13169 124 324 15360
subst 9848 124 13169 15361 9856
* 15357 5
+ 248 15363
+ 15344 15364
* 15357 1
= 15365 15366
= 15365 1
+ 229 12250
+ 12390 15369
+ 61 15370
* 13169 110
* 15357 315
= 1 15373
= 15373 1
* 13874 12637
+ 17 298
* 15377 3961
= 15378 1
+ 12390 12250
+ 12643 15380
+ 233 248
+ 5890 12339
+ 15382 15383
= 15384 1
+ 229 15380
+ 61 15386
+ 248 15383
+ 233 15388
= 15389 12607
+ 5890 1
+ 248 15391
+ 5890 12610
= 15392 15393
spec 13484 12390 13485
spec 15394 12250 15395
refl 15387
law 15397
subst 15390 15386 15370 15396 15398
+ 15382 1
= 15400 13479
spec 12629 229 12630
spec 15401 15380 15402
subst 15385 15387 15371 15399 15403
* 295 12637
+ 12654 15405
* 298 3961
+ 12657 15407
= 15408 1
+ 12643 15405
+ 15382 15407
= 15411 15400
= 15407 1
+ 3722 15338
+ 378 15344
= 15415 1
+ 12390 15338
+ 5890 15344
= 15418 15391
spec 5860 109 5861
refl 15417
law 15421
subst 15419 15338 12250 15420 15422
+ 1 15344
= 15415 15424
spec 5860 1 5861
refl 15414
law 15427
subst 15425 3722 12390 15426 15428
subst 15416 15417 15380 15423 15429
* 298 8
+ 378 5795
= 15431 15432
* 291 8
* 291 5
+ 15435 5766
= 15434 15436
all 15437
spec 71 295 324
spec 15438 1 15439
spec 15433 109 15440
subst 15413 15414 15380 15430 15441
refl 15410
law 15443
subst 15412 15405 15380 15442 15444
+ 1 15407
= 15408 15446
refl 15406
law 15448
subst 15447 12654 12643 12681 15449
subst 15409 15410 15381 15445 15450
* 15377 1
+ 67 5795
= 15452 15453
spec 3970 295 3971
spec 15454 12637 15455
subst 15379 15406 15381 15451 15456
subst 15379 15381 15371 15404 15457
* 13874 110
* 15377 315
= 15460 15452
refl 15459
law 15462
subst 15461 110 12637 12709 15463
* 1 315
= 15373 15465
spec 14308 5 14309
refl 15372
law 15468
subst 15466 13169 13874 15467 15469
subst 15375 15459 15376 15464 15470
subst 15375 15376 15371 15458 15471
subst 15374 15372 15371 15472 15469
+ 12390 229
+ 61 15474
+ 12250 15475
+ 5890 248
+ 233 15477
+ 12339 15478
= 15479 1
+ 12250 15474
+ 61 15481
+ 12339 15477
+ 233 15483
= 15484 12607
= 15483 1
+ 12250 229
+ 12390 15487
+ 12339 248
+ 5890 15489
= 15490 15391
spec 14233 229 14234
refl 15488
law 15493
subst 15491 15487 15369 15492 15494
+ 12339 15391
+ 5890 13954
= 15496 15497
spec 14377 12390 14378
spec 15498 229 15499
subst 15486 15488 15370 15495 15500
refl 15482
law 15502
subst 15485 15481 15370 15501 15503
+ 12339 12607
+ 233 13954
= 15505 15506
spec 14377 61 14378
spec 15507 15474 15508
subst 15480 15482 15371 15504 15509
* 13169 1
+ 229 15511
+ 12250 15512
+ 12339 15364
= 15514 13954
= 15364 1
+ 61 12390
+ 229 15517
+ 233 5890
+ 248 15519
= 15520 1
+ 229 12390
+ 61 15522
+ 248 5890
+ 233 15524
= 15525 12607
spec 14130 12390 14131
refl 15523
law 15528
subst 15526 15522 15474 15527 15529
spec 13480 12390 13486
subst 15521 15523 15475 15530 15531
= 15364 12610
= 15363 1
* 13874 1
* 15377 5
= 15536 1
+ 56 3722
+ 66 378
= 15539 1
+ 61 3722
+ 233 378
= 15542 12607
refl 15541
law 15544
subst 15543 3722 12390 15426 15545
+ 1 378
= 15539 15547
refl 15538
law 15549
subst 15548 56 61 12670 15550
subst 15540 15541 15517 15546 15551
spec 15454 1 15455
subst 15537 15538 15517 15552 15553
= 15363 61
refl 15511
law 15556
subst 15555 13169 13874 15467 15557
subst 15534 15535 15517 15554 15558
refl 15512
law 15560
subst 15533 15511 15517 15559 15561
subst 15516 15518 15475 15532 15562
refl 15513
law 15564
subst 15515 15512 15475 15563 15565
+ 1 15364
= 15365 15567
+ 15338 15512
refl 15569
law 15570
subst 15568 15338 12250 15420 15571
subst 15368 15513 15476 15566 15572
subst 15368 15476 15371 15510 15573
subst 15368 15371 15372 15473 15574
subst 15367 110 17 13113 15575
subst 15356 13169 124 15362 15576
mp 15352 15353 15577
intro 15578
mp 15349 324 15579
intro 15580
gen 15581
mp 113 324 15582
intro 15583
dne 15584
mp 15343 324 15585
intro 15586
gen 15587
mp 128 324 15588
intro 15589
dne 15590
intro 15591
intro 15592
gen 15593
gen 15594
gen 15595
gen 15596
mp 142 15337 15597
intro 15598
= 12846 17
spec 14551 8 324
+ 295 18
= 15602 1
= 15602 13
= 1 455
refl 315
law 15606
subst 15605 315 109 324 15607
subst 12470 109 315 15608 12472
+ 1 3961
+ 455 5
= 1 15611
= 15611 1
+ 3963 5
= 15614 1
+ 5 3947
spec 32 124 15281
+ 17 13169
= 15618 25
refl 12847
law 15620
subst 15619 125 3947 13917 15621
+ 3963 1
+ 17 3975
= 15623 15624
spec 12615 124 12616
spec 15625 1 15626
subst 15615 12847 15616 15622 15627
subst 15615 15616 15610 15617 15628
= 15611 13
refl 316
law 15631
subst 15630 315 3961 3979 15632
subst 15613 15311 15610 15629 15633
subst 15612 316 15610 15634 15632
+ 124 13
+ 5 17
+ 295 15637
= 15638 1
+ 1 315
+ 5 455
= 15641 8
refl 15640
law 15643
subst 15642 315 3961 3979 15644
spec 13380 1 13381
spec 12718 5 15646
subst 15639 15640 15610 15645 15647
= 15602 3975
refl 12846
law 15650
subst 15649 8 13 15106 15651
subst 15603 15636 15610 15648 15652
subst 15603 15610 316 15635 15653
subst 15604 315 109 15609 15654
subst 15603 110 17 13113 15655
mp 15600 15601 15656
intro 15657
mp 14553 324 15658
intro 15659
gen 15660
mp 113 324 15661
intro 15662
dne 15663
mp 12442 324 15664
intro 15665
gen 15666
mp 113 324 15667
intro 15668
dne 15669
intro 15670
intro 15671
gen 15672
gen 15673
gen 15674
mp 123 15599 15675
intro 15676
= 12734 1
spec 103 0 324
= 13391 1
subst 15680 5 1 324 13395
mp 15678 15679 15681
intro 15682
intro 15683
gen 15684
gen 15685
mp 108 15677 15686
intro 15687
= 12726 178
spec 97 51 324
subst 14079 178 12692 12748 14082
subst 12731 12692 178 15691 12728
mp 15689 15690 15692
intro 15693
gen 15694
mp 100 15688 15695
intro 15696
spec 92 1 324
spec 3 1 324
mp 3 15698 15699
intro 15700
gen 15701
mp 95 15697 15702
intro 15703
= 12732 1
spec 87 0 324
mp 15705 15706 12738
intro 15707
gen 15708
mp 90 15704 15709
intro 15710
* 66 178
* 17 206
= 15712 15713
imp 81 15714
all 15715
* 56 0
* 5 3473
= 15717 15718
ind 81
* 66 0
= 15721 1
= 0 1
* 5 0
* 17 0
= 15725 67
= 1 15724
mul0 1
law 15728
refl 3473
law 15730
subst 15727 3473 0 15729 15731
refl 15724
law 15733
subst 15726 0 3473 15732 15734
= 1 15725
mul0 5
law 15737
subst 15736 15724 0 15738 15734
subst 15723 15724 15718 15735 15739
mul0 56
law 15741
subst 15722 0 15718 15740 15742
mp 15719 15720 15743
* 109 17
* 15745 6
= 15746 1
+ 79 66
* 15745 5
+ 15749 15745
= 15750 1
+ 80 66
* 109 66
+ 15753 15745
= 15754 1
+ 56 5
* 17 15756
+ 66 17
* 109 15758
= 15759 3798
= 1 218
mulS 5 1
law 15762
subst 15761 206 15756 15763 12807
refl 15757
law 15765
subst 15760 15756 206 15764 15766
= 1 15759
+ 66 1
* 109 15769
+ 15753 3798
= 15770 15771
spec 12918 56 12919
spec 15772 5 15773
subst 15768 15757 15752 15774 15766
subst 15755 15757 15713 15767 15775
+ 1 15745
= 15750 15777
refl 15748
law 15779
subst 15778 79 80 324 15780
subst 15751 15752 15713 15776 15781
mulS 66 1
law 15783
subst 15747 15748 15713 15782 15784
intro 15785
gen 15786
mp 15716 15744 15787
gen 15788
gen 15789
mp 84 15711 15790
intro 15791
* 317 5
= 15793 1
* 1 18
* 5 317
= 15796 1
+ 230 61
+ 229 233
= 15799 1
+ 67 61
+ 132 233
+ 132 1
= 15802 15803
spec 63 1 324
spec 62 5 15805
refl 15801
law 15807
subst 15804 61 56 15806 15808
= 15799 13637
spec 62 17 15805
refl 15798
law 15812
subst 15810 230 67 15811 15813
subst 15800 15801 74 15809 15814
* 5 110
+ 229 56
= 15816 15817
spec 70 17 13334
spec 15818 5 15819
subst 15797 15798 74 15815 15820
* 317 1
* 1 317
= 15822 15823
spec 63 18 324
spec 15824 1 15825
subst 15794 15795 74 15821 15826
gen 15827
gen 15828
gen 15829
mp 78 15792 15830
intro 15831
* 17 14831
+ 66 205
= 15833 15834
imp 69 15835
all 15836
* 5 12732
+ 56 15724
= 15838 15839
ind 69
* 17 12734
= 15842 1
= 66 1
+ 56 0
+ 66 0
= 15846 15769
refl 15845
law 15848
subst 15847 0 15724 15739 15849
= 1 15846
add0 56
law 15852
subst 15851 15845 56 15853 15849
subst 15844 15845 15839 15850 15854
= 15842 67
refl 15838
law 15857
subst 15856 12732 1 12738 15858
subst 15843 56 15839 15855 15859
mp 15840 15841 15860
* 109 14850
= 15862 1
* 17 9
* 109 14848
= 15865 1
+ 65 17
* 109 18
+ 15868 109
= 15869 1
+ 68 17
+ 15745 132
+ 15872 109
= 15873 1
+ 67 17
+ 66 15875
+ 132 109
+ 15745 15877
+ 15745 1
= 15878 15879
mulS 17 1
law 15881
subst 14607 205 15875 15882 13001
refl 15876
law 15884
subst 15880 15875 205 15883 15885
+ 15872 1
+ 15745 15803
= 15887 15888
* 124 109
+ 15890 5
+ 15891 1
+ 15890 8
= 15892 15893
all 15894
spec 23 66 324
spec 15895 67 15896
spec 15889 17 15897
subst 15874 15876 15834 15886 15898
= 15869 12637
refl 15867
law 15901
subst 15900 65 68 324 15902
subst 15870 15871 15834 15899 15903
mulS 17 8
law 15905
subst 15866 15867 15834 15904 15906
= 15862 3798
refl 15833
law 15909
subst 15908 14831 9 14853 15910
subst 15863 15864 15834 15907 15911
intro 15912
gen 15913
mp 15837 15861 15914
gen 15915
gen 15916
mp 72 15832 15917
intro 15918
* 178 5
= 206 15920
imp 62 15921
all 15922
= 3473 48
ind 62
= 15724 1
* 0 5
= 1 15927
spec 49 1 324
refl 48
law 15930
subst 15928 48 0 15929 15931
subst 15926 0 48 15932 15729
mp 15924 15925 15933
= 15758 1
* 6 17
= 1 15936
spec 59 1 324
spec 58 5 15938
refl 15920
law 15940
subst 15937 15920 12760 15939 15941
= 15758 42
refl 15756
law 15944
subst 15943 56 61 324 15945
subst 15935 12760 15920 15942 15946
subst 12779 15756 15920 15947 15763
intro 15948
gen 15949
mp 15923 15934 15950
gen 15951
mp 64 15919 15952
intro 15953
* 6 178
+ 206 178
= 15955 15956
imp 58 15957
all 15958
* 178 0
+ 3473 0
= 15960 15961
ind 58
* 6 0
= 15964 1
+ 15724 0
= 1 15966
add0 3473
law 15968
refl 15961
law 15970
subst 15967 15961 3473 15969 15971
subst 15723 3473 15961 15972 15732
mul0 178
law 15974
subst 15965 0 15961 15973 15975
mp 15962 15963 15976
* 153 6
= 15978 1
+ 55 6
* 153 5
+ 15981 153
= 15982 1
+ 57 6
+ 66 5
+ 15985 153
= 15986 1
+ 57 5
s 15988
+ 15985 17
s 15990
= 15991 1
+ 15756 1
s 15993
+ 15758 5
s 15995
= 15996 1
+ 15756 178
+ 15758 6
= 15999 15080
refl 15998
law 16001
subst 16000 15756 206 15764 16002
= 1 15999
addS 15756 1
law 16005
subst 16004 15998 15994 16006 16002
subst 15997 15998 15956 16003 16007
= 15991 178
+ 15985 1
+ 15769 5
= 16010 16011
+ 15745 5
+ 16013 1
+ 15879 5
= 16014 16015
all 16016
spec 29 56 324
spec 16017 1 16018
spec 16012 5 16019
refl 15989
law 16021
subst 16009 15988 15993 16020 16022
subst 15992 15994 15956 16008 16023
addS 57 5
law 16025
subst 15987 15989 15956 16024 16026
= 15982 15084
refl 15980
law 16029
subst 16028 55 57 324 16030
subst 15983 15984 15956 16027 16031
mulS 6 1
law 16033
subst 15979 15980 15956 16032 16034
intro 16035
gen 16036
mp 15959 15977 16037
gen 16038
mp 60 15954 16039
intro 16040
= 4276 1
+ 3473 1
+ 15724 5
= 16044 1
= 16044 13
refl 16043
law 16047
subst 16046 3473 0 15729 16048
subst 16045 2 1 15699 16049
mulS 1 0
law 16051
subst 16042 16043 1 16050 16052
gen 16053
mp 54 16041 16054
intro 16055
* 0 178
= 16057 0
imp 49 16058
all 16059
* 0 0
= 16061 0
ind 49
mul0 0
law 16064
mp 16062 16063 16065
* 0 6
= 16067 1
+ 48 0
+ 15927 0
= 16070 1
add0 48
law 16072
subst 16071 48 0 324 16073
mulS 0 1
law 16075
subst 16068 16069 0 16074 16076
intro 16077
gen 16078
mp 16060 16066 16079
mp 50 16056 16080
intro 16081
= 110 25
imp 16083 227
= 125 8
imp 16085 14170
all 16086
spec 40 17 324
spec 16087 5 16088
spec 16084 1 16089
= 143 1
= 15166 1
spec 14 5 12727
subst 16092 13 8 16093 324
subst 16091 42 8 16094 15206
mp 36 16090 16095
intro 16096
gen 16097
gen 16098
gen 16099
mp 47 16082 16100
intro 16101
+ 17 178
= 16103 14831
imp 16104 37
imp 38 16105
all 16106
= 12734 12732
imp 16108 101
ind 38
subst 15680 12732 1 12738 324
subst 12239 12734 1 16111 15098
intro 16112
mp 16109 16110 16113
= 15161 9
inj 25 8
law 16116
+ 109 6
= 16118 1
subst 16119 14831 9 14853 324
= 1 16118
addS 17 1
law 16122
refl 16103
law 16124
subst 16121 16103 15161 16123 16125
subst 15164 16103 9 16120 16126
mp 16115 16117 16127
mp 36 324 16128
intro 16129
intro 16130
gen 16131
mp 16107 16114 16132
gen 16133
gen 16134
mp 41 16102 16135
intro 16136
+ 109 18
= 16138 1
+ 317 5
= 16140 1
+ 15637 1
+ 3933 1
+ 17 110
= 16143 16144
spec 12615 17 12616
spec 16145 1 16146
= 16140 13
spec 12979 5 12980
refl 19
law 16150
subst 16148 18 15637 16149 16151
subst 16141 16142 31 16147 16152
= 1 16140
+ 317 1
+ 109 25
= 16155 16156
spec 12863 5 12864
spec 16157 1 16158
subst 16154 19 20 16159 16151
subst 16139 19 31 16153 16160
gen 16161
gen 16162
gen 16163
mp 35 16137 16164
intro 16165
+ 17 13
+ 143 17
= 1 16168
spec 12863 1 12864
spec 12614 5 16170
refl 26
law 16172
subst 16169 26 16167 16171 16173
= 16138 110
refl 20
law 16176
subst 16175 8 13 15106 16177
subst 16139 16167 26 16174 16178
subst 16141 20 26 16179 16159
gen 16180
gen 16181
gen 16182
mp 30 16166 16183
intro 16184
+ 18 178
+ 17 14831
= 16186 16187
imp 21 16188
all 16189
+ 8 0
+ 5 12732
= 16191 16192
ind 21
+ 18 0
= 16195 1
= 18 25
= 1 12734
refl 12732
law 16199
subst 16198 12732 1 12738 16200
refl 8
law 16202
subst 16197 1 12732 16201 16203
add0 8
law 16205
subst 16196 8 16192 16204 16206
mp 16193 16194 16207
+ 317 6
= 16209 1
s 19
s 16140
= 16212 1
s 20
s 16138
= 16215 1
+ 17 9
+ 109 14848
= 16218 110
refl 16217
law 16220
subst 16219 9 14831 14856 16221
= 1 16218
addS 17 8
law 16224
subst 16223 16217 16214 16225 16221
subst 16216 16217 16187 16222 16226
= 16212 178
refl 16211
law 16229
subst 16228 19 20 324 16230
subst 16213 16214 16187 16227 16231
addS 18 1
law 16233
subst 16210 16211 16187 16232 16234
intro 16235
gen 16236
mp 16190 16208 16237
gen 16238
gen 16239
mp 24 16185 16240
intro 16241
+ 178 5
= 14831 16243
imp 14 16244
all 16245
= 12732 2
ind 14
+ 0 5
= 1 16249
refl 2
law 16251
subst 16250 2 1 15699 16252
subst 15678 1 2 16253 12738
mp 16247 16248 16254
s 13
+ 6 17
= 1 16257
spec 11 1 324
spec 10 5 16259
refl 16243
law 16261
subst 16258 16243 16256 16260 16262
= 14848 178
refl 9
law 16265
subst 16264 8 13 324 16266
subst 14849 16256 16243 16263 16267
subst 15092 9 16243 16268 14853
intro 16269
gen 16270
mp 16246 16255 16271
gen 16272
mp 16 16242 16273
intro 16274
+ 6 178
s 14831
= 16276 16277
imp 10 16278
all 16279
+ 178 0
= 16281 12733
ind 10
+ 6 0
= 16284 1
subst 15036 1 12732 16201 14082
add0 178
law 16287
subst 16285 178 12733 16286 16288
mp 16282 16283 16289
+ 153 6
= 16291 1
s 7
s 15093
= 16294 1
s 9
s 14848
= 16297 178
refl 16296
law 16299
subst 16298 9 14831 14856 16300
= 16294 178
refl 16293
law 16303
subst 16302 7 9 324 16304
subst 16295 16296 16277 16301 16305
addS 6 1
law 16307
subst 16292 16293 16277 16306 16308
intro 16309
gen 16310
mp 16280 16290 16311
gen 16312
mp 12 16275 16313
intro 16314
+ 0 178
= 16316 178
imp 3 16317
all 16318
+ 0 0
= 16320 0
ind 3
add0 0
law 16323
mp 16321 16322 16324
+ 0 6
= 16326 1
s 2
s 16249
= 16329 178
refl 16328
law 16331
subst 16330 2 1 324 16332
addS 0 1
law 16334
subst 16327 16328 178 16333 16335
intro 16336
gen 16337
mp 16319 16325 16338
mp 4 16315 16339"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (n2 + 0)) + n12) = (n3 + 0)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ (0 + n7)) + n12) = (0 + n6)) → False)) → False) → (((n0 + ((n3 * n8) + (n2 * n9))) = (n1 + ((n2 * n8) + (n3 * n9)))) → (((n4 + ((n7 * n10) + (n6 * n11))) = (n5 + ((n6 * n10) + (n7 * n11)))) → (((((∀ n12 : Nat, ((((n8 + n11) + n12) = (n9 + n10)) → False)) → False) → ((∀ n12 : Nat, ((((((n4 * n2) + (n5 * n3)) + ((n7 * n0) + (n6 * n1))) + n12) = (((n5 * n2) + (n4 * n3)) + ((n6 * n0) + (n7 * n1)))) → False)) → False)) → ((((∀ n12 : Nat, ((((((n4 * n2) + (n5 * n3)) + ((n7 * n0) + (n6 * n1))) + n12) = (((n5 * n2) + (n4 * n3)) + ((n6 * n0) + (n7 * n1)))) → False)) → False) → ((∀ n12 : Nat, ((((n8 + n11) + n12) = (n9 + n10)) → False)) → False)) → False)) → False))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (n2 + 0)) + n12) = (n3 + 0))) → ((∃ n12 : Nat, (((Nat.succ (0 + n7)) + n12) = (0 + n6))) → (((n0 + ((n3 * n8) + (n2 * n9))) = (n1 + ((n2 * n8) + (n3 * n9)))) → (((n4 + ((n7 * n10) + (n6 * n11))) = (n5 + ((n6 * n10) + (n7 * n11)))) → (((∃ n12 : Nat, (((n8 + n11) + n12) = (n9 + n10))) → (∃ n12 : Nat, (((((n4 * n2) + (n5 * n3)) + ((n7 * n0) + (n6 * n1))) + n12) = (((n5 * n2) + (n4 * n3)) + ((n6 * n0) + (n7 * n1)))))) ∧ ((∃ n12 : Nat, (((((n4 * n2) + (n5 * n3)) + ((n7 * n0) + (n6 * n1))) + n12) = (((n5 * n2) + (n4 * n3)) + ((n6 * n0) + (n7 * n1))))) → (∃ n12 : Nat, (((n8 + n11) + n12) = (n9 + n10))))))))))))))))))))) :=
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
