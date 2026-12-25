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
v n6
+ 13 1
s 14
+ 15 4
v n5
+ 17 1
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
* 17 4
+ 39 40
+ 36 41
* 17 38
* 37 4
+ 43 44
+ 13 45
= 42 46
+ 37 38
s 48
+ 49 4
+ 25 27
= 50 51
imp 52 9
all 53
imp 54 9
v n12
* 13 56
* 17 23
+ 57 58
* 36 0
* 24 6
+ 60 61
+ 59 62
s 63
+ 64 4
* 17 56
* 13 23
+ 66 67
* 24 0
* 36 6
+ 69 70
+ 68 71
= 65 72
imp 73 9
all 74
imp 75 9
imp 55 76
imp 76 55
imp 78 9
imp 77 79
imp 80 9
imp 47 81
imp 35 82
imp 22 83
imp 12 84
all 85
all 86
all 87
all 88
all 89
all 90
all 91
all 92
all 93
all 94
all 95
all 96"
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
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
* 127 17
+ 133 1
* 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
+ 112 5
+ 146 1
= 147 18
imp 148 89
all 149
imp 150 89
imp 151 117
all 152
all 153
all 154
s 17
+ 156 1
= 157 6
imp 158 89
all 159
imp 160 89
imp 108 161
all 162
all 163
= 7 5
imp 165 89
all 166
imp 167 89
imp 168 89
all 169
= 157 5
imp 171 89
all 172
imp 173 89
imp 104 89
imp 174 175
all 176
all 177
= 1 0
imp 179 89
s 1
= 5 181
imp 182 89
all 183
imp 184 89
imp 180 185
all 186
imp 108 89
= 8 17
imp 189 89
all 190
imp 191 89
imp 188 192
all 193
all 194
imp 175 174
imp 108 196
all 197
all 198
imp 192 104
imp 108 200
all 201
all 202
= 8 0
imp 204 179
all 205
all 206
* 17 181
* 5 181
= 208 209
imp 210 37
imp 117 211
all 212
all 213
all 214
all 211
all 216
all 217
* 112 6
+ 219 1
* 17 6
= 220 221
imp 222 89
all 223
imp 224 89
imp 225 117
all 226
all 227
all 228
= 112 17
imp 230 89
* 5 112
* 1 17
+ 232 233
* 1 112
* 5 17
+ 235 236
= 234 237
imp 238 104
imp 231 239
all 240
all 241
all 242
all 243
s 112
+ 245 1
= 246 127
imp 247 89
all 248
imp 249 89
* 17 127
+ 251 232
+ 252 1
* 5 127
* 17 112
+ 254 255
= 253 256
imp 257 89
all 258
imp 259 89
imp 108 260
imp 250 261
all 262
all 263
all 264
all 265
imp 260 108
imp 250 267
all 268
all 269
all 270
all 271
s 252
+ 273 1
= 274 256
imp 275 89
all 276
imp 277 89
imp 174 278
imp 250 279
all 280
all 281
all 282
all 283
imp 278 174
imp 250 285
all 286
all 287
all 288
all 289
v n6
v n12
* 291 292
v n5
v n11
* 294 295
+ 293 296
v n7
v n10
* 298 299
v n8
v n9
* 301 302
+ 300 303
+ 297 304
s 305
+ 306 1
* 294 292
* 291 295
+ 308 309
* 301 299
* 298 302
+ 311 312
+ 310 313
= 307 314
imp 315 89
all 316
imp 317 89
+ 127 5
s 319
+ 320 1
+ 112 17
= 321 322
imp 323 89
all 324
imp 325 89
imp 318 326
imp 326 318
hyp
* 319 302
* 322 299
+ 330 331
s 332
+ 333 1
* 322 302
* 319 299
+ 335 336
= 334 337
imp 338 89
all 339
imp 340 89
* 332 294
* 337 291
+ 342 343
s 344
+ 345 1
* 337 294
* 332 291
+ 347 348
= 346 349
imp 350 89
all 351
imp 352 89
v n13
* 298 354
+ 355 293
* 301 295
* 302 299
+ 357 358
+ 356 359
s 360
+ 361 1
* 291 354
* 298 292
+ 363 364
* 302 295
+ 366 311
+ 365 367
= 362 368
imp 369 89
all 370
imp 371 89
spec 370 1 329
* 302 127
* 299 112
+ 374 375
+ 292 376
* 377 291
* 299 127
* 302 112
+ 379 380
+ 295 381
* 382 294
+ 378 383
* 294 17
* 291 5
+ 385 386
+ 301 387
* 388 302
* 291 17
* 294 5
+ 390 391
+ 298 392
* 393 299
+ 389 394
+ 384 395
* 346 51
* 349 0
+ 397 398
+ 396 399
* 382 291
* 377 294
+ 401 402
* 393 302
* 388 299
+ 404 405
+ 403 406
* 349 51
* 346 0
+ 408 409
+ 407 410
= 400 411
+ 307 411
+ 314 411
= 413 414
+ 361 5
+ 416 1
+ 368 1
= 417 418
= 416 368
imp 419 420
v n14
* 301 422
+ 423 355
* 302 292
* 299 295
+ 425 426
+ 424 427
s 428
+ 429 17
+ 430 1
= 431 8
= 430 5
imp 432 433
all 434
spec 40 307 329
spec 435 314 436
spec 421 411 437
mp 415 438 329
intro 439
* 295 294
+ 441 379
+ 292 442
* 443 298
* 299 294
* 295 127
+ 445 446
+ 354 447
* 448 291
+ 444 449
* 298 112
+ 451 390
+ 301 452
* 453 299
* 291 112
* 298 17
+ 455 456
+ 302 457
* 458 295
+ 454 459
+ 450 460
+ 127 112
* 462 299
+ 294 17
* 464 295
+ 463 465
* 466 291
* 464 299
* 462 295
+ 468 469
* 470 298
+ 467 471
* 472 51
* 470 291
* 466 298
+ 474 475
s 476
+ 477 5
* 478 0
+ 473 479
+ 461 480
+ 416 481
= 482 1
+ 314 400
+ 368 481
= 418 485
* 448 298
* 443 291
+ 487 488
* 458 299
* 453 295
+ 490 491
+ 489 492
* 478 51
* 472 0
+ 494 495
+ 493 496
= 1 497
refl 400
law 499
subst 498 400 411 329 500
refl 414
law 502
subst 486 411 400 501 503
* 294 302
* 5 505
* 294 299
* 5 507
* 291 302
* 5 509
* 291 299
* 5 511
* 17 505
* 17 507
* 17 509
* 17 511
* 112 505
* 112 507
* 112 509
* 112 511
* 127 505
* 127 507
* 127 509
* 127 511
+ 303 311
+ 300 525
+ 312 526
+ 293 527
+ 309 528
+ 308 529
+ 296 530
+ 524 531
+ 523 532
+ 522 533
+ 521 534
+ 520 535
+ 519 536
+ 518 537
+ 517 538
+ 516 539
+ 515 540
+ 514 541
+ 513 542
+ 512 543
+ 510 544
+ 508 545
+ 506 546
+ 1 547
+ 51 548
+ 368 497
= 1 550
= 550 1
+ 312 311
+ 309 553
+ 308 554
+ 293 304
+ 296 556
+ 524 557
+ 523 558
+ 522 559
+ 521 560
+ 520 561
+ 519 562
+ 518 563
+ 517 564
+ 516 565
+ 515 566
+ 514 567
+ 513 568
+ 512 569
+ 510 570
+ 508 571
+ 506 572
+ 1 573
+ 51 574
+ 555 575
+ 311 366
+ 364 577
+ 363 578
* 17 309
* 17 300
* 298 295
* 17 582
* 112 309
* 112 300
* 112 582
* 127 309
* 127 300
* 127 582
* 294 511
* 294 309
* 294 300
* 294 582
+ 355 359
+ 293 594
+ 593 595
+ 592 596
+ 591 597
+ 590 598
+ 589 599
+ 588 600
+ 587 601
+ 524 602
+ 586 603
+ 585 604
+ 584 605
+ 520 606
+ 583 607
+ 581 608
+ 580 609
+ 516 610
+ 5 611
+ 51 612
+ 579 613
= 614 1
+ 296 529
+ 524 616
+ 523 617
+ 522 618
+ 521 619
+ 520 620
+ 519 621
+ 518 622
+ 517 623
+ 516 624
+ 515 625
+ 514 626
+ 513 627
+ 512 628
+ 510 629
+ 508 630
+ 506 631
+ 1 632
+ 51 633
+ 308 634
+ 358 366
+ 357 636
+ 311 637
+ 355 638
+ 364 639
+ 293 640
+ 593 641
+ 592 642
+ 591 643
+ 590 644
+ 589 645
+ 588 646
+ 587 647
+ 524 648
+ 586 649
+ 585 650
+ 584 651
+ 520 652
+ 583 653
+ 581 654
+ 580 655
+ 516 656
+ 5 657
+ 51 658
+ 363 659
= 660 1
+ 308 633
+ 51 662
+ 363 658
+ 51 664
+ 51 1
= 665 666
= 664 1
+ 308 632
+ 1 669
+ 363 657
+ 5 671
= 672 8
= 671 1
+ 308 631
+ 506 675
+ 363 656
+ 516 677
+ 516 1
= 678 679
= 677 1
+ 308 630
+ 508 682
+ 363 655
+ 580 684
+ 580 1
= 685 686
= 684 1
+ 308 629
+ 510 689
+ 363 654
+ 581 691
+ 581 1
= 692 693
= 691 1
+ 308 628
+ 512 696
+ 363 653
+ 583 698
+ 583 1
= 699 700
= 698 1
+ 308 627
+ 513 703
+ 363 652
+ 520 705
+ 520 1
= 706 707
= 705 1
+ 308 626
+ 514 710
+ 363 651
+ 584 712
+ 584 1
= 713 714
= 712 1
+ 308 625
+ 515 717
+ 363 650
+ 585 719
+ 585 1
= 720 721
= 719 1
+ 308 624
+ 516 724
+ 363 649
+ 586 726
+ 586 1
= 727 728
= 726 1
+ 308 623
+ 517 731
+ 363 648
+ 524 733
+ 524 1
= 734 735
= 733 1
+ 308 622
+ 518 738
+ 363 647
+ 587 740
+ 587 1
= 741 742
= 740 1
+ 308 621
+ 519 745
+ 363 646
+ 588 747
+ 588 1
= 748 749
= 747 1
+ 308 620
+ 520 752
+ 363 645
+ 589 754
+ 589 1
= 755 756
= 754 1
+ 308 619
+ 521 759
+ 363 644
+ 590 761
+ 590 1
= 762 763
= 761 1
+ 308 618
+ 522 766
+ 363 643
+ 591 768
+ 591 1
= 769 770
= 768 1
+ 308 617
+ 523 773
+ 363 642
+ 592 775
+ 592 1
= 776 777
= 775 1
+ 308 616
+ 524 780
+ 363 641
+ 593 782
+ 593 1
= 783 784
+ 293 1
+ 363 786
+ 363 1
+ 293 788
= 787 789
* 298 422
+ 791 8
+ 791 1
+ 5 793
= 792 794
all 795
spec 34 308 329
spec 796 296 797
spec 790 529 798
refl 781
law 800
subst 785 780 531 799 801
+ 363 784
+ 593 788
= 803 804
spec 796 524 797
spec 805 616 806
subst 779 781 532 802 807
refl 774
law 809
subst 778 773 532 808 810
+ 363 777
+ 592 788
= 812 813
spec 796 523 797
spec 814 617 815
subst 772 774 533 811 816
refl 767
law 818
subst 771 766 533 817 819
+ 363 770
+ 591 788
= 821 822
spec 796 522 797
spec 823 618 824
subst 765 767 534 820 825
refl 760
law 827
subst 764 759 534 826 828
+ 363 763
+ 590 788
= 830 831
spec 796 521 797
spec 832 619 833
subst 758 760 535 829 834
refl 753
law 836
subst 757 752 535 835 837
+ 363 756
+ 589 788
= 839 840
spec 796 520 797
spec 841 620 842
subst 751 753 536 838 843
refl 746
law 845
subst 750 745 536 844 846
+ 363 749
+ 588 788
= 848 849
spec 796 519 797
spec 850 621 851
subst 744 746 537 847 852
refl 739
law 854
subst 743 738 537 853 855
+ 363 742
+ 587 788
= 857 858
spec 796 518 797
spec 859 622 860
subst 737 739 538 856 861
refl 732
law 863
subst 736 731 538 862 864
+ 363 735
+ 524 788
= 866 867
spec 796 517 797
spec 868 623 869
subst 730 732 539 865 870
refl 725
law 872
subst 729 724 539 871 873
+ 363 728
+ 586 788
= 875 876
spec 796 516 797
spec 877 624 878
subst 723 725 540 874 879
refl 718
law 881
subst 722 717 540 880 882
+ 363 721
+ 585 788
= 884 885
spec 796 515 797
spec 886 625 887
subst 716 718 541 883 888
refl 711
law 890
subst 715 710 541 889 891
+ 363 714
+ 584 788
= 893 894
spec 796 514 797
spec 895 626 896
subst 709 711 542 892 897
refl 704
law 899
subst 708 703 542 898 900
+ 363 707
+ 520 788
= 902 903
spec 796 513 797
spec 904 627 905
subst 702 704 543 901 906
refl 697
law 908
subst 701 696 543 907 909
+ 363 700
+ 583 788
= 911 912
spec 796 512 797
spec 913 628 914
subst 695 697 544 910 915
refl 690
law 917
subst 694 689 544 916 918
+ 363 693
+ 581 788
= 920 921
spec 796 510 797
spec 922 629 923
subst 688 690 545 919 924
refl 683
law 926
subst 687 682 545 925 927
+ 363 686
+ 580 788
= 929 930
spec 796 508 797
spec 931 630 932
subst 681 683 546 928 933
refl 676
law 935
subst 680 675 546 934 936
+ 363 679
+ 516 788
= 938 939
spec 796 506 797
spec 940 631 941
subst 674 676 547 937 942
refl 670
law 944
subst 673 669 547 943 945
+ 363 8
+ 5 788
= 947 948
spec 796 1 797
spec 949 632 950
subst 668 670 548 946 951
refl 663
law 953
subst 667 662 548 952 954
+ 363 666
+ 51 788
= 956 957
spec 796 51 797
spec 958 633 959
subst 661 663 549 955 960
+ 554 575
+ 308 962
+ 578 613
+ 363 964
= 965 788
= 964 1
+ 296 528
+ 524 968
+ 523 969
+ 522 970
+ 521 971
+ 520 972
+ 519 973
+ 518 974
+ 517 975
+ 516 976
+ 515 977
+ 514 978
+ 513 979
+ 512 980
+ 510 981
+ 508 982
+ 506 983
+ 1 984
+ 51 985
+ 309 986
+ 293 639
+ 593 988
+ 592 989
+ 591 990
+ 590 991
+ 589 992
+ 588 993
+ 587 994
+ 524 995
+ 586 996
+ 585 997
+ 584 998
+ 520 999
+ 583 1000
+ 581 1001
+ 580 1002
+ 516 1003
+ 5 1004
+ 51 1005
+ 364 1006
= 1007 1
+ 309 985
+ 51 1009
+ 364 1005
+ 51 1011
= 1012 666
= 1011 1
+ 309 984
+ 1 1015
+ 364 1004
+ 5 1017
= 1018 8
= 1017 1
+ 309 983
+ 506 1021
+ 364 1003
+ 516 1023
= 1024 679
= 1023 1
+ 309 982
+ 508 1027
+ 364 1002
+ 580 1029
= 1030 686
= 1029 1
+ 309 981
+ 510 1033
+ 364 1001
+ 581 1035
= 1036 693
= 1035 1
+ 309 980
+ 512 1039
+ 364 1000
+ 583 1041
= 1042 700
= 1041 1
+ 309 979
+ 513 1045
+ 364 999
+ 520 1047
= 1048 707
= 1047 1
+ 309 978
+ 514 1051
+ 364 998
+ 584 1053
= 1054 714
= 1053 1
+ 309 977
+ 515 1057
+ 364 997
+ 585 1059
= 1060 721
= 1059 1
+ 309 976
+ 516 1063
+ 364 996
+ 586 1065
= 1066 728
= 1065 1
+ 309 975
+ 517 1069
+ 364 995
+ 524 1071
= 1072 735
= 1071 1
+ 309 974
+ 518 1075
+ 364 994
+ 587 1077
= 1078 742
= 1077 1
+ 309 973
+ 519 1081
+ 364 993
+ 588 1083
= 1084 749
= 1083 1
+ 309 972
+ 520 1087
+ 364 992
+ 589 1089
= 1090 756
= 1089 1
+ 309 971
+ 521 1093
+ 364 991
+ 590 1095
= 1096 763
= 1095 1
+ 309 970
+ 522 1099
+ 364 990
+ 591 1101
= 1102 770
= 1101 1
+ 309 969
+ 523 1105
+ 364 989
+ 592 1107
= 1108 777
= 1107 1
+ 309 968
+ 524 1111
+ 364 988
+ 593 1113
= 1114 784
+ 364 786
+ 364 1
+ 293 1117
= 1116 1118
* 301 354
+ 1120 8
+ 1120 1
+ 5 1122
= 1121 1123
all 1124
spec 34 309 329
spec 1125 296 1126
spec 1119 528 1127
refl 1112
law 1129
subst 1115 1111 616 1128 1130
+ 364 784
+ 593 1117
= 1132 1133
spec 1125 524 1126
spec 1134 968 1135
subst 1110 1112 617 1131 1136
refl 1106
law 1138
subst 1109 1105 617 1137 1139
+ 364 777
+ 592 1117
= 1141 1142
spec 1125 523 1126
spec 1143 969 1144
subst 1104 1106 618 1140 1145
refl 1100
law 1147
subst 1103 1099 618 1146 1148
+ 364 770
+ 591 1117
= 1150 1151
spec 1125 522 1126
spec 1152 970 1153
subst 1098 1100 619 1149 1154
refl 1094
law 1156
subst 1097 1093 619 1155 1157
+ 364 763
+ 590 1117
= 1159 1160
spec 1125 521 1126
spec 1161 971 1162
subst 1092 1094 620 1158 1163
refl 1088
law 1165
subst 1091 1087 620 1164 1166
+ 364 756
+ 589 1117
= 1168 1169
spec 1125 520 1126
spec 1170 972 1171
subst 1086 1088 621 1167 1172
refl 1082
law 1174
subst 1085 1081 621 1173 1175
+ 364 749
+ 588 1117
= 1177 1178
spec 1125 519 1126
spec 1179 973 1180
subst 1080 1082 622 1176 1181
refl 1076
law 1183
subst 1079 1075 622 1182 1184
+ 364 742
+ 587 1117
= 1186 1187
spec 1125 518 1126
spec 1188 974 1189
subst 1074 1076 623 1185 1190
refl 1070
law 1192
subst 1073 1069 623 1191 1193
+ 364 735
+ 524 1117
= 1195 1196
spec 1125 517 1126
spec 1197 975 1198
subst 1068 1070 624 1194 1199
refl 1064
law 1201
subst 1067 1063 624 1200 1202
+ 364 728
+ 586 1117
= 1204 1205
spec 1125 516 1126
spec 1206 976 1207
subst 1062 1064 625 1203 1208
refl 1058
law 1210
subst 1061 1057 625 1209 1211
+ 364 721
+ 585 1117
= 1213 1214
spec 1125 515 1126
spec 1215 977 1216
subst 1056 1058 626 1212 1217
refl 1052
law 1219
subst 1055 1051 626 1218 1220
+ 364 714
+ 584 1117
= 1222 1223
spec 1125 514 1126
spec 1224 978 1225
subst 1050 1052 627 1221 1226
refl 1046
law 1228
subst 1049 1045 627 1227 1229
+ 364 707
+ 520 1117
= 1231 1232
spec 1125 513 1126
spec 1233 979 1234
subst 1044 1046 628 1230 1235
refl 1040
law 1237
subst 1043 1039 628 1236 1238
+ 364 700
+ 583 1117
= 1240 1241
spec 1125 512 1126
spec 1242 980 1243
subst 1038 1040 629 1239 1244
refl 1034
law 1246
subst 1037 1033 629 1245 1247
+ 364 693
+ 581 1117
= 1249 1250
spec 1125 510 1126
spec 1251 981 1252
subst 1032 1034 630 1248 1253
refl 1028
law 1255
subst 1031 1027 630 1254 1256
+ 364 686
+ 580 1117
= 1258 1259
spec 1125 508 1126
spec 1260 982 1261
subst 1026 1028 631 1257 1262
refl 1022
law 1264
subst 1025 1021 631 1263 1265
+ 364 679
+ 516 1117
= 1267 1268
spec 1125 506 1126
spec 1269 983 1270
subst 1020 1022 632 1266 1271
refl 1016
law 1273
subst 1019 1015 632 1272 1274
+ 364 8
+ 5 1117
= 1276 1277
spec 1125 1 1126
spec 1278 984 1279
subst 1014 1016 633 1275 1280
refl 1010
law 1282
subst 1013 1009 633 1281 1283
+ 364 666
+ 51 1117
= 1285 1286
spec 1125 51 1126
spec 1287 985 1288
subst 1008 1010 634 1284 1289
+ 553 575
+ 309 1291
+ 577 613
+ 364 1293
= 1294 1117
= 1293 1
+ 293 526
+ 296 1297
+ 524 1298
+ 523 1299
+ 522 1300
+ 521 1301
+ 520 1302
+ 519 1303
+ 518 1304
+ 517 1305
+ 516 1306
+ 515 1307
+ 514 1308
+ 513 1309
+ 512 1310
+ 510 1311
+ 508 1312
+ 506 1313
+ 1 1314
+ 51 1315
+ 312 1316
+ 355 637
+ 293 1318
+ 593 1319
+ 592 1320
+ 591 1321
+ 590 1322
+ 589 1323
+ 588 1324
+ 587 1325
+ 524 1326
+ 586 1327
+ 585 1328
+ 584 1329
+ 520 1330
+ 583 1331
+ 581 1332
+ 580 1333
+ 516 1334
+ 5 1335
+ 51 1336
+ 311 1337
= 1338 1
+ 312 1315
+ 51 1340
+ 311 1336
+ 51 1342
= 1343 666
= 1342 1
+ 312 1314
+ 1 1346
+ 311 1335
+ 5 1348
= 1349 8
= 1348 1
+ 312 1313
+ 506 1352
+ 311 1334
+ 516 1354
= 1355 679
= 1354 1
+ 312 1312
+ 508 1358
+ 311 1333
+ 580 1360
= 1361 686
= 1360 1
+ 312 1311
+ 510 1364
+ 311 1332
+ 581 1366
= 1367 693
= 1366 1
+ 312 1310
+ 512 1370
+ 311 1331
+ 583 1372
= 1373 700
= 1372 1
+ 312 1309
+ 513 1376
+ 311 1330
+ 520 1378
= 1379 707
= 1378 1
+ 312 1308
+ 514 1382
+ 311 1329
+ 584 1384
= 1385 714
= 1384 1
+ 312 1307
+ 515 1388
+ 311 1328
+ 585 1390
= 1391 721
= 1390 1
+ 312 1306
+ 516 1394
+ 311 1327
+ 586 1396
= 1397 728
= 1396 1
+ 312 1305
+ 517 1400
+ 311 1326
+ 524 1402
= 1403 735
= 1402 1
+ 312 1304
+ 518 1406
+ 311 1325
+ 587 1408
= 1409 742
= 1408 1
+ 312 1303
+ 519 1412
+ 311 1324
+ 588 1414
= 1415 749
= 1414 1
+ 312 1302
+ 520 1418
+ 311 1323
+ 589 1420
= 1421 756
= 1420 1
+ 312 1301
+ 521 1424
+ 311 1322
+ 590 1426
= 1427 763
= 1426 1
+ 312 1300
+ 522 1430
+ 311 1321
+ 591 1432
= 1433 770
= 1432 1
+ 312 1299
+ 523 1436
+ 311 1320
+ 592 1438
= 1439 777
= 1438 1
+ 312 1298
+ 524 1442
+ 311 1319
+ 593 1444
= 1445 784
= 1444 1
+ 312 1297
+ 296 1448
+ 311 1318
+ 293 1450
= 1451 786
+ 355 1
+ 311 1453
+ 311 1
+ 355 1455
= 1454 1456
+ 366 8
+ 366 1
+ 5 1459
= 1458 1460
all 1461
spec 34 312 329
spec 1462 293 1463
spec 1457 526 1464
refl 1449
law 1466
subst 1452 1448 528 1465 1467
+ 311 786
+ 293 1455
= 1469 1470
spec 1462 296 1463
spec 1471 1297 1472
subst 1447 1449 968 1468 1473
refl 1443
law 1475
subst 1446 1442 968 1474 1476
+ 311 784
+ 593 1455
= 1478 1479
spec 1462 524 1463
spec 1480 1298 1481
subst 1441 1443 969 1477 1482
refl 1437
law 1484
subst 1440 1436 969 1483 1485
+ 311 777
+ 592 1455
= 1487 1488
spec 1462 523 1463
spec 1489 1299 1490
subst 1435 1437 970 1486 1491
refl 1431
law 1493
subst 1434 1430 970 1492 1494
+ 311 770
+ 591 1455
= 1496 1497
spec 1462 522 1463
spec 1498 1300 1499
subst 1429 1431 971 1495 1500
refl 1425
law 1502
subst 1428 1424 971 1501 1503
+ 311 763
+ 590 1455
= 1505 1506
spec 1462 521 1463
spec 1507 1301 1508
subst 1423 1425 972 1504 1509
refl 1419
law 1511
subst 1422 1418 972 1510 1512
+ 311 756
+ 589 1455
= 1514 1515
spec 1462 520 1463
spec 1516 1302 1517
subst 1417 1419 973 1513 1518
refl 1413
law 1520
subst 1416 1412 973 1519 1521
+ 311 749
+ 588 1455
= 1523 1524
spec 1462 519 1463
spec 1525 1303 1526
subst 1411 1413 974 1522 1527
refl 1407
law 1529
subst 1410 1406 974 1528 1530
+ 311 742
+ 587 1455
= 1532 1533
spec 1462 518 1463
spec 1534 1304 1535
subst 1405 1407 975 1531 1536
refl 1401
law 1538
subst 1404 1400 975 1537 1539
+ 311 735
+ 524 1455
= 1541 1542
spec 1462 517 1463
spec 1543 1305 1544
subst 1399 1401 976 1540 1545
refl 1395
law 1547
subst 1398 1394 976 1546 1548
+ 311 728
+ 586 1455
= 1550 1551
spec 1462 516 1463
spec 1552 1306 1553
subst 1393 1395 977 1549 1554
refl 1389
law 1556
subst 1392 1388 977 1555 1557
+ 311 721
+ 585 1455
= 1559 1560
spec 1462 515 1463
spec 1561 1307 1562
subst 1387 1389 978 1558 1563
refl 1383
law 1565
subst 1386 1382 978 1564 1566
+ 311 714
+ 584 1455
= 1568 1569
spec 1462 514 1463
spec 1570 1308 1571
subst 1381 1383 979 1567 1572
refl 1377
law 1574
subst 1380 1376 979 1573 1575
+ 311 707
+ 520 1455
= 1577 1578
spec 1462 513 1463
spec 1579 1309 1580
subst 1375 1377 980 1576 1581
refl 1371
law 1583
subst 1374 1370 980 1582 1584
+ 311 700
+ 583 1455
= 1586 1587
spec 1462 512 1463
spec 1588 1310 1589
subst 1369 1371 981 1585 1590
refl 1365
law 1592
subst 1368 1364 981 1591 1593
+ 311 693
+ 581 1455
= 1595 1596
spec 1462 510 1463
spec 1597 1311 1598
subst 1363 1365 982 1594 1599
refl 1359
law 1601
subst 1362 1358 982 1600 1602
+ 311 686
+ 580 1455
= 1604 1605
spec 1462 508 1463
spec 1606 1312 1607
subst 1357 1359 983 1603 1608
refl 1353
law 1610
subst 1356 1352 983 1609 1611
+ 311 679
+ 516 1455
= 1613 1614
spec 1462 506 1463
spec 1615 1313 1616
subst 1351 1353 984 1612 1617
refl 1347
law 1619
subst 1350 1346 984 1618 1620
+ 311 8
+ 5 1455
= 1622 1623
spec 1462 1 1463
spec 1624 1314 1625
subst 1345 1347 985 1621 1626
refl 1341
law 1628
subst 1344 1340 985 1627 1629
+ 311 666
+ 51 1455
= 1631 1632
spec 1462 51 1463
spec 1633 1315 1634
subst 1339 1341 986 1630 1635
+ 311 575
+ 312 1637
+ 366 613
+ 311 1639
= 1640 1455
= 1639 1
+ 311 574
+ 51 1643
+ 366 612
+ 51 1645
= 1646 666
= 1645 1
+ 311 573
+ 1 1649
+ 366 611
+ 5 1651
= 1652 8
= 1651 1
+ 311 572
+ 506 1655
+ 366 610
+ 516 1657
= 1658 679
= 1657 1
+ 311 571
+ 508 1661
+ 366 609
+ 580 1663
= 1664 686
= 1663 1
+ 311 570
+ 510 1667
+ 366 608
+ 581 1669
= 1670 693
= 1669 1
+ 311 569
+ 512 1673
+ 366 607
+ 583 1675
= 1676 700
= 1675 1
+ 311 568
+ 513 1679
+ 366 606
+ 520 1681
= 1682 707
= 1681 1
+ 311 567
+ 514 1685
+ 366 605
+ 584 1687
= 1688 714
= 1687 1
+ 311 566
+ 515 1691
+ 366 604
+ 585 1693
= 1694 721
= 1693 1
+ 311 565
+ 516 1697
+ 366 603
+ 586 1699
= 1700 728
= 1699 1
+ 311 564
+ 517 1703
+ 366 602
+ 524 1705
= 1706 735
= 1705 1
+ 311 563
+ 518 1709
+ 366 601
+ 587 1711
= 1712 742
= 1711 1
+ 311 562
+ 519 1715
+ 366 600
+ 588 1717
= 1718 749
= 1717 1
+ 311 561
+ 520 1721
+ 366 599
+ 589 1723
= 1724 756
= 1723 1
+ 311 560
+ 521 1727
+ 366 598
+ 590 1729
= 1730 763
= 1729 1
+ 311 559
+ 522 1733
+ 366 597
+ 591 1735
= 1736 770
= 1735 1
+ 311 558
+ 523 1739
+ 366 596
+ 592 1741
= 1742 777
= 1741 1
+ 311 557
+ 524 1745
+ 366 595
+ 593 1747
= 1748 784
= 1747 1
+ 311 556
+ 296 1751
+ 366 594
+ 293 1753
= 1754 786
= 1753 1
+ 311 304
+ 293 1757
+ 366 359
+ 355 1759
= 1760 1453
= 1759 1
+ 311 303
+ 300 1763
+ 366 358
+ 357 1765
+ 357 1
= 1766 1767
+ 1 366
= 1459 1769
spec 15 311 329
spec 1770 303 1771
refl 1764
law 1773
subst 1768 1763 525 1772 1774
+ 366 1767
+ 357 1459
= 1776 1777
* 299 292
+ 1779 8
+ 1779 1
+ 5 1781
= 1780 1782
all 1783
spec 34 311 329
spec 1784 300 1785
spec 1778 303 1786
subst 1762 1764 526 1775 1787
refl 1758
law 1789
subst 1761 1757 526 1788 1790
+ 366 1453
+ 355 1459
= 1792 1793
spec 1784 293 1785
spec 1794 304 1795
subst 1756 1758 1297 1791 1796
refl 1752
law 1798
subst 1755 1751 1297 1797 1799
+ 366 786
+ 293 1459
= 1801 1802
spec 1784 296 1785
spec 1803 556 1804
subst 1750 1752 1298 1800 1805
refl 1746
law 1807
subst 1749 1745 1298 1806 1808
+ 366 784
+ 593 1459
= 1810 1811
spec 1784 524 1785
spec 1812 557 1813
subst 1744 1746 1299 1809 1814
refl 1740
law 1816
subst 1743 1739 1299 1815 1817
+ 366 777
+ 592 1459
= 1819 1820
spec 1784 523 1785
spec 1821 558 1822
subst 1738 1740 1300 1818 1823
refl 1734
law 1825
subst 1737 1733 1300 1824 1826
+ 366 770
+ 591 1459
= 1828 1829
spec 1784 522 1785
spec 1830 559 1831
subst 1732 1734 1301 1827 1832
refl 1728
law 1834
subst 1731 1727 1301 1833 1835
+ 366 763
+ 590 1459
= 1837 1838
spec 1784 521 1785
spec 1839 560 1840
subst 1726 1728 1302 1836 1841
refl 1722
law 1843
subst 1725 1721 1302 1842 1844
+ 366 756
+ 589 1459
= 1846 1847
spec 1784 520 1785
spec 1848 561 1849
subst 1720 1722 1303 1845 1850
refl 1716
law 1852
subst 1719 1715 1303 1851 1853
+ 366 749
+ 588 1459
= 1855 1856
spec 1784 519 1785
spec 1857 562 1858
subst 1714 1716 1304 1854 1859
refl 1710
law 1861
subst 1713 1709 1304 1860 1862
+ 366 742
+ 587 1459
= 1864 1865
spec 1784 518 1785
spec 1866 563 1867
subst 1708 1710 1305 1863 1868
refl 1704
law 1870
subst 1707 1703 1305 1869 1871
+ 366 735
+ 524 1459
= 1873 1874
spec 1784 517 1785
spec 1875 564 1876
subst 1702 1704 1306 1872 1877
refl 1698
law 1879
subst 1701 1697 1306 1878 1880
+ 366 728
+ 586 1459
= 1882 1883
spec 1784 516 1785
spec 1884 565 1885
subst 1696 1698 1307 1881 1886
refl 1692
law 1888
subst 1695 1691 1307 1887 1889
+ 366 721
+ 585 1459
= 1891 1892
spec 1784 515 1785
spec 1893 566 1894
subst 1690 1692 1308 1890 1895
refl 1686
law 1897
subst 1689 1685 1308 1896 1898
+ 366 714
+ 584 1459
= 1900 1901
spec 1784 514 1785
spec 1902 567 1903
subst 1684 1686 1309 1899 1904
refl 1680
law 1906
subst 1683 1679 1309 1905 1907
+ 366 707
+ 520 1459
= 1909 1910
spec 1784 513 1785
spec 1911 568 1912
subst 1678 1680 1310 1908 1913
refl 1674
law 1915
subst 1677 1673 1310 1914 1916
+ 366 700
+ 583 1459
= 1918 1919
spec 1784 512 1785
spec 1920 569 1921
subst 1672 1674 1311 1917 1922
refl 1668
law 1924
subst 1671 1667 1311 1923 1925
+ 366 693
+ 581 1459
= 1927 1928
spec 1784 510 1785
spec 1929 570 1930
subst 1666 1668 1312 1926 1931
refl 1662
law 1933
subst 1665 1661 1312 1932 1934
+ 366 686
+ 580 1459
= 1936 1937
spec 1784 508 1785
spec 1938 571 1939
subst 1660 1662 1313 1935 1940
refl 1656
law 1942
subst 1659 1655 1313 1941 1943
+ 366 679
+ 516 1459
= 1945 1946
spec 1784 506 1785
spec 1947 572 1948
subst 1654 1656 1314 1944 1949
refl 1650
law 1951
subst 1653 1649 1314 1950 1952
spec 1784 1 1785
spec 1461 573 1954
subst 1648 1650 1315 1953 1955
refl 1644
law 1957
subst 1647 1643 1315 1956 1958
+ 366 666
+ 51 1459
= 1960 1961
spec 1784 51 1785
spec 1962 574 1963
subst 1642 1644 1316 1959 1964
refl 1638
law 1966
subst 1641 1637 1316 1965 1967
+ 577 1
+ 311 1459
= 1969 1970
+ 366 5
+ 1972 1
= 1973 1458
all 1974
spec 23 312 329
spec 1975 311 1976
spec 1971 575 1977
subst 1296 1638 1317 1968 1978
subst 1296 1317 986 1636 1979
refl 1292
law 1981
subst 1295 1291 986 1980 1982
+ 578 1
+ 364 1969
= 1984 1985
+ 1120 5
+ 1987 1
= 1988 1121
all 1989
spec 23 309 329
spec 1990 553 1991
spec 1986 575 1992
subst 967 1292 987 1983 1993
subst 967 987 634 1290 1994
refl 963
law 1996
subst 966 962 634 1995 1997
+ 579 1
+ 363 1984
= 1999 2000
+ 791 5
+ 2002 1
= 2003 792
all 2004
spec 23 308 329
spec 2005 554 2006
spec 2001 575 2007
subst 615 963 635 1998 2008
subst 615 635 549 961 2009
+ 555 400
+ 579 497
= 2012 1999
= 497 1
+ 523 557
+ 522 2015
+ 520 2016
+ 517 2017
+ 516 2018
+ 513 2019
+ 510 2020
+ 508 2021
+ 521 524
+ 519 2023
+ 518 2024
+ 515 2025
+ 514 2026
+ 512 2027
+ 506 2028
+ 1 2029
+ 51 2030
+ 2022 2031
+ 592 595
+ 591 2033
+ 589 2034
+ 524 2035
+ 586 2036
+ 520 2037
+ 581 2038
+ 580 2039
+ 590 593
+ 588 2041
+ 587 2042
+ 585 2043
+ 584 2044
+ 583 2045
+ 516 2046
+ 5 2047
+ 51 2048
+ 2040 2049
= 2050 1
+ 506 571
+ 1 2052
+ 51 2053
+ 508 2054
+ 516 609
+ 5 2056
+ 51 2057
+ 580 2058
= 2059 1
+ 508 2053
+ 51 2061
+ 580 2057
+ 51 2063
= 2064 666
= 2063 1
+ 508 2052
+ 1 2067
+ 580 2056
+ 5 2069
= 2070 8
+ 580 679
+ 516 686
= 2072 2073
* 112 364
+ 2075 8
+ 2075 1
+ 5 2077
= 2076 2078
all 2079
spec 34 508 329
spec 2080 506 2081
spec 2074 571 2082
refl 2068
law 2084
subst 2071 2067 573 2083 2085
+ 580 8
+ 5 686
= 2087 2088
spec 2080 1 2081
spec 2089 2052 2090
subst 2066 2068 574 2086 2091
refl 2062
law 2093
subst 2065 2061 574 2092 2094
+ 580 666
+ 51 686
= 2096 2097
spec 2080 51 2081
spec 2098 2053 2099
subst 2060 2062 575 2095 2100
+ 2021 2031
+ 508 2102
+ 2039 2049
+ 580 2104
= 2105 686
= 2104 1
+ 506 570
+ 1 2108
+ 51 2109
+ 510 2110
+ 516 608
+ 5 2112
+ 51 2113
+ 581 2114
= 2115 1
+ 510 2109
+ 51 2117
+ 581 2113
+ 51 2119
= 2120 666
= 2119 1
+ 510 2108
+ 1 2123
+ 581 2112
+ 5 2125
= 2126 8
+ 581 679
+ 516 693
= 2128 2129
* 112 357
+ 2131 8
+ 2131 1
+ 5 2133
= 2132 2134
all 2135
spec 34 510 329
spec 2136 506 2137
spec 2130 570 2138
refl 2124
law 2140
subst 2127 2123 2052 2139 2141
+ 581 8
+ 5 693
= 2143 2144
spec 2136 1 2137
spec 2145 2108 2146
subst 2122 2124 2053 2142 2147
refl 2118
law 2149
subst 2121 2117 2053 2148 2150
+ 581 666
+ 51 693
= 2152 2153
spec 2136 51 2137
spec 2154 2109 2155
subst 2116 2118 2054 2151 2156
+ 2020 2031
+ 510 2158
+ 2038 2049
+ 581 2160
= 2161 693
= 2160 1
+ 512 568
+ 506 2164
+ 1 2165
+ 51 2166
+ 513 2167
+ 583 606
+ 516 2169
+ 5 2170
+ 51 2171
+ 520 2172
= 2173 1
+ 513 2166
+ 51 2175
+ 520 2171
+ 51 2177
= 2178 666
= 2177 1
+ 513 2165
+ 1 2181
+ 520 2170
+ 5 2183
= 2184 8
= 2183 1
+ 513 2164
+ 506 2187
+ 520 2169
+ 516 2189
= 2190 679
+ 520 700
+ 583 707
= 2192 2193
+ 589 8
+ 5 756
= 2195 2196
all 2197
spec 34 513 329
spec 2198 512 2199
spec 2194 568 2200
refl 2188
law 2202
subst 2191 2187 570 2201 2203
+ 520 679
+ 516 707
= 2205 2206
spec 2198 506 2199
spec 2207 2164 2208
subst 2186 2188 2108 2204 2209
refl 2182
law 2211
subst 2185 2181 2108 2210 2212
+ 520 8
+ 5 707
= 2214 2215
spec 2198 1 2199
spec 2216 2165 2217
subst 2180 2182 2109 2213 2218
refl 2176
law 2220
subst 2179 2175 2109 2219 2221
+ 520 666
+ 51 707
= 2223 2224
spec 2198 51 2199
spec 2225 2166 2226
subst 2174 2176 2110 2222 2227
+ 2019 2031
+ 513 2229
+ 2037 2049
+ 520 2231
= 2232 707
= 2231 1
+ 515 565
+ 514 2235
+ 512 2236
+ 506 2237
+ 1 2238
+ 51 2239
+ 516 2240
+ 585 603
+ 584 2242
+ 583 2243
+ 516 2244
+ 5 2245
+ 51 2246
+ 586 2247
= 2248 1
+ 516 2239
+ 51 2250
+ 586 2246
+ 51 2252
= 2253 666
= 2252 1
+ 516 2238
+ 1 2256
+ 586 2245
+ 5 2258
= 2259 8
= 2258 1
+ 516 2237
+ 506 2262
+ 586 2244
+ 516 2264
= 2265 679
= 2264 1
+ 516 2236
+ 512 2268
+ 586 2243
+ 583 2270
= 2271 700
= 2270 1
+ 516 2235
+ 514 2274
+ 586 2242
+ 584 2276
= 2277 714
+ 586 721
+ 585 728
= 2279 2280
* 301 292
* 127 2282
+ 2283 8
+ 2283 1
+ 5 2285
= 2284 2286
all 2287
spec 34 516 329
spec 2288 515 2289
spec 2281 565 2290
refl 2275
law 2292
subst 2278 2274 567 2291 2293
+ 586 714
+ 584 728
= 2295 2296
spec 2288 514 2289
spec 2297 2235 2298
subst 2273 2275 568 2294 2299
refl 2269
law 2301
subst 2272 2268 568 2300 2302
+ 586 700
+ 583 728
= 2304 2305
spec 2288 512 2289
spec 2306 2236 2307
subst 2267 2269 2164 2303 2308
refl 2263
law 2310
subst 2266 2262 2164 2309 2311
+ 586 679
+ 516 728
= 2313 2314
spec 2288 506 2289
spec 2315 2237 2316
subst 2261 2263 2165 2312 2317
refl 2257
law 2319
subst 2260 2256 2165 2318 2320
+ 586 8
+ 5 728
= 2322 2323
spec 2288 1 2289
spec 2324 2238 2325
subst 2255 2257 2166 2321 2326
refl 2251
law 2328
subst 2254 2250 2166 2327 2329
+ 586 666
+ 51 728
= 2331 2332
spec 2288 51 2289
spec 2333 2239 2334
subst 2249 2251 2167 2330 2335
+ 2018 2031
+ 516 2337
+ 2036 2049
+ 586 2339
= 2340 728
= 2339 1
+ 515 564
+ 514 2343
+ 512 2344
+ 506 2345
+ 1 2346
+ 51 2347
+ 517 2348
+ 585 602
+ 584 2350
+ 583 2351
+ 516 2352
+ 5 2353
+ 51 2354
+ 524 2355
= 2356 1
+ 517 2347
+ 51 2358
+ 524 2354
+ 51 2360
= 2361 666
= 2360 1
+ 517 2346
+ 1 2364
+ 524 2353
+ 5 2366
= 2367 8
= 2366 1
+ 517 2345
+ 506 2370
+ 524 2352
+ 516 2372
= 2373 679
= 2372 1
+ 517 2344
+ 512 2376
+ 524 2351
+ 583 2378
= 2379 700
= 2378 1
+ 517 2343
+ 514 2382
+ 524 2350
+ 584 2384
= 2385 714
+ 524 721
+ 585 735
= 2387 2388
+ 593 8
+ 5 784
= 2390 2391
all 2392
spec 34 517 329
spec 2393 515 2394
spec 2389 564 2395
refl 2383
law 2397
subst 2386 2382 2235 2396 2398
+ 524 714
+ 584 735
= 2400 2401
spec 2393 514 2394
spec 2402 2343 2403
subst 2381 2383 2236 2399 2404
refl 2377
law 2406
subst 2380 2376 2236 2405 2407
+ 524 700
+ 583 735
= 2409 2410
spec 2393 512 2394
spec 2411 2344 2412
subst 2375 2377 2237 2408 2413
refl 2371
law 2415
subst 2374 2370 2237 2414 2416
+ 524 679
+ 516 735
= 2418 2419
spec 2393 506 2394
spec 2420 2345 2421
subst 2369 2371 2238 2417 2422
refl 2365
law 2424
subst 2368 2364 2238 2423 2425
+ 524 8
+ 5 735
= 2427 2428
spec 2393 1 2394
spec 2429 2346 2430
subst 2363 2365 2239 2426 2431
refl 2359
law 2433
subst 2362 2358 2239 2432 2434
+ 524 666
+ 51 735
= 2436 2437
spec 2393 51 2394
spec 2438 2347 2439
subst 2357 2359 2240 2435 2440
+ 2017 2031
+ 517 2442
+ 2035 2049
+ 524 2444
= 2445 735
= 2444 1
+ 519 561
+ 518 2448
+ 515 2449
+ 514 2450
+ 512 2451
+ 506 2452
+ 1 2453
+ 51 2454
+ 520 2455
+ 588 599
+ 587 2457
+ 585 2458
+ 584 2459
+ 583 2460
+ 516 2461
+ 5 2462
+ 51 2463
+ 589 2464
= 2465 1
+ 520 2454
+ 51 2467
+ 589 2463
+ 51 2469
= 2470 666
= 2469 1
+ 520 2453
+ 1 2473
+ 589 2462
+ 5 2475
= 2476 8
= 2475 1
+ 520 2452
+ 506 2479
+ 589 2461
+ 516 2481
= 2482 679
= 2481 1
+ 520 2451
+ 512 2485
+ 589 2460
+ 583 2487
= 2488 700
= 2487 1
+ 520 2450
+ 514 2491
+ 589 2459
+ 584 2493
= 2494 714
= 2493 1
+ 520 2449
+ 515 2497
+ 589 2458
+ 585 2499
= 2500 721
= 2499 1
+ 520 2448
+ 518 2503
+ 589 2457
+ 587 2505
= 2506 742
+ 589 749
+ 588 756
= 2508 2509
* 294 2282
+ 2511 8
+ 2511 1
+ 5 2513
= 2512 2514
all 2515
spec 34 520 329
spec 2516 519 2517
spec 2510 561 2518
refl 2504
law 2520
subst 2507 2503 563 2519 2521
+ 589 742
+ 587 756
= 2523 2524
spec 2516 518 2517
spec 2525 2448 2526
subst 2502 2504 564 2522 2527
refl 2498
law 2529
subst 2501 2497 564 2528 2530
+ 589 721
+ 585 756
= 2532 2533
spec 2516 515 2517
spec 2534 2449 2535
subst 2496 2498 2343 2531 2536
refl 2492
law 2538
subst 2495 2491 2343 2537 2539
+ 589 714
+ 584 756
= 2541 2542
spec 2516 514 2517
spec 2543 2450 2544
subst 2490 2492 2344 2540 2545
refl 2486
law 2547
subst 2489 2485 2344 2546 2548
+ 589 700
+ 583 756
= 2550 2551
spec 2516 512 2517
spec 2552 2451 2553
subst 2484 2486 2345 2549 2554
refl 2480
law 2556
subst 2483 2479 2345 2555 2557
+ 589 679
+ 516 756
= 2559 2560
spec 2516 506 2517
spec 2561 2452 2562
subst 2478 2480 2346 2558 2563
refl 2474
law 2565
subst 2477 2473 2346 2564 2566
spec 2516 1 2517
spec 2197 2453 2568
subst 2472 2474 2347 2567 2569
refl 2468
law 2571
subst 2471 2467 2347 2570 2572
+ 589 666
+ 51 756
= 2574 2575
spec 2516 51 2517
spec 2576 2454 2577
subst 2466 2468 2348 2573 2578
+ 2016 2031
+ 520 2580
+ 2034 2049
+ 589 2582
= 2583 756
= 2582 1
+ 521 559
+ 519 2586
+ 518 2587
+ 515 2588
+ 514 2589
+ 512 2590
+ 506 2591
+ 1 2592
+ 51 2593
+ 522 2594
+ 590 597
+ 588 2596
+ 587 2597
+ 585 2598
+ 584 2599
+ 583 2600
+ 516 2601
+ 5 2602
+ 51 2603
+ 591 2604
= 2605 1
+ 522 2593
+ 51 2607
+ 591 2603
+ 51 2609
= 2610 666
= 2609 1
+ 522 2592
+ 1 2613
+ 591 2602
+ 5 2615
= 2616 8
= 2615 1
+ 522 2591
+ 506 2619
+ 591 2601
+ 516 2621
= 2622 679
= 2621 1
+ 522 2590
+ 512 2625
+ 591 2600
+ 583 2627
= 2628 700
= 2627 1
+ 522 2589
+ 514 2631
+ 591 2599
+ 584 2633
= 2634 714
= 2633 1
+ 522 2588
+ 515 2637
+ 591 2598
+ 585 2639
= 2640 721
= 2639 1
+ 522 2587
+ 518 2643
+ 591 2597
+ 587 2645
= 2646 742
= 2645 1
+ 522 2586
+ 519 2649
+ 591 2596
+ 588 2651
= 2652 749
+ 591 763
+ 590 770
= 2654 2655
* 291 364
+ 2657 8
+ 2657 1
+ 5 2659
= 2658 2660
all 2661
spec 34 522 329
spec 2662 521 2663
spec 2656 559 2664
refl 2650
law 2666
subst 2653 2649 561 2665 2667
+ 591 749
+ 588 770
= 2669 2670
spec 2662 519 2663
spec 2671 2586 2672
subst 2648 2650 2448 2668 2673
refl 2644
law 2675
subst 2647 2643 2448 2674 2676
+ 591 742
+ 587 770
= 2678 2679
spec 2662 518 2663
spec 2680 2587 2681
subst 2642 2644 2449 2677 2682
refl 2638
law 2684
subst 2641 2637 2449 2683 2685
+ 591 721
+ 585 770
= 2687 2688
spec 2662 515 2663
spec 2689 2588 2690
subst 2636 2638 2450 2686 2691
refl 2632
law 2693
subst 2635 2631 2450 2692 2694
+ 591 714
+ 584 770
= 2696 2697
spec 2662 514 2663
spec 2698 2589 2699
subst 2630 2632 2451 2695 2700
refl 2626
law 2702
subst 2629 2625 2451 2701 2703
+ 591 700
+ 583 770
= 2705 2706
spec 2662 512 2663
spec 2707 2590 2708
subst 2624 2626 2452 2704 2709
refl 2620
law 2711
subst 2623 2619 2452 2710 2712
+ 591 679
+ 516 770
= 2714 2715
spec 2662 506 2663
spec 2716 2591 2717
subst 2618 2620 2453 2713 2718
refl 2614
law 2720
subst 2617 2613 2453 2719 2721
+ 591 8
+ 5 770
= 2723 2724
spec 2662 1 2663
spec 2725 2592 2726
subst 2612 2614 2454 2722 2727
refl 2608
law 2729
subst 2611 2607 2454 2728 2730
+ 591 666
+ 51 770
= 2732 2733
spec 2662 51 2663
spec 2734 2593 2735
subst 2606 2608 2455 2731 2736
+ 2015 2031
+ 522 2738
+ 2033 2049
+ 591 2740
= 2741 770
= 2740 1
+ 521 558
+ 519 2744
+ 518 2745
+ 515 2746
+ 514 2747
+ 512 2748
+ 506 2749
+ 1 2750
+ 51 2751
+ 523 2752
+ 590 596
+ 588 2754
+ 587 2755
+ 585 2756
+ 584 2757
+ 583 2758
+ 516 2759
+ 5 2760
+ 51 2761
+ 592 2762
= 2763 1
+ 523 2751
+ 51 2765
+ 592 2761
+ 51 2767
= 2768 666
= 2767 1
+ 523 2750
+ 1 2771
+ 592 2760
+ 5 2773
= 2774 8
= 2773 1
+ 523 2749
+ 506 2777
+ 592 2759
+ 516 2779
= 2780 679
= 2779 1
+ 523 2748
+ 512 2783
+ 592 2758
+ 583 2785
= 2786 700
= 2785 1
+ 523 2747
+ 514 2789
+ 592 2757
+ 584 2791
= 2792 714
= 2791 1
+ 523 2746
+ 515 2795
+ 592 2756
+ 585 2797
= 2798 721
= 2797 1
+ 523 2745
+ 518 2801
+ 592 2755
+ 587 2803
= 2804 742
= 2803 1
+ 523 2744
+ 519 2807
+ 592 2754
+ 588 2809
= 2810 749
+ 592 763
+ 590 777
= 2812 2813
* 291 357
+ 2815 8
+ 2815 1
+ 5 2817
= 2816 2818
all 2819
spec 34 523 329
spec 2820 521 2821
spec 2814 558 2822
refl 2808
law 2824
subst 2811 2807 2586 2823 2825
+ 592 749
+ 588 777
= 2827 2828
spec 2820 519 2821
spec 2829 2744 2830
subst 2806 2808 2587 2826 2831
refl 2802
law 2833
subst 2805 2801 2587 2832 2834
+ 592 742
+ 587 777
= 2836 2837
spec 2820 518 2821
spec 2838 2745 2839
subst 2800 2802 2588 2835 2840
refl 2796
law 2842
subst 2799 2795 2588 2841 2843
+ 592 721
+ 585 777
= 2845 2846
spec 2820 515 2821
spec 2847 2746 2848
subst 2794 2796 2589 2844 2849
refl 2790
law 2851
subst 2793 2789 2589 2850 2852
+ 592 714
+ 584 777
= 2854 2855
spec 2820 514 2821
spec 2856 2747 2857
subst 2788 2790 2590 2853 2858
refl 2784
law 2860
subst 2787 2783 2590 2859 2861
+ 592 700
+ 583 777
= 2863 2864
spec 2820 512 2821
spec 2865 2748 2866
subst 2782 2784 2591 2862 2867
refl 2778
law 2869
subst 2781 2777 2591 2868 2870
+ 592 679
+ 516 777
= 2872 2873
spec 2820 506 2821
spec 2874 2749 2875
subst 2776 2778 2592 2871 2876
refl 2772
law 2878
subst 2775 2771 2592 2877 2879
+ 592 8
+ 5 777
= 2881 2882
spec 2820 1 2821
spec 2883 2750 2884
subst 2770 2772 2593 2880 2885
refl 2766
law 2887
subst 2769 2765 2593 2886 2888
+ 592 666
+ 51 777
= 2890 2891
spec 2820 51 2821
spec 2892 2751 2893
subst 2764 2766 2594 2889 2894
+ 557 2031
+ 523 2896
+ 595 2049
+ 592 2898
= 2899 777
= 2898 1
+ 524 556
+ 521 2902
+ 519 2903
+ 518 2904
+ 515 2905
+ 514 2906
+ 512 2907
+ 506 2908
+ 1 2909
+ 51 2910
+ 296 2911
+ 593 594
+ 590 2913
+ 588 2914
+ 587 2915
+ 585 2916
+ 584 2917
+ 583 2918
+ 516 2919
+ 5 2920
+ 51 2921
+ 293 2922
= 2923 1
+ 296 2910
+ 51 2925
+ 293 2921
+ 51 2927
= 2928 666
= 2927 1
+ 296 2909
+ 1 2931
+ 293 2920
+ 5 2933
= 2934 8
= 2933 1
+ 296 2908
+ 506 2937
+ 293 2919
+ 516 2939
= 2940 679
= 2939 1
+ 296 2907
+ 512 2943
+ 293 2918
+ 583 2945
= 2946 700
= 2945 1
+ 296 2906
+ 514 2949
+ 293 2917
+ 584 2951
= 2952 714
= 2951 1
+ 296 2905
+ 515 2955
+ 293 2916
+ 585 2957
= 2958 721
= 2957 1
+ 296 2904
+ 518 2961
+ 293 2915
+ 587 2963
= 2964 742
= 2963 1
+ 296 2903
+ 519 2967
+ 293 2914
+ 588 2969
= 2970 749
= 2969 1
+ 296 2902
+ 521 2973
+ 293 2913
+ 590 2975
= 2976 763
+ 293 784
+ 593 786
= 2978 2979
+ 355 8
+ 5 1453
= 2981 2982
all 2983
spec 34 296 329
spec 2984 524 2985
spec 2980 556 2986
refl 2974
law 2988
subst 2977 2973 558 2987 2989
+ 293 763
+ 590 786
= 2991 2992
spec 2984 521 2985
spec 2993 2902 2994
subst 2972 2974 2744 2990 2995
refl 2968
law 2997
subst 2971 2967 2744 2996 2998
+ 293 749
+ 588 786
= 3000 3001
spec 2984 519 2985
spec 3002 2903 3003
subst 2966 2968 2745 2999 3004
refl 2962
law 3006
subst 2965 2961 2745 3005 3007
+ 293 742
+ 587 786
= 3009 3010
spec 2984 518 2985
spec 3011 2904 3012
subst 2960 2962 2746 3008 3013
refl 2956
law 3015
subst 2959 2955 2746 3014 3016
+ 293 721
+ 585 786
= 3018 3019
spec 2984 515 2985
spec 3020 2905 3021
subst 2954 2956 2747 3017 3022
refl 2950
law 3024
subst 2953 2949 2747 3023 3025
+ 293 714
+ 584 786
= 3027 3028
spec 2984 514 2985
spec 3029 2906 3030
subst 2948 2950 2748 3026 3031
refl 2944
law 3033
subst 2947 2943 2748 3032 3034
+ 293 700
+ 583 786
= 3036 3037
spec 2984 512 2985
spec 3038 2907 3039
subst 2942 2944 2749 3035 3040
refl 2938
law 3042
subst 2941 2937 2749 3041 3043
+ 293 679
+ 516 786
= 3045 3046
spec 2984 506 2985
spec 3047 2908 3048
subst 2936 2938 2750 3044 3049
refl 2932
law 3051
subst 2935 2931 2750 3050 3052
+ 293 8
+ 5 786
= 3054 3055
spec 2984 1 2985
spec 3056 2909 3057
subst 2930 2932 2751 3053 3058
refl 2926
law 3060
subst 2929 2925 2751 3059 3061
+ 293 666
+ 51 786
= 3063 3064
spec 2984 51 2985
spec 3065 2910 3066
subst 2924 2926 2752 3062 3067
+ 556 2031
+ 296 3069
+ 594 2049
+ 293 3071
= 3072 786
= 3071 1
+ 524 304
+ 521 3075
+ 519 3076
+ 518 3077
+ 515 3078
+ 514 3079
+ 512 3080
+ 506 3081
+ 1 3082
+ 51 3083
+ 293 3084
+ 593 359
+ 590 3086
+ 588 3087
+ 587 3088
+ 585 3089
+ 584 3090
+ 583 3091
+ 516 3092
+ 5 3093
+ 51 3094
+ 355 3095
= 3096 1
+ 293 3083
+ 51 3098
+ 355 3094
+ 51 3100
= 3101 666
= 3100 1
+ 293 3082
+ 1 3104
+ 355 3093
+ 5 3106
= 3107 8
= 3106 1
+ 293 3081
+ 506 3110
+ 355 3092
+ 516 3112
= 3113 679
= 3112 1
+ 293 3080
+ 512 3116
+ 355 3091
+ 583 3118
= 3119 700
= 3118 1
+ 293 3079
+ 514 3122
+ 355 3090
+ 584 3124
= 3125 714
= 3124 1
+ 293 3078
+ 515 3128
+ 355 3089
+ 585 3130
= 3131 721
= 3130 1
+ 293 3077
+ 518 3134
+ 355 3088
+ 587 3136
= 3137 742
= 3136 1
+ 293 3076
+ 519 3140
+ 355 3087
+ 588 3142
= 3143 749
= 3142 1
+ 293 3075
+ 521 3146
+ 355 3086
+ 590 3148
= 3149 763
+ 355 784
+ 593 1453
= 3151 3152
+ 423 8
+ 423 1
+ 5 3155
= 3154 3156
all 3157
spec 34 293 329
spec 3158 524 3159
spec 3153 304 3160
refl 3147
law 3162
subst 3150 3146 2902 3161 3163
+ 355 763
+ 590 1453
= 3165 3166
spec 3158 521 3159
spec 3167 3075 3168
subst 3145 3147 2903 3164 3169
refl 3141
law 3171
subst 3144 3140 2903 3170 3172
+ 355 749
+ 588 1453
= 3174 3175
spec 3158 519 3159
spec 3176 3076 3177
subst 3139 3141 2904 3173 3178
refl 3135
law 3180
subst 3138 3134 2904 3179 3181
+ 355 742
+ 587 1453
= 3183 3184
spec 3158 518 3159
spec 3185 3077 3186
subst 3133 3135 2905 3182 3187
refl 3129
law 3189
subst 3132 3128 2905 3188 3190
+ 355 721
+ 585 1453
= 3192 3193
spec 3158 515 3159
spec 3194 3078 3195
subst 3127 3129 2906 3191 3196
refl 3123
law 3198
subst 3126 3122 2906 3197 3199
+ 355 714
+ 584 1453
= 3201 3202
spec 3158 514 3159
spec 3203 3079 3204
subst 3121 3123 2907 3200 3205
refl 3117
law 3207
subst 3120 3116 2907 3206 3208
+ 355 700
+ 583 1453
= 3210 3211
spec 3158 512 3159
spec 3212 3080 3213
subst 3115 3117 2908 3209 3214
refl 3111
law 3216
subst 3114 3110 2908 3215 3217
+ 355 679
+ 516 1453
= 3219 3220
spec 3158 506 3159
spec 3221 3081 3222
subst 3109 3111 2909 3218 3223
refl 3105
law 3225
subst 3108 3104 2909 3224 3226
spec 3158 1 3159
spec 2983 3082 3228
subst 3103 3105 2910 3227 3229
refl 3099
law 3231
subst 3102 3098 2910 3230 3232
+ 355 666
+ 51 1453
= 3234 3235
spec 3158 51 3159
spec 3236 3083 3237
subst 3097 3099 2911 3233 3238
+ 304 2031
+ 293 3240
+ 359 2049
+ 355 3242
= 3243 1453
= 3242 1
+ 524 303
+ 521 3246
+ 519 3247
+ 518 3248
+ 515 3249
+ 514 3250
+ 512 3251
+ 506 3252
+ 1 3253
+ 51 3254
+ 300 3255
+ 593 358
+ 590 3257
+ 588 3258
+ 587 3259
+ 585 3260
+ 584 3261
+ 583 3262
+ 516 3263
+ 5 3264
+ 51 3265
+ 357 3266
= 3267 1
+ 300 3254
+ 51 3269
+ 357 3265
+ 51 3271
= 3272 666
= 3271 1
+ 300 3253
+ 1 3275
+ 357 3264
+ 5 3277
= 3278 8
= 3277 1
+ 300 3252
+ 506 3281
+ 357 3263
+ 516 3283
= 3284 679
= 3283 1
+ 300 3251
+ 512 3287
+ 357 3262
+ 583 3289
= 3290 700
= 3289 1
+ 300 3250
+ 514 3293
+ 357 3261
+ 584 3295
= 3296 714
= 3295 1
+ 300 3249
+ 515 3299
+ 357 3260
+ 585 3301
= 3302 721
= 3301 1
+ 300 3248
+ 518 3305
+ 357 3259
+ 587 3307
= 3308 742
= 3307 1
+ 300 3247
+ 519 3311
+ 357 3258
+ 588 3313
= 3314 749
= 3313 1
+ 300 3246
+ 521 3317
+ 357 3257
+ 590 3319
= 3320 763
+ 357 784
+ 593 1767
= 3322 3323
+ 425 8
+ 425 1
+ 5 3326
= 3325 3327
all 3328
spec 34 300 329
spec 3329 524 3330
spec 3324 303 3331
refl 3318
law 3333
subst 3321 3317 3075 3332 3334
+ 357 763
+ 590 1767
= 3336 3337
spec 3329 521 3330
spec 3338 3246 3339
subst 3316 3318 3076 3335 3340
refl 3312
law 3342
subst 3315 3311 3076 3341 3343
+ 357 749
+ 588 1767
= 3345 3346
spec 3329 519 3330
spec 3347 3247 3348
subst 3310 3312 3077 3344 3349
refl 3306
law 3351
subst 3309 3305 3077 3350 3352
+ 357 742
+ 587 1767
= 3354 3355
spec 3329 518 3330
spec 3356 3248 3357
subst 3304 3306 3078 3353 3358
refl 3300
law 3360
subst 3303 3299 3078 3359 3361
+ 357 721
+ 585 1767
= 3363 3364
spec 3329 515 3330
spec 3365 3249 3366
subst 3298 3300 3079 3362 3367
refl 3294
law 3369
subst 3297 3293 3079 3368 3370
+ 357 714
+ 584 1767
= 3372 3373
spec 3329 514 3330
spec 3374 3250 3375
subst 3292 3294 3080 3371 3376
refl 3288
law 3378
subst 3291 3287 3080 3377 3379
+ 357 700
+ 583 1767
= 3381 3382
spec 3329 512 3330
spec 3383 3251 3384
subst 3286 3288 3081 3380 3385
refl 3282
law 3387
subst 3285 3281 3081 3386 3388
+ 357 679
+ 516 1767
= 3390 3391
spec 3329 506 3330
spec 3392 3252 3393
subst 3280 3282 3082 3389 3394
refl 3276
law 3396
subst 3279 3275 3082 3395 3397
+ 357 8
+ 5 1767
= 3399 3400
spec 3329 1 3330
spec 3401 3253 3402
subst 3274 3276 3083 3398 3403
refl 3270
law 3405
subst 3273 3269 3083 3404 3406
+ 357 666
+ 51 1767
= 3408 3409
spec 3329 51 3330
spec 3410 3254 3411
subst 3268 3270 3084 3407 3412
+ 303 2031
+ 300 3414
+ 358 2049
+ 357 3416
= 3417 1767
= 3416 1
+ 303 2030
+ 51 3420
+ 358 2048
+ 51 3422
= 3423 666
= 3422 1
+ 303 2029
+ 1 3426
+ 358 2047
+ 5 3428
= 3429 8
= 3428 1
+ 303 2028
+ 506 3432
+ 358 2046
+ 516 3434
= 3435 679
= 3434 1
+ 303 2027
+ 512 3438
+ 358 2045
+ 583 3440
= 3441 700
= 3440 1
+ 303 2026
+ 514 3444
+ 358 2044
+ 584 3446
= 3447 714
= 3446 1
+ 303 2025
+ 515 3450
+ 358 2043
+ 585 3452
= 3453 721
= 3452 1
+ 303 2024
+ 518 3456
+ 358 2042
+ 587 3458
= 3459 742
= 3458 1
+ 303 2023
+ 519 3462
+ 358 2041
+ 588 3464
= 3465 749
= 3464 1
+ 303 524
+ 521 3468
+ 358 593
+ 590 3470
= 3471 763
+ 358 1
+ 1 358
= 3473 3474
spec 15 303 329
spec 3475 524 3476
refl 3469
law 3478
subst 3472 3468 3246 3477 3479
+ 358 763
+ 590 3473
= 3481 3482
+ 426 8
+ 426 1
+ 5 3485
= 3484 3486
all 3487
spec 34 303 329
spec 3488 521 3489
spec 3483 524 3490
subst 3467 3469 3247 3480 3491
refl 3463
law 3493
subst 3466 3462 3247 3492 3494
+ 358 749
+ 588 3473
= 3496 3497
spec 3488 519 3489
spec 3498 2023 3499
subst 3461 3463 3248 3495 3500
refl 3457
law 3502
subst 3460 3456 3248 3501 3503
+ 358 742
+ 587 3473
= 3505 3506
spec 3488 518 3489
spec 3507 2024 3508
subst 3455 3457 3249 3504 3509
refl 3451
law 3511
subst 3454 3450 3249 3510 3512
+ 358 721
+ 585 3473
= 3514 3515
spec 3488 515 3489
spec 3516 2025 3517
subst 3449 3451 3250 3513 3518
refl 3445
law 3520
subst 3448 3444 3250 3519 3521
+ 358 714
+ 584 3473
= 3523 3524
spec 3488 514 3489
spec 3525 2026 3526
subst 3443 3445 3251 3522 3527
refl 3439
law 3529
subst 3442 3438 3251 3528 3530
+ 358 700
+ 583 3473
= 3532 3533
spec 3488 512 3489
spec 3534 2027 3535
subst 3437 3439 3252 3531 3536
refl 3433
law 3538
subst 3436 3432 3252 3537 3539
+ 358 679
+ 516 3473
= 3541 3542
spec 3488 506 3489
spec 3543 2028 3544
subst 3431 3433 3253 3540 3545
refl 3427
law 3547
subst 3430 3426 3253 3546 3548
+ 358 8
+ 5 3473
= 3550 3551
spec 3488 1 3489
spec 3552 2029 3553
subst 3425 3427 3254 3549 3554
refl 3421
law 3556
subst 3424 3420 3254 3555 3557
+ 358 666
+ 51 3473
= 3559 3560
spec 3488 51 3489
spec 3561 2030 3562
subst 3419 3421 3255 3558 3563
refl 3415
law 3565
subst 3418 3414 3255 3564 3566
+ 359 1
+ 357 3473
= 3568 3569
+ 425 5
+ 3571 1
= 3572 3325
all 3573
spec 23 300 329
spec 3574 303 3575
spec 3570 2031 3576
subst 3245 3415 3256 3567 3577
subst 3245 3256 3084 3413 3578
refl 3241
law 3580
subst 3244 3240 3084 3579 3581
+ 594 1
+ 355 3568
= 3583 3584
+ 423 5
+ 3586 1
= 3587 3154
all 3588
spec 23 293 329
spec 3589 304 3590
spec 3585 2031 3591
subst 3074 3241 3085 3582 3592
subst 3074 3085 2911 3239 3593
refl 3070
law 3595
subst 3073 3069 2911 3594 3596
+ 595 1
+ 293 3583
= 3598 3599
+ 355 5
+ 3601 1
= 3602 2981
all 3603
spec 23 296 329
spec 3604 556 3605
spec 3600 2031 3606
subst 2901 3070 2912 3597 3607
subst 2901 2912 2752 3068 3608
refl 2897
law 3610
subst 2900 2896 2752 3609 3611
+ 2033 1
+ 592 3598
= 3613 3614
+ 2815 5
+ 3616 1
= 3617 2816
all 3618
spec 23 523 329
spec 3619 557 3620
spec 3615 2031 3621
subst 2743 2897 2753 3612 3622
subst 2743 2753 2594 2895 3623
refl 2739
law 3625
subst 2742 2738 2594 3624 3626
+ 2034 1
+ 591 3613
= 3628 3629
+ 2657 5
+ 3631 1
= 3632 2658
all 3633
spec 23 522 329
spec 3634 2015 3635
spec 3630 2031 3636
subst 2585 2739 2595 3627 3637
subst 2585 2595 2455 2737 3638
refl 2581
law 3640
subst 2584 2580 2455 3639 3641
+ 2035 1
+ 589 3628
= 3643 3644
+ 2511 5
+ 3646 1
= 3647 2512
all 3648
spec 23 520 329
spec 3649 2016 3650
spec 3645 2031 3651
subst 2447 2581 2456 3642 3652
subst 2447 2456 2348 2579 3653
refl 2443
law 3655
subst 2446 2442 2348 3654 3656
+ 2036 1
+ 524 3643
= 3658 3659
+ 593 5
+ 3661 1
= 3662 2390
all 3663
spec 23 517 329
spec 3664 2017 3665
spec 3660 2031 3666
subst 2342 2443 2349 3657 3667
subst 2342 2349 2240 2441 3668
refl 2338
law 3670
subst 2341 2337 2240 3669 3671
+ 2037 1
+ 586 3658
= 3673 3674
+ 2283 5
+ 3676 1
= 3677 2284
all 3678
spec 23 516 329
spec 3679 2018 3680
spec 3675 2031 3681
subst 2234 2338 2241 3672 3682
subst 2234 2241 2167 2336 3683
refl 2230
law 3685
subst 2233 2229 2167 3684 3686
+ 2038 1
+ 520 3673
= 3688 3689
+ 589 5
+ 3691 1
= 3692 2195
all 3693
spec 23 513 329
spec 3694 2019 3695
spec 3690 2031 3696
subst 2163 2230 2168 3687 3697
subst 2163 2168 2110 2228 3698
refl 2159
law 3700
subst 2162 2158 2110 3699 3701
+ 2039 1
+ 581 3688
= 3703 3704
+ 2131 5
+ 3706 1
= 3707 2132
all 3708
spec 23 510 329
spec 3709 2020 3710
spec 3705 2031 3711
subst 2107 2159 2111 3702 3712
subst 2107 2111 2054 2157 3713
refl 2103
law 3715
subst 2106 2102 2054 3714 3716
+ 2040 1
+ 580 3703
= 3718 3719
+ 2075 5
+ 3721 1
= 3722 2076
all 3723
spec 23 508 329
spec 3724 2021 3725
spec 3720 2031 3726
subst 2051 2103 2055 3717 3727
subst 2051 2055 575 2101 3728
+ 2022 399
+ 2040 496
= 3731 3718
= 496 1
+ 2031 0
add0 2031
law 3735
+ 2031 398
+ 2049 495
+ 2049 1
= 3738 3739
= 495 1
+ 522 523
+ 520 3742
+ 517 3743
+ 516 3744
+ 513 3745
+ 510 3746
+ 508 3747
* 3748 0
mul0 3748
law 3750
* 1 0
= 495 3752
= 472 1
+ 517 522
+ 513 3755
+ 508 3756
+ 520 523
+ 516 3758
+ 510 3759
+ 3757 3760
+ 524 591
+ 520 3762
+ 580 3763
+ 589 592
+ 586 3765
+ 581 3766
+ 3764 3767
= 3768 1
+ 3756 3760
+ 508 3770
+ 3763 3767
+ 580 3772
= 3773 686
= 3772 1
+ 510 3745
+ 513 3776
+ 520 693
+ 581 707
= 3778 3779
spec 2198 510 2199
spec 3780 3745 3781
+ 3755 3760
+ 513 3783
+ 3762 3767
+ 520 3785
= 3786 707
= 3785 1
+ 516 3743
+ 510 3789
+ 517 3790
+ 591 592
+ 589 3792
+ 586 3793
+ 581 3794
+ 524 3795
= 3796 1
+ 517 3789
+ 510 3798
+ 524 3794
+ 581 3800
= 3801 693
+ 524 728
+ 586 735
= 3803 3804
spec 2393 516 2394
spec 3805 3743 3806
refl 3799
law 3808
subst 3802 3798 3745 3807 3809
+ 524 693
+ 581 735
= 3811 3812
spec 2393 510 2394
spec 3813 3789 3814
subst 3797 3799 3776 3810 3815
+ 522 3760
+ 517 3817
+ 591 3767
+ 524 3819
= 3820 735
= 3819 1
+ 522 3759
+ 510 3823
+ 591 3766
+ 581 3825
= 3826 693
= 3825 1
+ 522 3758
+ 516 3829
+ 591 3765
+ 586 3831
= 3832 728
+ 591 756
+ 589 770
= 3834 3835
spec 2662 520 2663
spec 3836 523 3837
refl 3830
law 3839
subst 3833 3829 3743 3838 3840
+ 591 728
+ 586 770
= 3842 3843
spec 2662 516 2663
spec 3844 3758 3845
subst 3828 3830 3789 3841 3846
refl 3824
law 3848
subst 3827 3823 3789 3847 3849
+ 591 693
+ 581 770
= 3851 3852
spec 2662 510 2663
spec 3853 3759 3854
subst 3822 3824 3790 3850 3855
refl 3818
law 3857
subst 3821 3817 3790 3856 3858
+ 3762 1
+ 524 770
= 3860 3861
spec 3664 522 3665
spec 3862 3760 3863
subst 3788 3818 3791 3859 3864
subst 3788 3791 3776 3816 3865
refl 3784
law 3867
subst 3787 3783 3776 3866 3868
+ 3763 1
+ 520 3860
= 3870 3871
spec 3694 3755 3695
spec 3872 3760 3873
subst 3775 3784 3777 3869 3874
subst 3775 3777 3747 3782 3875
refl 3771
law 3877
subst 3774 3770 3747 3876 3878
+ 3764 1
+ 580 3870
= 3880 3881
spec 3724 3756 3725
spec 3882 3760 3883
subst 3769 3771 3748 3879 3884
+ 3757 348
+ 3764 471
= 3887 3880
= 471 1
* 5 302
* 17 299
* 112 299
* 127 302
+ 3892 3893
+ 3891 3894
+ 3890 3895
* 3896 291
* 112 295
* 127 295
+ 3899 507
+ 3898 3900
+ 3891 3901
* 3902 298
= 3903 1
* 3890 291
* 3895 291
+ 3905 3906
* 3891 298
* 3901 298
+ 3908 3909
= 3910 1
+ 510 3906
+ 581 3909
= 3913 693
= 3909 1
* 3891 291
* 3894 291
+ 3916 3917
* 3898 298
* 3900 298
+ 3919 3920
= 3921 1
+ 516 3917
+ 586 3920
= 3924 728
= 3920 1
* 3892 291
* 3893 291
+ 3927 3928
* 3899 298
* 507 298
+ 3930 3931
= 3932 1
+ 520 3928
+ 589 3931
= 3935 756
= 3931 1
* 302 291
* 127 3938
* 299 298
* 294 3940
* 294 1
= 3941 3942
* 299 1
* 1 299
= 3944 3945
spec 66 302 329
spec 3946 291 3947
refl 3939
law 3949
subst 3943 3938 509 3948 3950
* 507 1
* 294 3944
= 3952 3953
* 386 1
* 291 59
= 3955 3956
all 3957
spec 86 127 329
spec 3958 302 3959
spec 3954 291 3960
subst 3937 3939 523 3951 3961
refl 3934
law 3963
subst 3936 3928 523 3962 3964
+ 1 3931
= 3932 3966
= 3930 1
* 299 291
* 112 3969
* 295 298
* 127 3971
* 127 1
= 3972 3973
* 295 1
* 1 295
= 3975 3976
spec 66 299 329
spec 3977 291 3978
refl 3970
law 3980
subst 3974 3969 511 3979 3981
* 3899 1
* 127 3975
= 3983 3984
* 391 1
* 294 59
= 3986 3987
all 3988
spec 86 112 329
spec 3989 299 3990
spec 3985 291 3991
subst 3968 3970 520 3982 3992
refl 3929
law 3994
subst 3967 3927 520 3993 3995
subst 3933 3934 3758 3965 3996
* 3900 1
+ 3983 3952
= 3998 3999
+ 308 5
* 4001 1
* 308 1
+ 4003 59
= 4002 4004
all 4005
spec 80 3892 329
spec 4006 3893 4007
spec 4000 291 4008
subst 3926 3929 3758 3997 4009
refl 3923
law 4011
subst 3925 3917 3758 4010 4012
+ 1 3920
= 3921 4014
= 3919 1
* 17 3969
* 112 3971
* 112 1
= 4018 4019
refl 4017
law 4021
subst 4020 3969 511 3979 4022
* 3898 1
* 112 3975
= 4024 4025
* 127 5
* 4027 1
* 127 59
= 4028 4029
all 4030
spec 86 17 329
spec 4031 299 4032
spec 4026 291 4033
subst 4016 4017 516 4023 4034
refl 3918
law 4036
subst 4015 3916 516 4035 4037
subst 3922 3923 3759 4013 4038
* 3901 1
+ 4024 3998
= 4040 4041
* 127 292
+ 4043 5
* 4044 1
* 4043 1
+ 4046 59
= 4045 4047
all 4048
spec 80 3891 329
spec 4049 3894 4050
spec 4042 291 4051
subst 3915 3918 3759 4039 4052
refl 3912
law 4054
subst 3914 3906 3759 4053 4055
+ 1 3909
= 3910 4057
= 3908 1
* 5 3938
* 17 3940
= 4061 70
refl 4060
law 4063
subst 4062 3938 509 3948 4064
* 3891 1
* 17 3944
= 4066 4067
* 135 1
* 112 59
= 4069 4070
all 4071
spec 86 5 329
spec 4072 302 4073
spec 4068 291 4074
subst 4059 4060 510 4065 4075
refl 3907
law 4077
subst 4058 3905 510 4076 4078
subst 3911 3912 3760 4056 4079
* 3902 1
+ 4066 4040
= 4081 4082
+ 3898 5
* 4084 1
+ 4024 59
= 4085 4086
all 4087
spec 80 3890 329
spec 4088 3895 4089
spec 4083 291 4090
subst 3904 3907 3760 4080 4091
* 1 298
= 471 4093
= 470 1
+ 3890 3893
+ 3891 3892
+ 4096 4097
+ 3891 507
+ 3898 3899
+ 4099 4100
= 4101 1
+ 3893 4097
+ 3890 4103
+ 507 4100
+ 3891 4105
+ 3891 1
= 4106 4107
= 4105 1
+ 3893 3892
+ 3891 4110
+ 507 3899
+ 3898 4112
+ 3898 1
= 4113 4114
+ 507 1
+ 1 507
= 4116 4117
spec 15 3893 329
spec 4118 3892 4119
refl 4111
law 4121
subst 4115 4110 3894 4120 4122
+ 507 4114
+ 3898 4116
= 4124 4125
+ 309 8
+ 309 1
+ 5 4128
= 4127 4129
all 4130
spec 34 3893 329
spec 4131 3891 4132
spec 4126 3892 4133
subst 4109 4111 3895 4123 4134
refl 4104
law 4136
subst 4108 4103 3895 4135 4137
+ 4099 1
+ 3891 4116
= 4139 4140
+ 4084 1
+ 3898 8
= 4142 4143
all 4144
spec 23 3890 329
spec 4145 3893 4146
spec 4141 4097 4147
subst 4102 4104 3896 4138 4148
+ 4096 331
+ 4099 469
= 4151 4139
= 469 1
+ 17 112
* 4154 299
+ 112 127
* 4156 1
+ 4019 3973
= 4157 4158
* 319 1
+ 3973 59
= 4160 4161
all 4162
spec 80 17 329
spec 4163 112 4164
spec 4159 299 4165
= 469 3976
+ 1 127
= 128 4168
spec 15 112 329
spec 4169 17 4170
refl 331
law 4172
subst 4167 322 4154 4171 4173
subst 4153 4155 4097 4166 4174
refl 4150
law 4176
subst 4152 331 4097 4175 4177
+ 1 469
= 470 4179
= 468 1
+ 5 127
* 4182 302
+ 17 294
* 4184 1
+ 70 3942
= 4185 4186
* 146 1
+ 4019 59
= 4188 4189
all 4190
spec 80 5 329
spec 4191 127 4192
spec 4187 302 4193
= 468 3945
+ 294 1
+ 1 294
= 4196 4197
spec 15 127 329
spec 4198 5 4199
refl 330
law 4201
subst 4195 319 4182 4200 4202
subst 4181 4183 4096 4194 4203
refl 332
law 4205
subst 4180 330 4096 4204 4206
subst 4095 4150 4098 4178 4207
subst 4095 4098 3896 4149 4208
refl 348
law 4210
subst 4094 332 3896 4209 4211
subst 3889 3897 3760 4092 4212
refl 3886
law 4214
subst 3888 348 3760 4213 4215
+ 1 471
= 472 4217
= 467 1
* 5 299
* 17 302
* 112 302
* 127 299
+ 4222 4223
+ 4221 4224
+ 4220 4225
* 4226 294
* 17 295
+ 4223 296
+ 3892 4229
+ 4228 4230
* 4231 291
= 4232 1
* 4220 294
* 4225 294
+ 4234 4235
* 4228 291
* 4230 291
+ 4237 4238
= 4239 1
+ 508 4235
+ 580 4238
= 4242 686
= 4238 1
* 4221 294
* 4224 294
+ 4245 4246
* 4229 291
+ 3927 4248
= 4249 1
+ 513 4246
+ 520 4248
= 4252 707
= 4248 1
* 4222 294
* 4223 294
+ 4255 4256
* 4223 291
* 296 291
+ 4258 4259
= 4260 1
+ 517 4256
+ 524 4259
= 4263 735
= 4259 1
* 127 445
* 295 291
* 294 4267
= 4268 3942
spec 3977 294 3978
refl 4266
law 4271
subst 4269 445 507 4270 4272
* 296 1
* 294 3975
= 4274 4275
spec 3958 299 3959
spec 4276 294 4277
subst 4265 4266 522 4273 4278
refl 4262
law 4280
subst 4264 4256 522 4279 4281
+ 1 4259
= 4260 4283
= 4258 1
* 302 294
* 112 4286
* 127 3969
= 4288 3973
spec 3946 294 3947
refl 4287
law 4291
subst 4289 4286 505 4290 4292
* 4223 1
* 127 3944
= 4294 4295
spec 3989 302 3990
spec 4296 294 4297
subst 4285 4287 517 4293 4298
refl 4257
law 4300
subst 4284 4255 517 4299 4301
subst 4261 4262 3755 4282 4302
* 4229 1
+ 4294 4274
= 4304 4305
+ 296 5
* 4307 1
+ 4274 59
= 4308 4309
all 4310
spec 80 4222 329
spec 4311 4223 4312
spec 4306 294 4313
subst 4254 4257 3755 4303 4314
refl 4251
law 4316
subst 4253 4246 3755 4315 4317
+ 1 4248
= 4249 4319
= 3927 1
* 17 4286
= 3970 4019
refl 4322
law 4324
subst 4323 4286 505 4290 4325
* 3892 1
* 112 3944
= 4327 4328
spec 4031 302 4032
spec 4329 294 4330
subst 4321 4322 513 4326 4331
refl 4247
law 4333
subst 4320 4245 513 4332 4334
subst 4250 4251 3756 4318 4335
* 4230 1
+ 4327 4304
= 4337 4338
+ 3899 5
* 4340 1
+ 3983 59
= 4341 4342
all 4343
spec 80 4221 329
spec 4344 4224 4345
spec 4339 294 4346
subst 4244 4247 3756 4336 4347
refl 4241
law 4349
subst 4243 4235 3756 4348 4350
+ 1 4238
= 4239 4352
= 4237 1
* 5 445
* 17 4267
= 4356 70
refl 4355
law 4358
subst 4357 445 507 4270 4359
* 4228 1
* 17 3975
= 4361 4362
spec 4072 299 4073
spec 4363 294 4364
subst 4354 4355 508 4360 4365
refl 4236
law 4367
subst 4353 4234 508 4366 4368
subst 4240 4241 3757 4351 4369
* 4231 1
+ 4361 4337
= 4371 4372
* 112 292
+ 4374 5
* 4375 1
* 4374 1
+ 4377 59
= 4376 4378
all 4379
spec 80 4220 329
spec 4380 4225 4381
spec 4373 294 4382
subst 4233 4236 3757 4370 4383
* 1 291
= 467 4385
= 466 1
+ 4221 4222
+ 4220 4223
+ 4388 4389
+ 3892 4223
+ 4228 296
+ 4391 4392
= 4393 1
+ 4220 4224
+ 4221 4395
+ 4228 1
+ 3892 4397
+ 3892 1
+ 4228 4399
= 4398 4400
+ 3899 8
+ 3899 1
+ 5 4403
= 4402 4404
all 4405
spec 34 4221 329
spec 4406 4220 4407
spec 4401 4224 4408
+ 4222 4389
+ 4221 4410
+ 4223 4392
+ 3892 4412
= 4413 4399
+ 4223 4397
+ 4223 1
+ 4228 4416
= 4415 4417
+ 296 8
+ 296 1
+ 5 4420
= 4419 4421
all 4422
spec 34 4222 329
spec 4423 4220 4424
spec 4418 4223 4425
refl 4411
law 4427
subst 4414 4410 4395 4426 4428
+ 4391 1
+ 3892 4416
= 4430 4431
+ 4340 1
= 4433 4402
all 4434
spec 23 4221 329
spec 4435 4222 4436
spec 4432 4389 4437
subst 4394 4411 4396 4429 4438
subst 4394 4396 4226 4409 4439
+ 4388 336
+ 4391 465
= 4442 4430
= 465 1
* 4182 299
spec 4187 299 4193
= 465 3976
refl 336
law 4448
subst 4447 319 4182 4200 4449
subst 4444 4445 4389 4446 4450
refl 4441
law 4452
subst 4443 336 4389 4451 4453
+ 1 465
= 466 4455
= 463 1
* 4154 302
spec 4159 302 4165
= 463 3945
refl 335
law 4461
subst 4460 322 4154 4171 4462
subst 4457 4458 4388 4459 4463
refl 337
law 4465
subst 4456 335 4388 4464 4466
subst 4387 4441 4390 4454 4467
subst 4387 4390 4226 4440 4468
refl 347
law 4470
subst 4386 337 4226 4469 4471
subst 4219 4227 3757 4384 4472
refl 349
law 4474
subst 4218 347 3757 4473 4475
subst 3754 3886 3761 4216 4476
subst 3754 3761 3748 3885 4477
refl 398
law 4479
subst 3753 349 3748 4478 4480
subst 3741 3749 0 3751 4481
refl 3737
law 4483
subst 3740 398 0 4482 4484
+ 1 495
= 496 4486
= 494 1
* 2031 51
* 2049 51
= 4490 1
* 51 51
* 2030 51
+ 4492 4493
* 2048 51
+ 4492 4495
= 4496 1
+ 51 4493
+ 51 4495
= 4499 666
= 4495 1
* 2029 51
+ 52 4502
* 5 51
* 2047 51
+ 4504 4505
= 4506 1
+ 1 4502
+ 5 4505
= 4509 8
= 4505 1
* 506 51
* 2028 51
+ 4512 4513
* 516 51
* 2046 51
+ 4515 4516
= 4517 1
+ 506 4513
+ 516 4516
= 4520 679
= 4516 1
* 512 51
* 2027 51
+ 4523 4524
* 583 51
* 2045 51
+ 4526 4527
= 4528 1
+ 512 4524
+ 583 4527
= 4531 700
= 4527 1
* 514 51
* 2026 51
+ 4534 4535
* 584 51
* 2044 51
+ 4537 4538
= 4539 1
+ 514 4535
+ 584 4538
= 4542 714
= 4538 1
* 515 51
* 2025 51
+ 4545 4546
* 585 51
* 2043 51
+ 4548 4549
= 4550 1
+ 515 4546
+ 585 4549
= 4553 721
= 4549 1
* 518 51
* 2024 51
+ 4556 4557
* 587 51
* 2042 51
+ 4559 4560
= 4561 1
+ 518 4557
+ 587 4560
= 4564 742
= 4560 1
* 519 51
* 2023 51
+ 4567 4568
* 588 51
* 2041 51
+ 4570 4571
= 4572 1
+ 519 4568
+ 588 4571
= 4575 749
= 4571 1
* 521 51
* 524 51
+ 4578 4579
* 590 51
* 593 51
+ 4581 4582
= 4583 1
+ 521 4579
+ 590 4582
= 4586 763
spec 53 524 329
refl 4585
law 4589
subst 4587 4579 524 4588 4590
+ 1 4582
= 4583 4592
spec 53 521 329
refl 4580
law 4595
subst 4593 4578 521 4594 4596
subst 4584 4585 2023 4591 4597
* 2041 1
* 590 1
* 593 1
+ 4600 4601
= 4599 4602
* 291 582
+ 4604 5
* 4605 1
* 4604 1
+ 4607 59
= 4606 4608
all 4609
spec 80 521 329
spec 4610 524 4611
spec 4603 51 4612
subst 4577 4580 2023 4598 4613
refl 4574
law 4615
subst 4576 4568 2023 4614 4616
+ 1 4571
= 4572 4618
spec 53 519 329
refl 4569
law 4621
subst 4619 4567 519 4620 4622
subst 4573 4574 2024 4617 4623
* 2042 1
* 588 1
+ 4626 4599
= 4625 4627
* 294 357
+ 4629 5
* 4630 1
* 4629 1
+ 4632 59
= 4631 4633
all 4634
spec 80 519 329
spec 4635 2023 4636
spec 4628 51 4637
subst 4566 4569 2024 4624 4638
refl 4563
law 4640
subst 4565 4557 2024 4639 4641
+ 1 4560
= 4561 4643
spec 53 518 329
refl 4558
law 4646
subst 4644 4556 518 4645 4647
subst 4562 4563 2025 4642 4648
* 2043 1
* 587 1
+ 4651 4625
= 4650 4652
* 294 364
+ 4654 5
* 4655 1
* 4654 1
+ 4657 59
= 4656 4658
all 4659
spec 80 518 329
spec 4660 2024 4661
spec 4653 51 4662
subst 4555 4558 2025 4649 4663
refl 4552
law 4665
subst 4554 4546 2025 4664 4666
+ 1 4549
= 4550 4668
spec 53 515 329
refl 4547
law 4671
subst 4669 4545 515 4670 4672
subst 4551 4552 2026 4667 4673
* 2044 1
* 585 1
+ 4676 4650
= 4675 4677
* 127 357
+ 4679 5
* 4680 1
* 4679 1
+ 4682 59
= 4681 4683
all 4684
spec 80 515 329
spec 4685 2025 4686
spec 4678 51 4687
subst 4544 4547 2026 4674 4688
refl 4541
law 4690
subst 4543 4535 2026 4689 4691
+ 1 4538
= 4539 4693
spec 53 514 329
refl 4536
law 4696
subst 4694 4534 514 4695 4697
subst 4540 4541 2027 4692 4698
* 2045 1
* 584 1
+ 4701 4675
= 4700 4702
* 127 364
+ 4704 5
* 4705 1
* 4704 1
+ 4707 59
= 4706 4708
all 4709
spec 80 514 329
spec 4710 2026 4711
spec 4703 51 4712
subst 4533 4536 2027 4699 4713
refl 4530
law 4715
subst 4532 4524 2027 4714 4716
+ 1 4527
= 4528 4718
spec 53 512 329
refl 4525
law 4721
subst 4719 4523 512 4720 4722
subst 4529 4530 2028 4717 4723
* 2046 1
* 583 1
+ 4726 4700
= 4725 4727
* 112 2282
+ 4729 5
* 4730 1
* 4729 1
+ 4732 59
= 4731 4733
all 4734
spec 80 512 329
spec 4735 2027 4736
spec 4728 51 4737
subst 4522 4525 2028 4724 4738
refl 4519
law 4740
subst 4521 4513 2028 4739 4741
+ 1 4516
= 4517 4743
spec 53 506 329
refl 4514
law 4746
subst 4744 4512 506 4745 4747
subst 4518 4519 2029 4742 4748
* 2047 1
* 516 1
+ 4751 4725
= 4750 4752
+ 586 5
* 4754 1
* 586 1
+ 4756 59
= 4755 4757
all 4758
spec 80 506 329
spec 4759 2028 4760
spec 4753 51 4761
subst 4511 4514 2029 4749 4762
refl 4508
law 4764
subst 4510 4502 2029 4763 4765
+ 1 4505
= 4506 4767
spec 53 1 329
refl 4503
law 4770
subst 4768 52 1 4769 4771
subst 4507 4508 2030 4766 4772
* 2048 1
+ 59 4750
= 4774 4775
spec 80 1 329
spec 79 2029 4777
spec 4776 51 4778
subst 4501 4503 2030 4773 4779
refl 4498
law 4781
subst 4500 4493 2030 4780 4782
+ 1 4495
= 4496 4784
spec 56 51 329
refl 4494
law 4787
subst 4785 4492 51 4786 4788
subst 4497 4498 2031 4783 4789
* 2049 1
+ 55 4774
= 4791 4792
+ 51 5
* 4794 1
+ 55 59
= 4795 4796
all 4797
spec 80 51 329
spec 4798 2030 4799
spec 4793 51 4800
subst 4491 4494 2031 4790 4801
= 494 52
= 478 1
+ 51 2029
+ 4805 1
+ 51 2047
+ 4807 5
= 4808 1
+ 2029 1
+ 51 4810
+ 2047 5
+ 51 4812
= 4813 666
= 4812 1
+ 1 2028
+ 506 4816
+ 516 8
+ 5 679
= 4818 4819
all 2324
spec 34 506 329
spec 4821 1 4822
spec 4820 2028 4823
+ 2028 1
+ 506 4825
+ 2046 5
+ 516 4827
= 4828 679
= 4827 1
+ 1 2027
+ 512 4831
+ 583 8
+ 5 700
= 4833 4834
+ 4729 8
+ 4729 1
+ 5 4837
= 4836 4838
all 4839
spec 34 512 329
spec 4840 1 4841
spec 4835 2027 4842
+ 2027 1
+ 512 4844
+ 2045 5
+ 583 4846
= 4847 700
= 4846 1
+ 1 2026
+ 514 4850
+ 584 8
+ 5 714
= 4852 4853
+ 4704 8
+ 4704 1
+ 5 4856
= 4855 4857
all 4858
spec 34 514 329
spec 4859 1 4860
spec 4854 2026 4861
+ 2026 1
+ 514 4863
+ 2044 5
+ 584 4865
= 4866 714
= 4865 1
+ 1 2025
+ 515 4869
+ 585 8
+ 5 721
= 4871 4872
+ 4679 8
+ 4679 1
+ 5 4875
= 4874 4876
all 4877
spec 34 515 329
spec 4878 1 4879
spec 4873 2025 4880
+ 2025 1
+ 515 4882
+ 2043 5
+ 585 4884
= 4885 721
= 4884 1
+ 1 2024
+ 518 4888
+ 587 8
+ 5 742
= 4890 4891
+ 4654 8
+ 4654 1
+ 5 4894
= 4893 4895
all 4896
spec 34 518 329
spec 4897 1 4898
spec 4892 2024 4899
+ 2024 1
+ 518 4901
+ 2042 5
+ 587 4903
= 4904 742
= 4903 1
+ 1 2023
+ 519 4907
+ 588 8
+ 5 749
= 4909 4910
+ 4629 8
+ 4629 1
+ 5 4913
= 4912 4914
all 4915
spec 34 519 329
spec 4916 1 4917
spec 4911 2023 4918
+ 2023 1
+ 519 4920
+ 2041 5
+ 588 4922
= 4923 749
= 4922 1
+ 1 524
+ 521 4926
+ 590 8
+ 5 763
= 4928 4929
+ 4604 8
+ 4604 1
+ 5 4932
= 4931 4933
all 4934
spec 34 521 329
spec 4935 1 4936
spec 4930 524 4937
+ 521 735
+ 590 3661
= 4940 763
+ 1 593
= 784 4942
spec 15 524 329
spec 4943 1 4944
refl 4939
law 4946
subst 4941 735 4926 4945 4947
+ 2041 1
+ 590 784
= 4949 4950
+ 4605 1
= 4952 4931
all 4953
spec 23 521 329
spec 4954 524 4955
spec 4951 1 4956
subst 4925 4939 4927 4948 4957
subst 4925 4927 4907 4938 4958
refl 4921
law 4960
subst 4924 4920 4907 4959 4961
+ 2042 1
+ 588 4949
= 4963 4964
+ 4630 1
= 4966 4912
all 4967
spec 23 519 329
spec 4968 2023 4969
spec 4965 1 4970
subst 4906 4921 4908 4962 4971
subst 4906 4908 4888 4919 4972
refl 4902
law 4974
subst 4905 4901 4888 4973 4975
+ 2043 1
+ 587 4963
= 4977 4978
+ 4655 1
= 4980 4893
all 4981
spec 23 518 329
spec 4982 2024 4983
spec 4979 1 4984
subst 4887 4902 4889 4976 4985
subst 4887 4889 4869 4900 4986
refl 4883
law 4988
subst 4886 4882 4869 4987 4989
+ 2044 1
+ 585 4977
= 4991 4992
+ 4680 1
= 4994 4874
all 4995
spec 23 515 329
spec 4996 2025 4997
spec 4993 1 4998
subst 4868 4883 4870 4990 4999
subst 4868 4870 4850 4881 5000
refl 4864
law 5002
subst 4867 4863 4850 5001 5003
+ 2045 1
+ 584 4991
= 5005 5006
+ 4705 1
= 5008 4855
all 5009
spec 23 514 329
spec 5010 2026 5011
spec 5007 1 5012
subst 4849 4864 4851 5004 5013
subst 4849 4851 4831 4862 5014
refl 4845
law 5016
subst 4848 4844 4831 5015 5017
+ 2046 1
+ 583 5005
= 5019 5020
+ 4730 1
= 5022 4836
all 5023
spec 23 512 329
spec 5024 2027 5025
spec 5021 1 5026
subst 4830 4845 4832 5018 5027
subst 4830 4832 4816 4843 5028
refl 4826
law 5030
subst 4829 4825 4816 5029 5031
+ 2047 1
+ 516 5019
= 5033 5034
+ 4754 1
= 5036 2322
all 5037
spec 23 506 329
spec 5038 2028 5039
spec 5035 1 5040
subst 4815 4826 4817 5032 5041
subst 4815 4817 2030 4824 5042
refl 4811
law 5044
subst 4814 4810 2030 5043 5045
+ 4807 1
+ 51 5033
= 5047 5048
+ 4794 1
+ 51 8
= 5050 5051
all 5052
spec 23 51 329
spec 5053 2029 5054
spec 5049 1 5055
subst 4809 4811 2031 5046 5056
= 478 13
= 477 1
+ 2029 51
+ 2047 51
= 5061 1
+ 51 2028
+ 506 5063
+ 516 666
+ 51 679
= 5065 5066
spec 4821 51 4822
spec 5067 2028 5068
+ 2028 51
+ 506 5070
+ 2046 51
+ 516 5072
= 5073 679
= 5072 1
+ 51 2027
+ 512 5076
+ 583 666
+ 51 700
= 5078 5079
spec 4840 51 4841
spec 5080 2027 5081
+ 2027 51
+ 512 5083
+ 2045 51
+ 583 5085
= 5086 700
= 5085 1
+ 51 2026
+ 514 5089
+ 584 666
+ 51 714
= 5091 5092
spec 4859 51 4860
spec 5093 2026 5094
+ 2026 51
+ 514 5096
+ 2044 51
+ 584 5098
= 5099 714
= 5098 1
+ 51 2025
+ 515 5102
+ 585 666
+ 51 721
= 5104 5105
spec 4878 51 4879
spec 5106 2025 5107
+ 2025 51
+ 515 5109
+ 2043 51
+ 585 5111
= 5112 721
= 5111 1
+ 51 2024
+ 518 5115
+ 587 666
+ 51 742
= 5117 5118
spec 4897 51 4898
spec 5119 2024 5120
+ 2024 51
+ 518 5122
+ 2042 51
+ 587 5124
= 5125 742
= 5124 1
+ 51 2023
+ 519 5128
+ 588 666
+ 51 749
= 5130 5131
spec 4916 51 4917
spec 5132 2023 5133
+ 2023 51
+ 519 5135
+ 2041 51
+ 588 5137
= 5138 749
= 5137 1
+ 51 524
+ 521 5141
+ 590 666
+ 51 763
= 5143 5144
spec 4935 51 4936
spec 5145 524 5146
+ 524 51
+ 521 5148
+ 593 51
+ 590 5150
= 5151 763
spec 4943 51 4944
refl 5149
law 5154
subst 5152 5148 5141 5153 5155
spec 4951 51 4956
subst 5140 5149 5142 5156 5157
subst 5140 5142 5128 5147 5158
refl 5136
law 5160
subst 5139 5135 5128 5159 5161
spec 4965 51 4970
subst 5127 5136 5129 5162 5163
subst 5127 5129 5115 5134 5164
refl 5123
law 5166
subst 5126 5122 5115 5165 5167
spec 4979 51 4984
subst 5114 5123 5116 5168 5169
subst 5114 5116 5102 5121 5170
refl 5110
law 5172
subst 5113 5109 5102 5171 5173
spec 4993 51 4998
subst 5101 5110 5103 5174 5175
subst 5101 5103 5089 5108 5176
refl 5097
law 5178
subst 5100 5096 5089 5177 5179
spec 5007 51 5012
subst 5088 5097 5090 5180 5181
subst 5088 5090 5076 5095 5182
refl 5084
law 5184
subst 5087 5083 5076 5183 5185
spec 5021 51 5026
subst 5075 5084 5077 5186 5187
subst 5075 5077 5063 5082 5188
refl 5071
law 5190
subst 5074 5070 5063 5189 5191
spec 5035 51 5040
subst 5062 5071 5064 5192 5193
subst 5062 5064 4805 5069 5194
s 2029
= 1 5061
+ 2029 0
s 5198
+ 2047 0
s 5200
= 5201 181
add0 2029
law 5203
refl 5199
law 5205
subst 5202 5198 2029 5204 5206
addS 2029 0
law 5208
subst 5062 5199 5196 5207 5209
refl 5060
law 5211
subst 5197 5060 5196 5210 5212
= 477 181
= 476 1
+ 518 521
+ 514 5216
+ 506 5217
+ 519 524
+ 515 5219
+ 512 5220
+ 5218 5221
+ 587 590
+ 584 5223
+ 516 5224
+ 588 593
+ 585 5226
+ 583 5227
+ 5225 5228
= 5229 1
+ 5217 5221
+ 506 5231
+ 5224 5228
+ 516 5233
= 5234 679
= 5233 1
+ 512 2026
+ 514 5237
+ 584 700
+ 583 714
= 5239 5240
spec 4859 512 4860
spec 5241 2026 5242
+ 5216 5221
+ 514 5244
+ 5223 5228
+ 584 5246
= 5247 714
= 5246 1
+ 515 2024
+ 512 5250
+ 518 5251
+ 585 2042
+ 583 5253
+ 587 5254
= 5255 1
+ 518 5250
+ 512 5257
+ 587 5253
+ 583 5259
= 5260 700
+ 587 721
+ 585 742
= 5262 5263
spec 4897 515 4898
spec 5264 2024 5265
refl 5258
law 5267
subst 5261 5257 2026 5266 5268
+ 587 700
+ 583 742
= 5270 5271
spec 4897 512 4898
spec 5272 5250 5273
subst 5256 5258 5237 5269 5274
+ 521 5221
+ 518 5276
+ 590 5228
+ 587 5278
= 5279 742
= 5278 1
+ 521 5220
+ 512 5282
+ 590 5227
+ 583 5284
= 5285 700
= 5284 1
+ 521 5219
+ 515 5288
+ 590 5226
+ 585 5290
= 5291 721
+ 590 749
+ 588 763
= 5293 5294
spec 4935 519 4936
spec 5295 524 5296
refl 5289
law 5298
subst 5292 5288 2024 5297 5299
+ 590 721
+ 585 763
= 5301 5302
spec 4935 515 4936
spec 5303 5219 5304
subst 5287 5289 5250 5300 5305
refl 5283
law 5307
subst 5286 5282 5250 5306 5308
+ 590 700
+ 583 763
= 5310 5311
spec 4935 512 4936
spec 5312 5220 5313
subst 5281 5283 5251 5309 5314
refl 5277
law 5316
subst 5280 5276 5251 5315 5317
+ 5223 1
+ 587 763
= 5319 5320
spec 4982 521 4983
spec 5321 5221 5322
subst 5249 5277 5252 5318 5323
subst 5249 5252 5237 5275 5324
refl 5245
law 5326
subst 5248 5244 5237 5325 5327
+ 5224 1
+ 584 5319
= 5329 5330
spec 5010 5216 5011
spec 5331 5221 5332
subst 5236 5245 5238 5328 5333
subst 5236 5238 2028 5243 5334
refl 5232
law 5336
subst 5235 5231 2028 5335 5337
+ 5225 1
+ 516 5329
= 5339 5340
spec 5038 5217 5039
spec 5341 5221 5342
subst 5230 5232 2029 5338 5343
+ 5218 343
+ 5225 475
= 5346 5339
= 475 1
* 4226 291
* 4231 298
= 5350 1
* 4220 291
* 4225 291
+ 5352 5353
* 4228 298
* 4230 298
+ 5355 5356
= 5357 1
+ 512 5353
+ 583 5356
= 5360 700
= 5356 1
* 4221 291
* 4224 291
+ 5363 5364
* 3892 298
* 4229 298
+ 5366 5367
= 5368 1
+ 515 5364
+ 585 5367
= 5371 721
= 5367 1
* 4222 291
+ 5374 4258
* 4223 298
* 296 298
+ 5376 5377
= 5378 1
+ 519 4258
+ 588 5377
= 5381 749
= 5377 1
* 294 3971
= 5384 3942
refl 4288
law 5386
subst 5385 3969 511 3979 5387
spec 4276 291 4277
subst 5383 4288 524 5388 5389
refl 5380
law 5391
subst 5382 4258 524 5390 5392
+ 1 5377
= 5378 5394
= 5376 1
* 112 3938
* 127 3940
= 5398 3973
refl 5397
law 5400
subst 5399 3938 509 3948 5401
spec 4296 291 4297
subst 5396 5397 519 5402 5403
refl 5375
law 5405
subst 5395 5374 519 5404 5406
subst 5379 5380 5219 5393 5407
spec 4306 291 4313
subst 5373 5375 5219 5408 5409
refl 5370
law 5411
subst 5372 5364 5219 5410 5412
+ 1 5367
= 5368 5414
= 5366 1
* 17 3938
* 112 3940
= 5418 4019
refl 5417
law 5420
subst 5419 3938 509 3948 5421
spec 4329 291 4330
subst 5416 5417 515 5422 5423
refl 5365
law 5425
subst 5415 5363 515 5424 5426
subst 5369 5370 5220 5413 5427
spec 4339 291 4346
subst 5362 5365 5220 5428 5429
refl 5359
law 5431
subst 5361 5353 5220 5430 5432
+ 1 5356
= 5357 5434
= 5355 1
* 5 3969
* 17 3971
= 5438 70
refl 5437
law 5440
subst 5439 3969 511 3979 5441
spec 4363 291 4364
subst 5436 5437 512 5442 5443
refl 5354
law 5445
subst 5435 5352 512 5444 5446
subst 5358 5359 5221 5433 5447
spec 4373 291 4382
subst 5351 5354 5221 5448 5449
= 475 4093
refl 343
law 5452
subst 5451 337 4226 4469 5453
subst 5348 5349 5221 5450 5454
refl 5345
law 5456
subst 5347 343 5221 5455 5457
+ 1 475
= 476 5459
= 474 1
* 3896 294
* 3902 291
= 5463 1
* 3890 294
* 3895 294
+ 5465 5466
* 3901 291
+ 3916 5468
= 5469 1
+ 506 5466
+ 516 5468
= 5472 679
= 5468 1
* 3891 294
* 3894 294
+ 5475 5476
* 3898 291
* 3900 291
+ 5478 5479
= 5480 1
+ 514 5476
+ 584 5479
= 5483 714
= 5479 1
* 3892 294
* 3893 294
+ 5486 5487
* 3899 291
* 507 291
+ 5489 5490
= 5491 1
+ 518 5487
+ 587 5490
= 5494 742
= 5490 1
* 127 4286
* 294 3969
= 5498 3942
refl 5497
law 5500
subst 5499 4286 505 4290 5501
spec 3954 294 3960
subst 5496 5497 521 5502 5503
refl 5493
law 5505
subst 5495 5487 521 5504 5506
+ 1 5490
= 5491 5508
= 5489 1
* 112 445
* 127 4267
= 5512 3973
refl 5511
law 5514
subst 5513 445 507 4270 5515
spec 3985 294 3991
subst 5510 5511 518 5516 5517
refl 5488
law 5519
subst 5509 5486 518 5518 5520
subst 5492 5493 5216 5507 5521
spec 4000 294 4008
subst 5485 5488 5216 5522 5523
refl 5482
law 5525
subst 5484 5476 5216 5524 5526
+ 1 5479
= 5480 5528
= 5478 1
* 17 445
* 112 4267
= 5532 4019
refl 5531
law 5534
subst 5533 445 507 4270 5535
spec 4026 294 4033
subst 5530 5531 514 5536 5537
refl 5477
law 5539
subst 5529 5475 514 5538 5540
subst 5481 5482 5217 5527 5541
spec 4042 294 4051
subst 5474 5477 5217 5542 5543
refl 5471
law 5545
subst 5473 5466 5217 5544 5546
+ 1 5468
= 5469 5548
= 3916 1
* 5 4286
= 4017 70
refl 5551
law 5553
subst 5552 4286 505 4290 5554
spec 4068 294 4074
subst 5550 5551 506 5555 5556
refl 5467
law 5558
subst 5549 5465 506 5557 5559
subst 5470 5471 5218 5547 5560
spec 4083 294 4090
subst 5464 5467 5218 5561 5562
= 474 4385
refl 342
law 5565
subst 5564 332 3896 4209 5566
subst 5461 5462 5218 5563 5567
refl 344
law 5569
subst 5460 342 5218 5568 5570
subst 5215 5345 5222 5458 5571
subst 5215 5222 2029 5344 5572
refl 345
law 5574
subst 5214 344 2029 5573 5575
subst 5059 5196 5060 5213 5576
subst 5059 5060 4805 5195 5577
refl 346
law 5579
subst 5058 345 4805 5578 5580
subst 4804 4806 2031 5057 5581
refl 397
law 5583
subst 4803 346 2031 5582 5584
subst 4488 4489 2031 4802 5585
refl 399
law 5587
subst 4487 397 2031 5586 5588
subst 3733 3737 3734 4485 5589
subst 3733 3734 2031 3736 5590
refl 3730
law 5592
subst 3732 399 2031 5591 5593
+ 1 496
= 497 5595
= 493 1
+ 296 293
+ 523 5598
+ 522 5599
+ 520 5600
+ 517 5601
+ 516 304
+ 513 5603
+ 510 5604
+ 508 5605
+ 5602 5606
+ 293 355
+ 592 5608
+ 591 5609
+ 589 5610
+ 524 5611
+ 586 359
+ 520 5613
+ 581 5614
+ 580 5615
+ 5612 5616
= 5617 1
+ 516 2017
+ 513 5619
+ 510 5620
+ 508 5621
+ 517 5622
+ 586 2035
+ 520 5624
+ 581 5625
+ 580 5626
+ 524 5627
= 5628 1
+ 517 5621
+ 508 5630
+ 524 5626
+ 580 5632
= 5633 686
= 5632 1
+ 517 5620
+ 510 5636
+ 524 5625
+ 581 5638
= 5639 693
= 5638 1
+ 517 5619
+ 513 5642
+ 524 5624
+ 520 5644
= 5645 707
spec 3805 2017 3806
refl 5643
law 5648
subst 5646 5642 2019 5647 5649
+ 524 707
+ 520 735
= 5651 5652
spec 2393 513 2394
spec 5653 5619 5654
subst 5641 5643 2020 5650 5655
refl 5637
law 5657
subst 5640 5636 2020 5656 5658
spec 3813 5620 3814
subst 5635 5637 2021 5659 5660
refl 5631
law 5662
subst 5634 5630 2021 5661 5663
+ 524 686
+ 580 735
= 5665 5666
spec 2393 508 2394
spec 5667 5621 5668
subst 5629 5631 2022 5664 5669
+ 5601 5606
+ 517 5671
+ 5611 5616
+ 524 5673
= 5674 735
= 5673 1
+ 516 2016
+ 513 5677
+ 510 5678
+ 508 5679
+ 520 5680
+ 586 2034
+ 520 5682
+ 581 5683
+ 580 5684
+ 589 5685
= 5686 1
+ 520 5679
+ 508 5688
+ 589 5684
+ 580 5690
= 5691 686
= 5690 1
+ 520 5678
+ 510 5694
+ 589 5683
+ 581 5696
= 5697 693
= 5696 1
+ 520 5677
+ 513 5700
+ 589 5682
+ 520 5702
= 5703 707
+ 589 728
+ 586 756
= 5705 5706
spec 2516 516 2517
spec 5707 2016 5708
refl 5701
law 5710
subst 5704 5700 5619 5709 5711
+ 589 707
+ 520 756
= 5713 5714
spec 2516 513 2517
spec 5715 5677 5716
subst 5699 5701 5620 5712 5717
refl 5695
law 5719
subst 5698 5694 5620 5718 5720
+ 589 693
+ 581 756
= 5722 5723
spec 2516 510 2517
spec 5724 5678 5725
subst 5693 5695 5621 5721 5726
refl 5689
law 5728
subst 5692 5688 5621 5727 5729
+ 589 686
+ 580 756
= 5731 5732
spec 2516 508 2517
spec 5733 5679 5734
subst 5687 5689 5622 5730 5735
+ 5600 5606
+ 520 5737
+ 5610 5616
+ 589 5739
= 5740 756
= 5739 1
+ 516 2015
+ 513 5743
+ 510 5744
+ 508 5745
+ 522 5746
+ 586 2033
+ 520 5748
+ 581 5749
+ 580 5750
+ 591 5751
= 5752 1
+ 522 5745
+ 508 5754
+ 591 5750
+ 580 5756
= 5757 686
= 5756 1
+ 522 5744
+ 510 5760
+ 591 5749
+ 581 5762
= 5763 693
= 5762 1
+ 522 5743
+ 513 5766
+ 591 5748
+ 520 5768
= 5769 707
spec 3844 2015 3845
refl 5767
law 5772
subst 5770 5766 5677 5771 5773
+ 591 707
+ 520 770
= 5775 5776
spec 2662 513 2663
spec 5777 5743 5778
subst 5765 5767 5678 5774 5779
refl 5761
law 5781
subst 5764 5760 5678 5780 5782
spec 3853 5744 3854
subst 5759 5761 5679 5783 5784
refl 5755
law 5786
subst 5758 5754 5679 5785 5787
+ 591 686
+ 580 770
= 5789 5790
spec 2662 508 2663
spec 5791 5745 5792
subst 5753 5755 5680 5788 5793
+ 5599 5606
+ 522 5795
+ 5609 5616
+ 591 5797
= 5798 770
= 5797 1
+ 516 557
+ 513 5801
+ 510 5802
+ 508 5803
+ 523 5804
+ 586 595
+ 520 5806
+ 581 5807
+ 580 5808
+ 592 5809
= 5810 1
+ 523 5803
+ 508 5812
+ 592 5808
+ 580 5814
= 5815 686
= 5814 1
+ 523 5802
+ 510 5818
+ 592 5807
+ 581 5820
= 5821 693
= 5820 1
+ 523 5801
+ 513 5824
+ 592 5806
+ 520 5826
= 5827 707
+ 592 728
+ 586 777
= 5829 5830
spec 2820 516 2821
spec 5831 557 5832
refl 5825
law 5834
subst 5828 5824 5743 5833 5835
+ 592 707
+ 520 777
= 5837 5838
spec 2820 513 2821
spec 5839 5801 5840
subst 5823 5825 5744 5836 5841
refl 5819
law 5843
subst 5822 5818 5744 5842 5844
+ 592 693
+ 581 777
= 5846 5847
spec 2820 510 2821
spec 5848 5802 5849
subst 5817 5819 5745 5845 5850
refl 5813
law 5852
subst 5816 5812 5745 5851 5853
+ 592 686
+ 580 777
= 5855 5856
spec 2820 508 2821
spec 5857 5803 5858
subst 5811 5813 5746 5854 5859
+ 5598 5606
+ 523 5861
+ 5608 5616
+ 592 5863
= 5864 777
= 5863 1
+ 516 556
+ 513 5867
+ 510 5868
+ 508 5869
+ 296 5870
+ 586 594
+ 520 5872
+ 581 5873
+ 580 5874
+ 293 5875
= 5876 1
+ 296 5869
+ 508 5878
+ 293 5874
+ 580 5880
= 5881 686
= 5880 1
+ 296 5868
+ 510 5884
+ 293 5873
+ 581 5886
= 5887 693
= 5886 1
+ 296 5867
+ 513 5890
+ 293 5872
+ 520 5892
= 5893 707
+ 293 728
+ 586 786
= 5895 5896
spec 2984 516 2985
spec 5897 556 5898
refl 5891
law 5900
subst 5894 5890 5801 5899 5901
+ 293 707
+ 520 786
= 5903 5904
spec 2984 513 2985
spec 5905 5867 5906
subst 5889 5891 5802 5902 5907
refl 5885
law 5909
subst 5888 5884 5802 5908 5910
+ 293 693
+ 581 786
= 5912 5913
spec 2984 510 2985
spec 5914 5868 5915
subst 5883 5885 5803 5911 5916
refl 5879
law 5918
subst 5882 5878 5803 5917 5919
+ 293 686
+ 580 786
= 5921 5922
spec 2984 508 2985
spec 5923 5869 5924
subst 5877 5879 5804 5920 5925
+ 293 5606
+ 296 5927
+ 355 5616
+ 293 5929
= 5930 786
= 5929 1
+ 293 5605
+ 508 5933
+ 355 5615
+ 580 5935
= 5936 686
= 5935 1
+ 293 5604
+ 510 5939
+ 355 5614
+ 581 5941
= 5942 693
= 5941 1
+ 293 5603
+ 513 5945
+ 355 5613
+ 520 5947
= 5948 707
+ 355 728
+ 586 1453
= 5950 5951
spec 3158 516 3159
spec 5952 304 5953
refl 5946
law 5955
subst 5949 5945 5867 5954 5956
+ 355 707
+ 520 1453
= 5958 5959
spec 3158 513 3159
spec 5960 5603 5961
subst 5944 5946 5868 5957 5962
refl 5940
law 5964
subst 5943 5939 5868 5963 5965
+ 355 693
+ 581 1453
= 5967 5968
spec 3158 510 3159
spec 5969 5604 5970
subst 5938 5940 5869 5966 5971
refl 5934
law 5973
subst 5937 5933 5869 5972 5974
+ 355 686
+ 580 1453
= 5976 5977
spec 3158 508 3159
spec 5978 5605 5979
subst 5932 5934 5870 5975 5980
refl 5928
law 5982
subst 5931 5927 5870 5981 5983
+ 5608 1
+ 293 1453
= 5985 5986
spec 3604 293 3605
spec 5987 5606 5988
subst 5866 5928 5871 5984 5989
subst 5866 5871 5804 5926 5990
refl 5862
law 5992
subst 5865 5861 5804 5991 5993
+ 5609 1
+ 592 5985
= 5995 5996
spec 3619 5598 3620
spec 5997 5606 5998
subst 5800 5862 5805 5994 5999
subst 5800 5805 5746 5860 6000
refl 5796
law 6002
subst 5799 5795 5746 6001 6003
+ 5610 1
+ 591 5995
= 6005 6006
spec 3634 5599 3635
spec 6007 5606 6008
subst 5742 5796 5747 6004 6009
subst 5742 5747 5680 5794 6010
refl 5738
law 6012
subst 5741 5737 5680 6011 6013
+ 5611 1
+ 589 6005
= 6015 6016
spec 3649 5600 3650
spec 6017 5606 6018
subst 5676 5738 5681 6014 6019
subst 5676 5681 5622 5736 6020
refl 5672
law 6022
subst 5675 5671 5622 6021 6023
+ 5612 1
+ 524 6015
= 6025 6026
spec 3664 5601 3665
spec 6027 5606 6028
subst 5618 5672 5623 6024 6029
subst 5618 5623 2022 5670 6030
+ 5602 395
+ 5612 492
= 6033 6025
= 492 1
+ 513 303
+ 510 6036
+ 516 300
+ 508 6038
+ 6037 6039
+ 520 358
+ 581 6041
+ 586 357
+ 580 6043
+ 6042 6044
= 6045 1
+ 508 5604
+ 510 6047
+ 581 686
+ 580 693
= 6049 6050
spec 2136 508 2137
spec 6051 5604 6052
+ 6036 6039
+ 510 6054
+ 6041 6044
+ 581 6056
= 6057 693
= 6056 1
+ 508 5603
+ 513 6060
+ 520 686
+ 580 707
= 6062 6063
spec 2198 508 2199
spec 6064 5603 6065
+ 303 6039
+ 513 6067
+ 358 6044
+ 520 6069
= 6070 707
= 6069 1
+ 303 6038
+ 508 6073
+ 358 6043
+ 580 6075
= 6076 686
= 6075 1
+ 303 300
+ 516 6079
+ 358 357
+ 586 6081
= 6082 728
spec 3475 300 3476
refl 6080
law 6085
subst 6083 6079 304 6084 6086
+ 358 728
+ 586 3473
= 6088 6089
spec 3488 516 3489
spec 6090 300 6091
subst 6078 6080 5603 6087 6092
refl 6074
law 6094
subst 6077 6073 5603 6093 6095
+ 358 686
+ 580 3473
= 6097 6098
spec 3488 508 3489
spec 6099 6038 6100
subst 6072 6074 6060 6096 6101
refl 6068
law 6103
subst 6071 6067 6060 6102 6104
+ 6041 1
+ 520 3473
= 6106 6107
spec 3694 303 3695
spec 6108 6039 6109
subst 6059 6068 6061 6105 6110
subst 6059 6061 6047 6066 6111
refl 6055
law 6113
subst 6058 6054 6047 6112 6114
+ 6042 1
+ 581 6106
= 6116 6117
spec 3709 6036 3710
spec 6118 6039 6119
subst 6046 6055 6048 6115 6120
subst 6046 6048 5606 6053 6121
+ 6037 394
+ 6042 491
= 6124 6116
= 491 1
* 5 294
* 17 291
+ 6128 298
+ 6127 6129
* 6130 299
* 112 298
+ 6132 301
+ 6128 6133
* 6134 295
= 6135 1
* 6127 299
* 6129 299
+ 6137 6138
* 6128 295
* 6133 295
+ 6140 6141
= 6142 1
+ 508 6138
+ 580 6141
= 6145 686
= 6141 1
* 6128 299
+ 6148 300
* 6132 295
+ 6150 357
+ 1 357
= 6151 6152
* 6132 1
* 298 1
* 112 6155
= 6154 6156
spec 4031 291 4032
spec 6157 299 6158
refl 6149
law 6160
subst 6153 6148 516 6159 6161
* 6133 1
* 301 1
+ 6154 6164
= 6163 6165
* 127 301
+ 6167 5
* 6168 1
* 6167 1
+ 6170 59
= 6169 6171
all 6172
spec 80 6128 329
spec 6173 298 6174
spec 6166 299 6175
subst 6147 6149 6038 6162 6176
refl 6144
law 6178
subst 6146 6138 6038 6177 6179
+ 1 6141
= 6142 6181
* 6128 1
* 291 1
* 17 6184
= 6183 6185
spec 4072 294 4073
spec 6186 299 6187
refl 6139
law 6189
subst 6182 6137 508 6188 6190
subst 6143 6144 6039 6180 6191
* 6134 1
+ 6183 6163
= 6193 6194
+ 6132 5
* 6196 1
+ 6154 59
= 6197 6198
all 6199
spec 80 6127 329
spec 6200 6129 6201
spec 6195 299 6202
subst 6136 6139 6039 6192 6203
= 491 3976
= 453 1
+ 6127 6128
+ 298 6207
+ 6128 6132
+ 301 6209
= 6210 1
+ 298 6128
+ 6127 6212
+ 301 6132
+ 6128 6214
+ 6128 1
= 6215 6216
+ 301 1
+ 1 301
= 6218 6219
spec 15 298 329
spec 6220 6128 6221
refl 6213
law 6223
subst 6217 6212 6129 6222 6224
+ 301 6216
+ 6128 6218
= 6226 6227
+ 302 8
+ 302 1
+ 5 6230
= 6229 6231
all 6232
spec 34 298 329
spec 6233 6127 6234
spec 6228 6128 6235
subst 6211 6213 6130 6225 6236
= 453 6218
= 452 1
+ 6128 6127
+ 6132 1
+ 1 6132
= 6241 6242
spec 15 6128 329
spec 6243 6127 6244
+ 6128 391
+ 6132 390
= 6247 6241
= 6184 4385
spec 66 294 329
spec 6249 5 6250
refl 6246
law 6252
subst 6248 391 6127 6251 6253
+ 1 390
= 452 6255
= 6155 4093
spec 66 291 329
spec 6257 17 6258
refl 392
law 6260
subst 6256 390 6128 6259 6261
subst 6239 6246 6240 6254 6262
subst 6239 6240 6207 6245 6263
refl 393
law 6265
subst 6238 392 6207 6264 6266
subst 6206 6208 6130 6237 6267
refl 394
law 6269
subst 6205 393 6130 6268 6270
subst 6126 6131 6039 6204 6271
refl 6123
law 6273
subst 6125 394 6039 6272 6274
+ 1 491
= 492 6276
= 490 1
* 5 291
* 17 294
+ 6280 301
+ 6279 6281
* 6282 302
* 17 298
* 112 291
+ 6285 302
+ 6284 6286
* 6287 299
= 6288 1
* 6279 302
* 6281 302
+ 6290 6291
* 6284 299
* 6286 299
+ 6293 6294
= 6295 1
+ 510 6291
+ 581 6294
= 6298 693
= 6294 1
* 6280 302
+ 6301 303
* 6285 299
+ 6303 358
= 6304 3474
* 6285 1
* 112 6184
= 6306 6307
spec 4031 294 4032
spec 6308 302 6309
refl 6302
law 6311
subst 6305 6301 513 6310 6312
* 6286 1
* 302 1
+ 6306 6315
= 6314 6316
* 127 298
+ 6318 5
* 6319 1
* 6318 1
+ 6321 59
= 6320 6322
all 6323
spec 80 6280 329
spec 6324 301 6325
spec 6317 302 6326
subst 6300 6302 6036 6313 6327
refl 6297
law 6329
subst 6299 6291 6036 6328 6330
+ 1 6294
= 6295 6332
* 6284 1
* 17 6155
= 6334 6335
spec 4072 291 4073
spec 6336 302 6337
refl 6292
law 6339
subst 6333 6290 510 6338 6340
subst 6296 6297 6037 6331 6341
* 6287 1
+ 6334 6314
= 6343 6344
* 112 301
+ 6346 5
* 6347 1
* 6346 1
+ 6349 59
= 6348 6350
all 6351
spec 80 6279 329
spec 6352 6281 6353
spec 6345 302 6354
subst 6289 6292 6037 6342 6355
= 490 3945
= 458 1
+ 6279 6280
+ 301 6359
+ 6284 6285
+ 302 6361
= 6362 1
+ 301 6280
+ 6279 6364
+ 302 6285
+ 6284 6366
+ 6284 1
= 6367 6368
+ 1 302
= 6230 6370
spec 15 301 329
spec 6371 6280 6372
refl 6365
law 6374
subst 6369 6364 6281 6373 6375
+ 302 6368
+ 6284 6230
= 6377 6378
+ 299 8
+ 299 1
+ 5 6381
= 6380 6382
all 6383
spec 34 301 329
spec 6384 6279 6385
spec 6379 6280 6386
subst 6363 6365 6282 6376 6387
= 458 6230
= 457 1
+ 6280 6279
+ 6285 1
+ 1 6285
= 6392 6393
spec 15 6280 329
spec 6394 6279 6395
+ 6280 386
+ 6285 456
= 6398 6392
spec 6257 5 6258
refl 6397
law 6401
subst 6399 386 6279 6400 6402
+ 1 456
= 457 6404
spec 6249 17 6250
refl 387
law 6407
subst 6405 385 6280 6406 6408
subst 6390 6397 6391 6403 6409
subst 6390 6391 6359 6396 6410
refl 388
law 6412
subst 6389 387 6359 6411 6413
subst 6358 6360 6282 6388 6414
refl 389
law 6416
subst 6357 388 6282 6415 6417
subst 6278 6283 6037 6356 6418
refl 395
law 6420
subst 6277 389 6037 6419 6421
subst 6035 6123 6040 6275 6422
subst 6035 6040 5606 6122 6423
refl 6032
law 6425
subst 6034 395 5606 6424 6426
+ 1 492
= 493 6428
= 489 1
+ 523 293
+ 520 6431
+ 522 296
+ 517 6433
+ 6432 6434
+ 592 355
+ 589 6436
+ 591 293
+ 524 6438
+ 6437 6439
= 6440 1
+ 517 5600
+ 520 6442
+ 589 735
+ 524 756
= 6444 6445
spec 2516 517 2517
spec 6446 5600 6447
+ 6431 6434
+ 520 6449
+ 6436 6439
+ 589 6451
= 6452 756
= 6451 1
+ 522 5598
+ 517 6455
+ 523 6456
+ 591 5608
+ 524 6458
+ 592 6459
= 6460 1
+ 523 6455
+ 517 6462
+ 592 6458
+ 524 6464
= 6465 735
+ 592 770
+ 591 777
= 6467 6468
spec 2820 522 2821
spec 6469 5598 6470
refl 6463
law 6472
subst 6466 6462 5600 6471 6473
+ 592 735
+ 524 777
= 6475 6476
spec 2820 517 2821
spec 6477 6455 6478
subst 6461 6463 6442 6474 6479
+ 293 6434
+ 523 6481
+ 355 6439
+ 592 6483
= 6484 777
= 6483 1
+ 293 6433
+ 517 6487
+ 355 6438
+ 524 6489
= 6490 735
= 6489 1
+ 522 297
+ 591 356
= 6494 770
+ 1 355
= 1453 6496
spec 15 293 329
spec 6497 296 6498
refl 6493
law 6500
subst 6495 297 5598 6499 6501
+ 355 770
+ 591 1453
= 6503 6504
spec 3158 522 3159
spec 6505 296 6506
subst 6492 6493 6455 6502 6507
refl 6488
law 6509
subst 6491 6487 6455 6508 6510
+ 355 735
+ 524 1453
= 6512 6513
spec 3158 517 3159
spec 6514 6433 6515
subst 6486 6488 6456 6511 6516
refl 6482
law 6518
subst 6485 6481 6456 6517 6519
+ 6436 1
+ 592 1453
= 6521 6522
spec 3619 293 3620
spec 6523 6434 6524
subst 6454 6482 6457 6520 6525
subst 6454 6457 6442 6480 6526
refl 6450
law 6528
subst 6453 6449 6442 6527 6529
+ 6437 1
+ 589 6521
= 6531 6532
spec 3649 6431 3650
spec 6533 6434 6534
subst 6441 6450 6443 6530 6535
subst 6441 6443 5602 6448 6536
+ 6432 383
+ 6437 488
= 6539 6531
= 488 1
+ 4223 295
+ 4222 6542
* 6543 294
+ 296 292
+ 4223 6545
* 6546 291
= 6547 1
* 6542 294
+ 4255 6549
* 6545 291
+ 4258 6551
= 6552 1
+ 517 6549
+ 524 6551
= 6555 735
= 6551 1
+ 4256 441
* 292 291
+ 4259 6559
= 6560 1
+ 522 441
+ 591 6559
= 6563 770
* 292 1
* 1 292
= 6565 6566
spec 66 295 329
spec 6567 294 6568
refl 6562
law 6570
subst 6564 441 296 6569 6571
+ 1 6559
= 6560 6573
refl 6558
law 6575
subst 6574 4256 522 4279 6576
subst 6561 6562 6433 6572 6577
* 6545 1
+ 4274 6565
= 6579 6580
+ 293 5
* 6582 1
* 293 1
+ 6584 59
= 6583 6585
all 6586
spec 80 4223 329
spec 6587 295 6588
spec 6581 294 6589
subst 6557 6558 6433 6578 6590
refl 6554
law 6592
subst 6556 6549 6433 6591 6593
+ 1 6551
= 6552 6595
refl 6550
law 6597
subst 6596 4255 517 4299 6598
subst 6553 6554 6434 6594 6599
* 6546 1
+ 4294 6579
= 6601 6602
spec 4311 6542 4312
spec 6603 294 6604
subst 6548 6550 6434 6600 6605
= 488 4385
= 443 1
+ 295 4224
+ 292 4229
= 6610 1
+ 295 4223
+ 4222 6612
+ 292 296
+ 4223 6614
= 6615 4416
+ 292 1
+ 1 292
= 6617 6618
spec 15 295 329
spec 6619 4223 6620
refl 6613
law 6622
subst 6616 6612 6542 6621 6623
+ 292 4416
+ 4223 6617
= 6625 6626
+ 354 8
+ 354 1
+ 5 6629
= 6628 6630
all 6631
spec 34 295 329
spec 6632 4222 6633
spec 6627 4223 6634
subst 6611 6613 6543 6624 6635
= 443 6617
= 442 1
+ 4223 4222
+ 1 296
= 4420 6640
spec 15 4223 329
spec 6641 4222 6642
+ 4223 380
+ 296 379
= 6645 4420
spec 3946 112 3947
refl 6644
law 6648
subst 6646 380 4222 6647 6649
+ 1 379
= 442 6651
spec 3977 127 3978
refl 381
law 6654
subst 6652 379 4223 6653 6655
subst 6638 6644 6639 6650 6656
subst 6638 6639 4224 6643 6657
refl 382
law 6659
subst 6637 381 4224 6658 6660
subst 6608 6609 6543 6636 6661
refl 383
law 6663
subst 6607 382 6543 6662 6664
subst 6541 6544 6434 6606 6665
refl 6538
law 6667
subst 6540 383 6434 6666 6668
+ 1 488
= 489 6670
= 487 1
+ 3893 292
+ 3892 6673
* 6674 291
+ 507 354
+ 3899 6676
* 6677 298
= 6678 1
* 6673 291
+ 3927 6680
* 6676 298
+ 3930 6682
= 6683 1
+ 520 6680
+ 589 6682
= 6686 756
= 6682 1
+ 3928 6559
* 354 298
+ 3931 6690
= 6691 1
+ 523 6559
+ 592 6690
= 6694 777
* 354 1
* 1 354
= 6696 6697
spec 66 292 329
spec 6698 291 6699
refl 6693
law 6701
subst 6695 6559 293 6700 6702
+ 1 6690
= 6691 6704
refl 6689
law 6706
subst 6705 3928 523 3962 6707
subst 6692 6693 6431 6703 6708
* 6676 1
+ 3952 6696
= 6710 6711
+ 309 5
* 6713 1
* 309 1
+ 6715 59
= 6714 6716
all 6717
spec 80 3893 329
spec 6718 292 6719
spec 6712 291 6720
subst 6688 6689 6431 6709 6721
refl 6685
law 6723
subst 6687 6680 6431 6722 6724
+ 1 6682
= 6683 6726
refl 6681
law 6728
subst 6727 3927 520 3993 6729
subst 6684 6685 6432 6725 6730
* 6677 1
+ 3983 6710
= 6732 6733
spec 4006 6673 4007
spec 6734 291 6735
subst 6679 6681 6432 6731 6736
= 487 4093
= 448 1
+ 292 3894
+ 354 3900
= 6741 1
+ 292 3893
+ 3892 6743
+ 354 507
+ 3899 6745
= 6746 4403
+ 1 354
= 6629 6748
spec 15 292 329
spec 6749 3893 6750
refl 6744
law 6752
subst 6747 6743 6673 6751 6753
+ 354 4403
+ 3899 6629
= 6755 6756
+ 422 8
+ 422 1
+ 5 6759
= 6758 6760
all 6761
spec 34 292 329
spec 6762 3892 6763
spec 6757 3893 6764
subst 6742 6744 6674 6754 6765
= 448 6629
= 447 1
+ 3893 375
+ 507 446
= 6770 4116
spec 3977 112 3978
refl 6769
law 6773
subst 6771 375 3892 6772 6774
+ 1 446
= 447 6776
spec 3946 127 3947
refl 376
law 6779
subst 6777 374 3893 6778 6780
subst 6768 6769 4110 6775 6781
subst 6768 4110 3894 4120 6782
refl 377
law 6784
subst 6767 376 3894 6783 6785
subst 6739 6740 6674 6766 6786
refl 378
law 6788
subst 6738 377 6674 6787 6789
subst 6672 6675 6432 6737 6790
refl 384
law 6792
subst 6671 378 6432 6791 6793
subst 6430 6538 6435 6669 6794
subst 6430 6435 5602 6537 6795
refl 396
law 6797
subst 6429 384 5602 6796 6798
subst 5597 6032 5607 6427 6799
subst 5597 5607 2022 6031 6800
subst 5596 396 2022 6801 500
subst 2014 3730 2032 5594 6802
subst 2014 2032 575 3729 6803
refl 2011
law 6805
subst 2013 400 575 6804 6806
+ 1 497
= 550 6808
= 368 1
+ 310 553
+ 365 1
+ 363 1117
= 6812 6813
spec 2005 309 2006
spec 6814 553 6815
= 368 6812
spec 1770 312 1771
refl 314
law 6819
subst 6817 313 553 6818 6820
subst 6810 6811 555 6816 6821
refl 484
law 6823
subst 6809 314 555 6822 6824
subst 552 2011 576 6807 6825
subst 552 576 549 2010 6826
subst 551 484 549 6827 6824
+ 1 557
+ 51 6829
+ 524 555
+ 523 6831
+ 522 6832
+ 521 6833
+ 520 6834
+ 519 6835
+ 518 6836
+ 517 6837
+ 516 6838
+ 515 6839
+ 514 6840
+ 513 6841
+ 512 6842
+ 510 6843
+ 508 6844
+ 506 6845
+ 6830 6846
+ 5 595
+ 51 6848
+ 593 579
+ 592 6850
+ 591 6851
+ 590 6852
+ 589 6853
+ 588 6854
+ 587 6855
+ 524 6856
+ 586 6857
+ 585 6858
+ 584 6859
+ 520 6860
+ 583 6861
+ 581 6862
+ 580 6863
+ 516 6864
+ 6849 6865
= 6866 1
+ 6829 6846
+ 51 6868
+ 6848 6865
+ 51 6870
= 6871 666
= 6870 1
+ 557 6846
+ 1 6874
+ 595 6865
+ 5 6876
= 6877 8
= 6876 1
+ 524 530
+ 523 6880
+ 522 6881
+ 521 6882
+ 520 6883
+ 519 6884
+ 518 6885
+ 517 6886
+ 516 6887
+ 515 6888
+ 514 6889
+ 513 6890
+ 512 6891
+ 510 6892
+ 508 6893
+ 506 6894
+ 296 6895
+ 363 640
+ 593 6897
+ 592 6898
+ 591 6899
+ 590 6900
+ 589 6901
+ 588 6902
+ 587 6903
+ 524 6904
+ 586 6905
+ 585 6906
+ 584 6907
+ 520 6908
+ 583 6909
+ 581 6910
+ 580 6911
+ 516 6912
+ 293 6913
= 6914 1
+ 296 6894
+ 506 6916
+ 293 6912
+ 516 6918
= 6919 679
= 6918 1
+ 296 6893
+ 508 6922
+ 293 6911
+ 580 6924
= 6925 686
= 6924 1
+ 296 6892
+ 510 6928
+ 293 6910
+ 581 6930
= 6931 693
= 6930 1
+ 296 6891
+ 512 6934
+ 293 6909
+ 583 6936
= 6937 700
= 6936 1
+ 296 6890
+ 513 6940
+ 293 6908
+ 520 6942
= 6943 707
= 6942 1
+ 296 6889
+ 514 6946
+ 293 6907
+ 584 6948
= 6949 714
= 6948 1
+ 296 6888
+ 515 6952
+ 293 6906
+ 585 6954
= 6955 721
= 6954 1
+ 296 6887
+ 516 6958
+ 293 6905
+ 586 6960
= 6961 728
= 6960 1
+ 296 6886
+ 517 6964
+ 293 6904
+ 524 6966
= 6967 735
= 6966 1
+ 296 6885
+ 518 6970
+ 293 6903
+ 587 6972
= 6973 742
= 6972 1
+ 296 6884
+ 519 6976
+ 293 6902
+ 588 6978
= 6979 749
= 6978 1
+ 296 6883
+ 520 6982
+ 293 6901
+ 589 6984
= 6985 756
= 6984 1
+ 296 6882
+ 521 6988
+ 293 6900
+ 590 6990
= 6991 763
= 6990 1
+ 296 6881
+ 522 6994
+ 293 6899
+ 591 6996
= 6997 770
= 6996 1
+ 296 6880
+ 523 7000
+ 293 6898
+ 592 7002
= 7003 777
spec 2980 530 2986
refl 7001
law 7006
subst 7004 7000 532 7005 7007
+ 293 777
+ 592 786
= 7009 7010
spec 2984 523 2985
spec 7011 6880 7012
subst 6999 7001 533 7008 7013
refl 6995
law 7015
subst 6998 6994 533 7014 7016
+ 293 770
+ 591 786
= 7018 7019
spec 2984 522 2985
spec 7020 6881 7021
subst 6993 6995 534 7017 7022
refl 6989
law 7024
subst 6992 6988 534 7023 7025
spec 2993 6882 2994
subst 6987 6989 535 7026 7027
refl 6983
law 7029
subst 6986 6982 535 7028 7030
+ 293 756
+ 589 786
= 7032 7033
spec 2984 520 2985
spec 7034 6883 7035
subst 6981 6983 536 7031 7036
refl 6977
law 7038
subst 6980 6976 536 7037 7039
spec 3002 6884 3003
subst 6975 6977 537 7040 7041
refl 6971
law 7043
subst 6974 6970 537 7042 7044
spec 3011 6885 3012
subst 6969 6971 538 7045 7046
refl 6965
law 7048
subst 6968 6964 538 7047 7049
+ 293 735
+ 524 786
= 7051 7052
spec 2984 517 2985
spec 7053 6886 7054
subst 6963 6965 539 7050 7055
refl 6959
law 7057
subst 6962 6958 539 7056 7058
spec 5897 6887 5898
subst 6957 6959 540 7059 7060
refl 6953
law 7062
subst 6956 6952 540 7061 7063
spec 3020 6888 3021
subst 6951 6953 541 7064 7065
refl 6947
law 7067
subst 6950 6946 541 7066 7068
spec 3029 6889 3030
subst 6945 6947 542 7069 7070
refl 6941
law 7072
subst 6944 6940 542 7071 7073
spec 5905 6890 5906
subst 6939 6941 543 7074 7075
refl 6935
law 7077
subst 6938 6934 543 7076 7078
spec 3038 6891 3039
subst 6933 6935 544 7079 7080
refl 6929
law 7082
subst 6932 6928 544 7081 7083
spec 5914 6892 5915
subst 6927 6929 545 7084 7085
refl 6923
law 7087
subst 6926 6922 545 7086 7088
spec 5923 6893 5924
subst 6921 6923 546 7089 7090
refl 6917
law 7092
subst 6920 6916 546 7091 7093
spec 3047 6894 3048
subst 6915 6917 547 7094 7095
+ 556 6846
+ 296 7097
+ 594 6865
+ 293 7099
= 7100 786
= 7099 1
+ 309 527
+ 308 7103
+ 524 7104
+ 523 7105
+ 522 7106
+ 521 7107
+ 520 7108
+ 519 7109
+ 518 7110
+ 517 7111
+ 516 7112
+ 515 7113
+ 514 7114
+ 513 7115
+ 512 7116
+ 510 7117
+ 508 7118
+ 506 7119
+ 293 7120
+ 364 638
+ 363 7122
+ 593 7123
+ 592 7124
+ 591 7125
+ 590 7126
+ 589 7127
+ 588 7128
+ 587 7129
+ 524 7130
+ 586 7131
+ 585 7132
+ 584 7133
+ 520 7134
+ 583 7135
+ 581 7136
+ 580 7137
+ 516 7138
+ 355 7139
= 7140 1
+ 293 7119
+ 506 7142
+ 355 7138
+ 516 7144
= 7145 679
= 7144 1
+ 293 7118
+ 508 7148
+ 355 7137
+ 580 7150
= 7151 686
= 7150 1
+ 293 7117
+ 510 7154
+ 355 7136
+ 581 7156
= 7157 693
= 7156 1
+ 293 7116
+ 512 7160
+ 355 7135
+ 583 7162
= 7163 700
= 7162 1
+ 293 7115
+ 513 7166
+ 355 7134
+ 520 7168
= 7169 707
= 7168 1
+ 293 7114
+ 514 7172
+ 355 7133
+ 584 7174
= 7175 714
= 7174 1
+ 293 7113
+ 515 7178
+ 355 7132
+ 585 7180
= 7181 721
= 7180 1
+ 293 7112
+ 516 7184
+ 355 7131
+ 586 7186
= 7187 728
= 7186 1
+ 293 7111
+ 517 7190
+ 355 7130
+ 524 7192
= 7193 735
= 7192 1
+ 293 7110
+ 518 7196
+ 355 7129
+ 587 7198
= 7199 742
= 7198 1
+ 293 7109
+ 519 7202
+ 355 7128
+ 588 7204
= 7205 749
= 7204 1
+ 293 7108
+ 520 7208
+ 355 7127
+ 589 7210
= 7211 756
= 7210 1
+ 293 7107
+ 521 7214
+ 355 7126
+ 590 7216
= 7217 763
= 7216 1
+ 293 7106
+ 522 7220
+ 355 7125
+ 591 7222
= 7223 770
= 7222 1
+ 293 7105
+ 523 7226
+ 355 7124
+ 592 7228
= 7229 777
= 7228 1
+ 293 7104
+ 524 7232
+ 355 7123
+ 593 7234
= 7235 784
= 7234 1
+ 293 7103
+ 308 7238
+ 355 7122
+ 363 7240
= 7241 788
+ 355 1117
+ 364 1453
= 7243 7244
spec 3158 309 3159
spec 7245 527 7246
refl 7239
law 7248
subst 7242 7238 529 7247 7249
+ 355 788
+ 363 1453
= 7251 7252
spec 3158 308 3159
spec 7253 7103 7254
subst 7237 7239 530 7250 7255
refl 7233
law 7257
subst 7236 7232 530 7256 7258
spec 3153 7104 3160
subst 7231 7233 6880 7259 7260
refl 7227
law 7262
subst 7230 7226 6880 7261 7263
+ 355 777
= 7265 6522
spec 3158 523 3159
spec 7266 7105 7267
subst 7225 7227 6881 7264 7268
refl 7221
law 7270
subst 7224 7220 6881 7269 7271
spec 6505 7106 6506
subst 7219 7221 6882 7272 7273
refl 7215
law 7275
subst 7218 7214 6882 7274 7276
spec 3167 7107 3168
subst 7213 7215 6883 7277 7278
refl 7209
law 7280
subst 7212 7208 6883 7279 7281
+ 355 756
+ 589 1453
= 7283 7284
spec 3158 520 3159
spec 7285 7108 7286
subst 7207 7209 6884 7282 7287
refl 7203
law 7289
subst 7206 7202 6884 7288 7290
spec 3176 7109 3177
subst 7201 7203 6885 7291 7292
refl 7197
law 7294
subst 7200 7196 6885 7293 7295
spec 3185 7110 3186
subst 7195 7197 6886 7296 7297
refl 7191
law 7299
subst 7194 7190 6886 7298 7300
spec 6514 7111 6515
subst 7189 7191 6887 7301 7302
refl 7185
law 7304
subst 7188 7184 6887 7303 7305
spec 5952 7112 5953
subst 7183 7185 6888 7306 7307
refl 7179
law 7309
subst 7182 7178 6888 7308 7310
spec 3194 7113 3195
subst 7177 7179 6889 7311 7312
refl 7173
law 7314
subst 7176 7172 6889 7313 7315
spec 3203 7114 3204
subst 7171 7173 6890 7316 7317
refl 7167
law 7319
subst 7170 7166 6890 7318 7320
spec 5960 7115 5961
subst 7165 7167 6891 7321 7322
refl 7161
law 7324
subst 7164 7160 6891 7323 7325
spec 3212 7116 3213
subst 7159 7161 6892 7326 7327
refl 7155
law 7329
subst 7158 7154 6892 7328 7330
spec 5969 7117 5970
subst 7153 7155 6893 7331 7332
refl 7149
law 7334
subst 7152 7148 6893 7333 7335
spec 5978 7118 5979
subst 7147 7149 6894 7336 7337
refl 7143
law 7339
subst 7146 7142 6894 7338 7340
spec 3221 7119 3222
subst 7141 7143 6895 7341 7342
+ 304 6846
+ 293 7344
+ 359 6865
+ 355 7346
= 7347 1453
= 7346 1
+ 312 525
+ 309 7350
+ 308 7351
+ 524 7352
+ 523 7353
+ 522 7354
+ 521 7355
+ 520 7356
+ 519 7357
+ 518 7358
+ 517 7359
+ 516 7360
+ 515 7361
+ 514 7362
+ 513 7363
+ 512 7364
+ 510 7365
+ 508 7366
+ 506 7367
+ 300 7368
+ 311 636
+ 364 7370
+ 363 7371
+ 593 7372
+ 592 7373
+ 591 7374
+ 590 7375
+ 589 7376
+ 588 7377
+ 587 7378
+ 524 7379
+ 586 7380
+ 585 7381
+ 584 7382
+ 520 7383
+ 583 7384
+ 581 7385
+ 580 7386
+ 516 7387
+ 357 7388
= 7389 1
+ 300 7367
+ 506 7391
+ 357 7387
+ 516 7393
= 7394 679
= 7393 1
+ 300 7366
+ 508 7397
+ 357 7386
+ 580 7399
= 7400 686
= 7399 1
+ 300 7365
+ 510 7403
+ 357 7385
+ 581 7405
= 7406 693
= 7405 1
+ 300 7364
+ 512 7409
+ 357 7384
+ 583 7411
= 7412 700
= 7411 1
+ 300 7363
+ 513 7415
+ 357 7383
+ 520 7417
= 7418 707
= 7417 1
+ 300 7362
+ 514 7421
+ 357 7382
+ 584 7423
= 7424 714
= 7423 1
+ 300 7361
+ 515 7427
+ 357 7381
+ 585 7429
= 7430 721
= 7429 1
+ 300 7360
+ 516 7433
+ 357 7380
+ 586 7435
= 7436 728
= 7435 1
+ 300 7359
+ 517 7439
+ 357 7379
+ 524 7441
= 7442 735
= 7441 1
+ 300 7358
+ 518 7445
+ 357 7378
+ 587 7447
= 7448 742
= 7447 1
+ 300 7357
+ 519 7451
+ 357 7377
+ 588 7453
= 7454 749
= 7453 1
+ 300 7356
+ 520 7457
+ 357 7376
+ 589 7459
= 7460 756
= 7459 1
+ 300 7355
+ 521 7463
+ 357 7375
+ 590 7465
= 7466 763
= 7465 1
+ 300 7354
+ 522 7469
+ 357 7374
+ 591 7471
= 7472 770
= 7471 1
+ 300 7353
+ 523 7475
+ 357 7373
+ 592 7477
= 7478 777
= 7477 1
+ 300 7352
+ 524 7481
+ 357 7372
+ 593 7483
= 7484 784
= 7483 1
+ 300 7351
+ 308 7487
+ 357 7371
+ 363 7489
= 7490 788
= 7489 1
+ 300 7350
+ 309 7493
+ 357 7370
+ 364 7495
= 7496 1117
+ 357 1455
+ 311 1767
= 7498 7499
spec 3329 312 3330
spec 7500 525 7501
refl 7494
law 7503
subst 7497 7493 527 7502 7504
+ 357 1117
+ 364 1767
= 7506 7507
spec 3329 309 3330
spec 7508 7350 7509
subst 7492 7494 7103 7505 7510
refl 7488
law 7512
subst 7491 7487 7103 7511 7513
+ 357 788
+ 363 1767
= 7515 7516
spec 3329 308 3330
spec 7517 7351 7518
subst 7486 7488 7104 7514 7519
refl 7482
law 7521
subst 7485 7481 7104 7520 7522
spec 3324 7352 3331
subst 7480 7482 7105 7523 7524
refl 7476
law 7526
subst 7479 7475 7105 7525 7527
+ 357 777
+ 592 1767
= 7529 7530
spec 3329 523 3330
spec 7531 7353 7532
subst 7474 7476 7106 7528 7533
refl 7470
law 7535
subst 7473 7469 7106 7534 7536
+ 357 770
+ 591 1767
= 7538 7539
spec 3329 522 3330
spec 7540 7354 7541
subst 7468 7470 7107 7537 7542
refl 7464
law 7544
subst 7467 7463 7107 7543 7545
spec 3338 7355 3339
subst 7462 7464 7108 7546 7547
refl 7458
law 7549
subst 7461 7457 7108 7548 7550
+ 357 756
+ 589 1767
= 7552 7553
spec 3329 520 3330
spec 7554 7356 7555
subst 7456 7458 7109 7551 7556
refl 7452
law 7558
subst 7455 7451 7109 7557 7559
spec 3347 7357 3348
subst 7450 7452 7110 7560 7561
refl 7446
law 7563
subst 7449 7445 7110 7562 7564
spec 3356 7358 3357
subst 7444 7446 7111 7565 7566
refl 7440
law 7568
subst 7443 7439 7111 7567 7569
+ 357 735
+ 524 1767
= 7571 7572
spec 3329 517 3330
spec 7573 7359 7574
subst 7438 7440 7112 7570 7575
refl 7434
law 7577
subst 7437 7433 7112 7576 7578
+ 357 728
+ 586 1767
= 7580 7581
spec 3329 516 3330
spec 7582 7360 7583
subst 7432 7434 7113 7579 7584
refl 7428
law 7586
subst 7431 7427 7113 7585 7587
spec 3365 7361 3366
subst 7426 7428 7114 7588 7589
refl 7422
law 7591
subst 7425 7421 7114 7590 7592
spec 3374 7362 3375
subst 7420 7422 7115 7593 7594
refl 7416
law 7596
subst 7419 7415 7115 7595 7597
+ 357 707
+ 520 1767
= 7599 7600
spec 3329 513 3330
spec 7601 7363 7602
subst 7414 7416 7116 7598 7603
refl 7410
law 7605
subst 7413 7409 7116 7604 7606
spec 3383 7364 3384
subst 7408 7410 7117 7607 7608
refl 7404
law 7610
subst 7407 7403 7117 7609 7611
+ 357 693
+ 581 1767
= 7613 7614
spec 3329 510 3330
spec 7615 7365 7616
subst 7402 7404 7118 7612 7617
refl 7398
law 7619
subst 7401 7397 7118 7618 7620
+ 357 686
+ 580 1767
= 7622 7623
spec 3329 508 3330
spec 7624 7366 7625
subst 7396 7398 7119 7621 7626
refl 7392
law 7628
subst 7395 7391 7119 7627 7629
spec 3392 7367 3393
subst 7390 7392 7120 7630 7631
+ 303 6846
+ 300 7633
+ 358 6865
+ 357 7635
= 7636 1767
= 7635 1
+ 303 6845
+ 506 7639
+ 358 6864
+ 516 7641
= 7642 679
= 7641 1
+ 303 6844
+ 508 7645
+ 358 6863
+ 580 7647
= 7648 686
= 7647 1
+ 303 6843
+ 510 7651
+ 358 6862
+ 581 7653
= 7654 693
= 7653 1
+ 303 6842
+ 512 7657
+ 358 6861
+ 583 7659
= 7660 700
= 7659 1
+ 303 6841
+ 513 7663
+ 358 6860
+ 520 7665
= 7666 707
= 7665 1
+ 303 6840
+ 514 7669
+ 358 6859
+ 584 7671
= 7672 714
= 7671 1
+ 303 6839
+ 515 7675
+ 358 6858
+ 585 7677
= 7678 721
= 7677 1
+ 303 6838
+ 516 7681
+ 358 6857
+ 586 7683
= 7684 728
= 7683 1
+ 303 6837
+ 517 7687
+ 358 6856
+ 524 7689
= 7690 735
= 7689 1
+ 303 6836
+ 518 7693
+ 358 6855
+ 587 7695
= 7696 742
= 7695 1
+ 303 6835
+ 519 7699
+ 358 6854
+ 588 7701
= 7702 749
= 7701 1
+ 303 6834
+ 520 7705
+ 358 6853
+ 589 7707
= 7708 756
= 7707 1
+ 303 6833
+ 521 7711
+ 358 6852
+ 590 7713
= 7714 763
= 7713 1
+ 303 6832
+ 522 7717
+ 358 6851
+ 591 7719
= 7720 770
= 7719 1
+ 303 6831
+ 523 7723
+ 358 6850
+ 592 7725
= 7726 777
= 7725 1
+ 303 555
+ 524 7729
+ 358 579
+ 593 7731
= 7732 784
= 7731 1
+ 303 554
+ 308 7735
+ 358 578
+ 363 7737
= 7738 788
= 7737 1
+ 303 553
+ 309 7741
+ 358 577
+ 364 7743
= 7744 1117
+ 358 1455
+ 311 3473
= 7746 7747
spec 3488 312 3489
spec 7748 311 7749
refl 7742
law 7751
subst 7745 7741 7350 7750 7752
+ 358 1117
+ 364 3473
= 7754 7755
spec 3488 309 3489
spec 7756 553 7757
subst 7740 7742 7351 7753 7758
refl 7736
law 7760
subst 7739 7735 7351 7759 7761
+ 358 788
+ 363 3473
= 7763 7764
spec 3488 308 3489
spec 7765 554 7766
subst 7734 7736 7352 7762 7767
refl 7730
law 7769
subst 7733 7729 7352 7768 7770
+ 358 784
+ 593 3473
= 7772 7773
spec 3488 524 3489
spec 7774 555 7775
subst 7728 7730 7353 7771 7776
refl 7724
law 7778
subst 7727 7723 7353 7777 7779
+ 358 777
+ 592 3473
= 7781 7782
spec 3488 523 3489
spec 7783 6831 7784
subst 7722 7724 7354 7780 7785
refl 7718
law 7787
subst 7721 7717 7354 7786 7788
+ 358 770
+ 591 3473
= 7790 7791
spec 3488 522 3489
spec 7792 6832 7793
subst 7716 7718 7355 7789 7794
refl 7712
law 7796
subst 7715 7711 7355 7795 7797
spec 3483 6833 3490
subst 7710 7712 7356 7798 7799
refl 7706
law 7801
subst 7709 7705 7356 7800 7802
+ 358 756
+ 589 3473
= 7804 7805
spec 3488 520 3489
spec 7806 6834 7807
subst 7704 7706 7357 7803 7808
refl 7700
law 7810
subst 7703 7699 7357 7809 7811
spec 3498 6835 3499
subst 7698 7700 7358 7812 7813
refl 7694
law 7815
subst 7697 7693 7358 7814 7816
spec 3507 6836 3508
subst 7692 7694 7359 7817 7818
refl 7688
law 7820
subst 7691 7687 7359 7819 7821
+ 358 735
+ 524 3473
= 7823 7824
spec 3488 517 3489
spec 7825 6837 7826
subst 7686 7688 7360 7822 7827
refl 7682
law 7829
subst 7685 7681 7360 7828 7830
spec 6090 6838 6091
subst 7680 7682 7361 7831 7832
refl 7676
law 7834
subst 7679 7675 7361 7833 7835
spec 3516 6839 3517
subst 7674 7676 7362 7836 7837
refl 7670
law 7839
subst 7673 7669 7362 7838 7840
spec 3525 6840 3526
subst 7668 7670 7363 7841 7842
refl 7664
law 7844
subst 7667 7663 7363 7843 7845
+ 358 707
= 7847 6107
spec 3488 513 3489
spec 7848 6841 7849
subst 7662 7664 7364 7846 7850
refl 7658
law 7852
subst 7661 7657 7364 7851 7853
spec 3534 6842 3535
subst 7656 7658 7365 7854 7855
refl 7652
law 7857
subst 7655 7651 7365 7856 7858
+ 358 693
+ 581 3473
= 7860 7861
spec 3488 510 3489
spec 7862 6843 7863
subst 7650 7652 7366 7859 7864
refl 7646
law 7866
subst 7649 7645 7366 7865 7867
spec 6099 6844 6100
subst 7644 7646 7367 7868 7869
refl 7640
law 7871
subst 7643 7639 7367 7870 7872
spec 3543 6845 3544
subst 7638 7640 7368 7873 7874
refl 7634
law 7876
subst 7637 7633 7368 7875 7877
spec 3570 6846 3576
subst 7349 7634 7369 7878 7879
subst 7349 7369 7120 7632 7880
refl 7345
law 7882
subst 7348 7344 7120 7881 7883
spec 3585 6846 3591
subst 7102 7345 7121 7884 7885
subst 7102 7121 6895 7343 7886
refl 7098
law 7888
subst 7101 7097 6895 7887 7889
spec 3600 6846 3606
subst 6879 7098 6896 7890 7891
subst 6879 6896 547 7096 7892
refl 6875
law 7894
subst 6878 6874 547 7893 7895
+ 6848 1
+ 5 3598
= 7897 7898
spec 23 1 329
spec 22 557 7900
spec 7899 6846 7901
subst 6873 6875 548 7896 7902
refl 6869
law 7904
subst 6872 6868 548 7903 7905
+ 6849 1
+ 51 7897
= 7907 7908
spec 5053 6829 5054
spec 7909 6846 7910
subst 6867 6869 549 7906 7911
+ 6830 411
+ 6849 481
= 7914 7907
= 481 1
+ 521 6831
+ 519 7917
+ 518 7918
+ 515 7919
+ 514 7920
+ 512 7921
+ 506 7922
+ 7923 3748
+ 590 6850
+ 588 7925
+ 587 7926
+ 585 7927
+ 584 7928
+ 583 7929
+ 516 7930
+ 524 3793
+ 586 7932
+ 520 7933
+ 581 7934
+ 580 7935
+ 7931 7936
= 7937 1
+ 7922 3748
+ 506 7939
+ 7930 7936
+ 516 7941
= 7942 679
= 7941 1
+ 510 6842
+ 508 7945
+ 512 7946
+ 581 6861
+ 580 7948
+ 583 7949
= 7950 1
+ 512 7945
+ 508 7952
+ 583 7948
+ 580 7954
= 7955 686
+ 583 693
+ 581 700
= 7957 7958
spec 4840 510 4841
spec 7959 6842 7960
refl 7953
law 7962
subst 7956 7952 6844 7961 7963
+ 583 686
+ 580 700
= 7965 7966
spec 4840 508 4841
spec 7967 7945 7968
subst 7951 7953 6845 7964 7969
+ 7921 3748
+ 512 7971
+ 7929 7936
+ 583 7973
= 7974 700
= 7973 1
+ 513 6840
+ 510 7977
+ 508 7978
+ 514 7979
+ 520 6859
+ 581 7981
+ 580 7982
+ 584 7983
= 7984 1
+ 514 7978
+ 508 7986
+ 584 7982
+ 580 7988
= 7989 686
= 7988 1
+ 514 7977
+ 510 7992
+ 584 7981
+ 581 7994
= 7995 693
+ 584 707
+ 520 714
= 7997 7998
spec 4859 513 4860
spec 7999 6840 8000
refl 7993
law 8002
subst 7996 7992 6842 8001 8003
+ 584 693
+ 581 714
= 8005 8006
spec 4859 510 4860
spec 8007 7977 8008
subst 7991 7993 7945 8004 8009
refl 7987
law 8011
subst 7990 7986 7945 8010 8012
+ 584 686
+ 580 714
= 8014 8015
spec 4859 508 4860
spec 8016 7978 8017
subst 7985 7987 7946 8013 8018
+ 7920 3748
+ 514 8020
+ 7928 7936
+ 584 8022
= 8023 714
= 8022 1
+ 513 6839
+ 510 8026
+ 508 8027
+ 515 8028
+ 520 6858
+ 581 8030
+ 580 8031
+ 585 8032
= 8033 1
+ 515 8027
+ 508 8035
+ 585 8031
+ 580 8037
= 8038 686
= 8037 1
+ 515 8026
+ 510 8041
+ 585 8030
+ 581 8043
= 8044 693
+ 585 707
+ 520 721
= 8046 8047
spec 4878 513 4879
spec 8048 6839 8049
refl 8042
law 8051
subst 8045 8041 7977 8050 8052
+ 585 693
+ 581 721
= 8054 8055
spec 4878 510 4879
spec 8056 8026 8057
subst 8040 8042 7978 8053 8058
refl 8036
law 8060
subst 8039 8035 7978 8059 8061
+ 585 686
+ 580 721
= 8063 8064
spec 4878 508 4879
spec 8065 8027 8066
subst 8034 8036 7979 8062 8067
+ 7919 3748
+ 515 8069
+ 7927 7936
+ 585 8071
= 8072 721
= 8071 1
+ 517 6836
+ 516 8075
+ 513 8076
+ 510 8077
+ 508 8078
+ 518 8079
+ 524 6855
+ 586 8081
+ 520 8082
+ 581 8083
+ 580 8084
+ 587 8085
= 8086 1
+ 518 8078
+ 508 8088
+ 587 8084
+ 580 8090
= 8091 686
= 8090 1
+ 518 8077
+ 510 8094
+ 587 8083
+ 581 8096
= 8097 693
= 8096 1
+ 518 8076
+ 513 8100
+ 587 8082
+ 520 8102
= 8103 707
= 8102 1
+ 518 8075
+ 516 8106
+ 587 8081
+ 586 8108
= 8109 728
+ 587 735
+ 524 742
= 8111 8112
spec 4897 517 4898
spec 8113 6836 8114
refl 8107
law 8116
subst 8110 8106 6838 8115 8117
+ 587 728
+ 586 742
= 8119 8120
spec 4897 516 4898
spec 8121 8075 8122
subst 8105 8107 6839 8118 8123
refl 8101
law 8125
subst 8104 8100 6839 8124 8126
+ 587 707
+ 520 742
= 8128 8129
spec 4897 513 4898
spec 8130 8076 8131
subst 8099 8101 8026 8127 8132
refl 8095
law 8134
subst 8098 8094 8026 8133 8135
+ 587 693
+ 581 742
= 8137 8138
spec 4897 510 4898
spec 8139 8077 8140
subst 8093 8095 8027 8136 8141
refl 8089
law 8143
subst 8092 8088 8027 8142 8144
+ 587 686
+ 580 742
= 8146 8147
spec 4897 508 4898
spec 8148 8078 8149
subst 8087 8089 8028 8145 8150
+ 7918 3748
+ 518 8152
+ 7926 7936
+ 587 8154
= 8155 742
= 8154 1
+ 517 6835
+ 516 8158
+ 513 8159
+ 510 8160
+ 508 8161
+ 519 8162
+ 524 6854
+ 586 8164
+ 520 8165
+ 581 8166
+ 580 8167
+ 588 8168
= 8169 1
+ 519 8161
+ 508 8171
+ 588 8167
+ 580 8173
= 8174 686
= 8173 1
+ 519 8160
+ 510 8177
+ 588 8166
+ 581 8179
= 8180 693
= 8179 1
+ 519 8159
+ 513 8183
+ 588 8165
+ 520 8185
= 8186 707
= 8185 1
+ 519 8158
+ 516 8189
+ 588 8164
+ 586 8191
= 8192 728
+ 588 735
+ 524 749
= 8194 8195
spec 4916 517 4917
spec 8196 6835 8197
refl 8190
law 8199
subst 8193 8189 8075 8198 8200
+ 588 728
+ 586 749
= 8202 8203
spec 4916 516 4917
spec 8204 8158 8205
subst 8188 8190 8076 8201 8206
refl 8184
law 8208
subst 8187 8183 8076 8207 8209
+ 588 707
+ 520 749
= 8211 8212
spec 4916 513 4917
spec 8213 8159 8214
subst 8182 8184 8077 8210 8215
refl 8178
law 8217
subst 8181 8177 8077 8216 8218
+ 588 693
+ 581 749
= 8220 8221
spec 4916 510 4917
spec 8222 8160 8223
subst 8176 8178 8078 8219 8224
refl 8172
law 8226
subst 8175 8171 8078 8225 8227
+ 588 686
+ 580 749
= 8229 8230
spec 4916 508 4917
spec 8231 8161 8232
subst 8170 8172 8079 8228 8233
+ 7917 3748
+ 519 8235
+ 7925 7936
+ 588 8237
= 8238 749
= 8237 1
+ 520 6833
+ 517 8241
+ 516 8242
+ 513 8243
+ 510 8244
+ 508 8245
+ 521 8246
+ 589 6852
+ 524 8248
+ 586 8249
+ 520 8250
+ 581 8251
+ 580 8252
+ 590 8253
= 8254 1
+ 521 8245
+ 508 8256
+ 590 8252
+ 580 8258
= 8259 686
= 8258 1
+ 521 8244
+ 510 8262
+ 590 8251
+ 581 8264
= 8265 693
= 8264 1
+ 521 8243
+ 513 8268
+ 590 8250
+ 520 8270
= 8271 707
= 8270 1
+ 521 8242
+ 516 8274
+ 590 8249
+ 586 8276
= 8277 728
= 8276 1
+ 521 8241
+ 517 8280
+ 590 8248
+ 524 8282
= 8283 735
+ 590 756
+ 589 763
= 8285 8286
spec 4935 520 4936
spec 8287 6833 8288
refl 8281
law 8290
subst 8284 8280 6835 8289 8291
+ 590 735
+ 524 763
= 8293 8294
spec 4935 517 4936
spec 8295 8241 8296
subst 8279 8281 8158 8292 8297
refl 8275
law 8299
subst 8278 8274 8158 8298 8300
+ 590 728
+ 586 763
= 8302 8303
spec 4935 516 4936
spec 8304 8242 8305
subst 8273 8275 8159 8301 8306
refl 8269
law 8308
subst 8272 8268 8159 8307 8309
+ 590 707
+ 520 763
= 8311 8312
spec 4935 513 4936
spec 8313 8243 8314
subst 8267 8269 8160 8310 8315
refl 8263
law 8317
subst 8266 8262 8160 8316 8318
+ 590 693
+ 581 763
= 8320 8321
spec 4935 510 4936
spec 8322 8244 8323
subst 8261 8263 8161 8319 8324
refl 8257
law 8326
subst 8260 8256 8161 8325 8327
+ 590 686
+ 580 763
= 8329 8330
spec 4935 508 4936
spec 8331 8245 8332
subst 8255 8257 8162 8328 8333
+ 6831 3748
+ 521 8335
+ 6850 7936
+ 590 8337
= 8338 763
= 8337 1
+ 523 555
+ 522 8341
+ 520 8342
+ 517 8343
+ 516 8344
+ 513 8345
+ 510 8346
+ 508 8347
+ 524 8348
+ 592 579
+ 591 8350
+ 589 8351
+ 524 8352
+ 586 8353
+ 520 8354
+ 581 8355
+ 580 8356
+ 593 8357
= 8358 1
+ 524 8347
+ 508 8360
+ 593 8356
+ 580 8362
= 8363 686
= 8362 1
+ 524 8346
+ 510 8366
+ 593 8355
+ 581 8368
= 8369 693
= 8368 1
+ 524 8345
+ 513 8372
+ 593 8354
+ 520 8374
= 8375 707
= 8374 1
+ 524 8344
+ 516 8378
+ 593 8353
+ 586 8380
= 8381 728
= 8380 1
+ 524 8343
+ 517 8384
+ 593 8352
+ 524 8386
= 8387 735
= 8386 1
+ 524 8342
+ 520 8390
+ 593 8351
+ 589 8392
= 8393 756
= 8392 1
+ 524 8341
+ 522 8396
+ 593 8350
+ 591 8398
= 8399 770
+ 593 777
+ 592 784
= 8401 8402
* 291 2282
+ 8404 8
+ 8404 1
+ 5 8406
= 8405 8407
all 8408
spec 34 524 329
spec 8409 523 8410
spec 8403 555 8411
refl 8397
law 8413
subst 8400 8396 6832 8412 8414
+ 593 770
+ 591 784
= 8416 8417
spec 8409 522 8410
spec 8418 8341 8419
subst 8395 8397 6833 8415 8420
refl 8391
law 8422
subst 8394 8390 6833 8421 8423
+ 593 756
+ 589 784
= 8425 8426
spec 8409 520 8410
spec 8427 8342 8428
subst 8389 8391 8241 8424 8429
refl 8385
law 8431
subst 8388 8384 8241 8430 8432
+ 593 735
+ 524 784
= 8434 8435
spec 8409 517 8410
spec 8436 8343 8437
subst 8383 8385 8242 8433 8438
refl 8379
law 8440
subst 8382 8378 8242 8439 8441
+ 593 728
+ 586 784
= 8443 8444
spec 8409 516 8410
spec 8445 8344 8446
subst 8377 8379 8243 8442 8447
refl 8373
law 8449
subst 8376 8372 8243 8448 8450
+ 593 707
+ 520 784
= 8452 8453
spec 8409 513 8410
spec 8454 8345 8455
subst 8371 8373 8244 8451 8456
refl 8367
law 8458
subst 8370 8366 8244 8457 8459
+ 593 693
+ 581 784
= 8461 8462
spec 8409 510 8410
spec 8463 8346 8464
subst 8365 8367 8245 8460 8465
refl 8361
law 8467
subst 8364 8360 8245 8466 8468
+ 593 686
+ 580 784
= 8470 8471
spec 8409 508 8410
spec 8472 8347 8473
subst 8359 8361 8246 8469 8474
+ 555 3748
+ 524 8476
+ 579 7936
+ 593 8478
= 8479 784
= 8478 1
+ 523 554
+ 522 8482
+ 520 8483
+ 517 8484
+ 516 8485
+ 513 8486
+ 510 8487
+ 508 8488
+ 308 8489
+ 592 578
+ 591 8491
+ 589 8492
+ 524 8493
+ 586 8494
+ 520 8495
+ 581 8496
+ 580 8497
+ 363 8498
= 8499 1
+ 308 8488
+ 508 8501
+ 363 8497
+ 580 8503
= 8504 686
= 8503 1
+ 308 8487
+ 510 8507
+ 363 8496
+ 581 8509
= 8510 693
= 8509 1
+ 308 8486
+ 513 8513
+ 363 8495
+ 520 8515
= 8516 707
= 8515 1
+ 308 8485
+ 516 8519
+ 363 8494
+ 586 8521
= 8522 728
= 8521 1
+ 308 8484
+ 517 8525
+ 363 8493
+ 524 8527
= 8528 735
= 8527 1
+ 308 8483
+ 520 8531
+ 363 8492
+ 589 8533
= 8534 756
= 8533 1
+ 308 8482
+ 522 8537
+ 363 8491
+ 591 8539
= 8540 770
spec 814 554 815
refl 8538
law 8543
subst 8541 8537 8341 8542 8544
spec 823 8482 824
subst 8536 8538 8342 8545 8546
refl 8532
law 8548
subst 8535 8531 8342 8547 8549
spec 841 8483 842
subst 8530 8532 8343 8550 8551
refl 8526
law 8553
subst 8529 8525 8343 8552 8554
spec 868 8484 869
subst 8524 8526 8344 8555 8556
refl 8520
law 8558
subst 8523 8519 8344 8557 8559
spec 877 8485 878
subst 8518 8520 8345 8560 8561
refl 8514
law 8563
subst 8517 8513 8345 8562 8564
spec 904 8486 905
subst 8512 8514 8346 8565 8566
refl 8508
law 8568
subst 8511 8507 8346 8567 8569
spec 922 8487 923
subst 8506 8508 8347 8570 8571
refl 8502
law 8573
subst 8505 8501 8347 8572 8574
spec 931 8488 932
subst 8500 8502 8348 8575 8576
+ 554 3748
+ 308 8578
+ 578 7936
+ 363 8580
= 8581 788
= 8580 1
+ 523 553
+ 522 8584
+ 520 8585
+ 517 8586
+ 516 8587
+ 513 8588
+ 510 8589
+ 508 8590
+ 309 8591
+ 592 577
+ 591 8593
+ 589 8594
+ 524 8595
+ 586 8596
+ 520 8597
+ 581 8598
+ 580 8599
+ 364 8600
= 8601 1
+ 309 8590
+ 508 8603
+ 364 8599
+ 580 8605
= 8606 686
= 8605 1
+ 309 8589
+ 510 8609
+ 364 8598
+ 581 8611
= 8612 693
= 8611 1
+ 309 8588
+ 513 8615
+ 364 8597
+ 520 8617
= 8618 707
= 8617 1
+ 309 8587
+ 516 8621
+ 364 8596
+ 586 8623
= 8624 728
= 8623 1
+ 309 8586
+ 517 8627
+ 364 8595
+ 524 8629
= 8630 735
= 8629 1
+ 309 8585
+ 520 8633
+ 364 8594
+ 589 8635
= 8636 756
= 8635 1
+ 309 8584
+ 522 8639
+ 364 8593
+ 591 8641
= 8642 770
spec 1143 553 1144
refl 8640
law 8645
subst 8643 8639 8482 8644 8646
spec 1152 8584 1153
subst 8638 8640 8483 8647 8648
refl 8634
law 8650
subst 8637 8633 8483 8649 8651
spec 1170 8585 1171
subst 8632 8634 8484 8652 8653
refl 8628
law 8655
subst 8631 8627 8484 8654 8656
spec 1197 8586 1198
subst 8626 8628 8485 8657 8658
refl 8622
law 8660
subst 8625 8621 8485 8659 8661
spec 1206 8587 1207
subst 8620 8622 8486 8662 8663
refl 8616
law 8665
subst 8619 8615 8486 8664 8666
spec 1233 8588 1234
subst 8614 8616 8487 8667 8668
refl 8610
law 8670
subst 8613 8609 8487 8669 8671
spec 1251 8589 1252
subst 8608 8610 8488 8672 8673
refl 8604
law 8675
subst 8607 8603 8488 8674 8676
spec 1260 8590 1261
subst 8602 8604 8489 8677 8678
+ 553 3748
+ 309 8680
+ 577 7936
+ 364 8682
= 8683 1117
= 8682 1
+ 523 311
+ 522 8686
+ 520 8687
+ 517 8688
+ 516 8689
+ 513 8690
+ 510 8691
+ 508 8692
+ 312 8693
+ 592 366
+ 591 8695
+ 589 8696
+ 524 8697
+ 586 8698
+ 520 8699
+ 581 8700
+ 580 8701
+ 311 8702
= 8703 1
+ 312 8692
+ 508 8705
+ 311 8701
+ 580 8707
= 8708 686
= 8707 1
+ 312 8691
+ 510 8711
+ 311 8700
+ 581 8713
= 8714 693
= 8713 1
+ 312 8690
+ 513 8717
+ 311 8699
+ 520 8719
= 8720 707
= 8719 1
+ 312 8689
+ 516 8723
+ 311 8698
+ 586 8725
= 8726 728
= 8725 1
+ 312 8688
+ 517 8729
+ 311 8697
+ 524 8731
= 8732 735
= 8731 1
+ 312 8687
+ 520 8735
+ 311 8696
+ 589 8737
= 8738 756
= 8737 1
+ 312 8686
+ 522 8741
+ 311 8695
+ 591 8743
= 8744 770
spec 1489 311 1490
refl 8742
law 8747
subst 8745 8741 8584 8746 8748
spec 1498 8686 1499
subst 8740 8742 8585 8749 8750
refl 8736
law 8752
subst 8739 8735 8585 8751 8753
spec 1516 8687 1517
subst 8734 8736 8586 8754 8755
refl 8730
law 8757
subst 8733 8729 8586 8756 8758
spec 1543 8688 1544
subst 8728 8730 8587 8759 8760
refl 8724
law 8762
subst 8727 8723 8587 8761 8763
spec 1552 8689 1553
subst 8722 8724 8588 8764 8765
refl 8718
law 8767
subst 8721 8717 8588 8766 8768
spec 1579 8690 1580
subst 8716 8718 8589 8769 8770
refl 8712
law 8772
subst 8715 8711 8589 8771 8773
spec 1597 8691 1598
subst 8710 8712 8590 8774 8775
refl 8706
law 8777
subst 8709 8705 8590 8776 8778
spec 1606 8692 1607
subst 8704 8706 8591 8779 8780
+ 311 3748
+ 312 8782
+ 366 7936
+ 311 8784
= 8785 1455
= 8784 1
+ 311 3747
+ 508 8788
+ 366 7935
+ 580 8790
= 8791 686
= 8790 1
+ 311 3746
+ 510 8794
+ 366 7934
+ 581 8796
= 8797 693
= 8796 1
+ 311 3745
+ 513 8800
+ 366 7933
+ 520 8802
= 8803 707
= 8802 1
+ 311 3744
+ 516 8806
+ 366 7932
+ 586 8808
= 8809 728
= 8808 1
+ 311 3743
+ 517 8812
+ 366 3793
+ 524 8814
= 8815 735
= 8814 1
+ 311 3742
+ 520 8818
+ 366 3792
+ 589 8820
= 8821 756
= 8820 1
+ 311 523
+ 522 8824
+ 366 592
+ 591 8826
= 8827 770
spec 1770 523 1771
refl 8825
law 8830
subst 8828 8824 8686 8829 8831
spec 1830 523 1831
subst 8823 8825 8687 8832 8833
refl 8819
law 8835
subst 8822 8818 8687 8834 8836
spec 1848 3742 1849
subst 8817 8819 8688 8837 8838
refl 8813
law 8840
subst 8816 8812 8688 8839 8841
spec 1875 3743 1876
subst 8811 8813 8689 8842 8843
refl 8807
law 8845
subst 8810 8806 8689 8844 8846
spec 1884 3744 1885
subst 8805 8807 8690 8847 8848
refl 8801
law 8850
subst 8804 8800 8690 8849 8851
spec 1911 3745 1912
subst 8799 8801 8691 8852 8853
refl 8795
law 8855
subst 8798 8794 8691 8854 8856
spec 1929 3746 1930
subst 8793 8795 8692 8857 8858
refl 8789
law 8860
subst 8792 8788 8692 8859 8861
spec 1938 3747 1939
subst 8787 8789 8693 8862 8863
refl 8783
law 8865
subst 8786 8782 8693 8864 8866
spec 1971 3748 1977
subst 8685 8783 8694 8867 8868
subst 8685 8694 8591 8781 8869
refl 8681
law 8871
subst 8684 8680 8591 8870 8872
spec 1986 3748 1992
subst 8583 8681 8592 8873 8874
subst 8583 8592 8489 8679 8875
refl 8579
law 8877
subst 8582 8578 8489 8876 8878
spec 2001 3748 2007
subst 8481 8579 8490 8879 8880
subst 8481 8490 8348 8577 8881
refl 8477
law 8883
subst 8480 8476 8348 8882 8884
+ 6850 1
+ 593 1999
= 8886 8887
+ 8404 5
+ 8889 1
= 8890 8405
all 8891
spec 23 524 329
spec 8892 555 8893
spec 8888 3748 8894
subst 8340 8477 8349 8885 8895
subst 8340 8349 8246 8475 8896
refl 8336
law 8898
subst 8339 8335 8246 8897 8899
+ 7925 1
+ 590 8886
= 8901 8902
spec 4954 6831 4955
spec 8903 3748 8904
subst 8240 8336 8247 8900 8905
subst 8240 8247 8162 8334 8906
refl 8236
law 8908
subst 8239 8235 8162 8907 8909
+ 7926 1
+ 588 8901
= 8911 8912
spec 4968 7917 4969
spec 8913 3748 8914
subst 8157 8236 8163 8910 8915
subst 8157 8163 8079 8234 8916
refl 8153
law 8918
subst 8156 8152 8079 8917 8919
+ 7927 1
+ 587 8911
= 8921 8922
spec 4982 7918 4983
spec 8923 3748 8924
subst 8074 8153 8080 8920 8925
subst 8074 8080 8028 8151 8926
refl 8070
law 8928
subst 8073 8069 8028 8927 8929
+ 7928 1
+ 585 8921
= 8931 8932
spec 4996 7919 4997
spec 8933 3748 8934
subst 8025 8070 8029 8930 8935
subst 8025 8029 7979 8068 8936
refl 8021
law 8938
subst 8024 8020 7979 8937 8939
+ 7929 1
+ 584 8931
= 8941 8942
spec 5010 7920 5011
spec 8943 3748 8944
subst 7976 8021 7980 8940 8945
subst 7976 7980 7946 8019 8946
refl 7972
law 8948
subst 7975 7971 7946 8947 8949
+ 7930 1
+ 583 8941
= 8951 8952
spec 5024 7921 5025
spec 8953 3748 8954
subst 7944 7972 7947 8950 8955
subst 7944 7947 6845 7970 8956
refl 7940
law 8958
subst 7943 7939 6845 8957 8959
+ 7931 1
+ 516 8951
= 8961 8962
spec 5038 7922 5039
spec 8963 3748 8964
subst 7938 7940 6846 8960 8965
+ 7923 410
+ 7931 480
= 8968 8961
= 480 1
+ 3748 0
add0 3748
law 8972
+ 3748 409
+ 7936 479
+ 7936 1
= 8975 8976
= 479 1
* 2031 0
mul0 2031
law 8980
= 479 3752
refl 409
law 8983
subst 8982 346 2031 5582 8984
subst 8978 8979 0 8981 8985
refl 8974
law 8987
subst 8977 409 0 8986 8988
+ 1 479
= 480 8990
= 473 1
* 3748 51
* 7936 51
= 8994 1
* 508 51
* 3747 51
+ 8996 8997
* 580 51
* 7935 51
+ 8999 9000
= 9001 1
+ 508 8997
+ 580 9000
= 9004 686
= 9000 1
* 510 51
* 3746 51
+ 9007 9008
* 581 51
* 7934 51
+ 9010 9011
= 9012 1
+ 510 9008
+ 581 9011
= 9015 693
= 9011 1
* 513 51
* 3745 51
+ 9018 9019
* 520 51
* 7933 51
+ 9021 9022
= 9023 1
+ 513 9019
+ 520 9022
= 9026 707
= 9022 1
* 3744 51
+ 4515 9029
* 586 51
* 7932 51
+ 9031 9032
= 9033 1
+ 516 9029
+ 586 9032
= 9036 728
= 9032 1
* 517 51
* 3743 51
+ 9039 9040
* 3793 51
+ 4579 9042
= 9043 1
+ 517 9040
+ 524 9042
= 9046 735
= 9042 1
* 3742 51
+ 9021 9049
* 589 51
* 3792 51
+ 9051 9052
= 9053 1
+ 520 9049
+ 589 9052
= 9056 756
= 9052 1
* 522 51
* 523 51
+ 9059 9060
* 591 51
* 592 51
+ 9062 9063
= 9064 1
+ 522 9060
+ 591 9063
= 9067 770
spec 53 523 329
refl 9066
law 9070
subst 9068 9060 523 9069 9071
+ 1 9063
= 9064 9073
spec 53 522 329
refl 9061
law 9076
subst 9074 9059 522 9075 9077
subst 9065 9066 3742 9072 9078
* 3792 1
* 591 1
* 592 1
+ 9081 9082
= 9080 9083
* 3631 1
* 2657 1
+ 9086 59
= 9085 9087
all 9088
spec 80 522 329
spec 9089 523 9090
spec 9084 51 9091
subst 9058 9061 3742 9079 9092
refl 9055
law 9094
subst 9057 9049 3742 9093 9095
+ 1 9052
= 9053 9097
spec 53 520 329
refl 9050
law 9100
subst 9098 9021 520 9099 9101
subst 9054 9055 3743 9096 9102
* 3793 1
* 589 1
+ 9105 9080
= 9104 9106
* 3646 1
* 2511 1
+ 9109 59
= 9108 9110
all 9111
spec 80 520 329
spec 9112 3742 9113
spec 9107 51 9114
subst 9048 9050 3743 9103 9115
refl 9045
law 9117
subst 9047 9040 3743 9116 9118
+ 1 9042
= 9043 9120
spec 53 517 329
refl 9041
law 9123
subst 9121 9039 517 9122 9124
subst 9044 9045 3744 9119 9125
* 7932 1
* 524 1
+ 9128 9104
= 9127 9129
* 3661 1
+ 4601 59
= 9131 9132
all 9133
spec 80 517 329
spec 9134 3743 9135
spec 9130 51 9136
subst 9038 9041 3744 9126 9137
refl 9035
law 9139
subst 9037 9029 3744 9138 9140
+ 1 9032
= 9033 9142
spec 53 516 329
refl 9030
law 9145
subst 9143 4515 516 9144 9146
subst 9034 9035 3745 9141 9147
* 7933 1
+ 4756 9127
= 9149 9150
* 3676 1
* 2283 1
+ 9153 59
= 9152 9154
all 9155
spec 80 516 329
spec 9156 3744 9157
spec 9151 51 9158
subst 9028 9030 3745 9148 9159
refl 9025
law 9161
subst 9027 9019 3745 9160 9162
+ 1 9022
= 9023 9164
spec 53 513 329
refl 9020
law 9167
subst 9165 9018 513 9166 9168
subst 9024 9025 3746 9163 9169
* 7934 1
* 520 1
+ 9172 9149
= 9171 9173
* 3691 1
+ 9105 59
= 9175 9176
all 9177
spec 80 513 329
spec 9178 3745 9179
spec 9174 51 9180
subst 9017 9020 3746 9170 9181
refl 9014
law 9183
subst 9016 9008 3746 9182 9184
+ 1 9011
= 9012 9186
spec 53 510 329
refl 9009
law 9189
subst 9187 9007 510 9188 9190
subst 9013 9014 3747 9185 9191
* 7935 1
* 581 1
+ 9194 9171
= 9193 9195
* 3706 1
* 2131 1
+ 9198 59
= 9197 9199
all 9200
spec 80 510 329
spec 9201 3746 9202
spec 9196 51 9203
subst 9006 9009 3747 9192 9204
refl 9003
law 9206
subst 9005 8997 3747 9205 9207
+ 1 9000
= 9001 9209
spec 53 508 329
refl 8998
law 9212
subst 9210 8996 508 9211 9213
subst 9002 9003 3748 9208 9214
* 7936 1
* 580 1
+ 9217 9193
= 9216 9218
* 3721 1
* 2075 1
+ 9221 59
= 9220 9222
all 9223
spec 80 508 329
spec 9224 3747 9225
spec 9219 51 9226
subst 8995 8998 3748 9215 9227
= 473 52
refl 408
law 9230
subst 9229 349 3748 4478 9231
subst 8992 8993 3748 9228 9232
refl 410
law 9234
subst 8991 408 3748 9233 9235
subst 8970 8974 8971 8989 9236
subst 8970 8971 3748 8973 9237
refl 8967
law 9239
subst 8969 410 3748 9238 9240
+ 1 480
= 481 9242
= 461 1
+ 524 310
+ 521 9245
+ 519 9246
+ 518 9247
+ 515 553
+ 514 9249
+ 512 9250
+ 506 9251
+ 9248 9252
+ 593 365
+ 590 9254
+ 588 9255
+ 587 9256
+ 585 577
+ 584 9258
+ 583 9259
+ 516 9260
+ 9257 9261
= 9262 1
+ 515 7918
+ 514 9264
+ 512 9265
+ 506 9266
+ 518 9267
+ 585 7926
+ 584 9269
+ 583 9270
+ 516 9271
+ 587 9272
= 9273 1
+ 518 9266
+ 506 9275
+ 587 9271
+ 516 9277
= 9278 679
= 9277 1
+ 518 9265
+ 512 9281
+ 587 9270
+ 583 9283
= 9284 700
= 9283 1
+ 518 9264
+ 514 9287
+ 587 9269
+ 584 9289
= 9290 714
spec 5264 7918 5265
refl 9288
law 9293
subst 9291 9287 7920 9292 9294
+ 587 714
+ 584 742
= 9296 9297
spec 4897 514 4898
spec 9298 9264 9299
subst 9286 9288 7921 9295 9300
refl 9282
law 9302
subst 9285 9281 7921 9301 9303
spec 5272 9265 5273
subst 9280 9282 7922 9304 9305
refl 9276
law 9307
subst 9279 9275 7922 9306 9308
+ 587 679
+ 516 742
= 9310 9311
spec 4897 506 4898
spec 9312 9266 9313
subst 9274 9276 7923 9309 9314
+ 9247 9252
+ 518 9316
+ 9256 9261
+ 587 9318
= 9319 742
= 9318 1
+ 515 7917
+ 514 9322
+ 512 9323
+ 506 9324
+ 519 9325
+ 585 7925
+ 584 9327
+ 583 9328
+ 516 9329
+ 588 9330
= 9331 1
+ 519 9324
+ 506 9333
+ 588 9329
+ 516 9335
= 9336 679
= 9335 1
+ 519 9323
+ 512 9339
+ 588 9328
+ 583 9341
= 9342 700
= 9341 1
+ 519 9322
+ 514 9345
+ 588 9327
+ 584 9347
= 9348 714
+ 588 721
+ 585 749
= 9350 9351
spec 4916 515 4917
spec 9352 7917 9353
refl 9346
law 9355
subst 9349 9345 9264 9354 9356
+ 588 714
+ 584 749
= 9358 9359
spec 4916 514 4917
spec 9360 9322 9361
subst 9344 9346 9265 9357 9362
refl 9340
law 9364
subst 9343 9339 9265 9363 9365
+ 588 700
+ 583 749
= 9367 9368
spec 4916 512 4917
spec 9369 9323 9370
subst 9338 9340 9266 9366 9371
refl 9334
law 9373
subst 9337 9333 9266 9372 9374
+ 588 679
+ 516 749
= 9376 9377
spec 4916 506 4917
spec 9378 9324 9379
subst 9332 9334 9267 9375 9380
+ 9246 9252
+ 519 9382
+ 9255 9261
+ 588 9384
= 9385 749
= 9384 1
+ 515 6831
+ 514 9388
+ 512 9389
+ 506 9390
+ 521 9391
+ 585 6850
+ 584 9393
+ 583 9394
+ 516 9395
+ 590 9396
= 9397 1
+ 521 9390
+ 506 9399
+ 590 9395
+ 516 9401
= 9402 679
= 9401 1
+ 521 9389
+ 512 9405
+ 590 9394
+ 583 9407
= 9408 700
= 9407 1
+ 521 9388
+ 514 9411
+ 590 9393
+ 584 9413
= 9414 714
spec 5303 6831 5304
refl 9412
law 9417
subst 9415 9411 9322 9416 9418
+ 590 714
+ 584 763
= 9420 9421
spec 4935 514 4936
spec 9422 9388 9423
subst 9410 9412 9323 9419 9424
refl 9406
law 9426
subst 9409 9405 9323 9425 9427
spec 5312 9389 5313
subst 9404 9406 9324 9428 9429
refl 9400
law 9431
subst 9403 9399 9324 9430 9432
+ 590 679
+ 516 763
= 9434 9435
spec 4935 506 4936
spec 9436 9390 9437
subst 9398 9400 9325 9433 9438
+ 9245 9252
+ 521 9440
+ 9254 9261
+ 590 9442
= 9443 763
= 9442 1
+ 515 555
+ 514 9446
+ 512 9447
+ 506 9448
+ 524 9449
+ 585 579
+ 584 9451
+ 583 9452
+ 516 9453
+ 593 9454
= 9455 1
+ 524 9448
+ 506 9457
+ 593 9453
+ 516 9459
= 9460 679
= 9459 1
+ 524 9447
+ 512 9463
+ 593 9452
+ 583 9465
= 9466 700
= 9465 1
+ 524 9446
+ 514 9469
+ 593 9451
+ 584 9471
= 9472 714
+ 593 721
+ 585 784
= 9474 9475
spec 8409 515 8410
spec 9476 555 9477
refl 9470
law 9479
subst 9473 9469 9388 9478 9480
+ 593 714
+ 584 784
= 9482 9483
spec 8409 514 8410
spec 9484 9446 9485
subst 9468 9470 9389 9481 9486
refl 9464
law 9488
subst 9467 9463 9389 9487 9489
+ 593 700
+ 583 784
= 9491 9492
spec 8409 512 8410
spec 9493 9447 9494
subst 9462 9464 9390 9490 9495
refl 9458
law 9497
subst 9461 9457 9390 9496 9498
+ 593 679
+ 516 784
= 9500 9501
spec 8409 506 8410
spec 9502 9448 9503
subst 9456 9458 9391 9499 9504
+ 310 9252
+ 524 9506
+ 365 9261
+ 593 9508
= 9509 784
= 9508 1
+ 515 554
+ 514 9512
+ 512 9513
+ 506 9514
+ 308 9515
+ 585 578
+ 584 9517
+ 583 9518
+ 516 9519
+ 363 9520
= 9521 1
+ 308 9514
+ 506 9523
+ 363 9519
+ 516 9525
= 9526 679
= 9525 1
+ 308 9513
+ 512 9529
+ 363 9518
+ 583 9531
= 9532 700
= 9531 1
+ 308 9512
+ 514 9535
+ 363 9517
+ 584 9537
= 9538 714
spec 886 554 887
refl 9536
law 9541
subst 9539 9535 9446 9540 9542
spec 895 9512 896
subst 9534 9536 9447 9543 9544
refl 9530
law 9546
subst 9533 9529 9447 9545 9547
spec 913 9513 914
subst 9528 9530 9448 9548 9549
refl 9524
law 9551
subst 9527 9523 9448 9550 9552
spec 940 9514 941
subst 9522 9524 9449 9553 9554
+ 309 9252
+ 308 9556
+ 364 9261
+ 363 9558
= 9559 788
= 9558 1
+ 309 9251
+ 506 9562
+ 364 9260
+ 516 9564
= 9565 679
= 9564 1
+ 309 9250
+ 512 9568
+ 364 9259
+ 583 9570
= 9571 700
= 9570 1
+ 309 9249
+ 514 9574
+ 364 9258
+ 584 9576
= 9577 714
spec 1215 553 1216
refl 9575
law 9580
subst 9578 9574 9512 9579 9581
spec 1224 9249 1225
subst 9573 9575 9513 9582 9583
refl 9569
law 9585
subst 9572 9568 9513 9584 9586
spec 1242 9250 1243
subst 9567 9569 9514 9587 9588
refl 9563
law 9590
subst 9566 9562 9514 9589 9591
spec 1269 9251 1270
subst 9561 9563 9515 9592 9593
refl 9557
law 9595
subst 9560 9556 9515 9594 9596
spec 6814 9252 6815
subst 9511 9557 9516 9597 9598
subst 9511 9516 9449 9555 9599
refl 9507
law 9601
subst 9510 9506 9449 9600 9602
+ 9254 1
+ 593 6812
= 9604 9605
spec 8892 310 8893
spec 9606 9252 9607
subst 9445 9507 9450 9603 9608
subst 9445 9450 9391 9505 9609
refl 9441
law 9611
subst 9444 9440 9391 9610 9612
+ 9255 1
+ 590 9604
= 9614 9615
spec 4954 9245 4955
spec 9616 9252 9617
subst 9387 9441 9392 9613 9618
subst 9387 9392 9325 9439 9619
refl 9383
law 9621
subst 9386 9382 9325 9620 9622
+ 9256 1
+ 588 9614
= 9624 9625
spec 4968 9246 4969
spec 9626 9252 9627
subst 9321 9383 9326 9623 9628
subst 9321 9326 9267 9381 9629
refl 9317
law 9631
subst 9320 9316 9267 9630 9632
+ 9257 1
+ 587 9624
= 9634 9635
spec 4982 9247 4983
spec 9636 9252 9637
subst 9263 9317 9268 9633 9638
subst 9263 9268 7923 9315 9639
+ 9248 406
+ 9257 460
= 9642 9634
= 460 1
+ 515 312
+ 506 9645
+ 514 311
+ 512 9647
+ 9646 9648
+ 585 311
+ 516 9650
+ 584 366
+ 583 9652
+ 9651 9653
= 9654 1
+ 9645 9648
+ 506 9656
+ 9650 9653
+ 516 9658
= 9659 679
= 9658 1
+ 514 553
+ 512 9662
+ 515 9663
+ 584 577
+ 583 9665
+ 585 9666
= 9667 1
+ 515 9662
+ 512 9669
+ 585 9665
+ 583 9671
= 9672 700
+ 585 714
+ 584 721
= 9674 9675
spec 4878 514 4879
spec 9676 553 9677
refl 9670
law 9679
subst 9673 9669 9250 9678 9680
+ 585 700
+ 583 721
= 9682 9683
spec 4878 512 4879
spec 9684 9662 9685
subst 9668 9670 9251 9681 9686
+ 312 9648
+ 515 9688
+ 311 9653
+ 585 9690
= 9691 721
= 9690 1
+ 312 9647
+ 512 9694
+ 311 9652
+ 583 9696
= 9697 700
spec 1570 311 1571
refl 9695
law 9700
subst 9698 9694 9662 9699 9701
spec 1588 9647 1589
subst 9693 9695 9663 9702 9703
refl 9689
law 9705
subst 9692 9688 9663 9704 9706
+ 9650 1
= 9708 1560
spec 4996 312 4997
spec 9709 9648 9710
subst 9661 9689 9664 9707 9711
subst 9661 9664 9251 9687 9712
refl 9657
law 9714
subst 9660 9656 9251 9713 9715
+ 9651 1
+ 516 9708
= 9717 9718
spec 5038 9645 5039
spec 9719 9648 9720
subst 9655 9657 9252 9716 9721
+ 9646 405
+ 9651 459
= 9724 9717
= 459 1
* 6282 299
* 6287 295
= 9728 1
* 6279 299
* 6281 299
+ 9730 9731
* 6284 295
* 6286 295
+ 9733 9734
= 9735 1
+ 512 9731
+ 583 9734
= 9738 700
= 9734 1
* 6280 299
+ 9741 311
* 6285 295
+ 9743 366
= 9744 1769
spec 6308 299 6309
refl 9742
law 9747
subst 9745 9741 514 9746 9748
spec 6317 299 6326
subst 9740 9742 9647 9749 9750
refl 9737
law 9752
subst 9739 9731 9647 9751 9753
+ 1 9734
= 9735 9755
spec 6336 299 6337
refl 9732
law 9758
subst 9756 9730 512 9757 9759
subst 9736 9737 9648 9754 9760
spec 6345 299 6354
subst 9729 9732 9648 9761 9762
= 459 3976
refl 405
law 9765
subst 9764 388 6282 6415 9766
subst 9726 9727 9648 9763 9767
refl 9723
law 9769
subst 9725 405 9648 9768 9770
+ 1 459
= 460 9772
= 454 1
* 6130 302
* 6134 299
= 9776 1
* 6127 302
* 6129 302
+ 9778 9779
* 6133 299
+ 6148 9781
= 9782 1
+ 506 9779
+ 516 9781
= 9785 679
= 9781 1
* 6128 302
+ 9788 312
* 6132 299
+ 9790 311
+ 1 311
= 9791 9792
spec 6157 302 6158
refl 9789
law 9795
subst 9793 9788 515 9794 9796
spec 6166 302 6175
subst 9787 9789 9645 9797 9798
refl 9784
law 9800
subst 9786 9779 9645 9799 9801
+ 1 9781
= 9782 9803
spec 6186 302 6187
refl 9780
law 9806
subst 9804 9778 506 9805 9807
subst 9783 9784 9646 9802 9808
spec 6195 302 6202
subst 9777 9780 9646 9809 9810
= 454 3945
refl 404
law 9813
subst 9812 393 6130 6268 9814
subst 9774 9775 9646 9811 9815
refl 406
law 9817
subst 9773 404 9646 9816 9818
subst 9644 9723 9649 9771 9819
subst 9644 9649 9252 9722 9820
refl 9641
law 9822
subst 9643 406 9252 9821 9823
+ 1 460
= 461 9825
= 450 1
+ 524 309
+ 519 9828
+ 521 308
+ 518 9830
+ 9829 9831
+ 593 364
+ 588 9833
+ 590 363
+ 587 9835
+ 9834 9836
= 9837 1
+ 518 9246
+ 519 9839
+ 588 742
+ 587 749
= 9841 9842
spec 4916 518 4917
spec 9843 9246 9844
+ 9828 9831
+ 519 9846
+ 9833 9836
+ 588 9848
= 9849 749
= 9848 1
+ 521 310
+ 518 9852
+ 524 9853
+ 590 365
+ 587 9855
+ 593 9856
= 9857 1
+ 524 9852
+ 518 9859
+ 593 9855
+ 587 9861
= 9862 742
+ 593 763
= 9864 4950
spec 8409 521 8410
spec 9865 310 9866
refl 9860
law 9868
subst 9863 9859 9246 9867 9869
+ 593 742
+ 587 784
= 9871 9872
spec 8409 518 8410
spec 9873 9852 9874
subst 9858 9860 9839 9870 9875
+ 309 9831
+ 524 9877
+ 364 9836
+ 593 9879
= 9880 784
= 9879 1
+ 309 9830
+ 518 9883
+ 364 9835
+ 587 9885
= 9886 742
= 9885 1
+ 309 308
+ 521 9889
+ 364 363
+ 590 9891
= 9892 763
+ 1 364
= 1117 9894
spec 15 309 329
spec 9895 308 9896
refl 9890
law 9898
subst 9893 9889 310 9897 9899
spec 1161 308 1162
subst 9888 9890 9852 9900 9901
refl 9884
law 9903
subst 9887 9883 9852 9902 9904
spec 1188 9830 1189
subst 9882 9884 9853 9905 9906
refl 9878
law 9908
subst 9881 9877 9853 9907 9909
+ 9833 1
= 9911 1133
spec 8892 309 8893
spec 9912 9831 9913
subst 9851 9878 9854 9910 9914
subst 9851 9854 9839 9876 9915
refl 9847
law 9917
subst 9850 9846 9839 9916 9918
+ 9834 1
+ 588 9911
= 9920 9921
spec 4968 9828 4969
spec 9922 9831 9923
subst 9838 9847 9840 9919 9924
subst 9838 9840 9248 9845 9925
+ 9829 402
+ 9834 449
= 9928 9920
= 449 1
* 6674 294
* 6677 291
= 9932 1
* 6673 294
+ 5486 9934
* 6676 291
+ 5489 9936
= 9937 1
+ 518 9934
+ 587 9936
= 9940 742
= 9936 1
* 292 294
+ 5487 9943
* 354 291
+ 5490 9945
= 9946 1
+ 521 9943
+ 590 9945
= 9949 763
spec 6698 294 6699
refl 9948
law 9952
subst 9950 9943 308 9951 9953
+ 1 9945
= 9946 9955
refl 9944
law 9957
subst 9956 5487 521 5504 9958
subst 9947 9948 9830 9954 9959
spec 6712 294 6720
subst 9942 9944 9830 9960 9961
refl 9939
law 9963
subst 9941 9934 9830 9962 9964
+ 1 9936
= 9937 9966
refl 9935
law 9968
subst 9967 5486 518 5518 9969
subst 9938 9939 9831 9965 9970
spec 6734 294 6735
subst 9933 9935 9831 9971 9972
= 449 4385
refl 402
law 9975
subst 9974 377 6674 6787 9976
subst 9930 9931 9831 9973 9977
refl 9927
law 9979
subst 9929 402 9831 9978 9980
+ 1 449
= 450 9982
= 444 1
* 6543 291
* 6546 298
= 9986 1
* 6542 291
+ 5374 9988
* 6545 298
+ 5376 9990
= 9991 1
+ 519 9988
+ 588 9990
= 9994 749
= 9990 1
+ 4258 4267
* 292 298
+ 5377 9998
= 9999 1
+ 524 4267
+ 593 9998
= 10002 784
spec 6567 291 6568
refl 10001
law 10005
subst 10003 4267 309 10004 10006
+ 1 9998
= 9999 10008
refl 9997
law 10010
subst 10009 4258 524 5390 10011
subst 10000 10001 9828 10007 10012
spec 6581 291 6589
subst 9996 9997 9828 10013 10014
refl 9993
law 10016
subst 9995 9988 9828 10015 10017
+ 1 9990
= 9991 10019
refl 9989
law 10021
subst 10020 5374 519 5404 10022
subst 9992 9993 9829 10018 10023
spec 6603 291 6604
subst 9987 9989 9829 10024 10025
= 444 4093
refl 401
law 10028
subst 10027 382 6543 6662 10029
subst 9984 9985 9829 10026 10030
refl 403
law 10032
subst 9983 401 9829 10031 10033
subst 9827 9927 9832 9981 10034
subst 9827 9832 9248 9926 10035
refl 407
law 10037
subst 9826 403 9248 10036 10038
subst 9244 9641 9253 9824 10039
subst 9244 9253 7923 9640 10040
refl 411
law 10042
subst 9243 407 7923 10041 10043
subst 7916 8967 7924 9241 10044
subst 7916 7924 6846 8966 10045
refl 7913
law 10047
subst 7915 411 6846 10046 10048
+ 1 481
= 482 10050
= 416 1
+ 51 557
+ 10053 1
+ 51 595
+ 10055 5
= 10056 1
+ 557 1
+ 51 10058
+ 595 5
+ 51 10060
= 10061 666
= 10060 1
+ 1 556
+ 296 10064
spec 3056 556 3057
+ 556 1
+ 296 10067
+ 594 5
+ 293 10069
= 10070 786
= 10069 1
+ 1 304
+ 293 10073
spec 2983 304 3228
+ 304 1
+ 293 10076
+ 359 5
+ 355 10078
= 10079 1453
= 10078 1
+ 1 303
+ 300 10082
spec 3401 303 3402
+ 303 1
+ 300 10085
+ 358 5
+ 357 10087
= 10088 1767
spec 3475 1 3476
refl 10086
law 10091
subst 10089 10085 10082 10090 10092
spec 3570 1 3576
subst 10081 10086 10083 10093 10094
subst 10081 10083 10073 10084 10095
refl 10077
law 10097
subst 10080 10076 10073 10096 10098
spec 3585 1 3591
subst 10072 10077 10074 10099 10100
subst 10072 10074 10064 10075 10101
refl 10068
law 10103
subst 10071 10067 10064 10102 10104
spec 3600 1 3606
subst 10063 10068 10065 10105 10106
subst 10063 10065 6829 10066 10107
refl 10059
law 10109
subst 10062 10058 6829 10108 10110
+ 10055 1
+ 51 3598
= 10112 10113
spec 5053 557 5054
spec 10114 1 10115
subst 10057 10059 6830 10111 10116
= 416 13
= 361 1
+ 557 51
+ 595 51
= 10121 1
+ 51 556
+ 296 10123
spec 3065 556 3066
+ 556 51
+ 296 10126
+ 594 51
+ 293 10128
= 10129 786
= 10128 1
+ 51 304
+ 293 10132
spec 3236 304 3237
+ 304 51
+ 293 10135
+ 359 51
+ 355 10137
= 10138 1453
= 10137 1
+ 51 303
+ 300 10141
spec 3410 303 3411
+ 303 51
+ 300 10144
+ 358 51
+ 357 10146
= 10147 1767
spec 3475 51 3476
refl 10145
law 10150
subst 10148 10144 10141 10149 10151
spec 3570 51 3576
subst 10140 10145 10142 10152 10153
subst 10140 10142 10132 10143 10154
refl 10136
law 10156
subst 10139 10135 10132 10155 10157
spec 3585 51 3591
subst 10131 10136 10133 10158 10159
subst 10131 10133 10123 10134 10160
refl 10127
law 10162
subst 10130 10126 10123 10161 10163
spec 3600 51 3606
subst 10122 10127 10124 10164 10165
subst 10122 10124 10053 10125 10166
s 557
= 1 10121
+ 557 0
s 10170
+ 595 0
s 10172
= 10173 181
add0 557
law 10175
refl 10171
law 10177
subst 10174 10170 557 10176 10178
addS 557 0
law 10180
subst 10122 10171 10168 10179 10181
refl 10120
law 10183
subst 10169 10120 10168 10182 10184
= 361 181
= 360 1
+ 5598 304
spec 5987 304 5988
+ 1 359
= 360 10190
refl 305
law 10192
subst 10191 297 5598 6499 10193
subst 10187 10188 557 10189 10194
refl 306
law 10196
subst 10186 305 557 10195 10197
subst 10119 10168 10120 10185 10198
subst 10119 10120 10053 10167 10199
refl 307
law 10201
subst 10118 306 10053 10200 10202
subst 10052 10054 6830 10117 10203
refl 413
law 10205
subst 10051 307 6830 10204 10206
subst 483 7913 6847 10049 10207
subst 483 6847 549 7912 10208
subst 483 549 484 6828 10209
subst 483 484 414 504 10210
mp 415 440 10211
intro 10212
+ 52 495
+ 493 10214
+ 473 3752
+ 461 10216
= 10215 10217
= 1 478
subst 10219 346 349 329 5580
+ 3945 491
+ 489 10221
+ 473 495
+ 10222 10223
+ 454 3976
+ 450 10225
+ 10226 10223
= 10224 10227
= 1 458
subst 10229 388 393 329 6413
+ 4093 488
+ 454 491
+ 10231 10232
+ 10233 10223
+ 444 4385
+ 10235 10232
+ 10236 10223
= 10234 10237
= 1 448
subst 10239 377 382 329 6785
+ 401 383
+ 404 394
+ 10241 10242
+ 408 398
+ 10243 10244
refl 10245
law 10246
subst 10238 382 377 10240 10247
subst 10228 393 388 10230 10248
subst 10218 349 346 10220 10249
mp 412 10213 10250
mp 315 373 10251
intro 10252
mp 372 329 10253
intro 10254
gen 10255
mp 352 329 10256
intro 10257
dne 10258
intro 10259
s 291
+ 10261 1
= 10262 294
imp 10263 89
all 10264
imp 10265 89
s 298
+ 10267 1
= 10268 291
imp 10269 89
all 10270
imp 10271 89
s 470
+ 10273 1
= 10274 5
imp 10275 89
all 10276
imp 10277 89
* 5 298
+ 474 10279
s 10280
+ 10281 1
+ 6279 471
= 10282 10283
imp 10284 89
all 10285
imp 10286 89
imp 10278 10287
imp 10272 10288
* 18 301
* 113 302
+ 10290 10291
s 301
+ 10293 1
= 10294 298
imp 10295 89
all 10296
imp 10297 89
* 5 301
+ 6284 10299
s 10300
+ 10301 1
* 17 301
+ 10279 10303
= 10302 10304
imp 10305 89
all 10306
imp 10307 89
imp 174 10308
imp 10298 10309
all 10310
* 113 301
* 18 302
+ 10312 10313
= 246 301
imp 10315 89
all 10316
imp 10317 89
+ 10303 232
s 10319
+ 10320 1
+ 10299 255
= 10321 10322
imp 10323 89
all 10324
imp 10325 89
imp 174 10326
imp 10318 10327
all 10328
all 10329
spec 283 127 329
spec 10330 294 10331
spec 10311 10314 10332
spec 10289 10292 10333
= 7 291
imp 10335 89
all 10336
imp 10337 89
+ 294 0
= 1 291
+ 291 0
= 1 10341
add0 294
law 10343
refl 10339
law 10345
subst 10342 10339 294 10344 10346
refl 294
law 10348
subst 10340 294 10339 10347 10349
+ 298 0
s 10351
+ 10352 1
= 10353 5
imp 10354 89
all 10355
imp 10356 89
+ 127 0
= 1 294
= 1 10339
add0 127
law 10361
refl 10358
law 10363
subst 10360 10358 127 10362 10364
refl 127
law 10366
subst 10359 127 10358 10365 10367
subst 10357 10358 127 10368 329
subst 10338 10339 294 10350 10369
mp 10266 10334 10370
mp 341 10371 329
mp 353 10260 10372
intro 10373
s 299
+ 10375 1
= 10376 302
imp 10377 89
all 10378
imp 10379 89
s 295
+ 10381 1
= 10382 299
imp 10383 89
all 10384
imp 10385 89
s 464
+ 10387 1
= 10388 5
imp 10389 89
all 10390
imp 10391 89
* 5 295
+ 468 10393
s 10394
+ 10395 1
+ 4220 465
= 10396 10397
imp 10398 89
all 10399
imp 10400 89
imp 10392 10401
imp 10386 10402
s 292
+ 10404 1
= 10405 295
imp 10406 89
all 10407
imp 10408 89
* 5 292
+ 4228 10410
s 10411
+ 10412 1
* 17 292
+ 10393 10414
= 10413 10415
imp 10416 89
all 10417
imp 10418 89
imp 174 10419
imp 10409 10420
all 10421
= 246 292
imp 10423 89
all 10424
imp 10425 89
+ 10414 232
s 10427
+ 10428 1
+ 10410 255
= 10429 10430
imp 10431 89
all 10432
imp 10433 89
imp 174 10434
imp 10426 10435
all 10436
all 10437
spec 283 301 329
spec 10438 302 10439
spec 10422 113 10440
spec 10403 18 10441
= 7 299
imp 10443 89
all 10444
imp 10445 89
+ 302 0
= 1 299
+ 299 0
= 1 10449
add0 302
law 10451
refl 10447
law 10453
subst 10450 10447 302 10452 10454
refl 302
law 10456
subst 10448 302 10447 10455 10457
+ 295 0
s 10459
+ 10460 1
= 10461 5
imp 10462 89
all 10463
imp 10464 89
+ 301 0
= 1 302
= 1 10447
add0 301
law 10469
refl 10466
law 10471
subst 10468 10466 301 10470 10472
refl 301
law 10474
subst 10467 301 10466 10473 10475
subst 10465 10466 301 10476 329
subst 10446 10447 302 10458 10477
mp 10380 10442 10478
mp 326 10479 329
mp 341 10374 10480
intro 10481
mp 328 329 10482
intro 329
imp 10401 10392
imp 10386 10485
imp 10419 174
imp 10409 10487
all 10488
imp 10434 174
imp 10426 10490
all 10491
all 10492
spec 289 301 329
spec 10493 302 10494
spec 10489 113 10495
spec 10486 18 10496
mp 10380 10497 10478
mp 341 10498 329
mp 326 10484 10499
intro 10500
imp 10287 10278
imp 10272 10502
imp 10308 174
imp 10298 10504
all 10505
imp 10326 174
imp 10318 10507
all 10508
all 10509
spec 289 127 329
spec 10510 294 10511
spec 10506 10314 10512
spec 10503 10292 10513
mp 10266 10514 10370
mp 353 10515 329
mp 341 10501 10516
intro 10517
+ 477 1
= 10519 472
imp 10520 89
all 10521
imp 10522 89
spec 10521 1 329
+ 402 401
+ 405 404
+ 10525 10526
* 307 51
* 314 0
+ 10528 10529
+ 10527 10530
+ 383 378
+ 394 389
+ 10532 10533
* 314 51
* 307 0
+ 10535 10536
+ 10534 10537
= 10531 10538
+ 346 10538
+ 349 10538
= 10540 10541
+ 478 1
+ 472 1
= 10543 10544
= 478 472
imp 10545 10546
+ 291 112
* 10548 295
+ 294 127
* 10550 292
+ 10549 10551
* 10552 298
* 10550 295
* 10548 292
+ 10554 10555
* 10556 301
+ 10553 10557
s 10558
+ 10559 17
+ 10560 1
= 10561 8
= 10560 5
imp 10562 10563
all 10564
spec 40 346 329
spec 10565 349 10566
spec 10547 10538 10567
mp 10542 10568 329
intro 10569
+ 488 487
+ 491 490
+ 10571 10572
* 368 51
* 416 0
+ 10574 10575
+ 10573 10576
+ 478 10577
= 10578 1
+ 349 10531
+ 472 10577
= 10544 10581
+ 449 444
+ 459 454
+ 10583 10584
* 416 51
* 368 0
+ 10586 10587
+ 10585 10588
= 1 10589
refl 10531
law 10591
subst 10590 10531 10538 329 10592
refl 10541
law 10594
subst 10582 10538 10531 10593 10595
+ 472 10589
= 1 10597
= 10597 1
+ 521 532
+ 519 10600
+ 518 10601
+ 515 10602
+ 514 10603
+ 512 10604
+ 506 10605
+ 1 10606
+ 51 10607
+ 3748 10608
+ 293 6897
+ 593 10610
+ 590 10611
+ 588 10612
+ 587 10613
+ 585 10614
+ 584 10615
+ 583 10616
+ 516 10617
+ 5 10618
+ 51 10619
+ 7936 10620
= 10621 1
+ 506 545
+ 1 10623
+ 51 10624
+ 508 10625
+ 592 10611
+ 591 10627
+ 590 10628
+ 589 10629
+ 588 10630
+ 587 10631
+ 524 10632
+ 586 10633
+ 585 10634
+ 584 10635
+ 520 10636
+ 583 10637
+ 581 10638
+ 516 10639
+ 5 10640
+ 51 10641
+ 580 10642
= 10643 1
+ 508 10624
+ 51 10645
+ 580 10641
+ 51 10647
= 10648 666
= 10647 1
+ 508 10623
+ 1 10651
+ 580 10640
+ 5 10653
= 10654 8
spec 2074 545 2082
refl 10652
law 10657
subst 10655 10651 547 10656 10658
spec 2089 10623 2090
subst 10650 10652 548 10659 10660
refl 10646
law 10662
subst 10649 10645 548 10661 10663
spec 2098 10624 2099
subst 10644 10646 549 10664 10665
+ 3747 10608
+ 508 10667
+ 7935 10620
+ 580 10669
= 10670 686
= 10669 1
+ 506 544
+ 1 10673
+ 51 10674
+ 510 10675
+ 516 10638
+ 5 10677
+ 51 10678
+ 581 10679
= 10680 1
+ 510 10674
+ 51 10682
+ 581 10678
+ 51 10684
= 10685 666
= 10684 1
+ 510 10673
+ 1 10688
+ 581 10677
+ 5 10690
= 10691 8
spec 2130 544 2138
refl 10689
law 10694
subst 10692 10688 10623 10693 10695
spec 2145 10673 2146
subst 10687 10689 10624 10696 10697
refl 10683
law 10699
subst 10686 10682 10624 10698 10700
spec 2154 10674 2155
subst 10681 10683 10625 10701 10702
+ 3746 10608
+ 510 10704
+ 7934 10620
+ 581 10706
= 10707 693
= 10706 1
+ 512 542
+ 506 10710
+ 1 10711
+ 51 10712
+ 513 10713
+ 583 10636
+ 516 10715
+ 5 10716
+ 51 10717
+ 520 10718
= 10719 1
+ 513 10712
+ 51 10721
+ 520 10717
+ 51 10723
= 10724 666
= 10723 1
+ 513 10711
+ 1 10727
+ 520 10716
+ 5 10729
= 10730 8
= 10729 1
+ 513 10710
+ 506 10733
+ 520 10715
+ 516 10735
= 10736 679
spec 2194 542 2200
refl 10734
law 10739
subst 10737 10733 544 10738 10740
spec 2207 10710 2208
subst 10732 10734 10673 10741 10742
refl 10728
law 10744
subst 10731 10727 10673 10743 10745
spec 2216 10711 2217
subst 10726 10728 10674 10746 10747
refl 10722
law 10749
subst 10725 10721 10674 10748 10750
spec 2225 10712 2226
subst 10720 10722 10675 10751 10752
+ 3745 10608
+ 513 10754
+ 7933 10620
+ 520 10756
= 10757 707
= 10756 1
+ 515 539
+ 514 10760
+ 512 10761
+ 506 10762
+ 1 10763
+ 51 10764
+ 516 10765
+ 585 10633
+ 584 10767
+ 583 10768
+ 516 10769
+ 5 10770
+ 51 10771
+ 586 10772
= 10773 1
+ 516 10764
+ 51 10775
+ 586 10771
+ 51 10777
= 10778 666
= 10777 1
+ 516 10763
+ 1 10781
+ 586 10770
+ 5 10783
= 10784 8
= 10783 1
+ 516 10762
+ 506 10787
+ 586 10769
+ 516 10789
= 10790 679
= 10789 1
+ 516 10761
+ 512 10793
+ 586 10768
+ 583 10795
= 10796 700
= 10795 1
+ 516 10760
+ 514 10799
+ 586 10767
+ 584 10801
= 10802 714
spec 2281 539 2290
refl 10800
law 10805
subst 10803 10799 541 10804 10806
spec 2297 10760 2298
subst 10798 10800 542 10807 10808
refl 10794
law 10810
subst 10797 10793 542 10809 10811
spec 2306 10761 2307
subst 10792 10794 10710 10812 10813
refl 10788
law 10815
subst 10791 10787 10710 10814 10816
spec 2315 10762 2316
subst 10786 10788 10711 10817 10818
refl 10782
law 10820
subst 10785 10781 10711 10819 10821
spec 2324 10763 2325
subst 10780 10782 10712 10822 10823
refl 10776
law 10825
subst 10779 10775 10712 10824 10826
spec 2333 10764 2334
subst 10774 10776 10713 10827 10828
+ 3744 10608
+ 516 10830
+ 7932 10620
+ 586 10832
= 10833 728
= 10832 1
+ 515 538
+ 514 10836
+ 512 10837
+ 506 10838
+ 1 10839
+ 51 10840
+ 517 10841
+ 585 10632
+ 584 10843
+ 583 10844
+ 516 10845
+ 5 10846
+ 51 10847
+ 524 10848
= 10849 1
+ 517 10840
+ 51 10851
+ 524 10847
+ 51 10853
= 10854 666
= 10853 1
+ 517 10839
+ 1 10857
+ 524 10846
+ 5 10859
= 10860 8
= 10859 1
+ 517 10838
+ 506 10863
+ 524 10845
+ 516 10865
= 10866 679
= 10865 1
+ 517 10837
+ 512 10869
+ 524 10844
+ 583 10871
= 10872 700
= 10871 1
+ 517 10836
+ 514 10875
+ 524 10843
+ 584 10877
= 10878 714
spec 2389 538 2395
refl 10876
law 10881
subst 10879 10875 10760 10880 10882
spec 2402 10836 2403
subst 10874 10876 10761 10883 10884
refl 10870
law 10886
subst 10873 10869 10761 10885 10887
spec 2411 10837 2412
subst 10868 10870 10762 10888 10889
refl 10864
law 10891
subst 10867 10863 10762 10890 10892
spec 2420 10838 2421
subst 10862 10864 10763 10893 10894
refl 10858
law 10896
subst 10861 10857 10763 10895 10897
spec 2429 10839 2430
subst 10856 10858 10764 10898 10899
refl 10852
law 10901
subst 10855 10851 10764 10900 10902
spec 2438 10840 2439
subst 10850 10852 10765 10903 10904
+ 3743 10608
+ 517 10906
+ 3793 10620
+ 524 10908
= 10909 735
= 10908 1
+ 519 535
+ 518 10912
+ 515 10913
+ 514 10914
+ 512 10915
+ 506 10916
+ 1 10917
+ 51 10918
+ 520 10919
+ 588 10629
+ 587 10921
+ 585 10922
+ 584 10923
+ 583 10924
+ 516 10925
+ 5 10926
+ 51 10927
+ 589 10928
= 10929 1
+ 520 10918
+ 51 10931
+ 589 10927
+ 51 10933
= 10934 666
= 10933 1
+ 520 10917
+ 1 10937
+ 589 10926
+ 5 10939
= 10940 8
= 10939 1
+ 520 10916
+ 506 10943
+ 589 10925
+ 516 10945
= 10946 679
= 10945 1
+ 520 10915
+ 512 10949
+ 589 10924
+ 583 10951
= 10952 700
= 10951 1
+ 520 10914
+ 514 10955
+ 589 10923
+ 584 10957
= 10958 714
= 10957 1
+ 520 10913
+ 515 10961
+ 589 10922
+ 585 10963
= 10964 721
= 10963 1
+ 520 10912
+ 518 10967
+ 589 10921
+ 587 10969
= 10970 742
spec 2510 535 2518
refl 10968
law 10973
subst 10971 10967 537 10972 10974
spec 2525 10912 2526
subst 10966 10968 538 10975 10976
refl 10962
law 10978
subst 10965 10961 538 10977 10979
spec 2534 10913 2535
subst 10960 10962 10836 10980 10981
refl 10956
law 10983
subst 10959 10955 10836 10982 10984
spec 2543 10914 2544
subst 10954 10956 10837 10985 10986
refl 10950
law 10988
subst 10953 10949 10837 10987 10989
spec 2552 10915 2553
subst 10948 10950 10838 10990 10991
refl 10944
law 10993
subst 10947 10943 10838 10992 10994
spec 2561 10916 2562
subst 10942 10944 10839 10995 10996
refl 10938
law 10998
subst 10941 10937 10839 10997 10999
spec 2197 10917 2568
subst 10936 10938 10840 11000 11001
refl 10932
law 11003
subst 10935 10931 10840 11002 11004
spec 2576 10918 2577
subst 10930 10932 10841 11005 11006
+ 3742 10608
+ 520 11008
+ 3792 10620
+ 589 11010
= 11011 756
= 11010 1
+ 521 533
+ 519 11014
+ 518 11015
+ 515 11016
+ 514 11017
+ 512 11018
+ 506 11019
+ 1 11020
+ 51 11021
+ 522 11022
+ 590 10627
+ 588 11024
+ 587 11025
+ 585 11026
+ 584 11027
+ 583 11028
+ 516 11029
+ 5 11030
+ 51 11031
+ 591 11032
= 11033 1
+ 522 11021
+ 51 11035
+ 591 11031
+ 51 11037
= 11038 666
= 11037 1
+ 522 11020
+ 1 11041
+ 591 11030
+ 5 11043
= 11044 8
= 11043 1
+ 522 11019
+ 506 11047
+ 591 11029
+ 516 11049
= 11050 679
= 11049 1
+ 522 11018
+ 512 11053
+ 591 11028
+ 583 11055
= 11056 700
= 11055 1
+ 522 11017
+ 514 11059
+ 591 11027
+ 584 11061
= 11062 714
= 11061 1
+ 522 11016
+ 515 11065
+ 591 11026
+ 585 11067
= 11068 721
= 11067 1
+ 522 11015
+ 518 11071
+ 591 11025
+ 587 11073
= 11074 742
= 11073 1
+ 522 11014
+ 519 11077
+ 591 11024
+ 588 11079
= 11080 749
spec 2656 533 2664
refl 11078
law 11083
subst 11081 11077 535 11082 11084
spec 2671 11014 2672
subst 11076 11078 10912 11085 11086
refl 11072
law 11088
subst 11075 11071 10912 11087 11089
spec 2680 11015 2681
subst 11070 11072 10913 11090 11091
refl 11066
law 11093
subst 11069 11065 10913 11092 11094
spec 2689 11016 2690
subst 11064 11066 10914 11095 11096
refl 11060
law 11098
subst 11063 11059 10914 11097 11099
spec 2698 11017 2699
subst 11058 11060 10915 11100 11101
refl 11054
law 11103
subst 11057 11053 10915 11102 11104
spec 2707 11018 2708
subst 11052 11054 10916 11105 11106
refl 11048
law 11108
subst 11051 11047 10916 11107 11109
spec 2716 11019 2717
subst 11046 11048 10917 11110 11111
refl 11042
law 11113
subst 11045 11041 10917 11112 11114
spec 2725 11020 2726
subst 11040 11042 10918 11115 11116
refl 11036
law 11118
subst 11039 11035 10918 11117 11119
spec 2734 11021 2735
subst 11034 11036 10919 11120 11121
+ 523 10608
+ 522 11123
+ 592 10620
+ 591 11125
= 11126 770
= 11125 1
+ 523 10607
+ 51 11129
+ 592 10619
+ 51 11131
= 11132 666
= 11131 1
+ 523 10606
+ 1 11135
+ 592 10618
+ 5 11137
= 11138 8
= 11137 1
+ 523 10605
+ 506 11141
+ 592 10617
+ 516 11143
= 11144 679
= 11143 1
+ 523 10604
+ 512 11147
+ 592 10616
+ 583 11149
= 11150 700
= 11149 1
+ 523 10603
+ 514 11153
+ 592 10615
+ 584 11155
= 11156 714
= 11155 1
+ 523 10602
+ 515 11159
+ 592 10614
+ 585 11161
= 11162 721
= 11161 1
+ 523 10601
+ 518 11165
+ 592 10613
+ 587 11167
= 11168 742
= 11167 1
+ 523 10600
+ 519 11171
+ 592 10612
+ 588 11173
= 11174 749
spec 2814 532 2822
refl 11172
law 11177
subst 11175 11171 11014 11176 11178
spec 2829 10600 2830
subst 11170 11172 11015 11179 11180
refl 11166
law 11182
subst 11169 11165 11015 11181 11183
spec 2838 10601 2839
subst 11164 11166 11016 11184 11185
refl 11160
law 11187
subst 11163 11159 11016 11186 11188
spec 2847 10602 2848
subst 11158 11160 11017 11189 11190
refl 11154
law 11192
subst 11157 11153 11017 11191 11193
spec 2856 10603 2857
subst 11152 11154 11018 11194 11195
refl 11148
law 11197
subst 11151 11147 11018 11196 11198
spec 2865 10604 2866
subst 11146 11148 11019 11199 11200
refl 11142
law 11202
subst 11145 11141 11019 11201 11203
spec 2874 10605 2875
subst 11140 11142 11020 11204 11205
refl 11136
law 11207
subst 11139 11135 11020 11206 11208
spec 2883 10606 2884
subst 11134 11136 11021 11209 11210
refl 11130
law 11212
subst 11133 11129 11021 11211 11213
spec 2892 10607 2893
subst 11128 11130 11022 11214 11215
refl 11124
law 11217
subst 11127 11123 11022 11216 11218
+ 3792 1
= 11220 6468
spec 3634 523 3635
spec 11221 10608 11222
subst 11013 11124 11023 11219 11223
subst 11013 11023 10919 11122 11224
refl 11009
law 11226
subst 11012 11008 10919 11225 11227
+ 3793 1
+ 589 11220
= 11229 11230
spec 3649 3742 3650
spec 11231 10608 11232
subst 10911 11009 10920 11228 11233
subst 10911 10920 10841 11007 11234
refl 10907
law 11236
subst 10910 10906 10841 11235 11237
+ 7932 1
+ 524 11229
= 11239 11240
spec 3664 3743 3665
spec 11241 10608 11242
subst 10835 10907 10842 11238 11243
subst 10835 10842 10765 10905 11244
refl 10831
law 11246
subst 10834 10830 10765 11245 11247
+ 7933 1
+ 586 11239
= 11249 11250
spec 3679 3744 3680
spec 11251 10608 11252
subst 10759 10831 10766 11248 11253
subst 10759 10766 10713 10829 11254
refl 10755
law 11256
subst 10758 10754 10713 11255 11257
+ 7934 1
+ 520 11249
= 11259 11260
spec 3694 3745 3695
spec 11261 10608 11262
subst 10709 10755 10714 11258 11263
subst 10709 10714 10675 10753 11264
refl 10705
law 11266
subst 10708 10704 10675 11265 11267
+ 7935 1
+ 581 11259
= 11269 11270
spec 3709 3746 3710
spec 11271 10608 11272
subst 10672 10705 10676 11268 11273
subst 10672 10676 10625 10703 11274
refl 10668
law 11276
subst 10671 10667 10625 11275 11277
+ 580 11269
= 8976 11279
spec 3724 3747 3725
spec 11280 10608 11281
subst 10622 10668 10626 11278 11282
subst 10622 10626 549 10666 11283
+ 3748 10531
+ 7936 10589
= 11286 8976
= 10589 1
+ 7923 6830
+ 7931 6849
= 11290 1
+ 1 10605
+ 51 11292
+ 506 11293
+ 5 10617
+ 51 11295
+ 516 11296
= 11297 1
+ 506 11292
+ 51 11299
+ 516 11295
+ 51 11301
= 11302 666
spec 4820 10605 4823
refl 11300
law 11305
subst 11303 11299 10607 11304 11306
spec 5067 11292 5068
subst 11298 11300 10608 11307 11308
+ 7922 6830
+ 506 11310
+ 7930 6849
+ 516 11312
= 11313 679
= 11312 1
+ 1 10604
+ 51 11316
+ 512 11317
+ 5 10616
+ 51 11319
+ 583 11320
= 11321 1
+ 512 11316
+ 51 11323
+ 583 11319
+ 51 11325
= 11326 666
spec 4835 10604 4842
refl 11324
law 11329
subst 11327 11323 11292 11328 11330
spec 5080 11316 5081
subst 11322 11324 11293 11331 11332
+ 7921 6830
+ 512 11334
+ 7929 6849
+ 583 11336
= 11337 700
= 11336 1
+ 1 10603
+ 51 11340
+ 514 11341
+ 5 10615
+ 51 11343
+ 584 11344
= 11345 1
+ 514 11340
+ 51 11347
+ 584 11343
+ 51 11349
= 11350 666
spec 4854 10603 4861
refl 11348
law 11353
subst 11351 11347 11316 11352 11354
spec 5093 11340 5094
subst 11346 11348 11317 11355 11356
+ 7920 6830
+ 514 11358
+ 7928 6849
+ 584 11360
= 11361 714
= 11360 1
+ 1 10602
+ 51 11364
+ 515 11365
+ 5 10614
+ 51 11367
+ 585 11368
= 11369 1
+ 515 11364
+ 51 11371
+ 585 11367
+ 51 11373
= 11374 666
spec 4873 10602 4880
refl 11372
law 11377
subst 11375 11371 11340 11376 11378
spec 5106 11364 5107
subst 11370 11372 11341 11379 11380
+ 7919 6830
+ 515 11382
+ 7927 6849
+ 585 11384
= 11385 721
= 11384 1
+ 1 10601
+ 51 11388
+ 518 11389
+ 5 10613
+ 51 11391
+ 587 11392
= 11393 1
+ 518 11388
+ 51 11395
+ 587 11391
+ 51 11397
= 11398 666
spec 4892 10601 4899
refl 11396
law 11401
subst 11399 11395 11364 11400 11402
spec 5119 11388 5120
subst 11394 11396 11365 11403 11404
+ 7918 6830
+ 518 11406
+ 7926 6849
+ 587 11408
= 11409 742
= 11408 1
+ 1 10600
+ 51 11412
+ 519 11413
+ 5 10612
+ 51 11415
+ 588 11416
= 11417 1
+ 519 11412
+ 51 11419
+ 588 11415
+ 51 11421
= 11422 666
spec 4911 10600 4918
refl 11420
law 11425
subst 11423 11419 11388 11424 11426
spec 5132 11412 5133
subst 11418 11420 11389 11427 11428
+ 7917 6830
+ 519 11430
+ 7925 6849
+ 588 11432
= 11433 749
= 11432 1
+ 1 532
+ 51 11436
+ 521 11437
+ 5 10611
+ 51 11439
+ 590 11440
= 11441 1
+ 521 11436
+ 51 11443
+ 590 11439
+ 51 11445
= 11446 666
spec 4930 532 4937
refl 11444
law 11449
subst 11447 11443 11412 11448 11450
spec 5145 11436 5146
subst 11442 11444 11413 11451 11452
+ 6831 6830
+ 521 11454
+ 6850 6849
+ 590 11456
= 11457 763
= 11456 1
+ 1 531
+ 51 11460
+ 524 11461
+ 5 10610
+ 51 11463
+ 593 11464
= 11465 1
+ 524 11460
+ 51 11467
+ 593 11463
+ 51 11469
= 11470 666
spec 8409 1 8410
spec 2392 531 11472
refl 11468
law 11474
subst 11471 11467 11436 11473 11475
+ 593 666
+ 51 784
= 11477 11478
spec 8409 51 8410
spec 11479 11460 11480
subst 11466 11468 11437 11476 11481
+ 555 6830
+ 524 11483
+ 579 6849
+ 593 11485
= 11486 784
= 11485 1
+ 1 616
+ 51 11489
+ 308 11490
+ 5 641
+ 51 11492
+ 363 11493
= 11494 1
+ 308 11489
+ 51 11496
+ 363 11492
+ 51 11498
= 11499 666
= 11498 1
+ 1 780
+ 5 782
= 11503 8
refl 11502
law 11505
subst 11504 780 531 799 11506
spec 949 616 950
subst 11501 11502 11460 11507 11508
refl 11497
law 11510
subst 11500 11496 11460 11509 11511
spec 958 11489 959
subst 11495 11497 11461 11512 11513
+ 554 6830
+ 308 11515
+ 578 6849
+ 363 11517
= 11518 788
= 11517 1
+ 1 968
+ 51 11521
+ 309 11522
+ 5 988
+ 51 11524
+ 364 11525
= 11526 1
+ 309 11521
+ 51 11528
+ 364 11524
+ 51 11530
= 11531 666
= 11530 1
+ 1 1111
+ 5 1113
= 11535 8
refl 11534
law 11537
subst 11536 1111 616 1128 11538
spec 1278 968 1279
subst 11533 11534 11489 11539 11540
refl 11529
law 11542
subst 11532 11528 11489 11541 11543
spec 1287 11521 1288
subst 11527 11529 11490 11544 11545
+ 553 6830
+ 309 11547
+ 577 6849
+ 364 11549
= 11550 1117
= 11549 1
+ 1 1298
+ 51 11553
+ 312 11554
+ 5 1319
+ 51 11556
+ 311 11557
= 11558 1
+ 312 11553
+ 51 11560
+ 311 11556
+ 51 11562
= 11563 666
= 11562 1
+ 1 1442
+ 5 1444
= 11567 8
refl 11566
law 11569
subst 11568 1442 968 1474 11570
spec 1624 1298 1625
subst 11565 11566 11521 11571 11572
refl 11561
law 11574
subst 11564 11560 11521 11573 11575
spec 1633 11553 1634
subst 11559 11561 11522 11576 11577
+ 311 6830
+ 312 11579
+ 366 6849
+ 311 11581
= 11582 1455
= 11581 1
+ 311 6829
+ 51 11585
+ 366 6848
+ 51 11587
= 11588 666
= 11587 1
+ 1 1745
+ 5 1747
= 11592 8
refl 11591
law 11594
subst 11593 1745 1298 1806 11595
spec 1461 557 1954
subst 11590 11591 11553 11596 11597
refl 11586
law 11599
subst 11589 11585 11553 11598 11600
spec 1962 6829 1963
subst 11584 11586 11554 11601 11602
refl 11580
law 11604
subst 11583 11579 11554 11603 11605
spec 1971 6830 1977
subst 11552 11580 11555 11606 11607
subst 11552 11555 11522 11578 11608
refl 11548
law 11610
subst 11551 11547 11522 11609 11611
spec 1986 6830 1992
subst 11520 11548 11523 11612 11613
subst 11520 11523 11490 11546 11614
refl 11516
law 11616
subst 11519 11515 11490 11615 11617
spec 2001 6830 2007
subst 11488 11516 11491 11618 11619
subst 11488 11491 11461 11514 11620
refl 11484
law 11622
subst 11487 11483 11461 11621 11623
spec 8888 6830 8894
subst 11459 11484 11462 11624 11625
subst 11459 11462 11437 11482 11626
refl 11455
law 11628
subst 11458 11454 11437 11627 11629
spec 8903 6830 8904
subst 11435 11455 11438 11630 11631
subst 11435 11438 11413 11453 11632
refl 11431
law 11634
subst 11434 11430 11413 11633 11635
spec 8913 6830 8914
subst 11411 11431 11414 11636 11637
subst 11411 11414 11389 11429 11638
refl 11407
law 11640
subst 11410 11406 11389 11639 11641
spec 8923 6830 8924
subst 11387 11407 11390 11642 11643
subst 11387 11390 11365 11405 11644
refl 11383
law 11646
subst 11386 11382 11365 11645 11647
spec 8933 6830 8934
subst 11363 11383 11366 11648 11649
subst 11363 11366 11341 11381 11650
refl 11359
law 11652
subst 11362 11358 11341 11651 11653
spec 8943 6830 8944
subst 11339 11359 11342 11654 11655
subst 11339 11342 11317 11357 11656
refl 11335
law 11658
subst 11338 11334 11317 11657 11659
spec 8953 6830 8954
subst 11315 11335 11318 11660 11661
subst 11315 11318 11293 11333 11662
refl 11311
law 11664
subst 11314 11310 11293 11663 11665
spec 8963 6830 8964
subst 11291 11311 11294 11666 11667
subst 11291 11294 10608 11309 11668
+ 7923 10530
+ 7931 10588
= 11671 8961
= 10588 1
+ 6830 0
add0 6830
law 11675
+ 6830 10529
+ 6849 10587
= 11678 7907
= 10587 1
* 555 0
mul0 555
law 11682
= 10587 3752
refl 10529
law 11685
subst 11684 314 555 6822 11686
subst 11680 11681 0 11683 11687
refl 11677
law 11689
subst 11679 10529 0 11688 11690
+ 1 10587
= 10588 11692
= 10586 1
* 6830 51
* 6849 51
= 11696 1
* 6829 51
+ 4492 11698
* 6848 51
+ 4492 11700
= 11701 1
+ 51 11698
+ 51 11700
= 11704 666
= 11700 1
* 557 51
+ 52 11707
* 595 51
+ 4504 11709
= 11710 1
+ 1 11707
+ 5 11709
= 11713 8
= 11709 1
* 296 51
* 556 51
+ 11716 11717
* 293 51
* 594 51
+ 11719 11720
= 11721 1
+ 296 11717
+ 293 11720
= 11724 786
= 11720 1
* 304 51
+ 11719 11727
* 355 51
* 359 51
+ 11729 11730
= 11731 1
+ 293 11727
+ 355 11730
= 11734 1453
= 11730 1
* 300 51
* 303 51
+ 11737 11738
* 357 51
* 358 51
+ 11740 11741
= 11742 1
+ 300 11738
+ 357 11741
= 11745 1767
spec 53 303 329
refl 11744
law 11748
subst 11746 11738 303 11747 11749
+ 1 11741
= 11742 11751
spec 53 300 329
refl 11739
law 11754
subst 11752 11737 300 11753 11755
subst 11743 11744 304 11750 11756
* 359 1
* 357 1
* 358 1
+ 11759 11760
= 11758 11761
* 3571 1
* 425 1
+ 11764 59
= 11763 11765
all 11766
spec 80 300 329
spec 11767 303 11768
spec 11762 51 11769
subst 11736 11739 304 11757 11770
refl 11733
law 11772
subst 11735 11727 304 11771 11773
+ 1 11730
= 11731 11775
spec 53 293 329
refl 11728
law 11778
subst 11776 11719 293 11777 11779
subst 11732 11733 556 11774 11780
* 594 1
* 355 1
+ 11783 11758
= 11782 11784
* 3586 1
* 423 1
+ 11787 59
= 11786 11788
all 11789
spec 80 293 329
spec 11790 304 11791
spec 11785 51 11792
subst 11726 11728 556 11781 11793
refl 11723
law 11795
subst 11725 11717 556 11794 11796
+ 1 11720
= 11721 11798
spec 53 296 329
refl 11718
law 11801
subst 11799 11716 296 11800 11802
subst 11722 11723 557 11797 11803
* 595 1
+ 6584 11782
= 11805 11806
* 3601 1
+ 11783 59
= 11808 11809
all 11810
spec 80 296 329
spec 11811 556 11812
spec 11807 51 11813
subst 11715 11718 557 11804 11814
refl 11712
law 11816
subst 11714 11707 557 11815 11817
+ 1 11709
= 11710 11819
refl 11708
law 11821
subst 11820 52 1 4769 11822
subst 11711 11712 6829 11818 11823
* 6848 1
+ 59 11805
= 11825 11826
spec 79 557 4777
spec 11827 51 11828
subst 11706 11708 6829 11824 11829
refl 11703
law 11831
subst 11705 11698 6829 11830 11832
+ 1 11700
= 11701 11834
refl 11699
law 11836
subst 11835 4492 51 4786 11837
subst 11702 11703 6830 11833 11838
* 6849 1
+ 55 11825
= 11840 11841
spec 4798 6829 4799
spec 11842 51 11843
subst 11697 11699 6830 11839 11844
= 10586 52
refl 10528
law 11847
subst 11846 307 6830 10204 11848
subst 11694 11695 6830 11845 11849
refl 10530
law 11851
subst 11693 10528 6830 11850 11852
subst 11673 11677 11674 11691 11853
subst 11673 11674 6830 11676 11854
refl 11670
law 11856
subst 11672 10530 6830 11855 11857
+ 1 10588
= 10589 11859
= 10585 1
+ 9248 10526
+ 9257 10584
= 11863 9634
= 10584 1
+ 9648 9646
+ 9653 9651
= 11867 1
+ 506 9250
+ 512 11869
+ 583 679
+ 516 700
= 11871 11872
spec 4840 506 4841
spec 11873 9250 11874
+ 9647 9646
+ 512 11876
+ 9652 9651
+ 583 11878
= 11879 700
= 11878 1
+ 506 9249
+ 514 11882
+ 584 679
+ 516 714
= 11884 11885
spec 4859 506 4860
spec 11886 9249 11887
+ 311 9646
+ 514 11889
+ 366 9651
+ 584 11891
= 11892 714
= 11891 1
+ 311 9645
+ 506 11895
+ 366 9650
+ 516 11897
= 11898 679
= 11897 1
+ 515 313
+ 585 367
= 11902 721
refl 11901
law 11904
subst 11903 313 553 6818 11905
spec 1893 312 1894
subst 11900 11901 9249 11906 11907
refl 11896
law 11909
subst 11899 11895 9249 11908 11910
spec 1947 9645 1948
subst 11894 11896 11882 11911 11912
refl 11890
law 11914
subst 11893 11889 11882 11913 11915
+ 9652 1
= 11917 1901
spec 5010 311 5011
spec 11918 9646 11919
subst 11881 11890 11883 11916 11920
subst 11881 11883 11869 11888 11921
refl 11877
law 11923
subst 11880 11876 11869 11922 11924
+ 9653 1
+ 583 11917
= 11926 11927
spec 5024 9647 5025
spec 11928 9646 11929
subst 11868 11877 11870 11925 11930
subst 11868 11870 9252 11875 11931
+ 9648 404
+ 9653 454
= 11934 11926
refl 11933
law 11936
subst 11935 404 9646 9816 11937
+ 1 454
= 10584 11939
refl 10526
law 11941
subst 11940 405 9648 9768 11942
subst 11865 11933 11866 11938 11943
subst 11865 11866 9252 11932 11944
refl 11862
law 11946
subst 11864 10526 9252 11945 11947
+ 1 10584
= 10585 11949
= 10583 1
+ 9831 9829
+ 9836 9834
= 11953 1
+ 9830 9829
+ 518 11955
+ 9835 9834
+ 587 11957
= 11958 742
= 11957 1
+ 519 9245
+ 521 11961
spec 5295 9245 5296
+ 308 9829
+ 521 11964
+ 363 9834
+ 590 11966
= 11967 763
= 11966 1
+ 308 9828
+ 519 11970
+ 363 9833
+ 588 11972
= 11973 749
spec 805 309 806
refl 11971
law 11976
subst 11974 11970 9245 11975 11977
spec 850 9828 851
subst 11969 11971 11961 11978 11979
refl 11965
law 11981
subst 11968 11964 11961 11980 11982
+ 9835 1
= 11984 831
spec 4954 308 4955
spec 11985 9829 11986
subst 11960 11965 11962 11983 11987
subst 11960 11962 9247 11963 11988
refl 11956
law 11990
subst 11959 11955 9247 11989 11991
+ 9836 1
+ 587 11984
= 11993 11994
spec 4982 9830 4983
spec 11995 9829 11996
subst 11954 11956 9248 11992 11997
+ 9831 401
+ 9836 444
= 12000 11993
refl 11999
law 12002
subst 12001 401 9829 10031 12003
+ 1 444
= 10583 12005
refl 10525
law 12007
subst 12006 402 9831 9978 12008
subst 11951 11999 11952 12004 12009
subst 11951 11952 9248 11998 12010
refl 10527
law 12012
subst 11950 10525 9248 12011 12013
subst 11861 11862 9253 11948 12014
subst 11861 9253 7923 9640 12015
subst 11860 10527 7923 12016 10592
subst 11288 11670 11289 11858 12017
subst 11288 11289 10608 11669 12018
refl 11285
law 12020
subst 11287 10531 10608 12019 12021
+ 1 10589
= 10597 12023
refl 10580
law 12025
subst 12024 349 3748 4478 12026
subst 10599 11285 10609 12022 12027
subst 10599 10609 549 11284 12028
subst 10598 10580 549 12029 12026
+ 523 531
+ 522 12031
+ 520 12032
+ 517 12033
+ 516 12034
+ 513 12035
+ 510 12036
+ 508 12037
+ 2031 12038
+ 592 10610
+ 591 12040
+ 589 12041
+ 524 12042
+ 586 12043
+ 520 12044
+ 581 12045
+ 580 12046
+ 2049 12047
= 12048 1
+ 2030 12038
+ 51 12050
+ 2048 12047
+ 51 12052
= 12053 666
= 12052 1
+ 2029 12038
+ 1 12056
+ 2047 12047
+ 5 12058
= 12059 8
= 12058 1
+ 2028 12038
+ 506 12062
+ 2046 12047
+ 516 12064
= 12065 679
= 12064 1
+ 510 543
+ 508 12068
+ 512 12069
+ 581 10637
+ 580 12071
+ 583 12072
= 12073 1
+ 512 12068
+ 508 12075
+ 583 12071
+ 580 12077
= 12078 686
spec 7959 543 7960
refl 12076
law 12081
subst 12079 12075 545 12080 12082
spec 7967 12068 7968
subst 12074 12076 546 12083 12084
+ 2027 12038
+ 512 12086
+ 2045 12047
+ 583 12088
= 12089 700
= 12088 1
+ 513 541
+ 510 12092
+ 508 12093
+ 514 12094
+ 520 10635
+ 581 12096
+ 580 12097
+ 584 12098
= 12099 1
+ 514 12093
+ 508 12101
+ 584 12097
+ 580 12103
= 12104 686
= 12103 1
+ 514 12092
+ 510 12107
+ 584 12096
+ 581 12109
= 12110 693
spec 7999 541 8000
refl 12108
law 12113
subst 12111 12107 543 12112 12114
spec 8007 12092 8008
subst 12106 12108 12068 12115 12116
refl 12102
law 12118
subst 12105 12101 12068 12117 12119
spec 8016 12093 8017
subst 12100 12102 12069 12120 12121
+ 2026 12038
+ 514 12123
+ 2044 12047
+ 584 12125
= 12126 714
= 12125 1
+ 513 540
+ 510 12129
+ 508 12130
+ 515 12131
+ 520 10634
+ 581 12133
+ 580 12134
+ 585 12135
= 12136 1
+ 515 12130
+ 508 12138
+ 585 12134
+ 580 12140
= 12141 686
= 12140 1
+ 515 12129
+ 510 12144
+ 585 12133
+ 581 12146
= 12147 693
spec 8048 540 8049
refl 12145
law 12150
subst 12148 12144 12092 12149 12151
spec 8056 12129 8057
subst 12143 12145 12093 12152 12153
refl 12139
law 12155
subst 12142 12138 12093 12154 12156
spec 8065 12130 8066
subst 12137 12139 12094 12157 12158
+ 2025 12038
+ 515 12160
+ 2043 12047
+ 585 12162
= 12163 721
= 12162 1
+ 517 537
+ 516 12166
+ 513 12167
+ 510 12168
+ 508 12169
+ 518 12170
+ 524 10631
+ 586 12172
+ 520 12173
+ 581 12174
+ 580 12175
+ 587 12176
= 12177 1
+ 518 12169
+ 508 12179
+ 587 12175
+ 580 12181
= 12182 686
= 12181 1
+ 518 12168
+ 510 12185
+ 587 12174
+ 581 12187
= 12188 693
= 12187 1
+ 518 12167
+ 513 12191
+ 587 12173
+ 520 12193
= 12194 707
= 12193 1
+ 518 12166
+ 516 12197
+ 587 12172
+ 586 12199
= 12200 728
spec 8113 537 8114
refl 12198
law 12203
subst 12201 12197 539 12202 12204
spec 8121 12166 8122
subst 12196 12198 540 12205 12206
refl 12192
law 12208
subst 12195 12191 540 12207 12209
spec 8130 12167 8131
subst 12190 12192 12129 12210 12211
refl 12186
law 12213
subst 12189 12185 12129 12212 12214
spec 8139 12168 8140
subst 12184 12186 12130 12215 12216
refl 12180
law 12218
subst 12183 12179 12130 12217 12219
spec 8148 12169 8149
subst 12178 12180 12131 12220 12221
+ 2024 12038
+ 518 12223
+ 2042 12047
+ 587 12225
= 12226 742
= 12225 1
+ 517 536
+ 516 12229
+ 513 12230
+ 510 12231
+ 508 12232
+ 519 12233
+ 524 10630
+ 586 12235
+ 520 12236
+ 581 12237
+ 580 12238
+ 588 12239
= 12240 1
+ 519 12232
+ 508 12242
+ 588 12238
+ 580 12244
= 12245 686
= 12244 1
+ 519 12231
+ 510 12248
+ 588 12237
+ 581 12250
= 12251 693
= 12250 1
+ 519 12230
+ 513 12254
+ 588 12236
+ 520 12256
= 12257 707
= 12256 1
+ 519 12229
+ 516 12260
+ 588 12235
+ 586 12262
= 12263 728
spec 8196 536 8197
refl 12261
law 12266
subst 12264 12260 12166 12265 12267
spec 8204 12229 8205
subst 12259 12261 12167 12268 12269
refl 12255
law 12271
subst 12258 12254 12167 12270 12272
spec 8213 12230 8214
subst 12253 12255 12168 12273 12274
refl 12249
law 12276
subst 12252 12248 12168 12275 12277
spec 8222 12231 8223
subst 12247 12249 12169 12278 12279
refl 12243
law 12281
subst 12246 12242 12169 12280 12282
spec 8231 12232 8232
subst 12241 12243 12170 12283 12284
+ 2023 12038
+ 519 12286
+ 2041 12047
+ 588 12288
= 12289 749
= 12288 1
+ 520 534
+ 517 12292
+ 516 12293
+ 513 12294
+ 510 12295
+ 508 12296
+ 521 12297
+ 589 10628
+ 524 12299
+ 586 12300
+ 520 12301
+ 581 12302
+ 580 12303
+ 590 12304
= 12305 1
+ 521 12296
+ 508 12307
+ 590 12303
+ 580 12309
= 12310 686
= 12309 1
+ 521 12295
+ 510 12313
+ 590 12302
+ 581 12315
= 12316 693
= 12315 1
+ 521 12294
+ 513 12319
+ 590 12301
+ 520 12321
= 12322 707
= 12321 1
+ 521 12293
+ 516 12325
+ 590 12300
+ 586 12327
= 12328 728
= 12327 1
+ 521 12292
+ 517 12331
+ 590 12299
+ 524 12333
= 12334 735
spec 8287 534 8288
refl 12332
law 12337
subst 12335 12331 536 12336 12338
spec 8295 12292 8296
subst 12330 12332 12229 12339 12340
refl 12326
law 12342
subst 12329 12325 12229 12341 12343
spec 8304 12293 8305
subst 12324 12326 12230 12344 12345
refl 12320
law 12347
subst 12323 12319 12230 12346 12348
spec 8313 12294 8314
subst 12318 12320 12231 12349 12350
refl 12314
law 12352
subst 12317 12313 12231 12351 12353
spec 8322 12295 8323
subst 12312 12314 12232 12354 12355
refl 12308
law 12357
subst 12311 12307 12232 12356 12358
spec 8331 12296 8332
subst 12306 12308 12233 12359 12360
+ 524 12038
+ 521 12362
+ 593 12047
+ 590 12364
= 12365 763
= 12364 1
+ 524 12037
+ 508 12368
+ 593 12046
+ 580 12370
= 12371 686
= 12370 1
+ 524 12036
+ 510 12374
+ 593 12045
+ 581 12376
= 12377 693
= 12376 1
+ 524 12035
+ 513 12380
+ 593 12044
+ 520 12382
= 12383 707
= 12382 1
+ 524 12034
+ 516 12386
+ 593 12043
+ 586 12388
= 12389 728
= 12388 1
+ 524 12033
+ 517 12392
+ 593 12042
+ 524 12394
= 12395 735
= 12394 1
+ 524 12032
+ 520 12398
+ 593 12041
+ 589 12400
= 12401 756
= 12400 1
+ 524 12031
+ 522 12404
+ 593 12040
+ 591 12406
= 12407 770
spec 8403 531 8411
refl 12405
law 12410
subst 12408 12404 533 12409 12411
spec 8418 12031 8419
subst 12403 12405 534 12412 12413
refl 12399
law 12415
subst 12402 12398 534 12414 12416
spec 8427 12032 8428
subst 12397 12399 12292 12417 12418
refl 12393
law 12420
subst 12396 12392 12292 12419 12421
spec 8436 12033 8437
subst 12391 12393 12293 12422 12423
refl 12387
law 12425
subst 12390 12386 12293 12424 12426
spec 8445 12034 8446
subst 12385 12387 12294 12427 12428
refl 12381
law 12430
subst 12384 12380 12294 12429 12431
spec 8454 12035 8455
subst 12379 12381 12295 12432 12433
refl 12375
law 12435
subst 12378 12374 12295 12434 12436
spec 8463 12036 8464
subst 12373 12375 12296 12437 12438
refl 12369
law 12440
subst 12372 12368 12296 12439 12441
spec 8472 12037 8473
subst 12367 12369 12297 12442 12443
refl 12363
law 12445
subst 12366 12362 12297 12444 12446
spec 4951 12038 4956
subst 12291 12363 12298 12447 12448
subst 12291 12298 12233 12361 12449
refl 12287
law 12451
subst 12290 12286 12233 12450 12452
spec 4965 12038 4970
subst 12228 12287 12234 12453 12454
subst 12228 12234 12170 12285 12455
refl 12224
law 12457
subst 12227 12223 12170 12456 12458
spec 4979 12038 4984
subst 12165 12224 12171 12459 12460
subst 12165 12171 12131 12222 12461
refl 12161
law 12463
subst 12164 12160 12131 12462 12464
spec 4993 12038 4998
subst 12128 12161 12132 12465 12466
subst 12128 12132 12094 12159 12467
refl 12124
law 12469
subst 12127 12123 12094 12468 12470
spec 5007 12038 5012
subst 12091 12124 12095 12471 12472
subst 12091 12095 12069 12122 12473
refl 12087
law 12475
subst 12090 12086 12069 12474 12476
spec 5021 12038 5026
subst 12067 12087 12070 12477 12478
subst 12067 12070 546 12085 12479
refl 12063
law 12481
subst 12066 12062 546 12480 12482
spec 5035 12038 5040
subst 12061 12063 547 12483 12484
refl 12057
law 12486
subst 12060 12056 547 12485 12487
+ 2048 1
+ 5 5033
= 12489 12490
spec 22 2029 7900
spec 12491 12038 12492
subst 12055 12057 548 12488 12493
refl 12051
law 12495
subst 12054 12050 548 12494 12496
+ 51 12489
= 3739 12498
spec 5053 2030 5054
spec 12499 12038 12500
subst 12049 12051 549 12497 12501
+ 2031 10538
+ 2049 10577
= 12504 3739
= 10577 1
+ 2022 555
+ 2040 579
= 12508 1
+ 2021 555
+ 508 12510
+ 2039 579
+ 580 12512
= 12513 686
= 12512 1
+ 2020 555
+ 510 12516
+ 2038 579
+ 581 12518
= 12519 693
= 12518 1
+ 2019 555
+ 513 12522
+ 2037 579
+ 520 12524
= 12525 707
= 12524 1
+ 2018 555
+ 516 12528
+ 2036 579
+ 586 12530
= 12531 728
= 12530 1
+ 2017 555
+ 517 12534
+ 2035 579
+ 524 12536
= 12537 735
= 12536 1
+ 2016 555
+ 520 12540
+ 2034 579
+ 589 12542
= 12543 756
= 12542 1
+ 2015 555
+ 522 12546
+ 2033 579
+ 591 12548
= 12549 770
= 12548 1
+ 557 555
+ 523 12552
+ 595 579
+ 592 12554
= 12555 777
= 12554 1
+ 556 555
+ 296 12558
+ 594 579
+ 293 12560
= 12561 786
= 12560 1
+ 304 555
+ 293 12564
+ 359 579
+ 355 12566
= 12567 1453
= 12566 1
+ 300 7729
+ 357 7731
= 12571 1767
refl 12570
law 12573
subst 12572 7729 7352 7768 12574
spec 3570 555 3576
subst 12569 12570 7481 12575 12576
subst 12569 7481 7104 7520 12577
refl 12565
law 12579
subst 12568 12564 7104 12578 12580
spec 3585 555 3591
subst 12563 12565 7232 12581 12582
subst 12563 7232 530 7256 12583
refl 12559
law 12585
subst 12562 12558 530 12584 12586
spec 3600 555 3606
subst 12557 12559 531 12587 12588
refl 12553
law 12590
subst 12556 12552 531 12589 12591
spec 3615 555 3621
subst 12551 12553 12031 12592 12593
refl 12547
law 12595
subst 12550 12546 12031 12594 12596
spec 3630 555 3636
subst 12545 12547 12032 12597 12598
refl 12541
law 12600
subst 12544 12540 12032 12599 12601
spec 3645 555 3651
subst 12539 12541 12033 12602 12603
refl 12535
law 12605
subst 12538 12534 12033 12604 12606
spec 3660 555 3666
subst 12533 12535 12034 12607 12608
refl 12529
law 12610
subst 12532 12528 12034 12609 12611
spec 3675 555 3681
subst 12527 12529 12035 12612 12613
refl 12523
law 12615
subst 12526 12522 12035 12614 12616
spec 3690 555 3696
subst 12521 12523 12036 12617 12618
refl 12517
law 12620
subst 12520 12516 12036 12619 12621
spec 3705 555 3711
subst 12515 12517 12037 12622 12623
refl 12511
law 12625
subst 12514 12510 12037 12624 12626
spec 3720 555 3726
subst 12509 12511 12038 12627 12628
+ 2022 10537
+ 2040 10576
= 12631 3718
= 10576 1
+ 555 0
add0 555
law 12635
+ 555 10536
+ 579 10575
= 12638 1999
= 10575 1
* 6830 0
mul0 6830
law 12642
= 10575 3752
refl 10536
law 12645
subst 12644 307 6830 10204 12646
subst 12640 12641 0 12643 12647
refl 12637
law 12649
subst 12639 10536 0 12648 12650
+ 1 10575
= 10576 12652
= 10574 1
* 555 51
* 579 51
= 12656 1
* 308 51
* 554 51
+ 12658 12659
* 363 51
* 578 51
+ 12661 12662
= 12663 1
+ 308 12659
+ 363 12662
= 12666 788
= 12662 1
* 309 51
* 553 51
+ 12669 12670
* 364 51
* 577 51
+ 12672 12673
= 12674 1
+ 309 12670
+ 364 12673
= 12677 1117
= 12673 1
* 312 51
* 311 51
+ 12680 12681
* 366 51
+ 12681 12683
= 12684 1
+ 312 12681
+ 311 12683
= 12687 1455
spec 53 311 329
refl 12686
law 12690
subst 12688 12681 311 12689 12691
+ 1 12683
= 12684 12693
spec 53 312 329
refl 12682
law 12696
subst 12694 12680 312 12695 12697
subst 12685 12686 553 12692 12698
* 577 1
* 311 1
* 366 1
+ 12701 12702
= 12700 12703
* 1972 1
+ 12702 59
= 12705 12706
all 12707
spec 80 312 329
spec 12708 311 12709
spec 12704 51 12710
subst 12679 12682 553 12699 12711
refl 12676
law 12713
subst 12678 12670 553 12712 12714
+ 1 12673
= 12674 12716
spec 53 309 329
refl 12671
law 12719
subst 12717 12669 309 12718 12720
subst 12675 12676 554 12715 12721
* 578 1
* 364 1
+ 12724 12700
= 12723 12725
* 1987 1
* 1120 1
+ 12728 59
= 12727 12729
all 12730
spec 80 309 329
spec 12731 553 12732
spec 12726 51 12733
subst 12668 12671 554 12722 12734
refl 12665
law 12736
subst 12667 12659 554 12735 12737
+ 1 12662
= 12663 12739
spec 53 308 329
refl 12660
law 12742
subst 12740 12658 308 12741 12743
subst 12664 12665 555 12738 12744
* 579 1
* 363 1
+ 12747 12723
= 12746 12748
* 2002 1
* 791 1
+ 12751 59
= 12750 12752
all 12753
spec 80 308 329
spec 12754 554 12755
spec 12749 51 12756
subst 12657 12660 555 12745 12757
= 10574 52
refl 10535
law 12760
subst 12759 314 555 6822 12761
subst 12654 12655 555 12758 12762
refl 10537
law 12764
subst 12653 10535 555 12763 12765
subst 12633 12637 12634 12651 12766
subst 12633 12634 555 12636 12767
refl 12630
law 12769
subst 12632 10537 555 12768 12770
+ 1 10576
= 10577 12772
= 10573 1
+ 5602 10533
+ 5612 10572
= 12776 6025
= 10572 1
+ 6039 6037
+ 6044 6042
= 12780 1
+ 6038 6037
+ 508 12782
+ 6043 6042
+ 580 12784
= 12785 686
= 12784 1
+ 513 304
+ 510 12788
+ 516 12789
+ 520 359
+ 581 12791
+ 586 12792
= 12793 1
+ 516 12788
+ 510 12795
+ 586 12791
+ 581 12797
= 12798 693
+ 586 707
+ 520 728
= 12800 12801
spec 2288 513 2289
spec 12802 304 12803
refl 12796
law 12805
subst 12799 12795 5604 12804 12806
+ 586 693
+ 581 728
= 12808 12809
spec 2288 510 2289
spec 12810 12788 12811
subst 12794 12796 5605 12807 12812
+ 300 6037
+ 516 12814
+ 357 6042
+ 586 12816
= 12817 728
= 12816 1
+ 300 6036
+ 510 12820
+ 357 6041
+ 581 12822
= 12823 693
spec 7601 303 7602
refl 12821
law 12826
subst 12824 12820 12788 12825 12827
spec 7615 6036 7616
subst 12819 12821 12789 12828 12829
refl 12815
law 12831
subst 12818 12814 12789 12830 12832
+ 6043 1
= 12834 7581
spec 3679 300 3680
spec 12835 6037 12836
subst 12787 12815 12790 12833 12837
subst 12787 12790 5605 12813 12838
refl 12783
law 12840
subst 12786 12782 5605 12839 12841
+ 6044 1
+ 580 12834
= 12843 12844
spec 3724 6038 3725
spec 12845 6037 12846
subst 12781 12783 5606 12842 12847
+ 6039 389
+ 6044 490
= 12850 12843
refl 12849
law 12852
subst 12851 389 6037 6419 12853
+ 1 490
= 10572 12855
refl 10533
law 12857
subst 12856 394 6039 6272 12858
subst 12778 12849 12779 12854 12859
subst 12778 12779 5606 12848 12860
refl 12775
law 12862
subst 12777 10533 5606 12861 12863
+ 1 10572
= 10573 12865
= 10571 1
+ 6434 6432
+ 6439 6437
= 12869 1
+ 6433 6432
+ 517 12871
+ 6438 6437
+ 524 12873
= 12874 735
= 12873 1
+ 520 5599
+ 522 12877
spec 3836 5599 3837
+ 296 6432
+ 522 12880
+ 293 6437
+ 591 12882
= 12883 770
= 12882 1
+ 296 6431
+ 520 12886
+ 293 6436
+ 589 12888
= 12889 756
spec 7011 293 7012
refl 12887
law 12892
subst 12890 12886 5599 12891 12893
spec 7034 6431 7035
subst 12885 12887 12877 12894 12895
refl 12881
law 12897
subst 12884 12880 12877 12896 12898
+ 6438 1
= 12900 7019
spec 3634 296 3635
spec 12901 6432 12902
subst 12876 12881 12878 12899 12903
subst 12876 12878 5601 12879 12904
refl 12872
law 12906
subst 12875 12871 5601 12905 12907
+ 6439 1
+ 524 12900
= 12909 12910
spec 3664 6433 3665
spec 12911 6432 12912
subst 12870 12872 5602 12908 12913
+ 6434 378
+ 6439 487
= 12916 12909
refl 12915
law 12918
subst 12917 378 6432 6791 12919
+ 1 487
= 10571 12921
refl 10532
law 12923
subst 12922 383 6434 6666 12924
subst 12867 12915 12868 12920 12925
subst 12867 12868 5602 12914 12926
refl 10534
law 12928
subst 12866 10532 5602 12927 12929
subst 12774 12775 5607 12864 12930
subst 12774 5607 2022 6031 12931
refl 10538
law 12933
subst 12773 10534 2022 12932 12934
subst 12506 12630 12507 12771 12935
subst 12506 12507 12038 12629 12936
refl 12503
law 12938
subst 12505 10538 12038 12937 12939
+ 1 10577
= 10578 12941
refl 10540
law 12943
subst 12942 346 2031 5582 12944
subst 10579 12503 12039 12940 12945
subst 10579 12039 549 12502 12946
subst 10579 549 10580 12030 12947
subst 10579 10580 10541 10596 12948
mp 10542 10570 12949
intro 12950
+ 52 10587
+ 10585 12952
+ 10574 3752
+ 10573 12954
= 12953 12955
= 1 416
subst 12957 307 314 329 10202
+ 3976 454
+ 10583 12959
+ 10574 10587
+ 12960 12961
+ 491 3945
+ 10571 12963
+ 12964 12961
= 12962 12965
+ 4385 444
+ 491 454
+ 12967 12968
+ 12969 12961
+ 488 4093
+ 12971 12968
+ 12972 12961
= 12970 12973
+ 383 401
+ 394 404
+ 12975 12976
+ 10535 10529
+ 12977 12978
refl 12979
law 12980
subst 12974 382 377 10240 12981
subst 12966 393 388 10230 12982
subst 12956 314 307 12958 12983
mp 10539 12951 12984
mp 350 10524 12985
intro 12986
mp 10523 329 12987
intro 12988
gen 12989
mp 317 329 12990
intro 12991
dne 12992
mp 353 10518 12993
intro 12994
mp 327 10483 12995
intro 12996
intro 12997
intro 12998
intro 12999
intro 13000
gen 13001
gen 13002
gen 13003
gen 13004
gen 13005
gen 13006
gen 13007
gen 13008
gen 13009
gen 13010
gen 13011
gen 13012
intro 13013
= 17 1
imp 13015 89
= 246 5
imp 13017 89
all 13018
imp 13019 89
imp 13016 13020
imp 121 13021
spec 198 5 329
spec 13022 1 13023
mp 108 13024 329
* 112 294
+ 13026 251
s 13027
+ 13028 1
= 13029 5
imp 13030 89
all 13031
imp 13032 89
= 252 1
imp 13034 89
imp 13033 13035
spec 177 234 329
spec 13036 237 13037
mp 278 13038 329
* 1 127
+ 13040 232
+ 254 235
= 13041 13042
= 1 17
refl 5
law 13045
subst 13044 5 1 329 13046
+ 235 233
refl 13048
law 13049
subst 13043 1 5 13047 13050
mp 238 13039 13051
intro 13052
mp 175 13025 13053
intro 13054
s 127
+ 13056 1
= 13057 294
imp 13058 89
all 13059
imp 13060 89
+ 13026 254
+ 13062 1
* 112 127
+ 6127 13064
= 13063 13065
imp 13066 89
all 13067
imp 13068 89
imp 13069 121
imp 13061 13070
s 294
+ 13072 1
= 13073 291
imp 13074 89
all 13075
imp 13076 89
+ 6240 1
= 13078 6359
imp 13079 89
all 13080
imp 13081 89
imp 13082 108
imp 13077 13083
all 13084
= 246 298
imp 13086 89
all 13087
imp 13088 89
+ 6284 232
+ 13090 1
+ 10279 255
= 13091 13092
imp 13093 89
all 13094
imp 13095 89
imp 13096 108
imp 13089 13097
all 13098
all 13099
spec 271 112 329
spec 13100 17 13101
spec 13085 5 13102
spec 13071 1 13103
mp 250 13104 329
= 253 273
imp 13106 89
all 13107
imp 13108 89
+ 13027 1
= 13110 13028
imp 13111 89
all 13112
imp 13113 89
= 13110 5
imp 13115 89
all 13116
imp 13117 89
imp 13033 13118
imp 13114 13119
* 127 291
+ 13121 13026
+ 13122 1
= 13123 17
imp 13124 89
all 13125
imp 13126 89
= 13123 5
imp 13128 89
all 13129
imp 13130 89
imp 108 13131
imp 13127 13132
all 13133
s 234
spec 125 234 329
spec 13134 13135 13136
spec 13120 237 13137
spec 102 234 329
mp 13109 13138 13139
mp 278 13140 329
mp 260 13105 13141
mp 108 13055 13142
intro 13143
intro 13144
gen 13145
gen 13146
gen 13147
gen 13148
mp 290 13014 13149
intro 13150
imp 238 89
imp 13035 13033
imp 13118 13153
spec 198 234 329
spec 13154 237 13155
mp 260 13156 329
imp 13020 13016
spec 177 5 329
spec 13158 1 13159
mp 174 13160 329
= 127 112
imp 13162 89
+ 251 235
+ 13040 255
= 13164 13165
imp 13166 13015
imp 13163 13167
= 294 127
imp 13169 89
+ 6127 13040
* 1 294
+ 13172 254
= 13171 13173
imp 13174 104
imp 13170 13175
all 13176
= 291 17
imp 13178 89
+ 6279 233
+ 4385 236
= 13180 13181
imp 13182 104
imp 13179 13183
all 13184
all 13185
spec 243 112 329
spec 13186 17 13187
spec 13177 5 13188
spec 13168 1 13189
mp 231 13190 329
mp 238 13191 329
mp 104 13161 13192
intro 13193
mp 13152 13157 13194
intro 13195
imp 121 13069
imp 13061 13197
imp 108 13082
imp 13077 13199
all 13200
imp 108 13096
imp 13089 13202
all 13203
all 13204
spec 265 112 329
spec 13205 17 13206
spec 13201 5 13207
spec 13198 1 13208
mp 250 13209 329
= 25 156
imp 13211 89
all 13212
imp 13213 89
= 113 245
imp 13215 89
all 13216
imp 13217 89
imp 13020 121
imp 13218 13219
= 128 17
imp 13221 89
all 13222
imp 13223 89
= 128 5
imp 13225 89
all 13226
imp 13227 89
imp 108 13228
imp 13224 13229
all 13230
spec 125 5 329
spec 13231 6 13232
spec 13220 1 13233
spec 102 5 329
mp 13214 13234 13235
mp 174 13236 329
mp 108 13210 13237
mp 260 13196 13238
intro 13239
= 17 112
= 13057 5
imp 13242 89
all 13243
imp 13244 89
= 112 1
imp 13246 89
imp 13245 13247
spec 177 17 329
spec 13248 112 13249
mp 250 13250 329
= 1 127
refl 112
law 13253
subst 13252 112 17 329 13254
mp 13241 13251 13255
intro 13256
mp 231 13240 13257
intro 13258
intro 13259
gen 13260
gen 13261
gen 13262
gen 13263
mp 284 13151 13264
intro 13265
+ 112 181
= 13267 127
+ 255 232
+ 208 13269
= 13270 252
+ 209 13269
= 13272 256
+ 13064 251
+ 219 13274
+ 13275 1
+ 221 13274
= 13276 13277
imp 13278 89
all 13279
imp 13280 89
* 127 6
+ 13282 1
= 13283 219
imp 13284 89
all 13285
imp 13286 89
imp 13287 132
* 294 6
+ 13289 1
= 13290 221
imp 13291 89
all 13292
imp 13293 89
= 4196 17
imp 13295 89
all 13296
imp 13297 89
imp 13294 13298
all 13299
spec 228 17 329
spec 13300 5 13301
spec 13288 1 13302
mp 225 13303 329
intro 13304
* 127 156
+ 13306 5
+ 13307 1
* 112 156
+ 13309 5
= 13308 13310
imp 13311 89
all 13312
imp 13313 89
+ 13306 1
= 13315 13309
imp 13316 89
all 13317
imp 13318 89
imp 13314 13319
* 294 245
+ 13321 5
+ 13322 1
= 13323 18
imp 13324 89
all 13325
imp 13326 89
+ 13321 1
= 13328 17
imp 13329 89
all 13330
imp 13331 89
imp 13327 13332
all 13333
spec 154 208 329
spec 13334 209 13335
spec 13320 13269 13336
mp 13281 13337 329
mp 225 13305 13338
intro 13339
* 127 294
+ 13341 13026
+ 13309 13342
= 8 13343
imp 13344 89
all 13345
imp 13346 89
= 1 13275
refl 13270
law 13349
subst 13348 13270 252 329 13350
= 1 13277
refl 13272
law 13353
subst 13352 13272 256 329 13354
subst 13131 256 13272 13355 329
subst 13347 252 13270 13351 13356
mp 13281 13340 13357
intro 13358
+ 70 13064
= 13277 13360
+ 127 6
= 1 13362
refl 13267
law 13364
subst 13363 13267 127 329 13365
subst 10359 127 13267 13366 10367
= 13277 1
+ 232 255
+ 5 13369
+ 64 13370
* 5 13267
+ 13372 255
* 17 13362
+ 13374 13064
= 1 13375
= 13375 1
+ 5 232
+ 64 13378
+ 13379 255
+ 17 251
+ 236 13381
+ 13382 13064
= 13383 1
+ 13378 255
+ 64 13385
+ 13381 13064
+ 236 13387
+ 236 1
= 13388 13389
+ 13381 1
+ 251 1
+ 17 13392
= 13391 13393
+ 112 8
= 147 13395
all 13396
spec 23 5 329
spec 13397 232 13398
spec 13394 255 13399
refl 13386
law 13401
subst 13390 13385 13370 13400 13402
+ 13382 1
+ 236 13391
= 13404 13405
+ 255 5
+ 13407 1
+ 255 8
= 13408 13409
all 13410
spec 23 64 329
spec 13411 13378 13412
spec 13406 255 13413
subst 13384 13386 13371 13403 13414
+ 1 13064
= 13375 13416
= 13374 1
+ 1 112
+ 51 13419
* 5 13420
+ 51 4182
* 17 13422
= 13423 1
+ 64 232
+ 5 13425
+ 17 13389
+ 236 25
= 13427 13428
+ 5 113
= 13395 13430
all 13431
spec 34 5 329
spec 13432 64 13433
spec 13429 232 13434
* 5 13419
+ 4504 13436
* 17 51
* 17 4182
+ 13438 13439
= 13440 1
+ 5 13436
+ 17 13439
= 13443 25
= 13439 1
+ 59 232
+ 69 251
+ 1 251
= 13447 13448
= 70 233
spec 66 5 329
spec 13450 1 13451
refl 13446
law 13453
subst 13449 59 64 13452 13454
* 112 8
+ 135 4019
= 13456 13457
all 13458
spec 74 5 329
spec 13459 1 13460
spec 72 112 13461
subst 13445 13446 13425 13455 13462
refl 13442
law 13464
subst 13444 13436 13425 13463 13465
+ 1 13439
= 13440 13467
spec 53 5 329
refl 13437
law 13470
subst 13468 4504 5 13469 13471
subst 13441 13442 13426 13466 13472
* 17 666
+ 13438 70
= 13474 13475
spec 13459 51 13460
spec 13476 13419 13477
subst 13424 13437 13426 13473 13478
subst 13424 13426 13379 13435 13479
= 13374 70
= 13362 1
+ 112 666
+ 127 4794
= 13484 1
+ 51 113
+ 51 319
= 13487 666
spec 4169 1 4170
refl 13486
law 13490
subst 13488 113 13419 13489 13491
+ 127 666
+ 51 128
= 13493 13494
+ 294 8
+ 5 4196
= 13496 13497
all 13498
spec 34 112 329
spec 13499 51 13500
spec 13495 1 13501
subst 13485 13486 13420 13492 13502
= 13362 128
= 6 1
+ 1 51
spec 15 1 329
spec 14 51 13507
+ 5 51
= 1 13509
= 13509 1
+ 1 0
s 13512
+ 5 0
s 13514
= 13515 181
add0 1
law 13517
refl 13513
law 13519
subst 13516 13512 1 13518 13520
addS 1 0
law 13522
subst 13511 13513 181 13521 13523
refl 13506
law 13525
subst 13510 13506 181 13524 13526
subst 13505 13506 666 13508 13527
subst 13504 181 666 13528 13365
subst 13482 13483 13420 13503 13529
refl 13372
law 13531
subst 13481 13267 13420 13530 13532
subst 13418 13421 13379 13480 13533
refl 13373
law 13535
subst 13417 13372 13379 13534 13536
subst 13377 13380 13371 13415 13537
subst 13376 13373 13371 13538 13536
+ 64 5
+ 13540 13369
+ 236 17
+ 13542 1
= 13543 13428
spec 13411 5 13412
spec 13544 13369 13545
+ 13540 13269
+ 13542 13274
= 13548 13543
+ 13064 1
= 13550 13416
spec 15 255 329
spec 13551 232 13552
refl 13547
law 13554
subst 13549 13269 13369 13553 13555
+ 1 13274
= 13277 13557
= 221 1
* 5 666
* 17 4794
= 13561 1
+ 5 64
= 25 42
spec 15 5 329
spec 13564 64 13565
+ 4504 59
+ 13438 69
= 13568 1
+ 5 59
+ 17 69
= 13571 25
refl 13570
law 13573
subst 13572 59 64 13452 13574
+ 1 69
= 13568 13576
refl 13567
law 13578
subst 13577 4504 5 13469 13579
subst 13569 13570 13563 13575 13580
spec 13476 1 13477
subst 13562 13567 13563 13581 13582
subst 13562 13563 13540 13566 13583
= 221 70
refl 209
law 13586
subst 13585 181 666 13528 13587
subst 13559 13560 13540 13584 13588
subst 13558 209 13540 13589 13354
subst 13368 13547 13541 13556 13590
subst 13368 13541 13371 13546 13591
subst 13368 13371 13373 13539 13592
subst 13361 13267 127 13367 13593
mp 13273 13359 13594
intro 13595
+ 4019 251
= 13275 13597
= 13275 1
+ 17 255
+ 232 13600
+ 233 13601
* 17 13267
+ 13603 232
* 112 13362
+ 13605 251
= 1 13606
= 13606 1
+ 233 13600
+ 13609 232
+ 112 13064
+ 232 13611
+ 13612 251
= 13613 1
+ 13600 232
+ 233 13615
+ 13611 251
+ 232 13617
+ 232 1
= 13618 13619
= 13617 1
+ 17 13369
+ 112 13392
+ 251 113
= 13623 13624
+ 127 8
+ 5 128
= 13626 13627
all 13628
spec 34 17 329
spec 13629 232 13630
spec 13625 255 13631
+ 17 13269
+ 112 13274
= 13634 113
refl 13633
law 13636
subst 13635 13269 13369 13553 13637
+ 13611 1
+ 112 13550
= 13639 13640
+ 319 1
= 13642 13626
all 13643
spec 23 17 329
spec 13644 255 13645
spec 13641 232 13646
subst 13621 13633 13622 13638 13647
subst 13621 13622 13601 13632 13648
refl 13616
law 13650
subst 13620 13615 13601 13649 13651
+ 13612 1
+ 232 13639
= 13653 13654
+ 251 5
+ 13656 1
+ 251 8
= 13657 13658
all 13659
spec 23 233 329
spec 13660 13600 13661
spec 13655 232 13662
subst 13614 13616 13602 13652 13663
= 13606 13448
= 13605 1
* 17 13420
* 112 13422
= 13668 1
+ 233 255
+ 17 13670
+ 112 13619
+ 232 113
= 13672 13673
spec 13629 233 13630
spec 13674 255 13675
* 17 13419
+ 13438 13677
* 112 51
* 112 4182
+ 13679 13680
= 13681 1
+ 17 13677
+ 112 13680
= 13684 113
= 13680 1
+ 70 255
+ 135 13064
= 13688 13416
= 4019 235
spec 66 17 329
spec 13690 1 13691
refl 13687
law 13693
subst 13689 70 233 13692 13694
* 127 8
+ 4027 3973
= 13696 13697
all 13698
spec 74 17 329
spec 13699 1 13700
spec 13458 112 13701
subst 13686 13687 13670 13695 13702
refl 13683
law 13704
subst 13685 13677 13670 13703 13705
+ 1 13680
= 13681 13707
spec 53 17 329
refl 13678
law 13710
subst 13708 13438 17 13709 13711
subst 13682 13683 13671 13706 13712
* 112 666
+ 13679 4019
= 13714 13715
spec 13699 51 13700
spec 13716 13419 13717
subst 13669 13678 13671 13713 13718
subst 13669 13671 13609 13676 13719
= 13605 4019
refl 13603
law 13722
subst 13721 13267 13420 13530 13723
subst 13666 13667 13609 13720 13724
refl 13604
law 13726
subst 13665 13603 13609 13725 13727
subst 13608 13610 13602 13664 13728
subst 13607 13604 13602 13729 13727
+ 233 17
+ 13731 13369
+ 232 112
+ 251 13064
+ 13733 13734
= 13735 1
+ 233 13622
+ 112 13734
+ 232 13738
= 13739 13619
refl 13737
law 13741
subst 13740 13622 13601 13632 13742
+ 13733 1
= 13744 13673
spec 13660 17 13661
spec 13745 13369 13746
subst 13736 13737 13602 13743 13747
+ 13731 13269
+ 13733 13274
= 13750 13744
refl 13749
law 13752
subst 13751 13269 13369 13553 13753
= 13275 13557
= 219 1
* 112 4794
= 13757 1
+ 17 233
= 113 13419
spec 15 17 329
spec 13760 233 13761
+ 13679 135
= 13763 1
+ 17 70
+ 112 135
= 13766 113
refl 13765
law 13768
subst 13767 70 233 13692 13769
+ 1 135
= 13763 13771
refl 13475
law 13773
subst 13772 13438 17 13709 13774
subst 13764 13765 13759 13770 13775
spec 13716 1 13717
subst 13758 13475 13759 13776 13777
subst 13758 13759 13731 13762 13778
= 219 4019
refl 208
law 13781
subst 13780 181 666 13528 13782
subst 13756 13474 13731 13779 13783
subst 13755 208 13731 13784 13350
subst 13599 13749 13732 13754 13785
subst 13599 13732 13602 13748 13786
subst 13599 13602 13604 13730 13787
subst 13598 13267 127 13367 13788
mp 13271 13596 13789
intro 13790
+ 13056 5
= 1 13792
= 13792 1
+ 51 112
+ 13795 1
+ 51 127
+ 13797 5
= 13798 1
+ 13797 1
= 13800 13494
spec 5053 112 5054
spec 13801 1 13802
subst 13799 13486 13420 13492 13803
= 13792 13
= 13056 1
+ 112 51
spec 4169 51 4170
+ 127 51
= 1 13809
= 13809 1
+ 112 0
s 13812
s 10358
= 13814 181
add0 112
law 13816
refl 13813
law 13818
subst 13815 13812 112 13817 13819
addS 112 0
law 13821
subst 13811 13813 245 13820 13822
refl 13807
law 13824
subst 13810 13807 245 13823 13825
subst 13806 13807 13795 13808 13826
refl 246
law 13828
subst 13805 245 13795 13827 13829
subst 13794 13796 13420 13804 13830
subst 13793 246 13420 13831 13829
subst 13482 13420 246 13832 13530
subst 13482 246 127 329 13833
mp 13268 13791 13834
mp 117 329 13835
intro 13836
gen 13837
mp 249 329 13838
intro 13839
dne 13840
intro 13841
intro 13842
gen 13843
gen 13844
gen 13845
gen 13846
mp 272 13266 13847
intro 13848
+ 6280 13064
= 13110 13850
imp 13851 89
all 13852
imp 13853 89
+ 6285 13341
= 13123 13855
imp 13856 89
all 13857
imp 13858 89
* 1 6
+ 13027 13860
= 13861 13850
spec 13857 13860 329
+ 3973 13026
* 5 156
+ 13864 13865
+ 4019 13341
= 13866 13867
+ 294 156
= 1 13869
refl 13362
law 13871
subst 13870 13362 294 329 13872
subst 10340 294 13362 13873 10349
* 127 13869
+ 13875 13172
+ 13876 13865
* 1 13869
+ 13878 13341
= 13877 13879
= 1 112
= 1 319
refl 113
law 13883
subst 13882 113 17 329 13884
refl 17
law 13886
subst 13881 17 113 13885 13887
* 319 294
+ 13875 13889
+ 13890 13865
= 13891 1
+ 13064 13064
+ 112 13893
+ 232 13894
+ 13040 13895
+ 64 13896
+ 1 13897
* 113 13362
+ 13899 13064
* 319 13869
+ 13901 13341
= 1 13902
= 13902 1
+ 13040 13612
+ 64 13905
+ 1 13906
+ 13907 13064
+ 127 13341
+ 251 13909
+ 6127 13910
+ 236 13911
+ 5 13912
+ 13913 13341
= 13914 1
+ 13906 13064
+ 1 13916
+ 13912 13341
+ 5 13918
= 13919 8
= 13918 1
+ 13905 13064
+ 64 13922
+ 13911 13341
+ 236 13924
= 13925 13389
= 13924 1
+ 13612 13064
+ 13040 13928
+ 13910 13341
+ 6127 13930
+ 6127 1
= 13931 13932
= 13930 1
+ 13611 13064
+ 232 13935
+ 13909 13341
+ 251 13937
= 13938 13392
+ 13909 1
+ 13341 1
+ 127 13941
= 13940 13942
+ 294 5
+ 13944 1
= 13945 13496
all 13946
spec 23 112 329
spec 13947 13064 13948
spec 13943 13064 13949
refl 13936
law 13951
subst 13939 13935 13894 13950 13952
+ 13910 1
+ 251 13940
= 13954 13955
+ 13026 5
+ 13957 1
+ 13026 8
= 13958 13959
all 13960
spec 23 232 329
spec 13961 13611 13962
spec 13956 13064 13963
subst 13934 13936 13895 13953 13964
refl 13929
law 13966
subst 13933 13928 13895 13965 13967
+ 13911 1
+ 6127 13954
= 13969 13970
+ 6128 5
+ 13972 1
+ 6128 8
= 13973 13974
all 13975
spec 23 13040 329
spec 13976 13612 13977
spec 13971 13064 13978
subst 13927 13929 13896 13968 13979
refl 13923
law 13981
subst 13926 13922 13896 13980 13982
+ 13912 1
+ 236 13969
= 13984 13985
spec 13411 13905 13412
spec 13986 13064 13987
subst 13921 13923 13897 13983 13988
refl 13917
law 13990
subst 13920 13916 13897 13989 13991
+ 13913 1
+ 5 13984
= 13993 13994
spec 22 13906 7900
spec 13995 13064 13996
subst 13915 13917 13898 13992 13997
+ 1 13341
= 13902 13999
= 13901 1
* 13419 13422
+ 51 4184
* 4182 14003
= 14004 1
+ 64 13040
+ 1 14006
+ 14007 13612
+ 236 6127
+ 5 14009
+ 14010 13910
= 14011 1
+ 14006 13612
+ 1 14013
+ 14009 13910
+ 5 14015
= 14016 8
+ 14009 1
+ 236 13932
= 14018 14019
spec 13411 13040 13412
spec 14020 13612 14021
refl 14014
law 14023
subst 14017 14013 13906 14022 14024
+ 14010 1
+ 5 14018
= 14026 14027
spec 22 14006 7900
spec 14028 13612 14029
subst 14012 14014 13907 14025 14030
* 1 13422
+ 14032 13668
* 5 14003
* 127 14003
+ 14034 14035
= 14036 1
+ 14007 13668
+ 14010 14035
= 14039 14026
= 14035 1
+ 232 13064
+ 112 14042
+ 127 13392
+ 251 128
= 14044 14045
spec 13499 232 13500
spec 14046 13064 14047
* 127 51
* 127 4184
+ 14049 14050
= 14051 1
+ 127 14050
= 14053 128
= 14050 1
+ 133 13341
= 14056 13999
= 3973 13040
spec 66 112 329
spec 14058 5 14059
refl 13688
law 14061
subst 14057 135 232 14060 14062
* 127 25
+ 133 3973
= 14064 14065
* 294 8
+ 391 3942
= 14067 14068
all 14069
spec 74 112 329
spec 14070 5 14071
spec 14066 127 14072
subst 14055 13688 14042 14063 14073
refl 13684
law 14075
subst 14054 13680 14042 14074 14076
+ 1 14050
= 14051 14078
spec 53 112 329
refl 13681
law 14081
subst 14079 13679 112 14080 14082
subst 14052 13684 14043 14077 14083
* 127 666
+ 14049 3973
= 14085 14086
spec 14070 51 14071
spec 14087 4182 14088
subst 14041 13681 14043 14084 14089
subst 14041 14043 13612 14048 14090
refl 14038
law 14092
subst 14040 13668 13612 14091 14093
+ 1 14035
= 14036 14095
= 14034 1
* 1 4182
+ 52 14098
* 5 4184
+ 4504 14100
= 14101 1
+ 1 14098
+ 5 14100
= 14104 8
* 5 25
+ 236 59
= 14106 14107
spec 74 1 329
spec 73 5 14109
spec 14108 127 14110
refl 14103
law 14112
subst 14105 14098 14006 14111 14113
+ 1 14100
= 14101 14115
refl 14099
law 14117
subst 14116 52 1 4769 14118
subst 14102 14103 14007 14114 14119
= 13560 13567
spec 73 51 14109
spec 14121 4182 14122
subst 14097 14099 14007 14120 14123
refl 14033
law 14125
subst 14096 14032 14007 14124 14126
subst 14037 14038 14008 14094 14127
* 4182 1
+ 59 3973
= 14129 14130
spec 79 112 4777
spec 14131 13422 14132
subst 14005 14033 14008 14128 14133
subst 14005 14008 13907 14031 14134
* 13419 13362
* 4182 13869
= 14137 14129
= 13869 1
+ 51 17
+ 294 14140
= 14141 1
+ 51 464
= 14143 666
refl 13487
law 14145
subst 14144 319 4182 4200 14146
+ 294 666
+ 51 4196
= 14148 14149
+ 291 8
+ 291 1
+ 5 14152
= 14151 14153
all 14154
spec 34 127 329
spec 14155 51 14156
spec 14150 5 14157
subst 14142 13487 13422 14147 14158
= 13869 4196
= 156 1
spec 13564 51 13565
+ 17 51
= 1 14163
= 14163 1
+ 17 0
s 14166
= 14167 181
add0 5
law 14169
refl 13515
law 14171
subst 14168 13514 5 14170 14172
addS 5 0
law 14174
subst 14165 13515 6 14173 14175
refl 13509
law 14177
subst 14164 13509 6 14176 14178
subst 14161 13509 4794 14162 14179
subst 14160 6 4794 14180 13872
subst 14139 13484 13422 14159 14181
refl 14136
law 14183
subst 14138 13362 13422 14182 14184
= 13901 13878
refl 13899
law 14187
subst 14186 113 13419 13489 14188
subst 14001 14136 14002 14185 14189
subst 14001 14002 13907 14135 14190
refl 13900
law 14192
subst 14000 13899 13907 14191 14193
subst 13904 13908 13898 13998 14194
subst 13903 13900 13898 14195 14193
+ 1 64
+ 13896 14197
+ 13341 13341
+ 127 14199
+ 251 14200
+ 6127 14201
+ 5 236
+ 14202 14203
= 14204 1
+ 64 13895
+ 1 14206
+ 13040 14207
+ 236 14201
+ 5 14209
+ 6127 14210
= 14211 1
+ 13040 14206
+ 1 14213
+ 6127 14209
+ 5 14215
= 14216 8
+ 6127 13389
= 14218 14019
+ 5 6216
= 13974 14220
all 14221
spec 34 13040 329
spec 14222 64 14223
spec 14219 13895 14224
refl 14214
law 14226
subst 14217 14213 13897 14225 14227
+ 6127 8
+ 5 13932
= 14229 14230
spec 14222 1 14223
spec 14231 14206 14232
subst 14212 14214 13898 14228 14233
+ 13895 14197
+ 13040 14235
+ 14201 14203
+ 6127 14237
= 14238 13932
= 14237 1
+ 64 13894
+ 1 14241
+ 232 14242
+ 236 14200
+ 5 14244
+ 251 14245
= 14246 1
+ 232 14241
+ 1 14248
+ 251 14244
+ 5 14250
= 14251 8
+ 251 13389
+ 236 13392
= 14253 14254
+ 13026 1
+ 5 14256
= 13959 14257
all 14258
spec 34 232 329
spec 14259 64 14260
spec 14255 13894 14261
refl 14249
law 14263
subst 14252 14248 14206 14262 14264
+ 5 13392
= 13658 14266
spec 14259 1 14260
spec 14267 14241 14268
subst 14247 14249 14207 14265 14269
+ 13894 14197
+ 232 14271
+ 14200 14203
+ 251 14273
= 14274 13392
= 14273 1
+ 64 13893
+ 1 14277
+ 112 14278
+ 236 14199
+ 5 14280
+ 127 14281
= 14282 1
+ 112 14277
+ 1 14284
+ 127 14280
+ 5 14286
= 14287 8
+ 127 13389
+ 236 128
= 14289 14290
spec 13499 64 13500
spec 14291 13893 14292
refl 14285
law 14294
subst 14288 14284 14241 14293 14295
spec 13499 1 13500
spec 13628 14277 14297
subst 14283 14285 14242 14296 14298
+ 13893 14197
+ 112 14300
+ 14199 14203
+ 127 14302
= 14303 128
= 14302 1
+ 64 13064
+ 1 14306
+ 13064 14307
+ 236 13341
+ 5 14309
+ 13341 14310
= 14311 1
+ 13064 14306
+ 1 14313
+ 13341 14309
+ 5 14315
= 14316 8
+ 13341 13389
+ 236 13941
= 14318 14319
* 294 291
+ 14321 8
+ 14321 1
+ 5 14323
= 14322 14324
all 14325
spec 34 13064 329
spec 14326 64 14327
spec 14320 13064 14328
refl 14314
law 14330
subst 14317 14313 14277 14329 14331
+ 13341 8
+ 5 13941
= 14333 14334
spec 14326 1 14327
spec 14335 14306 14336
subst 14312 14314 14278 14332 14337
+ 13064 14197
+ 13064 14339
+ 13341 14203
+ 13341 14341
= 14342 13941
= 14341 1
+ 13064 64
+ 1 14345
+ 13341 236
+ 5 14347
= 14348 8
= 13941 13999
spec 15 13064 329
spec 14350 64 14351
refl 14346
law 14353
subst 14349 14345 14306 14352 14354
spec 14335 64 14336
subst 14344 14346 14307 14355 14356
refl 14340
law 14358
subst 14343 14339 14307 14357 14359
+ 14199 1
+ 13341 13941
= 14361 14362
+ 14321 5
+ 14364 1
= 14365 14322
all 14366
spec 23 13064 329
spec 14367 13064 14368
spec 14363 14197 14369
subst 14305 14340 14308 14360 14370
subst 14305 14308 14278 14338 14371
refl 14301
law 14373
subst 14304 14300 14278 14372 14374
+ 14200 1
+ 127 14361
= 14376 14377
spec 13947 13893 13948
spec 14378 14197 14379
subst 14276 14301 14279 14375 14380
subst 14276 14279 14242 14299 14381
refl 14272
law 14383
subst 14275 14271 14242 14382 14384
+ 14201 1
+ 251 14376
= 14386 14387
spec 13961 13894 13962
spec 14388 14197 14389
subst 14240 14272 14243 14385 14390
subst 14240 14243 14207 14270 14391
refl 14236
law 14393
subst 14239 14235 14207 14392 14394
+ 14202 1
+ 6127 14386
= 14396 14397
spec 13976 13895 13977
spec 14398 14197 14399
subst 14205 14236 14208 14395 14400
subst 14205 14208 13898 14234 14401
+ 13896 13860
+ 14202 13865
= 14404 14396
= 13865 1
* 1 4794
* 5 14140
= 14408 1
+ 52 64
+ 4504 236
+ 1 236
= 14411 14412
refl 14410
law 14414
subst 14413 52 1 4769 14415
spec 14121 5 14122
subst 14409 14410 14197 14416 14417
= 13865 59
refl 13860
law 14420
subst 14419 6 4794 14180 14421
subst 14406 14407 14197 14418 14422
refl 14403
law 14424
subst 14405 13860 14197 14423 14425
+ 1 13865
= 13891 14427
* 113 127
+ 13605 14429
= 13890 1
+ 13040 13064
+ 13612 14432
+ 6127 13341
+ 13910 14434
= 14435 1
+ 13040 13894
+ 232 14437
+ 251 13932
+ 6127 13392
= 14439 14440
spec 14259 13040 14260
spec 14441 13894 14442
+ 13611 14432
+ 232 14444
+ 13909 14434
+ 251 14446
= 14447 13392
= 14446 1
+ 13040 13893
+ 112 14450
+ 127 13932
+ 6127 128
= 14452 14453
spec 13499 13040 13500
spec 14454 13893 14455
+ 13064 14432
+ 112 14457
+ 13341 14434
+ 127 14459
= 14460 128
+ 13341 13932
+ 6127 13941
= 14462 14463
spec 14326 13040 14327
spec 14464 13064 14465
refl 14458
law 14467
subst 14461 14457 14450 14466 14468
spec 13943 14432 13949
subst 14449 14458 14451 14469 14470
subst 14449 14451 14437 14456 14471
refl 14445
law 14473
subst 14448 14444 14437 14472 14474
spec 13956 14432 13963
subst 14436 14445 14438 14475 14476
subst 14436 14438 13896 14443 14477
+ 13612 14429
+ 13910 13889
= 14480 13954
= 13889 1
* 13419 127
spec 14131 127 14132
= 13889 13172
refl 14429
law 14486
subst 14485 113 13419 13489 14487
subst 14482 14483 14432 14484 14488
refl 14479
law 14490
subst 14481 14429 14432 14489 14491
+ 1 13889
= 13890 14493
= 13875 1
= 13875 3973
refl 13605
law 14497
subst 14496 13362 13422 14182 14498
subst 14495 13668 13612 14091 14499
refl 14430
law 14501
subst 14494 13605 13612 14500 14502
subst 14431 14479 14433 14492 14503
subst 14431 14433 13896 14478 14504
+ 14430 13860
refl 14506
law 14507
subst 14428 14430 13896 14505 14508
subst 13892 14403 14198 14426 14509
subst 13892 14198 13898 14402 14510
subst 13892 13898 13900 14196 14511
subst 13880 113 17 13888 14512
subst 13868 13362 294 13874 14513
mp 13862 13863 14514
intro 14515
mp 13859 329 14516
intro 14517
gen 14518
mp 116 329 14519
intro 14520
dne 14521
intro 14522
mp 13268 14523 13834
mp 13854 329 14524
intro 14525
gen 14526
mp 249 329 14527
intro 14528
dne 14529
intro 14530
intro 14531
gen 14532
gen 14533
gen 14534
gen 14535
mp 266 13849 14536
intro 14537
imp 132 89
= 113 127
imp 14540 89
all 14541
imp 14542 89
imp 13241 89
+ 233 232
+ 236 235
= 14545 14546
spec 186 1 329
mp 180 14548 329
+ 127 181
= 14550 294
* 112 181
+ 14552 13734
+ 208 13734
= 14553 14554
= 14552 208
* 127 181
= 14557 14552
imp 14558 13162
* 294 181
= 14560 209
= 294 5
imp 14561 14562
all 14563
spec 217 112 329
spec 14564 17 14565
spec 14559 1 14566
= 13283 220
= 13282 219
imp 14568 14569
* 294 156
+ 14571 1
= 14572 8
= 14571 5
imp 14573 14574
all 14575
spec 40 14552 329
spec 14576 208 14577
spec 14570 13734 14578
mp 14555 14579 329
mp 14556 14567 14580
intro 14581
+ 13026 13341
+ 13282 14583
= 14584 1
* 112 14550
+ 251 14586
+ 294 6
* 127 14588
+ 13026 14589
= 14590 1
* 17 14550
+ 13064 14592
* 112 14588
+ 13341 14594
= 14595 1
+ 17 13734
+ 233 14597
+ 219 14583
= 1 14599
= 14599 1
+ 13731 13734
spec 13745 13734 13746
+ 1 14583
= 14599 14604
refl 14554
law 14606
subst 14605 208 13731 13784 14607
subst 14601 14602 14598 14603 14608
subst 14600 14554 14598 14609 14607
+ 233 13381
+ 13064 14611
+ 112 13026
+ 232 14613
+ 13341 14614
= 14615 1
+ 13064 13381
+ 233 14617
+ 13341 14613
+ 232 14619
= 14620 13619
= 14619 1
+ 17 13274
+ 112 13342
= 14624 113
spec 14350 251 14351
refl 14623
law 14627
subst 14625 13274 13734 14626 14628
+ 13341 113
+ 112 13941
= 14630 14631
spec 14326 17 14327
spec 14632 251 14633
subst 14622 14623 14597 14629 14634
refl 14618
law 14636
subst 14621 14617 14597 14635 14637
+ 13341 13619
+ 232 13941
= 14639 14640
spec 14326 233 14327
spec 14641 13381 14642
subst 14616 14618 14598 14638 14643
= 14595 13941
= 14594 1
+ 51 4168
* 17 14647
+ 5 294
+ 51 14649
* 112 14650
= 14651 1
+ 233 251
+ 17 14653
spec 13674 251 13675
* 17 4168
+ 13438 14656
* 112 14649
+ 13679 14658
= 14659 1
+ 17 14656
+ 112 14658
= 14662 113
= 14658 1
+ 70 251
+ 135 13026
+ 1 13026
= 14666 14667
refl 14665
law 14669
subst 14668 70 233 13692 14670
spec 13458 127 13701
subst 14664 14665 14653 14671 14672
refl 14661
law 14674
subst 14663 14656 14653 14673 14675
+ 1 14658
= 14659 14677
refl 14657
law 14679
subst 14678 13438 17 13709 14680
subst 14660 14661 14654 14676 14681
spec 13716 4168 13717
subst 14652 14657 14654 14682 14683
subst 14652 14654 14611 14655 14684
= 14594 4019
= 14588 1
+ 294 4794
= 14688 1
+ 51 13944
= 14690 666
spec 4198 1 4199
refl 13494
law 14693
subst 14691 128 4168 14692 14694
spec 14150 1 14157
subst 14689 13494 14647 14695 14696
= 14588 4196
refl 14550
law 14699
subst 14698 181 666 13528 14700
subst 14687 13493 14647 14697 14701
refl 14592
law 14703
subst 14686 14550 14647 14702 14704
subst 14646 14648 14611 14685 14705
refl 14593
law 14707
subst 14645 14592 14611 14706 14708
subst 14596 14612 14598 14644 14709
subst 14596 14598 14554 14610 14710
+ 13026 3973
+ 13341 4019
= 14712 14713
= 1 14588
subst 14715 14550 294 329 14700
subst 14714 294 14550 14716 329
subst 14591 14593 14554 14711 14717
+ 251 13611
+ 235 14719
= 1 14590
+ 235 13611
+ 251 14722
+ 254 1
+ 13026 14724
+ 254 14256
= 14725 14726
+ 13121 8
+ 13121 1
+ 5 14729
= 14728 14730
all 14731
spec 34 251 329
spec 14732 235 14733
spec 14727 13611 14734
= 14590 14256
= 14589 1
* 112 14647
* 127 14650
= 14739 1
+ 235 13064
+ 112 14741
+ 127 14724
+ 254 128
= 14743 14744
spec 13499 235 13500
spec 14745 13064 14746
* 112 4168
+ 13679 14748
* 127 14649
+ 14049 14750
= 14751 1
+ 112 14748
+ 127 14750
= 14754 128
= 14750 1
+ 4019 13064
+ 4027 13341
= 14758 13999
spec 14058 1 14059
refl 14757
law 14761
subst 14759 4019 235 14760 14762
spec 14070 1 14071
spec 13698 127 14764
subst 14756 14757 14741 14763 14765
refl 14753
law 14767
subst 14755 14748 14741 14766 14768
+ 1 14750
= 14751 14770
refl 14749
law 14772
subst 14771 13679 112 14080 14773
subst 14752 14753 14742 14769 14774
spec 14087 4168 14088
subst 14740 14749 14742 14775 14776
subst 14740 14742 14722 14747 14777
= 14589 3973
refl 14586
law 14780
subst 14779 14550 14647 14702 14781
subst 14737 14738 14722 14778 14782
refl 14587
law 14784
subst 14736 14586 14722 14783 14785
subst 14591 14723 14720 14735 14786
subst 14721 14587 14720 14787 14785
+ 235 112
+ 14789 13734
+ 254 127
+ 14791 14583
= 14792 1
+ 235 13738
+ 127 14583
+ 254 14795
= 14796 14724
+ 127 14256
+ 13026 128
= 14798 14799
spec 13499 251 13500
spec 14800 13064 14801
refl 14794
law 14803
subst 14797 13738 14719 14802 14804
+ 14791 1
= 14806 14744
+ 6280 5
+ 14808 1
+ 6280 8
= 14809 14810
all 14811
spec 23 235 329
spec 14812 112 14813
spec 14807 13734 14814
subst 14793 14794 14720 14805 14815
= 14584 14604
= 13282 1
* 127 4794
= 14819 1
+ 112 235
spec 4169 235 4170
+ 14049 4027
= 14823 1
+ 112 4019
+ 127 4027
= 14826 128
refl 14825
law 14828
subst 14827 4019 235 14760 14829
+ 1 4027
= 14823 14831
refl 13715
law 14833
subst 14832 13679 112 14080 14834
subst 14824 14825 14821 14830 14835
spec 14087 1 14088
subst 14820 13715 14821 14836 14837
subst 14820 14821 14789 14822 14838
= 13282 3973
refl 14552
law 14841
subst 14840 181 666 13528 14842
subst 14818 13714 14789 14839 14843
refl 14553
law 14845
subst 14817 14552 14789 14844 14846
subst 14585 14790 14720 14816 14847
subst 14585 14720 14587 14788 14848
subst 14585 14587 14554 14718 14849
mp 14555 14582 14850
intro 14851
= 4196 291
= 1 6
subst 13044 5 181 329 13046
refl 181
law 14856
subst 14854 181 5 14855 14857
subst 14853 5 181 14858 329
mp 14551 14852 14859
mp 230 329 14860
intro 14861
gen 14862
mp 184 14549 14863
intro 14864
dne 14865
intro 14866
= 112 127
= 127 1
= 127 128
= 1 5
refl 1
law 14872
subst 14871 1 0 329 14873
= 1 10358
refl 13812
law 14876
subst 14875 13812 112 13817 14877
subst 14870 0 1 14874 14878
subst 14869 113 127 329 14879
mp 14868 329 14880
intro 14881
mp 180 14867 14882
mp 37 329 14883
intro 14884
gen 14885
mp 14542 329 14886
intro 14887
dne 14888
intro 14889
+ 232 251
= 14891 1
+ 255 254
= 1 14893
+ 255 1
+ 1 255
= 14895 14896
spec 15 236 329
spec 14897 235 14898
refl 14546
law 14900
subst 14894 14546 237 14899 14901
subst 13034 237 14546 14902 329
= 1 252
= 13392 13448
spec 15 232 329
spec 14905 233 14906
refl 234
law 14908
subst 14904 234 14545 14907 14909
subst 14892 234 14546 14903 14910
mp 14547 14890 14911
intro 14912
subst 13881 17 112 329 13887
mp 230 329 14914
intro 14915
mp 14544 14913 14916
intro 14917
= 4196 5
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
= 8 294
imp 14924 89
all 14925
imp 14926 89
imp 14923 14927
spec 194 112 329
spec 14928 17 14929
mp 14539 14930 329
mp 14543 14918 14931
mp 104 329 14932
intro 14933
+ 294 181
= 14935 127
+ 13026 6280
+ 208 14937
+ 14552 14937
= 14938 14939
= 208 14552
= 14552 14557
imp 14942 14868
= 14557 209
= 127 5
imp 14944 14945
all 14946
spec 217 17 329
spec 14947 112 14948
spec 14943 1 14949
= 220 13283
= 219 13282
imp 14951 14952
= 13315 8
= 13306 5
imp 14954 14955
all 14956
spec 40 208 329
spec 14957 14552 14958
spec 14953 14937 14959
mp 14940 14960 329
mp 14941 14950 14961
subst 13881 17 112 14962 13887
intro 14963
+ 13121 6285
+ 219 14965
= 14966 1
* 17 14935
+ 13026 14968
+ 291 6
* 112 14970
+ 13121 14971
= 14972 1
* 112 14935
+ 6280 14974
* 127 14970
+ 6285 14976
= 14977 1
+ 6280 14613
+ 235 14979
+ 13282 14965
= 1 14981
= 14981 1
+ 6280 13026
+ 14789 14984
+ 6285 13121
+ 14791 14986
= 14987 1
+ 112 14984
+ 235 14989
+ 127 14986
+ 254 14991
= 14992 14724
+ 127 6392
+ 6285 128
= 14994 14995
spec 13499 6280 13500
spec 14996 13026 14997
refl 14990
law 14999
subst 14993 14989 14979 14998 15000
spec 14807 14984 14814
subst 14988 14990 14980 15001 15002
+ 14789 14937
+ 14791 14965
= 15005 14806
+ 1 13121
= 14729 15007
spec 15 13026 329
spec 15008 6280 15009
refl 15004
law 15011
subst 15006 14937 14984 15010 15012
+ 1 14965
= 14981 15014
refl 14939
law 15016
subst 15015 14552 14789 14844 15017
subst 14983 15004 14985 15013 15018
subst 14983 14985 14980 15003 15019
subst 14982 14939 14980 15020 15017
+ 235 14613
+ 6280 15022
+ 6285 14724
+ 254 6392
= 15024 15025
+ 6318 8
+ 6318 1
+ 5 15028
= 15027 15029
all 15030
spec 34 6280 329
spec 15031 235 15032
spec 15026 14613 15033
= 14977 6392
= 14976 1
+ 51 4197
* 112 15037
+ 5 291
+ 51 15039
* 127 15040
= 15041 1
+ 235 13026
+ 112 15043
spec 14745 13026 14746
* 112 4197
+ 13679 15046
* 127 15039
+ 14049 15048
= 15049 1
+ 112 15046
+ 127 15048
= 15052 128
= 15048 1
+ 4019 13026
+ 4027 13121
= 15056 15007
refl 15055
law 15058
subst 15057 4019 235 14760 15059
spec 13698 294 14764
subst 15054 15055 15043 15060 15061
refl 15051
law 15063
subst 15053 15046 15043 15062 15064
+ 1 15048
= 15049 15066
refl 15047
law 15068
subst 15067 13679 112 14080 15069
subst 15050 15051 15044 15065 15070
spec 14087 4197 14088
subst 15042 15047 15044 15071 15072
subst 15042 15044 15022 15045 15073
= 14976 3973
= 14970 1
+ 291 4794
= 15077 1
+ 291 5
+ 51 15079
= 15080 666
+ 1 291
= 14152 15082
spec 15 294 329
spec 15083 1 15084
refl 14149
law 15086
subst 15081 4196 4197 15085 15087
+ 291 666
+ 51 14152
= 15089 15090
+ 298 8
+ 298 1
+ 5 15093
= 15092 15094
all 15095
spec 34 294 329
spec 15096 51 15097
spec 15091 1 15098
subst 15078 14149 15037 15088 15099
= 14970 14152
refl 14935
law 15102
subst 15101 181 666 13528 15103
subst 15076 14148 15037 15100 15104
refl 14974
law 15106
subst 15075 14935 15037 15105 15107
subst 15036 15038 15022 15074 15108
refl 14975
law 15110
subst 15035 14974 15022 15109 15111
subst 14978 15023 14980 15034 15112
subst 14978 14980 14939 15021 15113
+ 13121 4019
+ 6285 3973
= 15115 15116
= 1 14970
subst 15118 14935 127 329 15103
subst 15117 127 14935 15119 329
subst 14973 14975 14939 15114 15120
+ 17 14984
+ 233 15122
= 1 14972
+ 17 6280
+ 233 15125
+ 13026 15126
+ 112 6285
+ 232 15128
+ 13121 15129
= 15130 1
+ 13026 15125
+ 233 15132
+ 13121 15128
+ 232 15134
= 15135 13619
= 15134 1
+ 17 14937
+ 112 14965
= 15139 113
refl 15138
law 15141
subst 15140 14937 14984 15010 15142
+ 13121 113
+ 112 14729
= 15144 15145
* 294 298
+ 15147 8
+ 15147 1
+ 5 15149
= 15148 15150
all 15151
spec 34 13026 329
spec 15152 17 15153
spec 15146 6280 15154
subst 15137 15138 15122 15143 15155
refl 15133
law 15157
subst 15136 15132 15122 15156 15158
+ 13121 13619
+ 232 14729
= 15160 15161
spec 15152 233 15153
spec 15162 15125 15163
subst 15131 15133 15123 15159 15164
= 14972 14729
= 14971 1
* 17 15037
* 112 15040
= 15169 1
+ 233 6280
+ 17 15171
spec 13674 6280 13675
* 17 4197
+ 13438 15174
* 112 15039
+ 13679 15176
= 15177 1
+ 17 15174
+ 112 15176
= 15180 113
= 15176 1
+ 70 6280
+ 135 6285
= 15184 6393
refl 15183
law 15186
subst 15185 70 233 13692 15187
spec 13458 294 13701
subst 15182 15183 15171 15188 15189
refl 15179
law 15191
subst 15181 15174 15171 15190 15192
+ 1 15176
= 15177 15194
refl 15175
law 15196
subst 15195 13438 17 13709 15197
subst 15178 15179 15172 15193 15198
spec 13716 4197 13717
subst 15170 15175 15172 15199 15200
subst 15170 15172 15126 15173 15201
= 14971 4019
refl 14968
law 15204
subst 15203 14935 15037 15105 15205
subst 15167 15168 15126 15202 15206
refl 14969
law 15208
subst 15166 14968 15126 15207 15209
subst 14973 15127 15123 15165 15210
subst 15124 14969 15123 15211 15209
+ 13731 14984
spec 13745 14984 13746
+ 13731 14937
+ 13733 14965
= 15216 13744
refl 15215
law 15218
subst 15217 14937 14984 15010 15219
= 14966 15014
refl 14938
law 15222
subst 15221 208 13731 13784 15223
subst 14967 15215 15213 15220 15224
subst 14967 15213 15123 15214 15225
subst 14967 15123 14969 15212 15226
subst 14967 14969 14939 15121 15227
mp 14940 14964 15228
intro 15229
= 14152 294
subst 15231 5 181 14858 329
mp 14936 15230 15232
mp 230 329 15233
intro 15234
gen 15235
mp 184 14549 15236
intro 15237
dne 15238
intro 15239
= 294 1
= 294 4196
subst 15242 0 1 14874 10365
subst 15241 128 112 329 15243
mp 13162 329 15244
intro 15245
mp 180 15240 15246
mp 37 329 15247
intro 15248
gen 15249
mp 131 329 15250
intro 15251
dne 15252
mp 104 329 15253
intro 15254
mp 14539 14934 15255
intro 15256
dne 15257
intro 15258
intro 15259
gen 15260
gen 15261
gen 15262
gen 15263
mp 244 14538 15264
intro 15265
imp 117 89
imp 13246 13228
spec 110 17 329
spec 15268 5 15269
imp 14556 230
spec 14947 5 14948
spec 15271 1 15272
+ 221 1
= 15274 219
imp 15275 89
all 15276
imp 15277 89
= 13315 5
imp 15279 89
all 15280
imp 15281 89
= 8 13306
imp 15283 89
all 15284
imp 15285 89
imp 15286 13756
imp 15282 15287
spec 202 208 329
spec 15288 209 15289
mp 225 15290 329
= 7 6
imp 15292 89
all 15293
imp 15294 89
= 25 112
imp 15296 89
all 15297
imp 15298 89
+ 13309 1
= 15300 4027
imp 15301 89
all 15302
imp 15303 89
imp 174 15304
imp 14543 15305
= 128 294
imp 15307 89
all 15308
imp 15309 89
= 134 391
imp 15311 89
all 15312
imp 15313 89
imp 108 15314
imp 15310 15315
all 15316
= 4196 112
imp 15318 89
all 15319
imp 15320 89
+ 385 1
= 15322 135
imp 15323 89
all 15324
imp 15325 89
imp 108 15326
imp 15321 15327
all 15328
all 15329
spec 144 5 329
spec 15330 17 15331
spec 15317 181 15332
spec 15306 181 15333
imp 13228 89
= 8 127
imp 15336 89
all 15337
imp 15338 89
imp 15335 15339
spec 194 17 329
spec 15340 5 15341
mp 15267 15342 329
mp 15299 15334 15343
spec 92 181 329
mp 15295 15344 15345
mp 15278 15291 15346
mp 210 15273 15347
mp 37 15270 15348
mp 117 329 15349
intro 15350
mp 117 329 329
intro 15352
mp 15267 15351 15353
intro 15354
dne 15355
intro 15356
gen 15357
gen 15358
gen 15359
mp 229 15266 15360
intro 15361
= 209 208
imp 14941 13241
imp 14543 15364
= 14552 209
= 112 5
imp 15366 15367
imp 13224 15368
all 15369
spec 214 5 329
spec 15370 17 15371
spec 15365 1 15372
mp 15299 15373 15343
= 1 219
subst 15375 208 209 329 13782
mp 15363 15374 15376
subst 13044 5 17 15377 13046
mp 37 329 15378
intro 15379
imp 132 15271
imp 13298 14946
all 15382
spec 214 17 329
spec 15383 5 15384
spec 15381 1 15385
mp 117 15386 329
mp 210 15387 329
mp 37 329 15388
intro 15389
mp 15267 15380 15390
intro 15391
dne 15392
intro 15393
gen 15394
gen 15395
gen 15396
mp 218 15362 15397
intro 15398
= 13860 0
subst 14869 113 17 329 14879
intro 15401
+ 64 1
= 15403 0
= 13389 0
imp 15405 179
spec 206 64 329
spec 15406 1 15407
+ 236 5
= 15409 1
= 1 13865
mulS 1 5
law 15412
subst 15411 13860 15403 15413 14421
subst 15410 13860 0 329 15414
mp 15404 15408 15415
mp 179 15402 15416
intro 15417
+ 219 13860
+ 219 0
= 15419 15420
= 14427 13512
= 13865 0
imp 15422 15423
* 17 245
+ 1 15425
= 15426 13
= 15425 5
imp 15427 15428
all 15429
spec 46 13860 329
spec 15430 0 15431
spec 15424 219 15432
+ 13306 13865
= 15434 1
* 113 6
* 319 156
= 15437 1
= 13309 1
+ 13306 0
= 1 15440
add0 219
law 15442
refl 15420
law 15444
subst 15441 15420 219 15443 15445
= 1 13306
refl 219
law 15448
subst 15447 219 221 329 15449
subst 15439 219 15420 15446 15450
* 1 156
= 15437 15452
refl 15436
law 15454
subst 15453 113 17 329 15455
subst 15438 221 15420 15451 15456
+ 64 13733
+ 1 15458
= 1 15437
* 13419 4794
* 4182 14140
= 15462 1
+ 14197 13733
+ 14203 1
+ 5 13389
= 15465 15466
spec 22 64 7900
spec 15467 13733 15468
+ 14407 13757
* 127 14140
+ 14408 15471
= 15472 1
+ 14197 13757
+ 14203 15471
= 15475 15465
= 15471 1
+ 112 232
spec 4169 232 4170
+ 14049 133
= 15480 1
+ 127 133
= 15482 128
refl 13766
law 15484
subst 15483 135 232 14060 15485
+ 1 133
= 15480 15487
refl 13763
law 15489
subst 15488 13679 112 14080 15490
subst 15481 13766 15478 15486 15491
spec 14087 5 14088
subst 15477 13763 15478 15492 15493
subst 15477 15478 13733 15479 15494
refl 15474
law 15496
subst 15476 13757 13733 15495 15497
+ 1 15471
= 15472 15499
refl 15470
law 15501
subst 15500 14407 14197 14418 15502
subst 15473 15474 15464 15498 15503
spec 14131 4794 14132
subst 15463 15470 15464 15504 15505
subst 15463 15464 15459 15469 15506
* 13419 6
* 4182 156
= 15509 14129
refl 15508
law 15511
subst 15510 6 4794 14180 15512
subst 15453 113 13419 13489 15455
subst 15438 15508 15461 15513 15514
subst 15438 15461 15459 15507 15515
subst 15460 15436 15459 15516 15455
+ 13733 14197
+ 251 127
+ 15519 14203
= 15520 1
+ 64 112
+ 1 15522
+ 232 15523
+ 236 127
+ 5 15525
+ 251 15526
= 15527 1
+ 232 15522
+ 1 15529
+ 251 15525
+ 5 15531
= 15532 8
spec 14255 112 14261
refl 15530
law 15535
subst 15533 15529 15458 15534 15536
spec 14267 15522 14268
subst 15528 15530 15459 15537 15538
+ 112 14197
+ 232 15540
+ 127 14203
+ 251 15542
= 15543 13392
= 15542 1
+ 112 64
+ 1 15546
+ 127 236
+ 5 15548
= 15549 8
spec 4169 64 4170
refl 15547
law 15552
subst 15550 15546 15522 15551 15553
spec 13628 64 14297
subst 15545 15547 15523 15554 15555
refl 15541
law 15557
subst 15544 15540 15523 15556 15558
+ 15519 1
= 15560 14045
spec 13961 112 13962
spec 15561 14197 15562
subst 15521 15541 15524 15559 15563
subst 15521 15524 15459 15539 15564
+ 13733 13860
+ 15519 13865
= 15567 15560
refl 15566
law 15569
subst 15568 13860 14197 14423 15570
= 15434 14427
= 13306 1
= 13306 3973
subst 15574 6 4794 14180 15449
subst 15573 13757 13733 15495 15575
refl 15419
law 15577
subst 15572 219 13733 15576 15578
subst 15435 15566 15518 15571 15579
subst 15435 15518 15459 15565 15580
subst 15435 15459 15436 15517 15581
subst 15435 15436 15420 15457 15582
mp 15421 15433 15583
mp 15400 15418 15584
mp 230 329 15585
intro 15586
gen 15587
mp 116 329 15588
intro 15589
dne 15590
intro 15591
intro 15592
gen 15593
gen 15594
gen 15595
mp 215 15399 15596
intro 15597
+ 5 181
= 15599 0
= 181 0
imp 15600 15601
imp 205 15602
all 15603
= 13512 0
= 0 0
imp 15605 15606
ind 205
refl 0
law 15609
intro 15610
mp 15607 15608 15611
= 9 0
nz 8
law 15614
s 18
= 15616 1
+ 17 6
= 1 15618
addS 5 1
law 15620
refl 15599
law 15622
subst 15619 15599 9 15621 15623
subst 15617 15599 0 329 15624
mp 15613 15615 15625
intro 15626
dne 15627
intro 15628
intro 15629
gen 15630
mp 15604 15612 15631
gen 15632
mp 207 15598 15633
intro 15634
= 157 17
imp 15636 89
all 15637
imp 15638 89
spec 169 5 329
= 246 17
imp 15641 89
all 15642
imp 15643 89
imp 108 13020
imp 15644 15645
= 13057 17
imp 15647 89
all 15648
imp 15649 89
imp 108 13245
imp 15650 15651
all 15652
spec 125 6 329
spec 15653 1 15654
spec 15646 5 15655
mp 175 13025 329
mp 174 15656 15657
mp 192 15658 329
mp 15639 15640 15659
intro 15660
dne 15661
intro 15662
intro 15663
gen 15664
gen 15665
mp 203 15635 15666
intro 15667
= 13057 112
imp 15669 89
all 15670
imp 15671 89
spec 15670 1 329
+ 127 17
= 1 15674
refl 146
law 15676
subst 15675 146 17 329 15677
subst 13881 17 146 15678 13887
= 13792 128
subst 13363 13267 13420 13530 13365
subst 13794 13420 13267 15681 13831
subst 15680 181 5 14855 15682
subst 13794 146 17 15679 15683
mp 15641 15673 15684
intro 15685
mp 15672 329 15686
intro 15687
gen 15688
mp 184 14549 15689
intro 15690
dne 15691
mp 15644 329 15692
intro 15693
= 112 113
= 1 13812
add0 17
law 15697
refl 14166
law 15699
subst 15696 14166 17 15698 15700
subst 15695 0 1 14874 15701
subst 13246 25 5 329 15702
mp 37 329 15703
intro 15704
dne 15705
mp 15644 329 15706
intro 15707
mp 180 15694 15708
intro 15709
dne 15710
mp 15644 329 15711
intro 15712
gen 15713
mp 107 329 15714
intro 15715
dne 15716
intro 15717
intro 15718
gen 15719
gen 15720
mp 199 15668 15721
intro 15722
imp 174 89
= 8 156
imp 15725 89
all 15726
imp 15727 89
imp 15724 15728
all 15729
imp 194 15730
all 15731
imp 97 89
imp 204 89
all 15734
imp 15735 89
imp 15733 15736
all 15737
ind 194
spec 97 1 329
mp 97 329 15740
intro 15741
dne 15742
intro 15743
gen 15744
mp 15738 15739 15745
= 25 245
imp 15747 89
all 15748
imp 15749 89
= 8 13056
imp 15751 89
all 15752
imp 15753 89
= 8 112
imp 15755 89
all 15756
imp 15757 89
spec 163 1 329
spec 162 17 15759
imp 121 89
spec 15340 1 329
= 13057 6
imp 15763 89
all 15764
imp 15765 89
imp 13228 15766
spec 163 17 329
spec 15767 1 15768
mp 121 15769 329
subst 13245 181 5 14855 15770
mp 15644 329 15771
intro 15772
mp 15761 15762 15773
mp 15758 15760 15774
subst 15754 181 5 14855 15775
mp 15750 329 15776
intro 15777
gen 15778
mp 184 14549 15779
intro 15780
dne 15781
mp 15728 329 15782
intro 15783
= 8 245
imp 15785 89
all 15786
imp 15787 89
spec 97 6 329
subst 15788 0 1 14874 15789
mp 15728 329 15790
intro 15791
mp 180 15784 15792
intro 15793
dne 15794
intro 15795
gen 15796
intro 15797
gen 15798
mp 15732 15746 15799
mp 195 15723 15800
intro 15801
imp 15601 89
= 6 181
imp 15804 89
all 15805
imp 15806 89
imp 15803 15807
imp 186 15808
all 15809
imp 15606 89
= 0 181
imp 15812 89
all 15813
imp 15814 89
imp 15811 15815
ind 186
mp 15606 329 15610
intro 15818
dne 15819
intro 15820
mp 15816 15817 15821
= 181 181
spec 15805 1 329
mp 15823 15824 14857
intro 15825
intro 15826
intro 15827
gen 15828
mp 15810 15822 15829
mp 187 15802 15830
intro 15831
mp 174 15656 329
spec 110 1 329
spec 109 5 15834
mp 14871 15835 13047
mp 192 15833 15836
mp 15639 15640 15837
intro 15838
intro 15839
gen 15840
gen 15841
mp 178 15832 15842
intro 15843
nz 1
law 15845
= 15599 13514
+ 1 6
= 15848 13512
= 6 0
imp 15849 15850
+ 1 156
= 15852 13
= 156 5
imp 15853 15854
all 15855
spec 46 181 329
spec 15856 0 15857
spec 15851 5 15858
= 15618 1
+ 156 5
= 15861 1
= 1 14166
refl 13514
law 15864
subst 15863 13514 5 14170 15865
subst 15862 5 13514 15866 329
+ 51 13
= 1 15861
+ 14140 5
= 15870 1
+ 51 18
= 15872 666
spec 13564 1 13565
refl 5051
law 15875
subst 15873 8 13 15874 15876
+ 14140 1
+ 51 25
= 15878 15879
spec 5053 5 5054
spec 15880 1 15881
subst 15871 5051 15868 15877 15882
= 15861 13
refl 7
law 15885
subst 15884 6 4794 14180 15886
subst 15862 5050 15868 15883 15887
subst 15869 7 15868 15888 15886
+ 5 666
+ 17 4794
= 15891 1
+ 17 666
= 15893 15879
spec 13432 51 13433
spec 15894 1 15895
subst 15892 5051 15868 15877 15896
= 15618 25
subst 15898 181 666 13528 15623
subst 15860 15890 15868 15897 15899
subst 15860 15868 7 15889 15900
subst 15860 7 13514 15867 15901
mp 15847 15859 15902
mp 15601 15846 15903
mp 89 329 15904
intro 15905
gen 15906
mp 167 329 15907
intro 15908
dne 15909
intro 15910
gen 15911
mp 170 15844 15912
intro 15913
= 246 156
imp 15915 89
all 15916
imp 15917 89
spec 15916 1 329
+ 245 5
= 15920 181
= 1 146
refl 25
law 15923
subst 15922 25 5 329 15924
subst 13044 5 25 15925 13046
= 15920 1
+ 51 42
s 25
s 146
= 1 15930
= 15930 1
+ 42 51
+ 5 112
+ 15934 51
= 15935 1
+ 1 14140
= 15890 5051
spec 34 1 329
spec 33 51 15939
spec 15938 17 15940
+ 1 14163
+ 5 13807
= 15943 8
spec 13760 51 13761
refl 15942
law 15946
subst 15944 14163 14140 15945 15947
+ 15934 1
= 15949 13430
spec 22 17 7900
spec 15950 51 15951
subst 15936 15942 15937 15948 15952
subst 15936 15937 15928 15941 15953
s 42
= 1 15935
+ 42 0
s 15957
+ 15934 0
s 15959
= 15960 181
add0 42
law 15962
refl 15958
law 15964
subst 15961 15957 42 15963 15965
addS 42 0
law 15967
subst 15936 15958 15955 15966 15968
refl 15933
law 15970
subst 15956 15933 15955 15969 15971
= 15930 181
spec 13760 1 13761
refl 15929
law 15975
subst 15973 25 42 15974 15976
subst 15932 15955 15933 15972 15977
subst 15932 15933 15928 15954 15978
subst 15931 15929 15928 15979 15976
+ 13795 5
= 15981 1
+ 51 146
= 15983 666
refl 15879
law 15985
subst 15984 25 42 15974 15986
= 13796 13486
spec 5053 17 5054
spec 15988 1 15989
subst 15982 15879 15928 15987 15990
= 15920 13
= 245 1
= 1 13807
= 13807 1
= 13813 181
refl 14167
law 15997
subst 15996 14166 17 15698 15998
addS 17 0
law 16000
subst 15995 14167 156 15999 16001
refl 14163
law 16003
subst 15994 14163 156 16002 16004
subst 15993 14163 14140 15945 16005
refl 157
law 16007
subst 15992 156 14140 16006 16008
subst 15927 15878 15928 15991 16009
subst 15927 15928 15929 15980 16010
subst 15921 25 5 15926 16011
mp 158 15919 16012
intro 16013
mp 15918 329 16014
intro 16015
gen 16016
mp 107 329 16017
intro 16018
dne 16019
intro 16020
gen 16021
gen 16022
mp 164 15914 16023
intro 16024
spec 130 1 329
+ 113 5
= 16027 18
= 13642 113
= 319 112
imp 16029 16030
+ 464 1
= 16032 8
= 464 5
imp 16033 16034
all 16035
spec 40 113 329
spec 16036 17 16037
spec 16031 5 16038
+ 319 17
= 16040 1
+ 1 15934
+ 15674 5
= 1 16043
= 16043 1
+ 17 127
+ 16046 5
= 16047 1
+ 5 13419
spec 13432 1 13433
spec 32 112 16050
+ 17 319
= 16052 25
refl 13430
law 16054
subst 16053 113 13419 13489 16055
+ 16046 1
+ 17 128
= 16057 16058
spec 13397 112 13398
spec 16059 1 16060
subst 16048 13430 16049 16056 16061
subst 16048 16049 16042 16051 16062
= 16043 13
spec 4169 5 4170
refl 147
law 16066
subst 16064 146 15934 16065 16067
subst 16045 15949 16042 16063 16068
subst 16044 147 16042 16069 16067
+ 13419 5
+ 4182 17
= 16072 1
+ 1 146
+ 5 15674
= 16075 8
refl 16074
law 16077
subst 16076 146 15934 16065 16078
+ 4182 1
= 16080 13627
spec 22 112 7900
spec 16081 5 16082
subst 16073 16074 16042 16079 16083
= 16040 42
refl 16027
law 16086
subst 16085 113 13419 13489 16087
subst 16041 16071 16042 16084 16088
subst 16041 16042 147 16070 16089
subst 16041 147 18 329 16090
mp 16028 16039 16091
mp 114 16026 16092
intro 16093
mp 132 329 16094
intro 16095
gen 16096
mp 150 329 16097
intro 16098
dne 16099
intro 16100
gen 16101
gen 16102
gen 16103
mp 155 16025 16104
intro 16105
* 294 112
+ 16107 1
= 16108 133
imp 16109 89
all 16110
imp 16111 89
* 291 127
+ 16113 1
= 16114 16107
imp 16115 89
all 16116
imp 16117 89
+ 232 3973
+ 16107 16119
= 16120 133
spec 16116 16119 329
+ 251 64
+ 16113 16123
= 16124 235
+ 291 17
= 1 16126
refl 13944
law 16128
subst 16127 13944 127 329 16129
subst 10359 127 13944 16130 10367
* 16126 5
+ 251 16132
+ 16113 16133
* 16126 1
= 16134 16135
= 16134 1
+ 232 13026
+ 13172 16138
+ 64 16139
* 13944 113
* 16126 319
= 1 16142
= 16142 1
* 14649 13419
+ 17 291
* 16146 4182
= 16147 1
+ 13172 13026
+ 13425 16149
+ 236 251
+ 6279 13121
+ 16151 16152
= 16153 1
+ 232 16149
+ 64 16155
+ 251 16152
+ 236 16157
= 16158 13389
+ 6279 1
+ 251 16160
+ 6279 13392
= 16161 16162
spec 14259 13172 14260
spec 16163 13026 16164
refl 16156
law 16166
subst 16159 16155 16139 16165 16167
+ 16151 1
= 16169 14254
spec 13411 232 13412
spec 16170 16149 16171
subst 16154 16156 16140 16168 16172
* 294 13419
+ 13436 16174
* 291 4182
+ 13439 16176
= 16177 1
+ 13425 16174
+ 16151 16176
= 16180 16169
= 16176 1
+ 3942 16107
+ 386 16113
= 16184 1
+ 13172 16107
+ 6279 16113
= 16187 16160
spec 6249 112 6250
refl 16186
law 16190
subst 16188 16107 13026 16189 16191
+ 1 16113
= 16184 16193
spec 6249 1 6250
refl 16183
law 16196
subst 16194 3942 13172 16195 16197
subst 16185 16186 16149 16192 16198
* 291 8
+ 386 6184
= 16200 16201
* 298 8
* 298 5
+ 16204 6155
= 16203 16205
all 16206
spec 74 294 329
spec 16207 1 16208
spec 16202 112 16209
subst 16182 16183 16149 16199 16210
refl 16179
law 16212
subst 16181 16174 16149 16211 16213
+ 1 16176
= 16177 16215
refl 16175
law 16217
subst 16216 13436 13425 13463 16218
subst 16178 16179 16150 16214 16219
* 16146 1
+ 70 6184
= 16221 16222
spec 4191 294 4192
spec 16223 13419 16224
subst 16148 16175 16150 16220 16225
subst 16148 16150 16140 16173 16226
* 14649 113
* 16146 319
= 16229 16221
refl 16228
law 16231
subst 16230 113 13419 13489 16232
* 1 319
= 16142 16234
spec 15083 5 15084
refl 16141
law 16237
subst 16235 13944 14649 16236 16238
subst 16144 16228 16145 16233 16239
subst 16144 16145 16140 16227 16240
subst 16143 16141 16140 16241 16238
+ 13172 232
+ 64 16243
+ 13026 16244
+ 6279 251
+ 236 16246
+ 13121 16247
= 16248 1
+ 13026 16243
+ 64 16250
+ 13121 16246
+ 236 16252
= 16253 13389
= 16252 1
+ 13026 232
+ 13172 16256
+ 13121 251
+ 6279 16258
= 16259 16160
spec 15008 232 15009
refl 16257
law 16262
subst 16260 16256 16138 16261 16263
+ 13121 16160
+ 6279 14729
= 16265 16266
spec 15152 13172 15153
spec 16267 232 16268
subst 16255 16257 16139 16264 16269
refl 16251
law 16271
subst 16254 16250 16139 16270 16272
+ 13121 13389
+ 236 14729
= 16274 16275
spec 15152 64 15153
spec 16276 16243 16277
subst 16249 16251 16140 16273 16278
* 13944 1
+ 232 16280
+ 13026 16281
+ 13121 16133
= 16283 14729
= 16133 1
+ 64 13172
+ 232 16286
+ 236 6279
+ 251 16288
= 16289 1
+ 232 13172
+ 64 16291
+ 251 6279
+ 236 16293
= 16294 13389
spec 14905 13172 14906
refl 16292
law 16297
subst 16295 16291 16243 16296 16298
spec 14255 13172 14261
subst 16290 16292 16244 16299 16300
= 16133 13392
= 16132 1
* 14649 1
* 16146 5
= 16305 1
+ 59 3942
+ 69 386
= 16308 1
+ 64 3942
+ 236 386
= 16311 13389
refl 16310
law 16313
subst 16312 3942 13172 16195 16314
+ 1 386
= 16308 16316
refl 16307
law 16318
subst 16317 59 64 13452 16319
subst 16309 16310 16286 16315 16320
spec 16223 1 16224
subst 16306 16307 16286 16321 16322
= 16132 64
refl 16280
law 16325
subst 16324 13944 14649 16236 16326
subst 16303 16304 16286 16323 16327
refl 16281
law 16329
subst 16302 16280 16286 16328 16330
subst 16285 16287 16244 16301 16331
refl 16282
law 16333
subst 16284 16281 16244 16332 16334
+ 1 16133
= 16134 16336
+ 16107 16281
refl 16338
law 16339
subst 16337 16107 13026 16189 16340
subst 16137 16282 16245 16335 16341
subst 16137 16245 16140 16279 16342
subst 16137 16140 16141 16242 16343
subst 16136 113 17 13888 16344
subst 16125 13944 127 16131 16345
mp 16121 16122 16346
intro 16347
mp 16118 329 16348
intro 16349
gen 16350
mp 116 329 16351
intro 16352
dne 16353
mp 16112 329 16354
intro 16355
gen 16356
mp 131 329 16357
intro 16358
dne 16359
intro 16360
intro 16361
gen 16362
gen 16363
gen 16364
gen 16365
mp 145 16106 16366
intro 16367
= 13626 17
spec 15319 8 329
+ 294 18
= 16371 1
= 16371 13
= 1 464
refl 319
law 16375
subst 16374 319 112 329 16376
subst 13252 112 319 16377 13254
+ 1 4182
+ 464 5
= 1 16380
= 16380 1
+ 4184 5
= 16383 1
+ 5 4168
spec 32 127 16050
+ 17 13944
= 16387 25
refl 13627
law 16389
subst 16388 128 4168 14692 16390
+ 4184 1
+ 17 4196
= 16392 16393
spec 13397 127 13398
spec 16394 1 16395
subst 16384 13627 16385 16391 16396
subst 16384 16385 16379 16386 16397
= 16380 13
refl 13642
law 16400
subst 16399 319 4182 4200 16401
subst 16382 16080 16379 16398 16402
subst 16381 13642 16379 16403 16401
+ 127 13
+ 5 17
+ 294 16406
= 16407 1
+ 1 319
+ 5 464
= 16410 8
refl 16409
law 16412
subst 16411 319 4182 4200 16413
spec 14155 1 14156
spec 13498 5 16415
subst 16408 16409 16379 16414 16416
= 16371 4196
refl 13626
law 16419
subst 16418 8 13 15874 16420
subst 16372 16405 16379 16417 16421
subst 16372 16379 13642 16404 16422
subst 16373 319 112 16378 16423
subst 16372 113 17 13888 16424
mp 16369 16370 16425
intro 16426
mp 15321 329 16427
intro 16428
gen 16429
mp 116 329 16430
intro 16431
dne 16432
mp 13224 329 16433
intro 16434
gen 16435
mp 116 329 16436
intro 16437
dne 16438
intro 16439
intro 16440
gen 16441
gen 16442
gen 16443
mp 126 16368 16444
intro 16445
= 13514 1
spec 106 0 329
= 14166 1
subst 16449 5 1 329 14170
mp 16447 16448 16450
intro 16451
intro 16452
gen 16453
gen 16454
mp 111 16446 16455
intro 16456
= 13506 181
spec 100 51 329
subst 14854 181 666 13528 14857
subst 13511 666 181 16460 13508
mp 16458 16459 16461
intro 16462
gen 16463
mp 103 16457 16464
intro 16465
spec 95 1 329
spec 3 1 329
mp 3 16467 16468
intro 16469
gen 16470
mp 98 16466 16471
intro 16472
= 13512 1
spec 90 0 329
mp 16474 16475 13518
intro 16476
gen 16477
mp 93 16473 16478
intro 16479
* 69 181
* 17 209
= 16481 16482
imp 84 16483
all 16484
* 59 0
* 5 3752
= 16486 16487
ind 84
* 69 0
= 16490 1
= 0 1
* 5 0
* 17 0
= 16494 70
= 1 16493
mul0 1
law 16497
refl 3752
law 16499
subst 16496 3752 0 16498 16500
refl 16493
law 16502
subst 16495 0 3752 16501 16503
= 1 16494
mul0 5
law 16506
subst 16505 16493 0 16507 16503
subst 16492 16493 16487 16504 16508
mul0 59
law 16510
subst 16491 0 16487 16509 16511
mp 16488 16489 16512
* 112 17
* 16514 6
= 16515 1
+ 82 69
* 16514 5
+ 16518 16514
= 16519 1
+ 83 69
* 112 69
+ 16522 16514
= 16523 1
+ 59 5
* 17 16525
+ 69 17
* 112 16527
= 16528 4019
= 1 221
mulS 5 1
law 16531
subst 16530 209 16525 16532 13587
refl 16526
law 16534
subst 16529 16525 209 16533 16535
= 1 16528
+ 69 1
* 112 16538
+ 16522 4019
= 16539 16540
spec 13699 59 13700
spec 16541 5 16542
subst 16537 16526 16521 16543 16535
subst 16524 16526 16482 16536 16544
+ 1 16514
= 16519 16546
refl 16517
law 16548
subst 16547 82 83 329 16549
subst 16520 16521 16482 16545 16550
mulS 69 1
law 16552
subst 16516 16517 16482 16551 16553
intro 16554
gen 16555
mp 16485 16513 16556
gen 16557
gen 16558
mp 87 16480 16559
intro 16560
* 322 5
= 16562 1
* 1 18
* 5 322
= 16565 1
+ 233 64
+ 232 236
= 16568 1
+ 70 64
+ 135 236
+ 135 1
= 16571 16572
spec 66 1 329
spec 65 5 16574
refl 16570
law 16576
subst 16573 64 59 16575 16577
= 16568 14412
spec 65 17 16574
refl 16567
law 16581
subst 16579 233 70 16580 16582
subst 16569 16570 77 16578 16583
* 5 113
+ 232 59
= 16585 16586
spec 73 17 14109
spec 16587 5 16588
subst 16566 16567 77 16584 16589
* 322 1
* 1 322
= 16591 16592
spec 66 18 329
spec 16593 1 16594
subst 16563 16564 77 16590 16595
gen 16596
gen 16597
gen 16598
mp 81 16561 16599
intro 16600
* 17 15599
+ 69 208
= 16602 16603
imp 72 16604
all 16605
* 5 13512
+ 59 16493
= 16607 16608
ind 72
* 17 13514
= 16611 1
= 69 1
+ 59 0
+ 69 0
= 16615 16538
refl 16614
law 16617
subst 16616 0 16493 16508 16618
= 1 16615
add0 59
law 16621
subst 16620 16614 59 16622 16618
subst 16613 16614 16608 16619 16623
= 16611 70
refl 16607
law 16626
subst 16625 13512 1 13518 16627
subst 16612 59 16608 16624 16628
mp 16609 16610 16629
* 112 15618
= 16631 1
* 17 9
* 112 15616
= 16634 1
+ 68 17
* 112 18
+ 16637 112
= 16638 1
+ 71 17
+ 16514 135
+ 16641 112
= 16642 1
+ 70 17
+ 69 16644
+ 135 112
+ 16514 16646
+ 16514 1
= 16647 16648
mulS 17 1
law 16650
subst 15375 208 16644 16651 13782
refl 16645
law 16653
subst 16649 16644 208 16652 16654
+ 16641 1
+ 16514 16572
= 16656 16657
* 127 112
+ 16659 5
+ 16660 1
+ 16659 8
= 16661 16662
all 16663
spec 23 69 329
spec 16664 70 16665
spec 16658 17 16666
subst 16643 16645 16603 16655 16667
= 16638 13419
refl 16636
law 16670
subst 16669 68 71 329 16671
subst 16639 16640 16603 16668 16672
mulS 17 8
law 16674
subst 16635 16636 16603 16673 16675
= 16631 4019
refl 16602
law 16678
subst 16677 15599 9 15621 16679
subst 16632 16633 16603 16676 16680
intro 16681
gen 16682
mp 16606 16630 16683
gen 16684
gen 16685
mp 75 16601 16686
intro 16687
* 181 5
= 209 16689
imp 65 16690
all 16691
= 3752 48
ind 65
= 16493 1
* 0 5
= 1 16696
spec 49 1 329
refl 48
law 16699
subst 16697 48 0 16698 16700
subst 16695 0 48 16701 16498
mp 16693 16694 16702
= 16527 1
* 6 17
= 1 16705
spec 62 1 329
spec 61 5 16707
refl 16689
law 16709
subst 16706 16689 13540 16708 16710
= 16527 42
refl 16525
law 16713
subst 16712 59 64 329 16714
subst 16704 13540 16689 16711 16715
subst 13559 16525 16689 16716 16532
intro 16717
gen 16718
mp 16692 16703 16719
gen 16720
mp 67 16688 16721
intro 16722
* 6 181
+ 209 181
= 16724 16725
imp 61 16726
all 16727
* 181 0
+ 3752 0
= 16729 16730
ind 61
* 6 0
= 16733 1
+ 16493 0
= 1 16735
add0 3752
law 16737
refl 16730
law 16739
subst 16736 16730 3752 16738 16740
subst 16492 3752 16730 16741 16501
mul0 181
law 16743
subst 16734 0 16730 16742 16744
mp 16731 16732 16745
* 156 6
= 16747 1
+ 58 6
* 156 5
+ 16750 156
= 16751 1
+ 60 6
+ 69 5
+ 16754 156
= 16755 1
+ 60 5
s 16757
+ 16754 17
s 16759
= 16760 1
+ 16525 1
s 16762
+ 16527 5
s 16764
= 16765 1
+ 16525 181
+ 16527 6
= 16768 15848
refl 16767
law 16770
subst 16769 16525 209 16533 16771
= 1 16768
addS 16525 1
law 16774
subst 16773 16767 16763 16775 16771
subst 16766 16767 16725 16772 16776
= 16760 181
+ 16754 1
+ 16538 5
= 16779 16780
+ 16514 5
+ 16782 1
+ 16648 5
= 16783 16784
all 16785
spec 29 59 329
spec 16786 1 16787
spec 16781 5 16788
refl 16758
law 16790
subst 16778 16757 16762 16789 16791
subst 16761 16763 16725 16777 16792
addS 60 5
law 16794
subst 16756 16758 16725 16793 16795
= 16751 15852
refl 16749
law 16798
subst 16797 58 60 329 16799
subst 16752 16753 16725 16796 16800
mulS 6 1
law 16802
subst 16748 16749 16725 16801 16803
intro 16804
gen 16805
mp 16728 16746 16806
gen 16807
mp 63 16723 16808
intro 16809
* 51 181
= 16811 181
imp 56 16812
all 16813
* 51 0
= 16815 0
ind 56
mul0 51
law 16818
mp 16816 16817 16819
* 51 6
= 16821 1
+ 55 51
* 51 5
+ 16824 51
= 16825 1
+ 55 0
s 16827
+ 16824 0
s 16829
= 16830 1
s 55
s 16824
= 16833 181
refl 16832
law 16835
subst 16834 55 1 329 16836
= 16830 181
add0 55
law 16839
refl 16828
law 16841
subst 16838 16827 55 16840 16842
subst 16831 16832 181 16837 16843
addS 55 0
law 16845
subst 16826 16828 181 16844 16846
mulS 51 1
law 16848
subst 16822 16823 181 16847 16849
intro 16850
gen 16851
mp 16814 16820 16852
mp 57 16810 16853
intro 16854
= 4504 1
+ 3752 1
+ 16493 5
= 16858 1
= 16858 13
refl 16857
law 16861
subst 16860 3752 0 16498 16862
subst 16859 2 1 16468 16863
mulS 1 0
law 16865
subst 16856 16857 1 16864 16866
gen 16867
mp 54 16855 16868
intro 16869
* 0 181
= 16871 0
imp 49 16872
all 16873
* 0 0
= 16875 0
ind 49
mul0 0
law 16878
mp 16876 16877 16879
* 0 6
= 16881 1
+ 48 0
+ 16696 0
= 16884 1
add0 48
law 16886
subst 16885 48 0 329 16887
mulS 0 1
law 16889
subst 16882 16883 0 16888 16890
intro 16891
gen 16892
mp 16874 16880 16893
mp 50 16870 16894
intro 16895
= 113 25
imp 16897 230
= 128 8
imp 16899 14945
all 16900
spec 40 17 329
spec 16901 5 16902
spec 16898 1 16903
= 146 1
= 15934 1
spec 14 5 13507
subst 16906 13 8 16907 329
subst 16905 42 8 16908 15974
mp 36 16904 16909
intro 16910
gen 16911
gen 16912
gen 16913
mp 47 16896 16914
intro 16915
+ 17 181
= 16917 15599
imp 16918 37
imp 38 16919
all 16920
= 13514 13512
imp 16922 104
ind 38
subst 16449 13512 1 13518 329
subst 13015 13514 1 16925 15866
intro 16926
mp 16923 16924 16927
= 15929 9
inj 25 8
law 16930
+ 112 6
= 16932 1
subst 16933 15599 9 15621 329
= 1 16932
addS 17 1
law 16936
refl 16917
law 16938
subst 16935 16917 15929 16937 16939
subst 15932 16917 9 16934 16940
mp 16929 16931 16941
mp 36 329 16942
intro 16943
intro 16944
gen 16945
mp 16921 16928 16946
gen 16947
gen 16948
mp 41 16916 16949
intro 16950
+ 112 18
= 16952 1
+ 322 5
= 16954 1
+ 16406 1
+ 4154 1
+ 17 113
= 16957 16958
spec 13397 17 13398
spec 16959 1 16960
= 16954 13
spec 13760 5 13761
refl 19
law 16964
subst 16962 18 16406 16963 16965
subst 16955 16956 31 16961 16966
= 1 16954
+ 322 1
+ 112 25
= 16969 16970
spec 13644 5 13645
spec 16971 1 16972
subst 16968 19 20 16973 16965
subst 16953 19 31 16967 16974
gen 16975
gen 16976
gen 16977
mp 35 16951 16978
intro 16979
+ 17 13
+ 146 17
= 1 16982
spec 13644 1 13645
spec 13396 5 16984
refl 26
law 16986
subst 16983 26 16981 16985 16987
= 16952 113
refl 20
law 16990
subst 16989 8 13 15874 16991
subst 16953 16981 26 16988 16992
subst 16955 20 26 16993 16973
gen 16994
gen 16995
gen 16996
mp 30 16980 16997
intro 16998
+ 18 181
+ 17 15599
= 17000 17001
imp 21 17002
all 17003
+ 8 0
+ 5 13512
= 17005 17006
ind 21
+ 18 0
= 17009 1
= 18 25
= 1 13514
refl 13512
law 17013
subst 17012 13512 1 13518 17014
refl 8
law 17016
subst 17011 1 13512 17015 17017
add0 8
law 17019
subst 17010 8 17006 17018 17020
mp 17007 17008 17021
+ 322 6
= 17023 1
s 19
s 16954
= 17026 1
s 20
s 16952
= 17029 1
+ 17 9
+ 112 15616
= 17032 113
refl 17031
law 17034
subst 17033 9 15599 15624 17035
= 1 17032
addS 17 8
law 17038
subst 17037 17031 17028 17039 17035
subst 17030 17031 17001 17036 17040
= 17026 181
refl 17025
law 17043
subst 17042 19 20 329 17044
subst 17027 17028 17001 17041 17045
addS 18 1
law 17047
subst 17024 17025 17001 17046 17048
intro 17049
gen 17050
mp 17004 17022 17051
gen 17052
gen 17053
mp 24 16999 17054
intro 17055
+ 181 5
= 15599 17057
imp 14 17058
all 17059
= 13512 2
ind 14
+ 0 5
= 1 17063
refl 2
law 17065
subst 17064 2 1 16468 17066
subst 16447 1 2 17067 13518
mp 17061 17062 17068
s 13
+ 6 17
= 1 17071
spec 11 1 329
spec 10 5 17073
refl 17057
law 17075
subst 17072 17057 17070 17074 17076
= 15616 181
refl 9
law 17079
subst 17078 8 13 329 17080
subst 15617 17070 17057 17077 17081
subst 15860 9 17057 17082 15621
intro 17083
gen 17084
mp 17060 17069 17085
gen 17086
mp 16 17056 17087
intro 17088
+ 6 181
s 15599
= 17090 17091
imp 10 17092
all 17093
+ 181 0
= 17095 13513
ind 10
+ 6 0
= 17098 1
subst 15804 1 13512 17015 14857
add0 181
law 17101
subst 17099 181 13513 17100 17102
mp 17096 17097 17103
+ 156 6
= 17105 1
s 7
s 15861
= 17108 1
s 9
s 15616
= 17111 181
refl 17110
law 17113
subst 17112 9 15599 15624 17114
= 17108 181
refl 17107
law 17117
subst 17116 7 9 329 17118
subst 17109 17110 17091 17115 17119
addS 6 1
law 17121
subst 17106 17107 17091 17120 17122
intro 17123
gen 17124
mp 17094 17104 17125
gen 17126
mp 12 17089 17127
intro 17128
+ 0 181
= 17130 181
imp 3 17131
all 17132
+ 0 0
= 17134 0
ind 3
add0 0
law 17137
mp 17135 17136 17138
+ 0 6
= 17140 1
s 2
s 17063
= 17143 181
refl 17142
law 17145
subst 17144 2 1 329 17146
addS 0 1
law 17148
subst 17141 17142 181 17147 17149
intro 17150
gen 17151
mp 17133 17139 17152
mp 4 17129 17153"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 1 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 3 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (n2 + 0)) + n12) = (n3 + 0)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ (n6 + 0)) + n12) = (n7 + 0)) → False)) → False) → (((n0 + ((n3 * n8) + (n2 * n9))) = (n1 + ((n2 * n8) + (n3 * n9)))) → (((n4 + ((n7 * n10) + (n6 * n11))) = (n5 + ((n6 * n10) + (n7 * n11)))) → (((((∀ n12 : Nat, ((((Nat.succ (n8 + n11)) + n12) = (n9 + n10)) → False)) → False) → ((∀ n12 : Nat, ((((Nat.succ (((n6 * n0) + (n7 * n1)) + ((n5 * n2) + (n4 * n3)))) + n12) = (((n7 * n0) + (n6 * n1)) + ((n4 * n2) + (n5 * n3)))) → False)) → False)) → ((((∀ n12 : Nat, ((((Nat.succ (((n6 * n0) + (n7 * n1)) + ((n5 * n2) + (n4 * n3)))) + n12) = (((n7 * n0) + (n6 * n1)) + ((n4 * n2) + (n5 * n3)))) → False)) → False) → ((∀ n12 : Nat, ((((Nat.succ (n8 + n11)) + n12) = (n9 + n10)) → False)) → False)) → False)) → False))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (n2 + 0)) + n12) = (n3 + 0))) → ((∃ n12 : Nat, (((Nat.succ (n6 + 0)) + n12) = (n7 + 0))) → (((n0 + ((n3 * n8) + (n2 * n9))) = (n1 + ((n2 * n8) + (n3 * n9)))) → (((n4 + ((n7 * n10) + (n6 * n11))) = (n5 + ((n6 * n10) + (n7 * n11)))) → (((∃ n12 : Nat, (((Nat.succ (n8 + n11)) + n12) = (n9 + n10))) → (∃ n12 : Nat, (((Nat.succ (((n6 * n0) + (n7 * n1)) + ((n5 * n2) + (n4 * n3)))) + n12) = (((n7 * n0) + (n6 * n1)) + ((n4 * n2) + (n5 * n3)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (((n6 * n0) + (n7 * n1)) + ((n5 * n2) + (n4 * n3)))) + n12) = (((n7 * n0) + (n6 * n1)) + ((n4 * n2) + (n5 * n3))))) → (∃ n12 : Nat, (((Nat.succ (n8 + n11)) + n12) = (n9 + n10))))))))))))))))))))) :=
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
