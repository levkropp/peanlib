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
s 48
+ 49 4
+ 25 27
= 50 51
imp 52 9
all 53
imp 54 9
* 24 0
* 36 6
+ 56 57
v n12
* 13 59
* 17 23
+ 60 61
+ 58 62
s 63
+ 64 4
* 36 0
* 24 6
+ 66 67
* 17 59
* 13 23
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
v n8
v n10
* 291 292
v n7
v n9
* 294 295
+ 293 296
v n5
v n12
* 298 299
v n6
v n11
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
* 319 295
* 322 292
+ 330 331
s 332
+ 333 1
* 322 295
* 319 292
+ 335 336
= 334 337
imp 338 89
all 339
imp 340 89
* 332 301
* 337 298
+ 342 343
s 344
+ 345 1
* 337 301
* 332 298
+ 347 348
= 346 349
imp 350 89
all 351
imp 352 89
* 295 302
+ 354 293
v n13
* 301 356
* 294 299
+ 357 358
+ 355 359
s 360
+ 361 1
* 291 302
* 295 292
+ 363 364
* 294 356
+ 366 311
+ 365 367
= 362 368
imp 369 89
all 370
imp 371 89
spec 370 1 329
* 295 127
* 292 112
+ 374 375
+ 299 376
* 377 298
* 292 127
* 295 112
+ 379 380
+ 302 381
* 382 301
+ 378 383
* 298 17
* 301 5
+ 385 386
+ 291 387
* 388 292
* 301 17
* 298 5
+ 390 391
+ 294 392
* 393 295
+ 389 394
+ 384 395
* 346 51
* 349 0
+ 397 398
+ 396 399
* 382 298
* 377 301
+ 401 402
* 393 292
* 388 295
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
* 292 299
+ 422 354
v n14
* 294 424
* 291 356
+ 425 426
+ 423 427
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
* 302 298
+ 441 379
+ 299 442
* 443 301
* 292 298
* 302 127
+ 445 446
+ 356 447
* 448 294
+ 444 449
* 294 112
+ 451 390
+ 291 452
* 453 302
* 301 112
* 294 17
+ 455 456
+ 295 457
* 458 292
+ 454 459
+ 450 460
+ 127 112
* 462 292
+ 298 17
* 464 302
+ 463 465
* 466 294
* 464 292
* 462 302
+ 468 469
* 470 301
+ 467 471
* 472 51
* 470 294
* 466 301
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
* 448 301
* 443 294
+ 487 488
* 458 302
* 453 292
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
* 298 295
* 5 505
* 298 292
* 5 507
* 301 295
* 5 509
* 301 292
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
+ 309 293
+ 308 525
+ 296 526
+ 311 527
+ 303 528
+ 300 529
+ 312 530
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
+ 311 310
+ 312 553
+ 296 293
+ 303 555
+ 300 556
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
+ 554 575
+ 366 365
+ 311 577
* 17 303
* 17 308
* 294 302
* 17 581
* 112 303
* 112 308
* 112 581
* 127 303
* 127 308
* 127 581
* 298 511
* 298 303
* 298 308
* 298 581
+ 293 354
+ 358 593
+ 357 594
+ 592 595
+ 591 596
+ 590 597
+ 589 598
+ 588 599
+ 587 600
+ 586 601
+ 524 602
+ 585 603
+ 584 604
+ 583 605
+ 520 606
+ 582 607
+ 580 608
+ 579 609
+ 516 610
+ 5 611
+ 51 612
+ 578 613
= 614 1
+ 524 530
+ 523 616
+ 522 617
+ 521 618
+ 520 619
+ 519 620
+ 518 621
+ 517 622
+ 516 623
+ 515 624
+ 514 625
+ 513 626
+ 512 627
+ 510 628
+ 508 629
+ 506 630
+ 1 631
+ 51 632
+ 312 633
+ 364 354
+ 363 635
+ 293 636
+ 366 637
+ 358 638
+ 357 639
+ 592 640
+ 591 641
+ 590 642
+ 589 643
+ 588 644
+ 587 645
+ 586 646
+ 524 647
+ 585 648
+ 584 649
+ 583 650
+ 520 651
+ 582 652
+ 580 653
+ 579 654
+ 516 655
+ 5 656
+ 51 657
+ 311 658
= 659 1
+ 312 632
+ 51 661
+ 311 657
+ 51 663
+ 51 1
= 664 665
= 663 1
+ 312 631
+ 1 668
+ 311 656
+ 5 670
= 671 8
= 670 1
+ 312 630
+ 506 674
+ 311 655
+ 516 676
+ 516 1
= 677 678
= 676 1
+ 312 629
+ 508 681
+ 311 654
+ 579 683
+ 579 1
= 684 685
= 683 1
+ 312 628
+ 510 688
+ 311 653
+ 580 690
+ 580 1
= 691 692
= 690 1
+ 312 627
+ 512 695
+ 311 652
+ 582 697
+ 582 1
= 698 699
= 697 1
+ 312 626
+ 513 702
+ 311 651
+ 520 704
+ 520 1
= 705 706
= 704 1
+ 312 625
+ 514 709
+ 311 650
+ 583 711
+ 583 1
= 712 713
= 711 1
+ 312 624
+ 515 716
+ 311 649
+ 584 718
+ 584 1
= 719 720
= 718 1
+ 312 623
+ 516 723
+ 311 648
+ 585 725
+ 585 1
= 726 727
= 725 1
+ 312 622
+ 517 730
+ 311 647
+ 524 732
+ 524 1
= 733 734
= 732 1
+ 312 621
+ 518 737
+ 311 646
+ 586 739
+ 586 1
= 740 741
= 739 1
+ 312 620
+ 519 744
+ 311 645
+ 587 746
+ 587 1
= 747 748
= 746 1
+ 312 619
+ 520 751
+ 311 644
+ 588 753
+ 588 1
= 754 755
= 753 1
+ 312 618
+ 521 758
+ 311 643
+ 589 760
+ 589 1
= 761 762
= 760 1
+ 312 617
+ 522 765
+ 311 642
+ 590 767
+ 590 1
= 768 769
= 767 1
+ 312 616
+ 523 772
+ 311 641
+ 591 774
+ 591 1
= 775 776
+ 592 1
+ 311 778
+ 311 1
+ 592 780
= 779 781
+ 366 8
+ 366 1
+ 5 784
= 783 785
all 786
spec 34 312 329
spec 787 524 788
spec 782 530 789
refl 773
law 791
subst 777 772 532 790 792
+ 311 776
+ 591 780
= 794 795
spec 787 523 788
spec 796 616 797
subst 771 773 533 793 798
refl 766
law 800
subst 770 765 533 799 801
+ 311 769
+ 590 780
= 803 804
spec 787 522 788
spec 805 617 806
subst 764 766 534 802 807
refl 759
law 809
subst 763 758 534 808 810
+ 311 762
+ 589 780
= 812 813
spec 787 521 788
spec 814 618 815
subst 757 759 535 811 816
refl 752
law 818
subst 756 751 535 817 819
+ 311 755
+ 588 780
= 821 822
spec 787 520 788
spec 823 619 824
subst 750 752 536 820 825
refl 745
law 827
subst 749 744 536 826 828
+ 311 748
+ 587 780
= 830 831
spec 787 519 788
spec 832 620 833
subst 743 745 537 829 834
refl 738
law 836
subst 742 737 537 835 837
+ 311 741
+ 586 780
= 839 840
spec 787 518 788
spec 841 621 842
subst 736 738 538 838 843
refl 731
law 845
subst 735 730 538 844 846
+ 311 734
+ 524 780
= 848 849
spec 787 517 788
spec 850 622 851
subst 729 731 539 847 852
refl 724
law 854
subst 728 723 539 853 855
+ 311 727
+ 585 780
= 857 858
spec 787 516 788
spec 859 623 860
subst 722 724 540 856 861
refl 717
law 863
subst 721 716 540 862 864
+ 311 720
+ 584 780
= 866 867
spec 787 515 788
spec 868 624 869
subst 715 717 541 865 870
refl 710
law 872
subst 714 709 541 871 873
+ 311 713
+ 583 780
= 875 876
spec 787 514 788
spec 877 625 878
subst 708 710 542 874 879
refl 703
law 881
subst 707 702 542 880 882
+ 311 706
+ 520 780
= 884 885
spec 787 513 788
spec 886 626 887
subst 701 703 543 883 888
refl 696
law 890
subst 700 695 543 889 891
+ 311 699
+ 582 780
= 893 894
spec 787 512 788
spec 895 627 896
subst 694 696 544 892 897
refl 689
law 899
subst 693 688 544 898 900
+ 311 692
+ 580 780
= 902 903
spec 787 510 788
spec 904 628 905
subst 687 689 545 901 906
refl 682
law 908
subst 686 681 545 907 909
+ 311 685
+ 579 780
= 911 912
spec 787 508 788
spec 913 629 914
subst 680 682 546 910 915
refl 675
law 917
subst 679 674 546 916 918
+ 311 678
+ 516 780
= 920 921
spec 787 506 788
spec 922 630 923
subst 673 675 547 919 924
refl 669
law 926
subst 672 668 547 925 927
+ 311 8
+ 5 780
= 929 930
spec 787 1 788
spec 931 631 932
subst 667 669 548 928 933
refl 662
law 935
subst 666 661 548 934 936
+ 311 665
+ 51 780
= 938 939
spec 787 51 788
spec 940 632 941
subst 660 662 549 937 942
+ 553 575
+ 312 944
+ 577 613
+ 311 946
= 947 780
= 946 1
+ 303 527
+ 300 950
+ 524 951
+ 523 952
+ 522 953
+ 521 954
+ 520 955
+ 519 956
+ 518 957
+ 517 958
+ 516 959
+ 515 960
+ 514 961
+ 513 962
+ 512 963
+ 510 964
+ 508 965
+ 506 966
+ 1 967
+ 51 968
+ 311 969
+ 358 637
+ 357 971
+ 592 972
+ 591 973
+ 590 974
+ 589 975
+ 588 976
+ 587 977
+ 586 978
+ 524 979
+ 585 980
+ 584 981
+ 583 982
+ 520 983
+ 582 984
+ 580 985
+ 579 986
+ 516 987
+ 5 988
+ 51 989
+ 366 990
= 991 1
+ 311 968
+ 51 993
+ 366 989
+ 51 995
= 996 665
= 995 1
+ 311 967
+ 1 999
+ 366 988
+ 5 1001
= 1002 8
= 1001 1
+ 311 966
+ 506 1005
+ 366 987
+ 516 1007
= 1008 678
= 1007 1
+ 311 965
+ 508 1011
+ 366 986
+ 579 1013
= 1014 685
= 1013 1
+ 311 964
+ 510 1017
+ 366 985
+ 580 1019
= 1020 692
= 1019 1
+ 311 963
+ 512 1023
+ 366 984
+ 582 1025
= 1026 699
= 1025 1
+ 311 962
+ 513 1029
+ 366 983
+ 520 1031
= 1032 706
= 1031 1
+ 311 961
+ 514 1035
+ 366 982
+ 583 1037
= 1038 713
= 1037 1
+ 311 960
+ 515 1041
+ 366 981
+ 584 1043
= 1044 720
= 1043 1
+ 311 959
+ 516 1047
+ 366 980
+ 585 1049
= 1050 727
= 1049 1
+ 311 958
+ 517 1053
+ 366 979
+ 524 1055
= 1056 734
= 1055 1
+ 311 957
+ 518 1059
+ 366 978
+ 586 1061
= 1062 741
= 1061 1
+ 311 956
+ 519 1065
+ 366 977
+ 587 1067
= 1068 748
= 1067 1
+ 311 955
+ 520 1071
+ 366 976
+ 588 1073
= 1074 755
= 1073 1
+ 311 954
+ 521 1077
+ 366 975
+ 589 1079
= 1080 762
= 1079 1
+ 311 953
+ 522 1083
+ 366 974
+ 590 1085
= 1086 769
= 1085 1
+ 311 952
+ 523 1089
+ 366 973
+ 591 1091
= 1092 776
= 1091 1
+ 311 951
+ 524 1095
+ 366 972
+ 592 1097
= 1098 778
= 1097 1
+ 311 950
+ 300 1101
+ 366 971
+ 357 1103
+ 357 1
= 1104 1105
+ 358 1
+ 366 1107
+ 358 784
= 1108 1109
* 291 424
+ 1111 8
+ 1111 1
+ 5 1113
= 1112 1114
all 1115
spec 34 311 329
spec 1116 303 1117
spec 1110 527 1118
refl 1102
law 1120
subst 1106 1101 529 1119 1121
+ 366 1105
+ 357 784
= 1123 1124
spec 1116 300 1117
spec 1125 950 1126
subst 1100 1102 530 1122 1127
refl 1096
law 1129
subst 1099 1095 530 1128 1130
+ 366 778
+ 592 784
= 1132 1133
spec 1116 524 1117
spec 1134 951 1135
subst 1094 1096 616 1131 1136
refl 1090
law 1138
subst 1093 1089 616 1137 1139
+ 366 776
+ 591 784
= 1141 1142
spec 1116 523 1117
spec 1143 952 1144
subst 1088 1090 617 1140 1145
refl 1084
law 1147
subst 1087 1083 617 1146 1148
+ 366 769
+ 590 784
= 1150 1151
spec 1116 522 1117
spec 1152 953 1153
subst 1082 1084 618 1149 1154
refl 1078
law 1156
subst 1081 1077 618 1155 1157
+ 366 762
+ 589 784
= 1159 1160
spec 1116 521 1117
spec 1161 954 1162
subst 1076 1078 619 1158 1163
refl 1072
law 1165
subst 1075 1071 619 1164 1166
+ 366 755
+ 588 784
= 1168 1169
spec 1116 520 1117
spec 1170 955 1171
subst 1070 1072 620 1167 1172
refl 1066
law 1174
subst 1069 1065 620 1173 1175
+ 366 748
+ 587 784
= 1177 1178
spec 1116 519 1117
spec 1179 956 1180
subst 1064 1066 621 1176 1181
refl 1060
law 1183
subst 1063 1059 621 1182 1184
+ 366 741
+ 586 784
= 1186 1187
spec 1116 518 1117
spec 1188 957 1189
subst 1058 1060 622 1185 1190
refl 1054
law 1192
subst 1057 1053 622 1191 1193
+ 366 734
+ 524 784
= 1195 1196
spec 1116 517 1117
spec 1197 958 1198
subst 1052 1054 623 1194 1199
refl 1048
law 1201
subst 1051 1047 623 1200 1202
+ 366 727
+ 585 784
= 1204 1205
spec 1116 516 1117
spec 1206 959 1207
subst 1046 1048 624 1203 1208
refl 1042
law 1210
subst 1045 1041 624 1209 1211
+ 366 720
+ 584 784
= 1213 1214
spec 1116 515 1117
spec 1215 960 1216
subst 1040 1042 625 1212 1217
refl 1036
law 1219
subst 1039 1035 625 1218 1220
+ 366 713
+ 583 784
= 1222 1223
spec 1116 514 1117
spec 1224 961 1225
subst 1034 1036 626 1221 1226
refl 1030
law 1228
subst 1033 1029 626 1227 1229
+ 366 706
+ 520 784
= 1231 1232
spec 1116 513 1117
spec 1233 962 1234
subst 1028 1030 627 1230 1235
refl 1024
law 1237
subst 1027 1023 627 1236 1238
+ 366 699
+ 582 784
= 1240 1241
spec 1116 512 1117
spec 1242 963 1243
subst 1022 1024 628 1239 1244
refl 1018
law 1246
subst 1021 1017 628 1245 1247
+ 366 692
+ 580 784
= 1249 1250
spec 1116 510 1117
spec 1251 964 1252
subst 1016 1018 629 1248 1253
refl 1012
law 1255
subst 1015 1011 629 1254 1256
+ 366 685
+ 579 784
= 1258 1259
spec 1116 508 1117
spec 1260 965 1261
subst 1010 1012 630 1257 1262
refl 1006
law 1264
subst 1009 1005 630 1263 1265
+ 366 678
+ 516 784
= 1267 1268
spec 1116 506 1117
spec 1269 966 1270
subst 1004 1006 631 1266 1271
refl 1000
law 1273
subst 1003 999 631 1272 1274
spec 1116 1 1117
spec 786 967 1276
subst 998 1000 632 1275 1277
refl 994
law 1279
subst 997 993 632 1278 1280
+ 366 665
+ 51 784
= 1282 1283
spec 1116 51 1117
spec 1284 968 1285
subst 992 994 633 1281 1286
+ 310 575
+ 311 1288
+ 365 613
+ 366 1290
= 1291 784
= 1290 1
+ 296 525
+ 303 1294
+ 300 1295
+ 524 1296
+ 523 1297
+ 522 1298
+ 521 1299
+ 520 1300
+ 519 1301
+ 518 1302
+ 517 1303
+ 516 1304
+ 515 1305
+ 514 1306
+ 513 1307
+ 512 1308
+ 510 1309
+ 508 1310
+ 506 1311
+ 1 1312
+ 51 1313
+ 308 1314
+ 293 635
+ 358 1316
+ 357 1317
+ 592 1318
+ 591 1319
+ 590 1320
+ 589 1321
+ 588 1322
+ 587 1323
+ 586 1324
+ 524 1325
+ 585 1326
+ 584 1327
+ 583 1328
+ 520 1329
+ 582 1330
+ 580 1331
+ 579 1332
+ 516 1333
+ 5 1334
+ 51 1335
+ 363 1336
= 1337 1
+ 308 1313
+ 51 1339
+ 363 1335
+ 51 1341
= 1342 665
= 1341 1
+ 308 1312
+ 1 1345
+ 363 1334
+ 5 1347
= 1348 8
= 1347 1
+ 308 1311
+ 506 1351
+ 363 1333
+ 516 1353
= 1354 678
= 1353 1
+ 308 1310
+ 508 1357
+ 363 1332
+ 579 1359
= 1360 685
= 1359 1
+ 308 1309
+ 510 1363
+ 363 1331
+ 580 1365
= 1366 692
= 1365 1
+ 308 1308
+ 512 1369
+ 363 1330
+ 582 1371
= 1372 699
= 1371 1
+ 308 1307
+ 513 1375
+ 363 1329
+ 520 1377
= 1378 706
= 1377 1
+ 308 1306
+ 514 1381
+ 363 1328
+ 583 1383
= 1384 713
= 1383 1
+ 308 1305
+ 515 1387
+ 363 1327
+ 584 1389
= 1390 720
= 1389 1
+ 308 1304
+ 516 1393
+ 363 1326
+ 585 1395
= 1396 727
= 1395 1
+ 308 1303
+ 517 1399
+ 363 1325
+ 524 1401
= 1402 734
= 1401 1
+ 308 1302
+ 518 1405
+ 363 1324
+ 586 1407
= 1408 741
= 1407 1
+ 308 1301
+ 519 1411
+ 363 1323
+ 587 1413
= 1414 748
= 1413 1
+ 308 1300
+ 520 1417
+ 363 1322
+ 588 1419
= 1420 755
= 1419 1
+ 308 1299
+ 521 1423
+ 363 1321
+ 589 1425
= 1426 762
= 1425 1
+ 308 1298
+ 522 1429
+ 363 1320
+ 590 1431
= 1432 769
= 1431 1
+ 308 1297
+ 523 1435
+ 363 1319
+ 591 1437
= 1438 776
= 1437 1
+ 308 1296
+ 524 1441
+ 363 1318
+ 592 1443
= 1444 778
= 1443 1
+ 308 1295
+ 300 1447
+ 363 1317
+ 357 1449
= 1450 1105
= 1449 1
+ 308 1294
+ 303 1453
+ 363 1316
+ 358 1455
= 1456 1107
+ 293 1
+ 363 1458
+ 363 1
+ 293 1460
= 1459 1461
* 295 299
+ 1463 8
+ 1463 1
+ 5 1465
= 1464 1466
all 1467
spec 34 308 329
spec 1468 296 1469
spec 1462 525 1470
refl 1454
law 1472
subst 1457 1453 527 1471 1473
+ 363 1107
+ 358 1460
= 1475 1476
spec 1468 303 1469
spec 1477 1294 1478
subst 1452 1454 950 1474 1479
refl 1448
law 1481
subst 1451 1447 950 1480 1482
+ 363 1105
+ 357 1460
= 1484 1485
spec 1468 300 1469
spec 1486 1295 1487
subst 1446 1448 951 1483 1488
refl 1442
law 1490
subst 1445 1441 951 1489 1491
+ 363 778
+ 592 1460
= 1493 1494
spec 1468 524 1469
spec 1495 1296 1496
subst 1440 1442 952 1492 1497
refl 1436
law 1499
subst 1439 1435 952 1498 1500
+ 363 776
+ 591 1460
= 1502 1503
spec 1468 523 1469
spec 1504 1297 1505
subst 1434 1436 953 1501 1506
refl 1430
law 1508
subst 1433 1429 953 1507 1509
+ 363 769
+ 590 1460
= 1511 1512
spec 1468 522 1469
spec 1513 1298 1514
subst 1428 1430 954 1510 1515
refl 1424
law 1517
subst 1427 1423 954 1516 1518
+ 363 762
+ 589 1460
= 1520 1521
spec 1468 521 1469
spec 1522 1299 1523
subst 1422 1424 955 1519 1524
refl 1418
law 1526
subst 1421 1417 955 1525 1527
+ 363 755
+ 588 1460
= 1529 1530
spec 1468 520 1469
spec 1531 1300 1532
subst 1416 1418 956 1528 1533
refl 1412
law 1535
subst 1415 1411 956 1534 1536
+ 363 748
+ 587 1460
= 1538 1539
spec 1468 519 1469
spec 1540 1301 1541
subst 1410 1412 957 1537 1542
refl 1406
law 1544
subst 1409 1405 957 1543 1545
+ 363 741
+ 586 1460
= 1547 1548
spec 1468 518 1469
spec 1549 1302 1550
subst 1404 1406 958 1546 1551
refl 1400
law 1553
subst 1403 1399 958 1552 1554
+ 363 734
+ 524 1460
= 1556 1557
spec 1468 517 1469
spec 1558 1303 1559
subst 1398 1400 959 1555 1560
refl 1394
law 1562
subst 1397 1393 959 1561 1563
+ 363 727
+ 585 1460
= 1565 1566
spec 1468 516 1469
spec 1567 1304 1568
subst 1392 1394 960 1564 1569
refl 1388
law 1571
subst 1391 1387 960 1570 1572
+ 363 720
+ 584 1460
= 1574 1575
spec 1468 515 1469
spec 1576 1305 1577
subst 1386 1388 961 1573 1578
refl 1382
law 1580
subst 1385 1381 961 1579 1581
+ 363 713
+ 583 1460
= 1583 1584
spec 1468 514 1469
spec 1585 1306 1586
subst 1380 1382 962 1582 1587
refl 1376
law 1589
subst 1379 1375 962 1588 1590
+ 363 706
+ 520 1460
= 1592 1593
spec 1468 513 1469
spec 1594 1307 1595
subst 1374 1376 963 1591 1596
refl 1370
law 1598
subst 1373 1369 963 1597 1599
+ 363 699
+ 582 1460
= 1601 1602
spec 1468 512 1469
spec 1603 1308 1604
subst 1368 1370 964 1600 1605
refl 1364
law 1607
subst 1367 1363 964 1606 1608
+ 363 692
+ 580 1460
= 1610 1611
spec 1468 510 1469
spec 1612 1309 1613
subst 1362 1364 965 1609 1614
refl 1358
law 1616
subst 1361 1357 965 1615 1617
+ 363 685
+ 579 1460
= 1619 1620
spec 1468 508 1469
spec 1621 1310 1622
subst 1356 1358 966 1618 1623
refl 1352
law 1625
subst 1355 1351 966 1624 1626
+ 363 678
+ 516 1460
= 1628 1629
spec 1468 506 1469
spec 1630 1311 1631
subst 1350 1352 967 1627 1632
refl 1346
law 1634
subst 1349 1345 967 1633 1635
+ 363 8
+ 5 1460
= 1637 1638
spec 1468 1 1469
spec 1639 1312 1640
subst 1344 1346 968 1636 1641
refl 1340
law 1643
subst 1343 1339 968 1642 1644
+ 363 665
+ 51 1460
= 1646 1647
spec 1468 51 1469
spec 1648 1313 1649
subst 1338 1340 969 1645 1650
+ 309 575
+ 308 1652
+ 364 613
+ 363 1654
= 1655 1460
= 1654 1
+ 309 574
+ 51 1658
+ 364 612
+ 51 1660
= 1661 665
= 1660 1
+ 309 573
+ 1 1664
+ 364 611
+ 5 1666
= 1667 8
= 1666 1
+ 309 572
+ 506 1670
+ 364 610
+ 516 1672
= 1673 678
= 1672 1
+ 309 571
+ 508 1676
+ 364 609
+ 579 1678
= 1679 685
= 1678 1
+ 309 570
+ 510 1682
+ 364 608
+ 580 1684
= 1685 692
= 1684 1
+ 309 569
+ 512 1688
+ 364 607
+ 582 1690
= 1691 699
= 1690 1
+ 309 568
+ 513 1694
+ 364 606
+ 520 1696
= 1697 706
= 1696 1
+ 309 567
+ 514 1700
+ 364 605
+ 583 1702
= 1703 713
= 1702 1
+ 309 566
+ 515 1706
+ 364 604
+ 584 1708
= 1709 720
= 1708 1
+ 309 565
+ 516 1712
+ 364 603
+ 585 1714
= 1715 727
= 1714 1
+ 309 564
+ 517 1718
+ 364 602
+ 524 1720
= 1721 734
= 1720 1
+ 309 563
+ 518 1724
+ 364 601
+ 586 1726
= 1727 741
= 1726 1
+ 309 562
+ 519 1730
+ 364 600
+ 587 1732
= 1733 748
= 1732 1
+ 309 561
+ 520 1736
+ 364 599
+ 588 1738
= 1739 755
= 1738 1
+ 309 560
+ 521 1742
+ 364 598
+ 589 1744
= 1745 762
= 1744 1
+ 309 559
+ 522 1748
+ 364 597
+ 590 1750
= 1751 769
= 1750 1
+ 309 558
+ 523 1754
+ 364 596
+ 591 1756
= 1757 776
= 1756 1
+ 309 557
+ 524 1760
+ 364 595
+ 592 1762
= 1763 778
= 1762 1
+ 309 556
+ 300 1766
+ 364 594
+ 357 1768
= 1769 1105
= 1768 1
+ 309 555
+ 303 1772
+ 364 593
+ 358 1774
= 1775 1107
+ 364 1458
+ 364 1
+ 293 1778
= 1777 1779
* 292 302
+ 1781 8
+ 1781 1
+ 5 1783
= 1782 1784
all 1785
spec 34 309 329
spec 1786 296 1787
spec 1780 293 1788
refl 1773
law 1790
subst 1776 1772 1294 1789 1791
+ 364 1107
+ 358 1778
= 1793 1794
spec 1786 303 1787
spec 1795 555 1796
subst 1771 1773 1295 1792 1797
refl 1767
law 1799
subst 1770 1766 1295 1798 1800
+ 364 1105
+ 357 1778
= 1802 1803
spec 1786 300 1787
spec 1804 556 1805
subst 1765 1767 1296 1801 1806
refl 1761
law 1808
subst 1764 1760 1296 1807 1809
+ 364 778
+ 592 1778
= 1811 1812
spec 1786 524 1787
spec 1813 557 1814
subst 1759 1761 1297 1810 1815
refl 1755
law 1817
subst 1758 1754 1297 1816 1818
+ 364 776
+ 591 1778
= 1820 1821
spec 1786 523 1787
spec 1822 558 1823
subst 1753 1755 1298 1819 1824
refl 1749
law 1826
subst 1752 1748 1298 1825 1827
+ 364 769
+ 590 1778
= 1829 1830
spec 1786 522 1787
spec 1831 559 1832
subst 1747 1749 1299 1828 1833
refl 1743
law 1835
subst 1746 1742 1299 1834 1836
+ 364 762
+ 589 1778
= 1838 1839
spec 1786 521 1787
spec 1840 560 1841
subst 1741 1743 1300 1837 1842
refl 1737
law 1844
subst 1740 1736 1300 1843 1845
+ 364 755
+ 588 1778
= 1847 1848
spec 1786 520 1787
spec 1849 561 1850
subst 1735 1737 1301 1846 1851
refl 1731
law 1853
subst 1734 1730 1301 1852 1854
+ 364 748
+ 587 1778
= 1856 1857
spec 1786 519 1787
spec 1858 562 1859
subst 1729 1731 1302 1855 1860
refl 1725
law 1862
subst 1728 1724 1302 1861 1863
+ 364 741
+ 586 1778
= 1865 1866
spec 1786 518 1787
spec 1867 563 1868
subst 1723 1725 1303 1864 1869
refl 1719
law 1871
subst 1722 1718 1303 1870 1872
+ 364 734
+ 524 1778
= 1874 1875
spec 1786 517 1787
spec 1876 564 1877
subst 1717 1719 1304 1873 1878
refl 1713
law 1880
subst 1716 1712 1304 1879 1881
+ 364 727
+ 585 1778
= 1883 1884
spec 1786 516 1787
spec 1885 565 1886
subst 1711 1713 1305 1882 1887
refl 1707
law 1889
subst 1710 1706 1305 1888 1890
+ 364 720
+ 584 1778
= 1892 1893
spec 1786 515 1787
spec 1894 566 1895
subst 1705 1707 1306 1891 1896
refl 1701
law 1898
subst 1704 1700 1306 1897 1899
+ 364 713
+ 583 1778
= 1901 1902
spec 1786 514 1787
spec 1903 567 1904
subst 1699 1701 1307 1900 1905
refl 1695
law 1907
subst 1698 1694 1307 1906 1908
+ 364 706
+ 520 1778
= 1910 1911
spec 1786 513 1787
spec 1912 568 1913
subst 1693 1695 1308 1909 1914
refl 1689
law 1916
subst 1692 1688 1308 1915 1917
+ 364 699
+ 582 1778
= 1919 1920
spec 1786 512 1787
spec 1921 569 1922
subst 1687 1689 1309 1918 1923
refl 1683
law 1925
subst 1686 1682 1309 1924 1926
+ 364 692
+ 580 1778
= 1928 1929
spec 1786 510 1787
spec 1930 570 1931
subst 1681 1683 1310 1927 1932
refl 1677
law 1934
subst 1680 1676 1310 1933 1935
+ 364 685
+ 579 1778
= 1937 1938
spec 1786 508 1787
spec 1939 571 1940
subst 1675 1677 1311 1936 1941
refl 1671
law 1943
subst 1674 1670 1311 1942 1944
+ 364 678
+ 516 1778
= 1946 1947
spec 1786 506 1787
spec 1948 572 1949
subst 1669 1671 1312 1945 1950
refl 1665
law 1952
subst 1668 1664 1312 1951 1953
+ 364 8
+ 5 1778
= 1955 1956
spec 1786 1 1787
spec 1957 573 1958
subst 1663 1665 1313 1954 1959
refl 1659
law 1961
subst 1662 1658 1313 1960 1962
+ 364 665
+ 51 1778
= 1964 1965
spec 1786 51 1787
spec 1966 574 1967
subst 1657 1659 1314 1963 1968
refl 1653
law 1970
subst 1656 1652 1314 1969 1971
+ 365 1
+ 363 1778
= 1973 1974
+ 1463 5
+ 1976 1
= 1977 1464
all 1978
spec 23 308 329
spec 1979 309 1980
spec 1975 575 1981
subst 1293 1653 1315 1972 1982
subst 1293 1315 969 1651 1983
refl 1289
law 1985
subst 1292 1288 969 1984 1986
+ 577 1
+ 366 1973
= 1988 1989
+ 1111 5
+ 1991 1
= 1992 1112
all 1993
spec 23 311 329
spec 1994 310 1995
spec 1990 575 1996
subst 949 1289 970 1987 1997
subst 949 970 633 1287 1998
refl 945
law 2000
subst 948 944 633 1999 2001
+ 578 1
+ 311 1988
= 2003 2004
+ 366 5
+ 2006 1
= 2007 783
all 2008
spec 23 312 329
spec 2009 553 2010
spec 2005 575 2011
subst 615 945 634 2002 2012
subst 615 634 549 943 2013
+ 554 400
+ 578 497
= 2016 2003
= 497 1
+ 521 558
+ 519 2019
+ 518 2020
+ 515 2021
+ 514 2022
+ 512 2023
+ 506 2024
+ 522 523
+ 520 2026
+ 517 2027
+ 516 2028
+ 513 2029
+ 510 2030
+ 508 2031
+ 1 2032
+ 51 2033
+ 2025 2034
+ 589 596
+ 587 2036
+ 586 2037
+ 584 2038
+ 583 2039
+ 582 2040
+ 516 2041
+ 590 591
+ 588 2043
+ 524 2044
+ 585 2045
+ 520 2046
+ 580 2047
+ 579 2048
+ 5 2049
+ 51 2050
+ 2042 2051
= 2052 1
+ 1 572
+ 51 2054
+ 506 2055
+ 5 610
+ 51 2057
+ 516 2058
= 2059 1
+ 506 2054
+ 51 2061
+ 516 2057
+ 51 2063
= 2064 665
+ 516 8
+ 5 678
= 2066 2067
+ 585 8
+ 5 727
= 2069 2070
all 2071
spec 34 506 329
spec 2072 1 2073
spec 2068 572 2074
refl 2062
law 2076
subst 2065 2061 574 2075 2077
+ 516 665
+ 51 678
= 2079 2080
spec 2072 51 2073
spec 2081 2054 2082
subst 2060 2062 575 2078 2083
+ 2024 2034
+ 506 2085
+ 2041 2051
+ 516 2087
= 2088 678
= 2087 1
+ 510 569
+ 508 2091
+ 1 2092
+ 51 2093
+ 512 2094
+ 580 607
+ 579 2096
+ 5 2097
+ 51 2098
+ 582 2099
= 2100 1
+ 512 2093
+ 51 2102
+ 582 2098
+ 51 2104
= 2105 665
= 2104 1
+ 512 2092
+ 1 2108
+ 582 2097
+ 5 2110
= 2111 8
= 2110 1
+ 512 2091
+ 508 2114
+ 582 2096
+ 579 2116
= 2117 685
+ 582 692
+ 580 699
= 2119 2120
* 291 299
* 112 2122
+ 2123 8
+ 2123 1
+ 5 2125
= 2124 2126
all 2127
spec 34 512 329
spec 2128 510 2129
spec 2121 569 2130
refl 2115
law 2132
subst 2118 2114 571 2131 2133
+ 582 685
+ 579 699
= 2135 2136
spec 2128 508 2129
spec 2137 2091 2138
subst 2113 2115 572 2134 2139
refl 2109
law 2141
subst 2112 2108 572 2140 2142
+ 582 8
+ 5 699
= 2144 2145
spec 2128 1 2129
spec 2146 2092 2147
subst 2107 2109 2054 2143 2148
refl 2103
law 2150
subst 2106 2102 2054 2149 2151
+ 582 665
+ 51 699
= 2153 2154
spec 2128 51 2129
spec 2155 2093 2156
subst 2101 2103 2055 2152 2157
+ 2023 2034
+ 512 2159
+ 2040 2051
+ 582 2161
= 2162 699
= 2161 1
+ 513 567
+ 510 2165
+ 508 2166
+ 1 2167
+ 51 2168
+ 514 2169
+ 520 605
+ 580 2171
+ 579 2172
+ 5 2173
+ 51 2174
+ 583 2175
= 2176 1
+ 514 2168
+ 51 2178
+ 583 2174
+ 51 2180
= 2181 665
= 2180 1
+ 514 2167
+ 1 2184
+ 583 2173
+ 5 2186
= 2187 8
= 2186 1
+ 514 2166
+ 508 2190
+ 583 2172
+ 579 2192
= 2193 685
= 2192 1
+ 514 2165
+ 510 2196
+ 583 2171
+ 580 2198
= 2199 692
+ 583 706
+ 520 713
= 2201 2202
* 127 358
+ 2204 8
+ 2204 1
+ 5 2206
= 2205 2207
all 2208
spec 34 514 329
spec 2209 513 2210
spec 2203 567 2211
refl 2197
law 2213
subst 2200 2196 569 2212 2214
+ 583 692
+ 580 713
= 2216 2217
spec 2209 510 2210
spec 2218 2165 2219
subst 2195 2197 2091 2215 2220
refl 2191
law 2222
subst 2194 2190 2091 2221 2223
+ 583 685
+ 579 713
= 2225 2226
spec 2209 508 2210
spec 2227 2166 2228
subst 2189 2191 2092 2224 2229
refl 2185
law 2231
subst 2188 2184 2092 2230 2232
+ 583 8
+ 5 713
= 2234 2235
spec 2209 1 2210
spec 2236 2167 2237
subst 2183 2185 2093 2233 2238
refl 2179
law 2240
subst 2182 2178 2093 2239 2241
+ 583 665
+ 51 713
= 2243 2244
spec 2209 51 2210
spec 2245 2168 2246
subst 2177 2179 2094 2242 2247
+ 2022 2034
+ 514 2249
+ 2039 2051
+ 583 2251
= 2252 713
= 2251 1
+ 513 566
+ 510 2255
+ 508 2256
+ 1 2257
+ 51 2258
+ 515 2259
+ 520 604
+ 580 2261
+ 579 2262
+ 5 2263
+ 51 2264
+ 584 2265
= 2266 1
+ 515 2258
+ 51 2268
+ 584 2264
+ 51 2270
= 2271 665
= 2270 1
+ 515 2257
+ 1 2274
+ 584 2263
+ 5 2276
= 2277 8
= 2276 1
+ 515 2256
+ 508 2280
+ 584 2262
+ 579 2282
= 2283 685
= 2282 1
+ 515 2255
+ 510 2286
+ 584 2261
+ 580 2288
= 2289 692
+ 584 706
+ 520 720
= 2291 2292
* 127 363
+ 2294 8
+ 2294 1
+ 5 2296
= 2295 2297
all 2298
spec 34 515 329
spec 2299 513 2300
spec 2293 566 2301
refl 2287
law 2303
subst 2290 2286 2165 2302 2304
+ 584 692
+ 580 720
= 2306 2307
spec 2299 510 2300
spec 2308 2255 2309
subst 2285 2287 2166 2305 2310
refl 2281
law 2312
subst 2284 2280 2166 2311 2313
+ 584 685
+ 579 720
= 2315 2316
spec 2299 508 2300
spec 2317 2256 2318
subst 2279 2281 2167 2314 2319
refl 2275
law 2321
subst 2278 2274 2167 2320 2322
+ 584 8
+ 5 720
= 2324 2325
spec 2299 1 2300
spec 2326 2257 2327
subst 2273 2275 2168 2323 2328
refl 2269
law 2330
subst 2272 2268 2168 2329 2331
+ 584 665
+ 51 720
= 2333 2334
spec 2299 51 2300
spec 2335 2258 2336
subst 2267 2269 2169 2332 2337
+ 2021 2034
+ 515 2339
+ 2038 2051
+ 584 2341
= 2342 720
= 2341 1
+ 517 563
+ 516 2345
+ 513 2346
+ 510 2347
+ 508 2348
+ 1 2349
+ 51 2350
+ 518 2351
+ 524 601
+ 585 2353
+ 520 2354
+ 580 2355
+ 579 2356
+ 5 2357
+ 51 2358
+ 586 2359
= 2360 1
+ 518 2350
+ 51 2362
+ 586 2358
+ 51 2364
= 2365 665
= 2364 1
+ 518 2349
+ 1 2368
+ 586 2357
+ 5 2370
= 2371 8
= 2370 1
+ 518 2348
+ 508 2374
+ 586 2356
+ 579 2376
= 2377 685
= 2376 1
+ 518 2347
+ 510 2380
+ 586 2355
+ 580 2382
= 2383 692
= 2382 1
+ 518 2346
+ 513 2386
+ 586 2354
+ 520 2388
= 2389 706
= 2388 1
+ 518 2345
+ 516 2392
+ 586 2353
+ 585 2394
= 2395 727
+ 586 734
+ 524 741
= 2397 2398
* 298 358
+ 2400 8
+ 2400 1
+ 5 2402
= 2401 2403
all 2404
spec 34 518 329
spec 2405 517 2406
spec 2399 563 2407
refl 2393
law 2409
subst 2396 2392 565 2408 2410
+ 586 727
+ 585 741
= 2412 2413
spec 2405 516 2406
spec 2414 2345 2415
subst 2391 2393 566 2411 2416
refl 2387
law 2418
subst 2390 2386 566 2417 2419
+ 586 706
+ 520 741
= 2421 2422
spec 2405 513 2406
spec 2423 2346 2424
subst 2385 2387 2255 2420 2425
refl 2381
law 2427
subst 2384 2380 2255 2426 2428
+ 586 692
+ 580 741
= 2430 2431
spec 2405 510 2406
spec 2432 2347 2433
subst 2379 2381 2256 2429 2434
refl 2375
law 2436
subst 2378 2374 2256 2435 2437
+ 586 685
+ 579 741
= 2439 2440
spec 2405 508 2406
spec 2441 2348 2442
subst 2373 2375 2257 2438 2443
refl 2369
law 2445
subst 2372 2368 2257 2444 2446
+ 586 8
+ 5 741
= 2448 2449
spec 2405 1 2406
spec 2450 2349 2451
subst 2367 2369 2258 2447 2452
refl 2363
law 2454
subst 2366 2362 2258 2453 2455
+ 586 665
+ 51 741
= 2457 2458
spec 2405 51 2406
spec 2459 2350 2460
subst 2361 2363 2259 2456 2461
+ 2020 2034
+ 518 2463
+ 2037 2051
+ 586 2465
= 2466 741
= 2465 1
+ 517 562
+ 516 2469
+ 513 2470
+ 510 2471
+ 508 2472
+ 1 2473
+ 51 2474
+ 519 2475
+ 524 600
+ 585 2477
+ 520 2478
+ 580 2479
+ 579 2480
+ 5 2481
+ 51 2482
+ 587 2483
= 2484 1
+ 519 2474
+ 51 2486
+ 587 2482
+ 51 2488
= 2489 665
= 2488 1
+ 519 2473
+ 1 2492
+ 587 2481
+ 5 2494
= 2495 8
= 2494 1
+ 519 2472
+ 508 2498
+ 587 2480
+ 579 2500
= 2501 685
= 2500 1
+ 519 2471
+ 510 2504
+ 587 2479
+ 580 2506
= 2507 692
= 2506 1
+ 519 2470
+ 513 2510
+ 587 2478
+ 520 2512
= 2513 706
= 2512 1
+ 519 2469
+ 516 2516
+ 587 2477
+ 585 2518
= 2519 727
+ 587 734
+ 524 748
= 2521 2522
* 298 363
+ 2524 8
+ 2524 1
+ 5 2526
= 2525 2527
all 2528
spec 34 519 329
spec 2529 517 2530
spec 2523 562 2531
refl 2517
law 2533
subst 2520 2516 2345 2532 2534
+ 587 727
+ 585 748
= 2536 2537
spec 2529 516 2530
spec 2538 2469 2539
subst 2515 2517 2346 2535 2540
refl 2511
law 2542
subst 2514 2510 2346 2541 2543
+ 587 706
+ 520 748
= 2545 2546
spec 2529 513 2530
spec 2547 2470 2548
subst 2509 2511 2347 2544 2549
refl 2505
law 2551
subst 2508 2504 2347 2550 2552
+ 587 692
+ 580 748
= 2554 2555
spec 2529 510 2530
spec 2556 2471 2557
subst 2503 2505 2348 2553 2558
refl 2499
law 2560
subst 2502 2498 2348 2559 2561
+ 587 685
+ 579 748
= 2563 2564
spec 2529 508 2530
spec 2565 2472 2566
subst 2497 2499 2349 2562 2567
refl 2493
law 2569
subst 2496 2492 2349 2568 2570
+ 587 8
+ 5 748
= 2572 2573
spec 2529 1 2530
spec 2574 2473 2575
subst 2491 2493 2350 2571 2576
refl 2487
law 2578
subst 2490 2486 2350 2577 2579
+ 587 665
+ 51 748
= 2581 2582
spec 2529 51 2530
spec 2583 2474 2584
subst 2485 2487 2351 2580 2585
+ 2019 2034
+ 519 2587
+ 2036 2051
+ 587 2589
= 2590 748
= 2589 1
+ 520 560
+ 517 2593
+ 516 2594
+ 513 2595
+ 510 2596
+ 508 2597
+ 1 2598
+ 51 2599
+ 521 2600
+ 588 598
+ 524 2602
+ 585 2603
+ 520 2604
+ 580 2605
+ 579 2606
+ 5 2607
+ 51 2608
+ 589 2609
= 2610 1
+ 521 2599
+ 51 2612
+ 589 2608
+ 51 2614
= 2615 665
= 2614 1
+ 521 2598
+ 1 2618
+ 589 2607
+ 5 2620
= 2621 8
= 2620 1
+ 521 2597
+ 508 2624
+ 589 2606
+ 579 2626
= 2627 685
= 2626 1
+ 521 2596
+ 510 2630
+ 589 2605
+ 580 2632
= 2633 692
= 2632 1
+ 521 2595
+ 513 2636
+ 589 2604
+ 520 2638
= 2639 706
= 2638 1
+ 521 2594
+ 516 2642
+ 589 2603
+ 585 2644
= 2645 727
= 2644 1
+ 521 2593
+ 517 2648
+ 589 2602
+ 524 2650
= 2651 734
+ 589 755
+ 588 762
= 2653 2654
* 301 581
+ 2656 8
+ 2656 1
+ 5 2658
= 2657 2659
all 2660
spec 34 521 329
spec 2661 520 2662
spec 2655 560 2663
refl 2649
law 2665
subst 2652 2648 562 2664 2666
+ 589 734
+ 524 762
= 2668 2669
spec 2661 517 2662
spec 2670 2593 2671
subst 2647 2649 2469 2667 2672
refl 2643
law 2674
subst 2646 2642 2469 2673 2675
+ 589 727
+ 585 762
= 2677 2678
spec 2661 516 2662
spec 2679 2594 2680
subst 2641 2643 2470 2676 2681
refl 2637
law 2683
subst 2640 2636 2470 2682 2684
+ 589 706
+ 520 762
= 2686 2687
spec 2661 513 2662
spec 2688 2595 2689
subst 2635 2637 2471 2685 2690
refl 2631
law 2692
subst 2634 2630 2471 2691 2693
+ 589 692
+ 580 762
= 2695 2696
spec 2661 510 2662
spec 2697 2596 2698
subst 2629 2631 2472 2694 2699
refl 2625
law 2701
subst 2628 2624 2472 2700 2702
+ 589 685
+ 579 762
= 2704 2705
spec 2661 508 2662
spec 2706 2597 2707
subst 2623 2625 2473 2703 2708
refl 2619
law 2710
subst 2622 2618 2473 2709 2711
+ 589 8
+ 5 762
= 2713 2714
spec 2661 1 2662
spec 2715 2598 2716
subst 2617 2619 2474 2712 2717
refl 2613
law 2719
subst 2616 2612 2474 2718 2720
+ 589 665
+ 51 762
= 2722 2723
spec 2661 51 2662
spec 2724 2599 2725
subst 2611 2613 2475 2721 2726
+ 558 2034
+ 521 2728
+ 596 2051
+ 589 2730
= 2731 762
= 2730 1
+ 523 557
+ 522 2734
+ 520 2735
+ 517 2736
+ 516 2737
+ 513 2738
+ 510 2739
+ 508 2740
+ 1 2741
+ 51 2742
+ 524 2743
+ 591 595
+ 590 2745
+ 588 2746
+ 524 2747
+ 585 2748
+ 520 2749
+ 580 2750
+ 579 2751
+ 5 2752
+ 51 2753
+ 592 2754
= 2755 1
+ 524 2742
+ 51 2757
+ 592 2753
+ 51 2759
= 2760 665
= 2759 1
+ 524 2741
+ 1 2763
+ 592 2752
+ 5 2765
= 2766 8
= 2765 1
+ 524 2740
+ 508 2769
+ 592 2751
+ 579 2771
= 2772 685
= 2771 1
+ 524 2739
+ 510 2775
+ 592 2750
+ 580 2777
= 2778 692
= 2777 1
+ 524 2738
+ 513 2781
+ 592 2749
+ 520 2783
= 2784 706
= 2783 1
+ 524 2737
+ 516 2787
+ 592 2748
+ 585 2789
= 2790 727
= 2789 1
+ 524 2736
+ 517 2793
+ 592 2747
+ 524 2795
= 2796 734
= 2795 1
+ 524 2735
+ 520 2799
+ 592 2746
+ 588 2801
= 2802 755
= 2801 1
+ 524 2734
+ 522 2805
+ 592 2745
+ 590 2807
= 2808 769
+ 592 776
+ 591 778
= 2810 2811
* 301 2122
+ 2813 8
+ 2813 1
+ 5 2815
= 2814 2816
all 2817
spec 34 524 329
spec 2818 523 2819
spec 2812 557 2820
refl 2806
law 2822
subst 2809 2805 559 2821 2823
+ 592 769
+ 590 778
= 2825 2826
spec 2818 522 2819
spec 2827 2734 2828
subst 2804 2806 560 2824 2829
refl 2800
law 2831
subst 2803 2799 560 2830 2832
+ 592 755
+ 588 778
= 2834 2835
spec 2818 520 2819
spec 2836 2735 2837
subst 2798 2800 2593 2833 2838
refl 2794
law 2840
subst 2797 2793 2593 2839 2841
+ 592 734
+ 524 778
= 2843 2844
spec 2818 517 2819
spec 2845 2736 2846
subst 2792 2794 2594 2842 2847
refl 2788
law 2849
subst 2791 2787 2594 2848 2850
+ 592 727
+ 585 778
= 2852 2853
spec 2818 516 2819
spec 2854 2737 2855
subst 2786 2788 2595 2851 2856
refl 2782
law 2858
subst 2785 2781 2595 2857 2859
+ 592 706
+ 520 778
= 2861 2862
spec 2818 513 2819
spec 2863 2738 2864
subst 2780 2782 2596 2860 2865
refl 2776
law 2867
subst 2779 2775 2596 2866 2868
+ 592 692
+ 580 778
= 2870 2871
spec 2818 510 2819
spec 2872 2739 2873
subst 2774 2776 2597 2869 2874
refl 2770
law 2876
subst 2773 2769 2597 2875 2877
+ 592 685
+ 579 778
= 2879 2880
spec 2818 508 2819
spec 2881 2740 2882
subst 2768 2770 2598 2878 2883
refl 2764
law 2885
subst 2767 2763 2598 2884 2886
+ 592 8
+ 5 778
= 2888 2889
spec 2818 1 2819
spec 2890 2741 2891
subst 2762 2764 2599 2887 2892
refl 2758
law 2894
subst 2761 2757 2599 2893 2895
+ 592 665
+ 51 778
= 2897 2898
spec 2818 51 2819
spec 2899 2742 2900
subst 2756 2758 2600 2896 2901
+ 557 2034
+ 524 2903
+ 595 2051
+ 592 2905
= 2906 778
= 2905 1
+ 523 556
+ 522 2909
+ 520 2910
+ 517 2911
+ 516 2912
+ 513 2913
+ 510 2914
+ 508 2915
+ 1 2916
+ 51 2917
+ 300 2918
+ 591 594
+ 590 2920
+ 588 2921
+ 524 2922
+ 585 2923
+ 520 2924
+ 580 2925
+ 579 2926
+ 5 2927
+ 51 2928
+ 357 2929
= 2930 1
+ 300 2917
+ 51 2932
+ 357 2928
+ 51 2934
= 2935 665
= 2934 1
+ 300 2916
+ 1 2938
+ 357 2927
+ 5 2940
= 2941 8
= 2940 1
+ 300 2915
+ 508 2944
+ 357 2926
+ 579 2946
= 2947 685
= 2946 1
+ 300 2914
+ 510 2950
+ 357 2925
+ 580 2952
= 2953 692
= 2952 1
+ 300 2913
+ 513 2956
+ 357 2924
+ 520 2958
= 2959 706
= 2958 1
+ 300 2912
+ 516 2962
+ 357 2923
+ 585 2964
= 2965 727
= 2964 1
+ 300 2911
+ 517 2968
+ 357 2922
+ 524 2970
= 2971 734
= 2970 1
+ 300 2910
+ 520 2974
+ 357 2921
+ 588 2976
= 2977 755
= 2976 1
+ 300 2909
+ 522 2980
+ 357 2920
+ 590 2982
= 2983 769
+ 357 776
+ 591 1105
= 2985 2986
+ 425 8
+ 425 1
+ 5 2989
= 2988 2990
all 2991
spec 34 300 329
spec 2992 523 2993
spec 2987 556 2994
refl 2981
law 2996
subst 2984 2980 2734 2995 2997
+ 357 769
+ 590 1105
= 2999 3000
spec 2992 522 2993
spec 3001 2909 3002
subst 2979 2981 2735 2998 3003
refl 2975
law 3005
subst 2978 2974 2735 3004 3006
+ 357 755
+ 588 1105
= 3008 3009
spec 2992 520 2993
spec 3010 2910 3011
subst 2973 2975 2736 3007 3012
refl 2969
law 3014
subst 2972 2968 2736 3013 3015
+ 357 734
+ 524 1105
= 3017 3018
spec 2992 517 2993
spec 3019 2911 3020
subst 2967 2969 2737 3016 3021
refl 2963
law 3023
subst 2966 2962 2737 3022 3024
+ 357 727
+ 585 1105
= 3026 3027
spec 2992 516 2993
spec 3028 2912 3029
subst 2961 2963 2738 3025 3030
refl 2957
law 3032
subst 2960 2956 2738 3031 3033
+ 357 706
+ 520 1105
= 3035 3036
spec 2992 513 2993
spec 3037 2913 3038
subst 2955 2957 2739 3034 3039
refl 2951
law 3041
subst 2954 2950 2739 3040 3042
+ 357 692
+ 580 1105
= 3044 3045
spec 2992 510 2993
spec 3046 2914 3047
subst 2949 2951 2740 3043 3048
refl 2945
law 3050
subst 2948 2944 2740 3049 3051
+ 357 685
+ 579 1105
= 3053 3054
spec 2992 508 2993
spec 3055 2915 3056
subst 2943 2945 2741 3052 3057
refl 2939
law 3059
subst 2942 2938 2741 3058 3060
+ 357 8
+ 5 1105
= 3062 3063
spec 2992 1 2993
spec 3064 2916 3065
subst 2937 2939 2742 3061 3066
refl 2933
law 3068
subst 2936 2932 2742 3067 3069
+ 357 665
+ 51 1105
= 3071 3072
spec 2992 51 2993
spec 3073 2917 3074
subst 2931 2933 2743 3070 3075
+ 556 2034
+ 300 3077
+ 594 2051
+ 357 3079
= 3080 1105
= 3079 1
+ 523 555
+ 522 3083
+ 520 3084
+ 517 3085
+ 516 3086
+ 513 3087
+ 510 3088
+ 508 3089
+ 1 3090
+ 51 3091
+ 303 3092
+ 591 593
+ 590 3094
+ 588 3095
+ 524 3096
+ 585 3097
+ 520 3098
+ 580 3099
+ 579 3100
+ 5 3101
+ 51 3102
+ 358 3103
= 3104 1
+ 303 3091
+ 51 3106
+ 358 3102
+ 51 3108
= 3109 665
= 3108 1
+ 303 3090
+ 1 3112
+ 358 3101
+ 5 3114
= 3115 8
= 3114 1
+ 303 3089
+ 508 3118
+ 358 3100
+ 579 3120
= 3121 685
= 3120 1
+ 303 3088
+ 510 3124
+ 358 3099
+ 580 3126
= 3127 692
= 3126 1
+ 303 3087
+ 513 3130
+ 358 3098
+ 520 3132
= 3133 706
= 3132 1
+ 303 3086
+ 516 3136
+ 358 3097
+ 585 3138
= 3139 727
= 3138 1
+ 303 3085
+ 517 3142
+ 358 3096
+ 524 3144
= 3145 734
= 3144 1
+ 303 3084
+ 520 3148
+ 358 3095
+ 588 3150
= 3151 755
= 3150 1
+ 303 3083
+ 522 3154
+ 358 3094
+ 590 3156
= 3157 769
+ 358 776
+ 591 1107
= 3159 3160
+ 426 8
+ 426 1
+ 5 3163
= 3162 3164
all 3165
spec 34 303 329
spec 3166 523 3167
spec 3161 555 3168
refl 3155
law 3170
subst 3158 3154 2909 3169 3171
+ 358 769
+ 590 1107
= 3173 3174
spec 3166 522 3167
spec 3175 3083 3176
subst 3153 3155 2910 3172 3177
refl 3149
law 3179
subst 3152 3148 2910 3178 3180
+ 358 755
+ 588 1107
= 3182 3183
spec 3166 520 3167
spec 3184 3084 3185
subst 3147 3149 2911 3181 3186
refl 3143
law 3188
subst 3146 3142 2911 3187 3189
+ 358 734
+ 524 1107
= 3191 3192
spec 3166 517 3167
spec 3193 3085 3194
subst 3141 3143 2912 3190 3195
refl 3137
law 3197
subst 3140 3136 2912 3196 3198
+ 358 727
+ 585 1107
= 3200 3201
spec 3166 516 3167
spec 3202 3086 3203
subst 3135 3137 2913 3199 3204
refl 3131
law 3206
subst 3134 3130 2913 3205 3207
+ 358 706
+ 520 1107
= 3209 3210
spec 3166 513 3167
spec 3211 3087 3212
subst 3129 3131 2914 3208 3213
refl 3125
law 3215
subst 3128 3124 2914 3214 3216
+ 358 692
+ 580 1107
= 3218 3219
spec 3166 510 3167
spec 3220 3088 3221
subst 3123 3125 2915 3217 3222
refl 3119
law 3224
subst 3122 3118 2915 3223 3225
+ 358 685
+ 579 1107
= 3227 3228
spec 3166 508 3167
spec 3229 3089 3230
subst 3117 3119 2916 3226 3231
refl 3113
law 3233
subst 3116 3112 2916 3232 3234
+ 358 8
+ 5 1107
= 3236 3237
spec 3166 1 3167
spec 3238 3090 3239
subst 3111 3113 2917 3235 3240
refl 3107
law 3242
subst 3110 3106 2917 3241 3243
+ 358 665
+ 51 1107
= 3245 3246
spec 3166 51 3167
spec 3247 3091 3248
subst 3105 3107 2918 3244 3249
+ 555 2034
+ 303 3251
+ 593 2051
+ 358 3253
= 3254 1107
= 3253 1
+ 523 293
+ 522 3257
+ 520 3258
+ 517 3259
+ 516 3260
+ 513 3261
+ 510 3262
+ 508 3263
+ 1 3264
+ 51 3265
+ 296 3266
+ 591 354
+ 590 3268
+ 588 3269
+ 524 3270
+ 585 3271
+ 520 3272
+ 580 3273
+ 579 3274
+ 5 3275
+ 51 3276
+ 293 3277
= 3278 1
+ 296 3265
+ 51 3280
+ 293 3276
+ 51 3282
= 3283 665
= 3282 1
+ 296 3264
+ 1 3286
+ 293 3275
+ 5 3288
= 3289 8
= 3288 1
+ 296 3263
+ 508 3292
+ 293 3274
+ 579 3294
= 3295 685
= 3294 1
+ 296 3262
+ 510 3298
+ 293 3273
+ 580 3300
= 3301 692
= 3300 1
+ 296 3261
+ 513 3304
+ 293 3272
+ 520 3306
= 3307 706
= 3306 1
+ 296 3260
+ 516 3310
+ 293 3271
+ 585 3312
= 3313 727
= 3312 1
+ 296 3259
+ 517 3316
+ 293 3270
+ 524 3318
= 3319 734
= 3318 1
+ 296 3258
+ 520 3322
+ 293 3269
+ 588 3324
= 3325 755
= 3324 1
+ 296 3257
+ 522 3328
+ 293 3268
+ 590 3330
= 3331 769
+ 293 776
+ 591 1458
= 3333 3334
+ 354 8
+ 354 1
+ 5 3337
= 3336 3338
all 3339
spec 34 296 329
spec 3340 523 3341
spec 3335 293 3342
refl 3329
law 3344
subst 3332 3328 3083 3343 3345
+ 293 769
+ 590 1458
= 3347 3348
spec 3340 522 3341
spec 3349 3257 3350
subst 3327 3329 3084 3346 3351
refl 3323
law 3353
subst 3326 3322 3084 3352 3354
+ 293 755
+ 588 1458
= 3356 3357
spec 3340 520 3341
spec 3358 3258 3359
subst 3321 3323 3085 3355 3360
refl 3317
law 3362
subst 3320 3316 3085 3361 3363
+ 293 734
+ 524 1458
= 3365 3366
spec 3340 517 3341
spec 3367 3259 3368
subst 3315 3317 3086 3364 3369
refl 3311
law 3371
subst 3314 3310 3086 3370 3372
+ 293 727
+ 585 1458
= 3374 3375
spec 3340 516 3341
spec 3376 3260 3377
subst 3309 3311 3087 3373 3378
refl 3305
law 3380
subst 3308 3304 3087 3379 3381
+ 293 706
+ 520 1458
= 3383 3384
spec 3340 513 3341
spec 3385 3261 3386
subst 3303 3305 3088 3382 3387
refl 3299
law 3389
subst 3302 3298 3088 3388 3390
+ 293 692
+ 580 1458
= 3392 3393
spec 3340 510 3341
spec 3394 3262 3395
subst 3297 3299 3089 3391 3396
refl 3293
law 3398
subst 3296 3292 3089 3397 3399
+ 293 685
+ 579 1458
= 3401 3402
spec 3340 508 3341
spec 3403 3263 3404
subst 3291 3293 3090 3400 3405
refl 3287
law 3407
subst 3290 3286 3090 3406 3408
+ 293 8
+ 5 1458
= 3410 3411
spec 3340 1 3341
spec 3412 3264 3413
subst 3285 3287 3091 3409 3414
refl 3281
law 3416
subst 3284 3280 3091 3415 3417
+ 293 665
+ 51 1458
= 3419 3420
spec 3340 51 3341
spec 3421 3265 3422
subst 3279 3281 3092 3418 3423
+ 293 2034
+ 296 3425
+ 354 2051
+ 293 3427
= 3428 1458
= 3427 1
+ 293 2033
+ 51 3431
+ 354 2050
+ 51 3433
= 3434 665
= 3433 1
+ 293 2032
+ 1 3437
+ 354 2049
+ 5 3439
= 3440 8
= 3439 1
+ 293 2031
+ 508 3443
+ 354 2048
+ 579 3445
= 3446 685
= 3445 1
+ 293 2030
+ 510 3449
+ 354 2047
+ 580 3451
= 3452 692
= 3451 1
+ 293 2029
+ 513 3455
+ 354 2046
+ 520 3457
= 3458 706
= 3457 1
+ 293 2028
+ 516 3461
+ 354 2045
+ 585 3463
= 3464 727
= 3463 1
+ 293 2027
+ 517 3467
+ 354 2044
+ 524 3469
= 3470 734
= 3469 1
+ 293 2026
+ 520 3473
+ 354 2043
+ 588 3475
= 3476 755
= 3475 1
+ 293 523
+ 522 3479
+ 354 591
+ 590 3481
= 3482 769
+ 1 354
= 3337 3484
spec 15 293 329
spec 3485 523 3486
refl 3480
law 3488
subst 3483 3479 3257 3487 3489
+ 354 769
+ 590 3337
= 3491 3492
+ 422 8
+ 422 1
+ 5 3495
= 3494 3496
all 3497
spec 34 293 329
spec 3498 522 3499
spec 3493 523 3500
subst 3478 3480 3258 3490 3501
refl 3474
law 3503
subst 3477 3473 3258 3502 3504
+ 354 755
+ 588 3337
= 3506 3507
spec 3498 520 3499
spec 3508 2026 3509
subst 3472 3474 3259 3505 3510
refl 3468
law 3512
subst 3471 3467 3259 3511 3513
+ 354 734
+ 524 3337
= 3515 3516
spec 3498 517 3499
spec 3517 2027 3518
subst 3466 3468 3260 3514 3519
refl 3462
law 3521
subst 3465 3461 3260 3520 3522
+ 354 727
+ 585 3337
= 3524 3525
spec 3498 516 3499
spec 3526 2028 3527
subst 3460 3462 3261 3523 3528
refl 3456
law 3530
subst 3459 3455 3261 3529 3531
+ 354 706
+ 520 3337
= 3533 3534
spec 3498 513 3499
spec 3535 2029 3536
subst 3454 3456 3262 3532 3537
refl 3450
law 3539
subst 3453 3449 3262 3538 3540
+ 354 692
+ 580 3337
= 3542 3543
spec 3498 510 3499
spec 3544 2030 3545
subst 3448 3450 3263 3541 3546
refl 3444
law 3548
subst 3447 3443 3263 3547 3549
+ 354 685
+ 579 3337
= 3551 3552
spec 3498 508 3499
spec 3553 2031 3554
subst 3442 3444 3264 3550 3555
refl 3438
law 3557
subst 3441 3437 3264 3556 3558
spec 3498 1 3499
spec 3339 2032 3560
subst 3436 3438 3265 3559 3561
refl 3432
law 3563
subst 3435 3431 3265 3562 3564
+ 354 665
+ 51 3337
= 3566 3567
spec 3498 51 3499
spec 3568 2033 3569
subst 3430 3432 3266 3565 3570
refl 3426
law 3572
subst 3429 3425 3266 3571 3573
+ 593 1
+ 293 3337
= 3575 3576
+ 354 5
+ 3578 1
= 3579 3336
all 3580
spec 23 296 329
spec 3581 293 3582
spec 3577 2034 3583
subst 3256 3426 3267 3574 3584
subst 3256 3267 3092 3424 3585
refl 3252
law 3587
subst 3255 3251 3092 3586 3588
+ 594 1
+ 358 3575
= 3590 3591
+ 426 5
+ 3593 1
= 3594 3162
all 3595
spec 23 303 329
spec 3596 555 3597
spec 3592 2034 3598
subst 3082 3252 3093 3589 3599
subst 3082 3093 2918 3250 3600
refl 3078
law 3602
subst 3081 3077 2918 3601 3603
+ 595 1
+ 357 3590
= 3605 3606
+ 425 5
+ 3608 1
= 3609 2988
all 3610
spec 23 300 329
spec 3611 556 3612
spec 3607 2034 3613
subst 2908 3078 2919 3604 3614
subst 2908 2919 2743 3076 3615
refl 2904
law 3617
subst 2907 2903 2743 3616 3618
+ 596 1
+ 592 3605
= 3620 3621
+ 2813 5
+ 3623 1
= 3624 2814
all 3625
spec 23 524 329
spec 3626 557 3627
spec 3622 2034 3628
subst 2733 2904 2744 3619 3629
subst 2733 2744 2600 2902 3630
refl 2729
law 3632
subst 2732 2728 2600 3631 3633
+ 2036 1
+ 589 3620
= 3635 3636
+ 2656 5
+ 3638 1
= 3639 2657
all 3640
spec 23 521 329
spec 3641 558 3642
spec 3637 2034 3643
subst 2592 2729 2601 3634 3644
subst 2592 2601 2475 2727 3645
refl 2588
law 3647
subst 2591 2587 2475 3646 3648
+ 2037 1
+ 587 3635
= 3650 3651
+ 2524 5
+ 3653 1
= 3654 2525
all 3655
spec 23 519 329
spec 3656 2019 3657
spec 3652 2034 3658
subst 2468 2588 2476 3649 3659
subst 2468 2476 2351 2586 3660
refl 2464
law 3662
subst 2467 2463 2351 3661 3663
+ 2038 1
+ 586 3650
= 3665 3666
+ 2400 5
+ 3668 1
= 3669 2401
all 3670
spec 23 518 329
spec 3671 2020 3672
spec 3667 2034 3673
subst 2344 2464 2352 3664 3674
subst 2344 2352 2259 2462 3675
refl 2340
law 3677
subst 2343 2339 2259 3676 3678
+ 2039 1
+ 584 3665
= 3680 3681
+ 2294 5
+ 3683 1
= 3684 2295
all 3685
spec 23 515 329
spec 3686 2021 3687
spec 3682 2034 3688
subst 2254 2340 2260 3679 3689
subst 2254 2260 2169 2338 3690
refl 2250
law 3692
subst 2253 2249 2169 3691 3693
+ 2040 1
+ 583 3680
= 3695 3696
+ 2204 5
+ 3698 1
= 3699 2205
all 3700
spec 23 514 329
spec 3701 2022 3702
spec 3697 2034 3703
subst 2164 2250 2170 3694 3704
subst 2164 2170 2094 2248 3705
refl 2160
law 3707
subst 2163 2159 2094 3706 3708
+ 2041 1
+ 582 3695
= 3710 3711
+ 2123 5
+ 3713 1
= 3714 2124
all 3715
spec 23 512 329
spec 3716 2023 3717
spec 3712 2034 3718
subst 2090 2160 2095 3709 3719
subst 2090 2095 2055 2158 3720
refl 2086
law 3722
subst 2089 2085 2055 3721 3723
+ 2042 1
+ 516 3710
= 3725 3726
+ 585 5
+ 3728 1
= 3729 2069
all 3730
spec 23 506 329
spec 3731 2024 3732
spec 3727 2034 3733
subst 2053 2086 2056 3724 3734
subst 2053 2056 575 2084 3735
+ 2025 399
+ 2042 496
= 3738 3725
= 496 1
+ 2034 0
add0 2034
law 3742
+ 2034 398
+ 2051 495
+ 2051 1
= 3745 3746
= 495 1
+ 521 524
+ 519 3749
+ 518 3750
+ 515 3751
+ 514 3752
+ 512 3753
+ 506 3754
* 3755 0
mul0 3755
law 3757
* 1 0
= 495 3759
= 472 1
+ 519 524
+ 515 3762
+ 512 3763
+ 518 521
+ 514 3765
+ 506 3766
+ 3764 3767
+ 587 592
+ 584 3769
+ 582 3770
+ 586 589
+ 583 3772
+ 516 3773
+ 3771 3774
= 3775 1
+ 506 3753
+ 512 3777
+ 582 678
+ 516 699
= 3779 3780
spec 2128 506 2129
spec 3781 3753 3782
+ 3763 3767
+ 512 3784
+ 3770 3774
+ 582 3786
= 3787 699
= 3786 1
+ 514 3751
+ 506 3790
+ 515 3791
+ 589 592
+ 587 3793
+ 586 3794
+ 583 3795
+ 516 3796
+ 584 3797
= 3798 1
+ 515 3790
+ 506 3800
+ 584 3796
+ 516 3802
= 3803 678
+ 584 713
+ 583 720
= 3805 3806
spec 2299 514 2300
spec 3807 3751 3808
refl 3801
law 3810
subst 3804 3800 3753 3809 3811
+ 584 678
+ 516 720
= 3813 3814
spec 2299 506 2300
spec 3815 3790 3816
subst 3799 3801 3777 3812 3817
+ 3762 3767
+ 515 3819
+ 3769 3774
+ 584 3821
= 3822 720
= 3821 1
+ 518 3749
+ 514 3825
+ 506 3826
+ 519 3827
+ 586 3793
+ 583 3829
+ 516 3830
+ 587 3831
= 3832 1
+ 519 3826
+ 506 3834
+ 587 3830
+ 516 3836
= 3837 678
= 3836 1
+ 519 3825
+ 514 3840
+ 587 3829
+ 583 3842
= 3843 713
+ 587 741
+ 586 748
= 3845 3846
spec 2529 518 2530
spec 3847 3749 3848
refl 3841
law 3850
subst 3844 3840 3751 3849 3851
+ 587 713
+ 583 748
= 3853 3854
spec 2529 514 2530
spec 3855 3825 3856
subst 3839 3841 3790 3852 3857
refl 3835
law 3859
subst 3838 3834 3790 3858 3860
+ 587 678
+ 516 748
= 3862 3863
spec 2529 506 2530
spec 3864 3826 3865
subst 3833 3835 3791 3861 3866
+ 524 3767
+ 519 3868
+ 592 3774
+ 587 3870
= 3871 748
= 3870 1
+ 524 3766
+ 506 3874
+ 592 3773
+ 516 3876
= 3877 678
= 3876 1
+ 524 3765
+ 514 3880
+ 592 3772
+ 583 3882
= 3883 713
= 3882 1
+ 524 521
+ 518 3886
+ 592 589
+ 586 3888
= 3889 741
+ 1 592
= 778 3891
spec 15 524 329
spec 3892 521 3893
refl 3887
law 3895
subst 3890 3886 3749 3894 3896
+ 592 741
+ 586 778
= 3898 3899
spec 2818 518 2819
spec 3900 521 3901
subst 3885 3887 3825 3897 3902
refl 3881
law 3904
subst 3884 3880 3825 3903 3905
+ 592 713
+ 583 778
= 3907 3908
spec 2818 514 2819
spec 3909 3765 3910
subst 3879 3881 3826 3906 3911
refl 3875
law 3913
subst 3878 3874 3826 3912 3914
+ 592 678
+ 516 778
= 3916 3917
spec 2818 506 2819
spec 3918 3766 3919
subst 3873 3875 3827 3915 3920
refl 3869
law 3922
subst 3872 3868 3827 3921 3923
+ 3769 1
+ 587 778
= 3925 3926
spec 3656 524 3657
spec 3927 3767 3928
subst 3824 3869 3828 3924 3929
subst 3824 3828 3791 3867 3930
refl 3820
law 3932
subst 3823 3819 3791 3931 3933
+ 3770 1
+ 584 3925
= 3935 3936
spec 3686 3762 3687
spec 3937 3767 3938
subst 3789 3820 3792 3934 3939
subst 3789 3792 3777 3818 3940
refl 3785
law 3942
subst 3788 3784 3777 3941 3943
+ 3771 1
+ 582 3935
= 3945 3946
spec 3716 3763 3717
spec 3947 3767 3948
subst 3776 3785 3778 3944 3949
subst 3776 3778 3755 3783 3950
+ 3764 348
+ 3771 471
= 3953 3945
= 471 1
* 5 295
* 17 292
* 112 292
* 127 295
+ 3958 3959
+ 3957 3960
+ 3956 3961
* 3962 298
* 112 302
* 127 302
+ 3965 507
+ 3964 3966
+ 3957 3967
* 3968 301
= 3969 1
* 3956 298
* 3961 298
+ 3971 3972
* 3957 301
* 3967 301
+ 3974 3975
= 3976 1
+ 506 3972
+ 516 3975
= 3979 678
= 3975 1
* 3957 298
* 3960 298
+ 3982 3983
* 3964 301
* 3966 301
+ 3985 3986
= 3987 1
+ 514 3983
+ 583 3986
= 3990 713
= 3986 1
* 3958 298
* 3959 298
+ 3993 3994
* 3965 301
* 507 301
+ 3996 3997
= 3998 1
+ 518 3994
+ 586 3997
= 4001 741
= 3997 1
* 295 298
* 127 4004
* 292 301
* 298 4006
* 298 1
= 4007 4008
* 292 1
* 1 292
= 4010 4011
spec 66 295 329
spec 4012 298 4013
refl 4005
law 4015
subst 4009 4004 505 4014 4016
* 507 1
* 298 4010
= 4018 4019
* 386 1
* 301 59
= 4021 4022
all 4023
spec 86 127 329
spec 4024 295 4025
spec 4020 298 4026
subst 4003 4005 521 4017 4027
refl 4000
law 4029
subst 4002 3994 521 4028 4030
+ 1 3997
= 3998 4032
= 3996 1
* 112 445
* 302 301
* 127 4036
* 127 1
= 4037 4038
* 302 1
* 1 302
= 4040 4041
spec 66 292 329
spec 4042 298 4043
refl 4035
law 4045
subst 4039 445 507 4044 4046
* 3965 1
* 127 4040
= 4048 4049
* 391 1
* 298 59
= 4051 4052
all 4053
spec 86 112 329
spec 4054 292 4055
spec 4050 298 4056
subst 4034 4035 518 4047 4057
refl 3995
law 4059
subst 4033 3993 518 4058 4060
subst 3999 4000 3765 4031 4061
* 3966 1
+ 4048 4018
= 4063 4064
+ 300 5
* 4066 1
* 300 1
+ 4068 59
= 4067 4069
all 4070
spec 80 3958 329
spec 4071 3959 4072
spec 4065 298 4073
subst 3992 3995 3765 4062 4074
refl 3989
law 4076
subst 3991 3983 3765 4075 4077
+ 1 3986
= 3987 4079
= 3985 1
* 17 445
* 112 4036
* 112 1
= 4083 4084
refl 4082
law 4086
subst 4085 445 507 4044 4087
* 3964 1
* 112 4040
= 4089 4090
* 127 5
* 4092 1
* 127 59
= 4093 4094
all 4095
spec 86 17 329
spec 4096 292 4097
spec 4091 298 4098
subst 4081 4082 514 4088 4099
refl 3984
law 4101
subst 4080 3982 514 4100 4102
subst 3988 3989 3766 4078 4103
* 3967 1
+ 4089 4063
= 4105 4106
* 127 299
+ 4108 5
* 4109 1
* 4108 1
+ 4111 59
= 4110 4112
all 4113
spec 80 3957 329
spec 4114 3960 4115
spec 4107 298 4116
subst 3981 3984 3766 4104 4117
refl 3978
law 4119
subst 3980 3972 3766 4118 4120
+ 1 3975
= 3976 4122
= 3974 1
* 5 4004
* 17 4006
= 4126 70
refl 4125
law 4128
subst 4127 4004 505 4014 4129
* 3957 1
* 17 4010
= 4131 4132
* 135 1
* 112 59
= 4134 4135
all 4136
spec 86 5 329
spec 4137 295 4138
spec 4133 298 4139
subst 4124 4125 506 4130 4140
refl 3973
law 4142
subst 4123 3971 506 4141 4143
subst 3977 3978 3767 4121 4144
* 3968 1
+ 4131 4105
= 4146 4147
+ 3964 5
* 4149 1
+ 4089 59
= 4150 4151
all 4152
spec 80 3956 329
spec 4153 3961 4154
spec 4148 298 4155
subst 3970 3973 3767 4145 4156
* 1 301
= 471 4158
= 470 1
+ 3956 3959
+ 3957 3958
+ 4161 4162
+ 3957 507
+ 3964 3965
+ 4164 4165
= 4166 1
+ 3959 4162
+ 3956 4168
+ 507 4165
+ 3957 4170
+ 3957 1
= 4171 4172
= 4170 1
+ 3959 3958
+ 3957 4175
+ 507 3965
+ 3964 4177
+ 3964 1
= 4178 4179
+ 507 1
+ 1 507
= 4181 4182
spec 15 3959 329
spec 4183 3958 4184
refl 4176
law 4186
subst 4180 4175 3960 4185 4187
+ 507 4179
+ 3964 4181
= 4189 4190
+ 303 8
+ 303 1
+ 5 4193
= 4192 4194
all 4195
spec 34 3959 329
spec 4196 3957 4197
spec 4191 3958 4198
subst 4174 4176 3961 4188 4199
refl 4169
law 4201
subst 4173 4168 3961 4200 4202
+ 4164 1
+ 3957 4181
= 4204 4205
+ 4149 1
+ 3964 8
= 4207 4208
all 4209
spec 23 3956 329
spec 4210 3959 4211
spec 4206 4162 4212
subst 4167 4169 3962 4203 4213
+ 4161 331
+ 4164 469
= 4216 4204
= 469 1
+ 17 112
* 4219 292
+ 112 127
* 4221 1
+ 4084 4038
= 4222 4223
* 319 1
+ 4038 59
= 4225 4226
all 4227
spec 80 17 329
spec 4228 112 4229
spec 4224 292 4230
= 469 4041
+ 1 127
= 128 4233
spec 15 112 329
spec 4234 17 4235
refl 331
law 4237
subst 4232 322 4219 4236 4238
subst 4218 4220 4162 4231 4239
refl 4215
law 4241
subst 4217 331 4162 4240 4242
+ 1 469
= 470 4244
= 468 1
+ 5 127
* 4247 295
+ 17 298
* 4249 1
+ 70 4008
= 4250 4251
* 146 1
+ 4084 59
= 4253 4254
all 4255
spec 80 5 329
spec 4256 127 4257
spec 4252 295 4258
= 468 4011
+ 298 1
+ 1 298
= 4261 4262
spec 15 127 329
spec 4263 5 4264
refl 330
law 4266
subst 4260 319 4247 4265 4267
subst 4246 4248 4161 4259 4268
refl 332
law 4270
subst 4245 330 4161 4269 4271
subst 4160 4215 4163 4243 4272
subst 4160 4163 3962 4214 4273
refl 348
law 4275
subst 4159 332 3962 4274 4276
subst 3955 3963 3767 4157 4277
refl 3952
law 4279
subst 3954 348 3767 4278 4280
+ 1 471
= 472 4282
= 467 1
* 5 292
* 17 295
* 112 295
* 127 292
+ 4287 4288
+ 4286 4289
+ 4285 4290
* 4291 301
* 17 302
+ 4288 312
+ 3958 4294
+ 4293 4295
* 4296 294
= 4297 1
* 4285 301
* 4290 301
+ 4299 4300
* 4293 294
* 4295 294
+ 4302 4303
= 4304 1
+ 512 4300
+ 582 4303
= 4307 699
= 4303 1
* 4286 301
* 4289 301
+ 4310 4311
* 3958 294
* 4294 294
+ 4313 4314
= 4315 1
+ 515 4311
+ 584 4314
= 4318 720
= 4314 1
* 4287 301
* 4288 301
+ 4321 4322
* 4288 294
* 312 294
+ 4324 4325
= 4326 1
+ 519 4322
+ 587 4325
= 4329 748
= 4325 1
* 127 4006
* 302 294
* 298 4333
= 4334 4008
spec 4042 301 4043
refl 4332
law 4337
subst 4335 4006 511 4336 4338
* 312 1
* 298 4040
= 4340 4341
spec 4024 292 4025
spec 4342 301 4343
subst 4331 4332 524 4339 4344
refl 4328
law 4346
subst 4330 4322 524 4345 4347
+ 1 4325
= 4326 4349
= 4324 1
* 295 301
* 112 4352
* 292 294
* 127 4354
= 4355 4038
spec 4012 301 4013
refl 4353
law 4358
subst 4356 4352 509 4357 4359
* 4288 1
* 127 4010
= 4361 4362
spec 4054 295 4055
spec 4363 301 4364
subst 4351 4353 519 4360 4365
refl 4323
law 4367
subst 4350 4321 519 4366 4368
subst 4327 4328 3762 4348 4369
* 4294 1
+ 4361 4340
= 4371 4372
+ 312 5
* 4374 1
+ 4340 59
= 4375 4376
all 4377
spec 80 4287 329
spec 4378 4288 4379
spec 4373 301 4380
subst 4320 4323 3762 4370 4381
refl 4317
law 4383
subst 4319 4311 3762 4382 4384
+ 1 4314
= 4315 4386
= 4313 1
* 17 4352
* 112 4354
= 4390 4084
refl 4389
law 4392
subst 4391 4352 509 4357 4393
* 3958 1
* 112 4010
= 4395 4396
spec 4096 295 4097
spec 4397 301 4398
subst 4388 4389 515 4394 4399
refl 4312
law 4401
subst 4387 4310 515 4400 4402
subst 4316 4317 3763 4385 4403
* 4295 1
+ 4395 4371
= 4405 4406
+ 3965 5
* 4408 1
+ 4048 59
= 4409 4410
all 4411
spec 80 4286 329
spec 4412 4289 4413
spec 4407 301 4414
subst 4309 4312 3763 4404 4415
refl 4306
law 4417
subst 4308 4300 3763 4416 4418
+ 1 4303
= 4304 4420
= 4302 1
* 5 4006
* 17 4333
= 4424 70
refl 4423
law 4426
subst 4425 4006 511 4336 4427
* 4293 1
* 17 4040
= 4429 4430
spec 4137 292 4138
spec 4431 301 4432
subst 4422 4423 512 4428 4433
refl 4301
law 4435
subst 4421 4299 512 4434 4436
subst 4305 4306 3764 4419 4437
* 4296 1
+ 4429 4405
= 4439 4440
* 112 299
+ 4442 5
* 4443 1
* 4442 1
+ 4445 59
= 4444 4446
all 4447
spec 80 4285 329
spec 4448 4290 4449
spec 4441 301 4450
subst 4298 4301 3764 4438 4451
* 1 294
= 467 4453
= 466 1
+ 4286 4287
+ 4285 4288
+ 4456 4457
+ 3958 4288
+ 4293 312
+ 4459 4460
= 4461 1
+ 4285 4289
+ 4286 4463
+ 4293 1
+ 3958 4465
+ 3958 1
+ 4293 4467
= 4466 4468
+ 3965 8
+ 3965 1
+ 5 4471
= 4470 4472
all 4473
spec 34 4286 329
spec 4474 4285 4475
spec 4469 4289 4476
+ 4287 4457
+ 4286 4478
+ 4288 4460
+ 3958 4480
= 4481 4467
+ 4288 4465
+ 4288 1
+ 4293 4484
= 4483 4485
+ 312 8
+ 312 1
+ 5 4488
= 4487 4489
all 4490
spec 34 4287 329
spec 4491 4285 4492
spec 4486 4288 4493
refl 4479
law 4495
subst 4482 4478 4463 4494 4496
+ 4459 1
+ 3958 4484
= 4498 4499
+ 4408 1
= 4501 4470
all 4502
spec 23 4286 329
spec 4503 4287 4504
spec 4500 4457 4505
subst 4462 4479 4464 4497 4506
subst 4462 4464 4291 4477 4507
+ 4456 336
+ 4459 465
= 4510 4498
= 465 1
* 4247 292
spec 4252 292 4258
= 465 4041
refl 336
law 4516
subst 4515 319 4247 4265 4517
subst 4512 4513 4457 4514 4518
refl 4509
law 4520
subst 4511 336 4457 4519 4521
+ 1 465
= 466 4523
= 463 1
* 4219 295
spec 4224 295 4230
= 463 4011
refl 335
law 4529
subst 4528 322 4219 4236 4530
subst 4525 4526 4456 4527 4531
refl 337
law 4533
subst 4524 335 4456 4532 4534
subst 4455 4509 4458 4522 4535
subst 4455 4458 4291 4508 4536
refl 347
law 4538
subst 4454 337 4291 4537 4539
subst 4284 4292 3764 4452 4540
refl 349
law 4542
subst 4283 347 3764 4541 4543
subst 3761 3952 3768 4281 4544
subst 3761 3768 3755 3951 4545
refl 398
law 4547
subst 3760 349 3755 4546 4548
subst 3748 3756 0 3758 4549
refl 3744
law 4551
subst 3747 398 0 4550 4552
+ 1 495
= 496 4554
= 494 1
* 2034 51
* 2051 51
= 4558 1
* 51 51
* 2033 51
+ 4560 4561
* 2050 51
+ 4560 4563
= 4564 1
+ 51 4561
+ 51 4563
= 4567 665
= 4563 1
* 2032 51
+ 52 4570
* 5 51
* 2049 51
+ 4572 4573
= 4574 1
+ 1 4570
+ 5 4573
= 4577 8
= 4573 1
* 508 51
* 2031 51
+ 4580 4581
* 579 51
* 2048 51
+ 4583 4584
= 4585 1
+ 508 4581
+ 579 4584
= 4588 685
= 4584 1
* 510 51
* 2030 51
+ 4591 4592
* 580 51
* 2047 51
+ 4594 4595
= 4596 1
+ 510 4592
+ 580 4595
= 4599 692
= 4595 1
* 513 51
* 2029 51
+ 4602 4603
* 520 51
* 2046 51
+ 4605 4606
= 4607 1
+ 513 4603
+ 520 4606
= 4610 706
= 4606 1
* 516 51
* 2028 51
+ 4613 4614
* 585 51
* 2045 51
+ 4616 4617
= 4618 1
+ 516 4614
+ 585 4617
= 4621 727
= 4617 1
* 517 51
* 2027 51
+ 4624 4625
* 524 51
* 2044 51
+ 4627 4628
= 4629 1
+ 517 4625
+ 524 4628
= 4632 734
= 4628 1
* 2026 51
+ 4605 4635
* 588 51
* 2043 51
+ 4637 4638
= 4639 1
+ 520 4635
+ 588 4638
= 4642 755
= 4638 1
* 522 51
* 523 51
+ 4645 4646
* 590 51
* 591 51
+ 4648 4649
= 4650 1
+ 522 4646
+ 590 4649
= 4653 769
spec 53 523 329
refl 4652
law 4656
subst 4654 4646 523 4655 4657
+ 1 4649
= 4650 4659
spec 53 522 329
refl 4647
law 4662
subst 4660 4645 522 4661 4663
subst 4651 4652 2026 4658 4664
* 2043 1
* 590 1
* 591 1
+ 4667 4668
= 4666 4669
* 301 358
+ 4671 5
* 4672 1
* 4671 1
+ 4674 59
= 4673 4675
all 4676
spec 80 522 329
spec 4677 523 4678
spec 4670 51 4679
subst 4644 4647 2026 4665 4680
refl 4641
law 4682
subst 4643 4635 2026 4681 4683
+ 1 4638
= 4639 4685
spec 53 520 329
refl 4636
law 4688
subst 4686 4605 520 4687 4689
subst 4640 4641 2027 4684 4690
* 2044 1
* 588 1
+ 4693 4666
= 4692 4694
* 298 2122
+ 4696 5
* 4697 1
* 4696 1
+ 4699 59
= 4698 4700
all 4701
spec 80 520 329
spec 4702 2026 4703
spec 4695 51 4704
subst 4634 4636 2027 4691 4705
refl 4631
law 4707
subst 4633 4625 2027 4706 4708
+ 1 4628
= 4629 4710
spec 53 517 329
refl 4626
law 4713
subst 4711 4624 517 4712 4714
subst 4630 4631 2028 4709 4715
* 2045 1
* 524 1
+ 4718 4692
= 4717 4719
+ 592 5
* 4721 1
* 592 1
+ 4723 59
= 4722 4724
all 4725
spec 80 517 329
spec 4726 2027 4727
spec 4720 51 4728
subst 4623 4626 2028 4716 4729
refl 4620
law 4731
subst 4622 4614 2028 4730 4732
+ 1 4617
= 4618 4734
spec 53 516 329
refl 4615
law 4737
subst 4735 4613 516 4736 4738
subst 4619 4620 2029 4733 4739
* 2046 1
* 585 1
+ 4742 4717
= 4741 4743
* 127 2122
+ 4745 5
* 4746 1
* 4745 1
+ 4748 59
= 4747 4749
all 4750
spec 80 516 329
spec 4751 2028 4752
spec 4744 51 4753
subst 4612 4615 2029 4740 4754
refl 4609
law 4756
subst 4611 4603 2029 4755 4757
+ 1 4606
= 4607 4759
spec 53 513 329
refl 4604
law 4762
subst 4760 4602 513 4761 4763
subst 4608 4609 2030 4758 4764
* 2047 1
* 520 1
+ 4767 4741
= 4766 4768
+ 588 5
* 4770 1
+ 4693 59
= 4771 4772
all 4773
spec 80 513 329
spec 4774 2029 4775
spec 4769 51 4776
subst 4601 4604 2030 4765 4777
refl 4598
law 4779
subst 4600 4592 2030 4778 4780
+ 1 4595
= 4596 4782
spec 53 510 329
refl 4593
law 4785
subst 4783 4591 510 4784 4786
subst 4597 4598 2031 4781 4787
* 2048 1
* 580 1
+ 4790 4766
= 4789 4791
* 112 363
+ 4793 5
* 4794 1
* 4793 1
+ 4796 59
= 4795 4797
all 4798
spec 80 510 329
spec 4799 2030 4800
spec 4792 51 4801
subst 4590 4593 2031 4788 4802
refl 4587
law 4804
subst 4589 4581 2031 4803 4805
+ 1 4584
= 4585 4807
spec 53 508 329
refl 4582
law 4810
subst 4808 4580 508 4809 4811
subst 4586 4587 2032 4806 4812
* 2049 1
* 579 1
+ 4815 4789
= 4814 4816
* 112 358
+ 4818 5
* 4819 1
* 4818 1
+ 4821 59
= 4820 4822
all 4823
spec 80 508 329
spec 4824 2031 4825
spec 4817 51 4826
subst 4579 4582 2032 4813 4827
refl 4576
law 4829
subst 4578 4570 2032 4828 4830
+ 1 4573
= 4574 4832
spec 53 1 329
refl 4571
law 4835
subst 4833 52 1 4834 4836
subst 4575 4576 2033 4831 4837
* 2050 1
+ 59 4814
= 4839 4840
spec 80 1 329
spec 79 2032 4842
spec 4841 51 4843
subst 4569 4571 2033 4838 4844
refl 4566
law 4846
subst 4568 4561 2033 4845 4847
+ 1 4563
= 4564 4849
spec 56 51 329
refl 4562
law 4852
subst 4850 4560 51 4851 4853
subst 4565 4566 2034 4848 4854
* 2051 1
+ 55 4839
= 4856 4857
+ 51 5
* 4859 1
+ 55 59
= 4860 4861
all 4862
spec 80 51 329
spec 4863 2033 4864
spec 4858 51 4865
subst 4559 4562 2034 4855 4866
= 494 52
= 478 1
+ 51 2032
+ 4870 1
+ 51 2049
+ 4872 5
= 4873 1
+ 2032 1
+ 51 4875
+ 2049 5
+ 51 4877
= 4878 665
= 4877 1
+ 1 2031
+ 508 4881
+ 579 8
+ 5 685
= 4883 4884
+ 4818 8
+ 4818 1
+ 5 4887
= 4886 4888
all 4889
spec 34 508 329
spec 4890 1 4891
spec 4885 2031 4892
+ 2031 1
+ 508 4894
+ 2048 5
+ 579 4896
= 4897 685
= 4896 1
+ 1 2030
+ 510 4900
+ 580 8
+ 5 692
= 4902 4903
+ 4793 8
+ 4793 1
+ 5 4906
= 4905 4907
all 4908
spec 34 510 329
spec 4909 1 4910
spec 4904 2030 4911
+ 2030 1
+ 510 4913
+ 2047 5
+ 580 4915
= 4916 692
= 4915 1
+ 1 2029
+ 513 4919
+ 520 8
+ 5 706
= 4921 4922
+ 588 8
+ 5 755
= 4924 4925
all 4926
spec 34 513 329
spec 4927 1 4928
spec 4923 2029 4929
+ 2029 1
+ 513 4931
+ 2046 5
+ 520 4933
= 4934 706
= 4933 1
+ 1 2028
+ 516 4937
+ 4745 8
+ 4745 1
+ 5 4940
= 4939 4941
all 4942
spec 34 516 329
spec 4943 1 4944
spec 2071 2028 4945
+ 2028 1
+ 516 4947
+ 2045 5
+ 585 4949
= 4950 727
= 4949 1
+ 1 2027
+ 517 4953
+ 524 8
+ 5 734
= 4955 4956
all 2890
spec 34 517 329
spec 4958 1 4959
spec 4957 2027 4960
+ 2027 1
+ 517 4962
+ 2044 5
+ 524 4964
= 4965 734
= 4964 1
+ 1 2026
+ 520 4968
+ 4696 8
+ 4696 1
+ 5 4971
= 4970 4972
all 4973
spec 34 520 329
spec 4974 1 4975
spec 4926 2026 4976
+ 2026 1
+ 520 4978
+ 2043 5
+ 588 4980
= 4981 755
= 4980 1
+ 1 523
+ 522 4984
+ 590 8
+ 5 769
= 4986 4987
+ 4671 8
+ 4671 1
+ 5 4990
= 4989 4991
all 4992
spec 34 522 329
spec 4993 1 4994
spec 4988 523 4995
+ 523 1
+ 522 4997
+ 591 5
+ 590 4999
= 5000 769
+ 1 591
= 776 5002
spec 15 523 329
spec 5003 1 5004
refl 4998
law 5006
subst 5001 4997 4984 5005 5007
+ 2043 1
+ 590 776
= 5009 5010
+ 4672 1
= 5012 4989
all 5013
spec 23 522 329
spec 5014 523 5015
spec 5011 1 5016
subst 4983 4998 4985 5008 5017
subst 4983 4985 4968 4996 5018
refl 4979
law 5020
subst 4982 4978 4968 5019 5021
+ 2044 1
+ 588 5009
= 5023 5024
+ 4697 1
= 5026 4970
all 5027
spec 23 520 329
spec 5028 2026 5029
spec 5025 1 5030
subst 4967 4979 4969 5022 5031
subst 4967 4969 4953 4977 5032
refl 4963
law 5034
subst 4966 4962 4953 5033 5035
+ 2045 1
+ 524 5023
= 5037 5038
+ 4721 1
= 5040 2888
all 5041
spec 23 517 329
spec 5042 2027 5043
spec 5039 1 5044
subst 4952 4963 4954 5036 5045
subst 4952 4954 4937 4961 5046
refl 4948
law 5048
subst 4951 4947 4937 5047 5049
+ 2046 1
+ 585 5037
= 5051 5052
+ 4746 1
= 5054 4939
all 5055
spec 23 516 329
spec 5056 2028 5057
spec 5053 1 5058
subst 4936 4948 4938 5050 5059
subst 4936 4938 4919 4946 5060
refl 4932
law 5062
subst 4935 4931 4919 5061 5063
+ 2047 1
+ 520 5051
= 5065 5066
+ 4770 1
= 5068 4924
all 5069
spec 23 513 329
spec 5070 2029 5071
spec 5067 1 5072
subst 4918 4932 4920 5064 5073
subst 4918 4920 4900 4930 5074
refl 4914
law 5076
subst 4917 4913 4900 5075 5077
+ 2048 1
+ 580 5065
= 5079 5080
+ 4794 1
= 5082 4905
all 5083
spec 23 510 329
spec 5084 2030 5085
spec 5081 1 5086
subst 4899 4914 4901 5078 5087
subst 4899 4901 4881 4912 5088
refl 4895
law 5090
subst 4898 4894 4881 5089 5091
+ 2049 1
+ 579 5079
= 5093 5094
+ 4819 1
= 5096 4886
all 5097
spec 23 508 329
spec 5098 2031 5099
spec 5095 1 5100
subst 4880 4895 4882 5092 5101
subst 4880 4882 2033 4893 5102
refl 4876
law 5104
subst 4879 4875 2033 5103 5105
+ 4872 1
+ 51 5093
= 5107 5108
+ 4859 1
+ 51 8
= 5110 5111
all 5112
spec 23 51 329
spec 5113 2032 5114
spec 5109 1 5115
subst 4874 4876 2034 5106 5116
= 478 13
= 477 1
+ 2032 51
+ 2049 51
= 5121 1
+ 51 2031
+ 508 5123
+ 579 665
+ 51 685
= 5125 5126
spec 4890 51 4891
spec 5127 2031 5128
+ 2031 51
+ 508 5130
+ 2048 51
+ 579 5132
= 5133 685
= 5132 1
+ 51 2030
+ 510 5136
+ 580 665
+ 51 692
= 5138 5139
spec 4909 51 4910
spec 5140 2030 5141
+ 2030 51
+ 510 5143
+ 2047 51
+ 580 5145
= 5146 692
= 5145 1
+ 51 2029
+ 513 5149
+ 520 665
+ 51 706
= 5151 5152
spec 4927 51 4928
spec 5153 2029 5154
+ 2029 51
+ 513 5156
+ 2046 51
+ 520 5158
= 5159 706
= 5158 1
+ 51 2028
+ 516 5162
+ 585 665
+ 51 727
= 5164 5165
spec 4943 51 4944
spec 5166 2028 5167
+ 2028 51
+ 516 5169
+ 2045 51
+ 585 5171
= 5172 727
= 5171 1
+ 51 2027
+ 517 5175
+ 524 665
+ 51 734
= 5177 5178
spec 4958 51 4959
spec 5179 2027 5180
+ 2027 51
+ 517 5182
+ 2044 51
+ 524 5184
= 5185 734
= 5184 1
+ 51 2026
+ 520 5188
+ 588 665
+ 51 755
= 5190 5191
spec 4974 51 4975
spec 5192 2026 5193
+ 2026 51
+ 520 5195
+ 2043 51
+ 588 5197
= 5198 755
= 5197 1
+ 51 523
+ 522 5201
+ 590 665
+ 51 769
= 5203 5204
spec 4993 51 4994
spec 5205 523 5206
+ 523 51
+ 522 5208
+ 591 51
+ 590 5210
= 5211 769
spec 5003 51 5004
refl 5209
law 5214
subst 5212 5208 5201 5213 5215
spec 5011 51 5016
subst 5200 5209 5202 5216 5217
subst 5200 5202 5188 5207 5218
refl 5196
law 5220
subst 5199 5195 5188 5219 5221
spec 5025 51 5030
subst 5187 5196 5189 5222 5223
subst 5187 5189 5175 5194 5224
refl 5183
law 5226
subst 5186 5182 5175 5225 5227
spec 5039 51 5044
subst 5174 5183 5176 5228 5229
subst 5174 5176 5162 5181 5230
refl 5170
law 5232
subst 5173 5169 5162 5231 5233
spec 5053 51 5058
subst 5161 5170 5163 5234 5235
subst 5161 5163 5149 5168 5236
refl 5157
law 5238
subst 5160 5156 5149 5237 5239
spec 5067 51 5072
subst 5148 5157 5150 5240 5241
subst 5148 5150 5136 5155 5242
refl 5144
law 5244
subst 5147 5143 5136 5243 5245
spec 5081 51 5086
subst 5135 5144 5137 5246 5247
subst 5135 5137 5123 5142 5248
refl 5131
law 5250
subst 5134 5130 5123 5249 5251
spec 5095 51 5100
subst 5122 5131 5124 5252 5253
subst 5122 5124 4870 5129 5254
s 2032
= 1 5121
+ 2032 0
s 5258
+ 2049 0
s 5260
= 5261 181
add0 2032
law 5263
refl 5259
law 5265
subst 5262 5258 2032 5264 5266
addS 2032 0
law 5268
subst 5122 5259 5256 5267 5269
refl 5120
law 5271
subst 5257 5120 5256 5270 5272
= 477 181
= 476 1
+ 520 523
+ 516 5276
+ 510 5277
+ 517 522
+ 513 5279
+ 508 5280
+ 5278 5281
+ 588 591
+ 585 5283
+ 580 5284
+ 524 590
+ 520 5286
+ 579 5287
+ 5285 5288
= 5289 1
+ 508 2030
+ 510 5291
+ 580 685
+ 579 692
= 5293 5294
spec 4909 508 4910
spec 5295 2030 5296
+ 5277 5281
+ 510 5298
+ 5284 5288
+ 580 5300
= 5301 692
= 5300 1
+ 513 2028
+ 508 5304
+ 516 5305
+ 520 2045
+ 579 5307
+ 585 5308
= 5309 1
+ 516 5304
+ 508 5311
+ 585 5307
+ 579 5313
= 5314 685
+ 585 706
+ 520 727
= 5316 5317
spec 4943 513 4944
spec 5318 2028 5319
refl 5312
law 5321
subst 5315 5311 2030 5320 5322
+ 585 685
+ 579 727
= 5324 5325
spec 4943 508 4944
spec 5326 5304 5327
subst 5310 5312 5291 5323 5328
+ 5276 5281
+ 516 5330
+ 5283 5288
+ 585 5332
= 5333 727
= 5332 1
+ 517 2026
+ 513 5336
+ 508 5337
+ 520 5338
+ 524 2043
+ 520 5340
+ 579 5341
+ 588 5342
= 5343 1
+ 520 5337
+ 508 5345
+ 588 5341
+ 579 5347
= 5348 685
= 5347 1
+ 520 5336
+ 513 5351
+ 588 5340
+ 520 5353
= 5354 706
+ 588 734
+ 524 755
= 5356 5357
spec 4974 517 4975
spec 5358 2026 5359
refl 5352
law 5361
subst 5355 5351 2028 5360 5362
+ 588 706
+ 520 755
= 5364 5365
spec 4974 513 4975
spec 5366 5336 5367
subst 5350 5352 5304 5363 5368
refl 5346
law 5370
subst 5349 5345 5304 5369 5371
+ 588 685
+ 579 755
= 5373 5374
spec 4974 508 4975
spec 5375 5337 5376
subst 5344 5346 5305 5372 5377
+ 523 5281
+ 520 5379
+ 591 5288
+ 588 5381
= 5382 755
= 5381 1
+ 523 5280
+ 508 5385
+ 591 5287
+ 579 5387
= 5388 685
= 5387 1
+ 523 5279
+ 513 5391
+ 591 5286
+ 520 5393
= 5394 706
= 5393 1
+ 523 522
+ 517 5397
+ 591 590
+ 524 5399
= 5400 734
spec 5003 522 5004
refl 5398
law 5403
subst 5401 5397 2026 5402 5404
+ 591 734
+ 524 776
= 5406 5407
* 301 363
+ 5409 8
+ 5409 1
+ 5 5411
= 5410 5412
all 5413
spec 34 523 329
spec 5414 517 5415
spec 5408 522 5416
subst 5396 5398 5336 5405 5417
refl 5392
law 5419
subst 5395 5391 5336 5418 5420
+ 591 706
+ 520 776
= 5422 5423
spec 5414 513 5415
spec 5424 5279 5425
subst 5390 5392 5337 5421 5426
refl 5386
law 5428
subst 5389 5385 5337 5427 5429
+ 591 685
+ 579 776
= 5431 5432
spec 5414 508 5415
spec 5433 5280 5434
subst 5384 5386 5338 5430 5435
refl 5380
law 5437
subst 5383 5379 5338 5436 5438
+ 5283 1
+ 588 776
= 5440 5441
spec 5028 523 5029
spec 5442 5281 5443
subst 5335 5380 5339 5439 5444
subst 5335 5339 5305 5378 5445
refl 5331
law 5447
subst 5334 5330 5305 5446 5448
+ 5284 1
+ 585 5440
= 5450 5451
spec 5056 5276 5057
spec 5452 5281 5453
subst 5303 5331 5306 5449 5454
subst 5303 5306 5291 5329 5455
refl 5299
law 5457
subst 5302 5298 5291 5456 5458
+ 5285 1
+ 580 5450
= 5460 5461
spec 5084 5277 5085
spec 5462 5281 5463
subst 5290 5299 5292 5459 5464
subst 5290 5292 2032 5297 5465
+ 5278 343
+ 5285 475
= 5468 5460
= 475 1
* 4291 298
* 4296 301
= 5472 1
* 4285 298
* 4290 298
+ 5474 5475
* 4293 301
* 4295 301
+ 5477 5478
= 5479 1
+ 508 5475
+ 579 5478
= 5482 685
= 5478 1
* 4286 298
* 4289 298
+ 5485 5486
* 3958 301
* 4294 301
+ 5488 5489
= 5490 1
+ 513 5486
+ 520 5489
= 5493 706
= 5489 1
* 4287 298
* 4288 298
+ 5496 5497
* 312 301
+ 4322 5499
= 5500 1
+ 517 5497
+ 524 5499
= 5503 734
= 5499 1
* 127 445
* 298 4036
= 5507 4008
refl 5506
law 5509
subst 5508 445 507 4044 5510
spec 4342 298 4343
subst 5505 5506 522 5511 5512
refl 5502
law 5514
subst 5504 5497 522 5513 5515
+ 1 5499
= 5500 5517
= 4322 1
* 112 4004
= 4332 4038
refl 5520
law 5522
subst 5521 4004 505 4014 5523
spec 4363 298 4364
subst 5519 5520 517 5524 5525
refl 5498
law 5527
subst 5518 5496 517 5526 5528
subst 5501 5502 5279 5516 5529
spec 4373 298 4380
subst 5495 5498 5279 5530 5531
refl 5492
law 5533
subst 5494 5486 5279 5532 5534
+ 1 5489
= 5490 5536
= 5488 1
* 17 4004
* 112 4006
= 5540 4084
refl 5539
law 5542
subst 5541 4004 505 4014 5543
spec 4397 298 4398
subst 5538 5539 513 5544 5545
refl 5487
law 5547
subst 5537 5485 513 5546 5548
subst 5491 5492 5280 5535 5549
spec 4407 298 4414
subst 5484 5487 5280 5550 5551
refl 5481
law 5553
subst 5483 5475 5280 5552 5554
+ 1 5478
= 5479 5556
= 5477 1
* 5 445
* 17 4036
= 5560 70
refl 5559
law 5562
subst 5561 445 507 4044 5563
spec 4431 298 4432
subst 5558 5559 508 5564 5565
refl 5476
law 5567
subst 5557 5474 508 5566 5568
subst 5480 5481 5281 5555 5569
spec 4441 298 4450
subst 5473 5476 5281 5570 5571
= 475 4158
refl 343
law 5574
subst 5573 337 4291 4537 5575
subst 5470 5471 5281 5572 5576
refl 5467
law 5578
subst 5469 343 5281 5577 5579
+ 1 475
= 476 5581
= 474 1
* 3962 301
* 3968 294
= 5585 1
* 3956 301
* 3961 301
+ 5587 5588
* 3957 294
* 3967 294
+ 5590 5591
= 5592 1
+ 510 5588
+ 580 5591
= 5595 692
= 5591 1
* 3960 301
+ 3974 5598
* 3964 294
* 3966 294
+ 5600 5601
= 5602 1
+ 516 5598
+ 585 5601
= 5605 727
= 5601 1
* 3959 301
+ 5488 5608
* 3965 294
* 507 294
+ 5610 5611
= 5612 1
+ 520 5608
+ 588 5611
= 5615 755
= 5611 1
* 127 4352
* 298 4354
= 5619 4008
refl 5618
law 5621
subst 5620 4352 509 4357 5622
spec 4020 301 4026
subst 5617 5618 523 5623 5624
refl 5614
law 5626
subst 5616 5608 523 5625 5627
+ 1 5611
= 5612 5629
= 5610 1
* 127 4333
= 5632 4038
refl 5540
law 5634
subst 5633 4006 511 4336 5635
spec 4050 301 4056
subst 5631 5540 520 5636 5637
refl 5609
law 5639
subst 5630 5488 520 5638 5640
subst 5613 5614 5276 5628 5641
spec 4065 301 4073
subst 5607 5609 5276 5642 5643
refl 5604
law 5645
subst 5606 5598 5276 5644 5646
+ 1 5601
= 5602 5648
= 5600 1
* 112 4333
= 5651 4084
refl 4126
law 5653
subst 5652 4006 511 4336 5654
spec 4091 301 4098
subst 5650 4126 516 5655 5656
refl 5599
law 5658
subst 5649 3974 516 5657 5659
subst 5603 5604 5277 5647 5660
spec 4107 301 4116
subst 5597 5599 5277 5661 5662
refl 5594
law 5664
subst 5596 5588 5277 5663 5665
+ 1 5591
= 5592 5667
= 5590 1
* 5 4352
* 17 4354
= 5671 70
refl 5670
law 5673
subst 5672 4352 509 4357 5674
spec 4133 301 4139
subst 5669 5670 510 5675 5676
refl 5589
law 5678
subst 5668 5587 510 5677 5679
subst 5593 5594 5278 5666 5680
spec 4148 301 4155
subst 5586 5589 5278 5681 5682
= 474 4453
refl 342
law 5685
subst 5684 332 3962 4274 5686
subst 5583 5584 5278 5683 5687
refl 344
law 5689
subst 5582 342 5278 5688 5690
subst 5275 5467 5282 5580 5691
subst 5275 5282 2032 5466 5692
refl 345
law 5694
subst 5274 344 2032 5693 5695
subst 5119 5256 5120 5273 5696
subst 5119 5120 4870 5255 5697
refl 346
law 5699
subst 5118 345 4870 5698 5700
subst 4869 4871 2034 5117 5701
refl 397
law 5703
subst 4868 346 2034 5702 5704
subst 4556 4557 2034 4867 5705
refl 399
law 5707
subst 4555 397 2034 5706 5708
subst 3740 3744 3741 4553 5709
subst 3740 3741 2034 3743 5710
refl 3737
law 5712
subst 3739 399 2034 5711 5713
+ 1 496
= 497 5715
= 493 1
+ 524 304
+ 521 5718
+ 519 5719
+ 518 5720
+ 515 555
+ 514 5722
+ 512 5723
+ 506 5724
+ 5721 5725
+ 592 359
+ 589 5727
+ 587 5728
+ 586 5729
+ 584 593
+ 583 5731
+ 582 5732
+ 516 5733
+ 5730 5734
= 5735 1
+ 515 2020
+ 514 5737
+ 512 5738
+ 506 5739
+ 518 5740
+ 584 2037
+ 583 5742
+ 582 5743
+ 516 5744
+ 586 5745
= 5746 1
+ 518 5739
+ 506 5748
+ 586 5744
+ 516 5750
= 5751 678
= 5750 1
+ 518 5738
+ 512 5754
+ 586 5743
+ 582 5756
= 5757 699
= 5756 1
+ 518 5737
+ 514 5760
+ 586 5742
+ 583 5762
= 5763 713
+ 586 720
+ 584 741
= 5765 5766
spec 2405 515 2406
spec 5767 2020 5768
refl 5761
law 5770
subst 5764 5760 2022 5769 5771
+ 586 713
+ 583 741
= 5773 5774
spec 2405 514 2406
spec 5775 5737 5776
subst 5759 5761 2023 5772 5777
refl 5755
law 5779
subst 5758 5754 2023 5778 5780
+ 586 699
+ 582 741
= 5782 5783
spec 2405 512 2406
spec 5784 5738 5785
subst 5753 5755 2024 5781 5786
refl 5749
law 5788
subst 5752 5748 2024 5787 5789
+ 586 678
+ 516 741
= 5791 5792
spec 2405 506 2406
spec 5793 5739 5794
subst 5747 5749 2025 5790 5795
+ 5720 5725
+ 518 5797
+ 5729 5734
+ 586 5799
= 5800 741
= 5799 1
+ 515 2019
+ 514 5803
+ 512 5804
+ 506 5805
+ 519 5806
+ 584 2036
+ 583 5808
+ 582 5809
+ 516 5810
+ 587 5811
= 5812 1
+ 519 5805
+ 506 5814
+ 587 5810
+ 516 5816
= 5817 678
= 5816 1
+ 519 5804
+ 512 5820
+ 587 5809
+ 582 5822
= 5823 699
= 5822 1
+ 519 5803
+ 514 5826
+ 587 5808
+ 583 5828
= 5829 713
+ 587 720
+ 584 748
= 5831 5832
spec 2529 515 2530
spec 5833 2019 5834
refl 5827
law 5836
subst 5830 5826 5737 5835 5837
spec 3855 5803 3856
subst 5825 5827 5738 5838 5839
refl 5821
law 5841
subst 5824 5820 5738 5840 5842
+ 587 699
+ 582 748
= 5844 5845
spec 2529 512 2530
spec 5846 5804 5847
subst 5819 5821 5739 5843 5848
refl 5815
law 5850
subst 5818 5814 5739 5849 5851
spec 3864 5805 3865
subst 5813 5815 5740 5852 5853
+ 5719 5725
+ 519 5855
+ 5728 5734
+ 587 5857
= 5858 748
= 5857 1
+ 515 558
+ 514 5861
+ 512 5862
+ 506 5863
+ 521 5864
+ 584 596
+ 583 5866
+ 582 5867
+ 516 5868
+ 589 5869
= 5870 1
+ 521 5863
+ 506 5872
+ 589 5868
+ 516 5874
= 5875 678
= 5874 1
+ 521 5862
+ 512 5878
+ 589 5867
+ 582 5880
= 5881 699
= 5880 1
+ 521 5861
+ 514 5884
+ 589 5866
+ 583 5886
= 5887 713
+ 589 720
+ 584 762
= 5889 5890
spec 2661 515 2662
spec 5891 558 5892
refl 5885
law 5894
subst 5888 5884 5803 5893 5895
+ 589 713
+ 583 762
= 5897 5898
spec 2661 514 2662
spec 5899 5861 5900
subst 5883 5885 5804 5896 5901
refl 5879
law 5903
subst 5882 5878 5804 5902 5904
+ 589 699
+ 582 762
= 5906 5907
spec 2661 512 2662
spec 5908 5862 5909
subst 5877 5879 5805 5905 5910
refl 5873
law 5912
subst 5876 5872 5805 5911 5913
+ 589 678
+ 516 762
= 5915 5916
spec 2661 506 2662
spec 5917 5863 5918
subst 5871 5873 5806 5914 5919
+ 5718 5725
+ 521 5921
+ 5727 5734
+ 589 5923
= 5924 762
= 5923 1
+ 515 557
+ 514 5927
+ 512 5928
+ 506 5929
+ 524 5930
+ 584 595
+ 583 5932
+ 582 5933
+ 516 5934
+ 592 5935
= 5936 1
+ 524 5929
+ 506 5938
+ 592 5934
+ 516 5940
= 5941 678
= 5940 1
+ 524 5928
+ 512 5944
+ 592 5933
+ 582 5946
= 5947 699
= 5946 1
+ 524 5927
+ 514 5950
+ 592 5932
+ 583 5952
= 5953 713
+ 592 720
+ 584 778
= 5955 5956
spec 2818 515 2819
spec 5957 557 5958
refl 5951
law 5960
subst 5954 5950 5861 5959 5961
spec 3909 5927 3910
subst 5949 5951 5862 5962 5963
refl 5945
law 5965
subst 5948 5944 5862 5964 5966
+ 592 699
+ 582 778
= 5968 5969
spec 2818 512 2819
spec 5970 5928 5971
subst 5943 5945 5863 5967 5972
refl 5939
law 5974
subst 5942 5938 5863 5973 5975
spec 3918 5929 3919
subst 5937 5939 5864 5976 5977
+ 304 5725
+ 524 5979
+ 359 5734
+ 592 5981
= 5982 778
= 5981 1
+ 515 556
+ 514 5985
+ 512 5986
+ 506 5987
+ 300 5988
+ 584 594
+ 583 5990
+ 582 5991
+ 516 5992
+ 357 5993
= 5994 1
+ 300 5987
+ 506 5996
+ 357 5992
+ 516 5998
= 5999 678
= 5998 1
+ 300 5986
+ 512 6002
+ 357 5991
+ 582 6004
= 6005 699
= 6004 1
+ 300 5985
+ 514 6008
+ 357 5990
+ 583 6010
= 6011 713
+ 357 720
+ 584 1105
= 6013 6014
spec 2992 515 2993
spec 6015 556 6016
refl 6009
law 6018
subst 6012 6008 5927 6017 6019
+ 357 713
+ 583 1105
= 6021 6022
spec 2992 514 2993
spec 6023 5985 6024
subst 6007 6009 5928 6020 6025
refl 6003
law 6027
subst 6006 6002 5928 6026 6028
+ 357 699
+ 582 1105
= 6030 6031
spec 2992 512 2993
spec 6032 5986 6033
subst 6001 6003 5929 6029 6034
refl 5997
law 6036
subst 6000 5996 5929 6035 6037
+ 357 678
+ 516 1105
= 6039 6040
spec 2992 506 2993
spec 6041 5987 6042
subst 5995 5997 5930 6038 6043
+ 303 5725
+ 300 6045
+ 358 5734
+ 357 6047
= 6048 1105
= 6047 1
+ 303 5724
+ 506 6051
+ 358 5733
+ 516 6053
= 6054 678
= 6053 1
+ 303 5723
+ 512 6057
+ 358 5732
+ 582 6059
= 6060 699
= 6059 1
+ 303 5722
+ 514 6063
+ 358 5731
+ 583 6065
= 6066 713
+ 358 720
+ 584 1107
= 6068 6069
spec 3166 515 3167
spec 6070 555 6071
refl 6064
law 6073
subst 6067 6063 5985 6072 6074
+ 358 713
+ 583 1107
= 6076 6077
spec 3166 514 3167
spec 6078 5722 6079
subst 6062 6064 5986 6075 6080
refl 6058
law 6082
subst 6061 6057 5986 6081 6083
+ 358 699
+ 582 1107
= 6085 6086
spec 3166 512 3167
spec 6087 5723 6088
subst 6056 6058 5987 6084 6089
refl 6052
law 6091
subst 6055 6051 5987 6090 6092
+ 358 678
+ 516 1107
= 6094 6095
spec 3166 506 3167
spec 6096 5724 6097
subst 6050 6052 5988 6093 6098
refl 6046
law 6100
subst 6049 6045 5988 6099 6101
+ 359 1
+ 357 1107
= 6103 6104
spec 3611 303 3612
spec 6105 5725 6106
subst 5984 6046 5989 6102 6107
subst 5984 5989 5930 6044 6108
refl 5980
law 6110
subst 5983 5979 5930 6109 6111
+ 5727 1
+ 592 6103
= 6113 6114
spec 3626 304 3627
spec 6115 5725 6116
subst 5926 5980 5931 6112 6117
subst 5926 5931 5864 5978 6118
refl 5922
law 6120
subst 5925 5921 5864 6119 6121
+ 5728 1
+ 589 6113
= 6123 6124
spec 3641 5718 3642
spec 6125 5725 6126
subst 5860 5922 5865 6122 6127
subst 5860 5865 5806 5920 6128
refl 5856
law 6130
subst 5859 5855 5806 6129 6131
+ 5729 1
+ 587 6123
= 6133 6134
spec 3656 5719 3657
spec 6135 5725 6136
subst 5802 5856 5807 6132 6137
subst 5802 5807 5740 5854 6138
refl 5798
law 6140
subst 5801 5797 5740 6139 6141
+ 5730 1
+ 586 6133
= 6143 6144
spec 3671 5720 3672
spec 6145 5725 6146
subst 5736 5798 5741 6142 6147
subst 5736 5741 2025 5796 6148
+ 5721 395
+ 5730 492
= 6151 6143
= 492 1
+ 514 293
+ 512 6154
+ 515 296
+ 506 6156
+ 6155 6157
+ 583 354
+ 582 6159
+ 584 293
+ 516 6161
+ 6160 6162
= 6163 1
+ 506 5723
+ 512 6165
spec 3781 5723 3782
+ 6154 6157
+ 512 6168
+ 6159 6162
+ 582 6170
= 6171 699
= 6170 1
+ 506 5722
+ 514 6174
+ 583 678
+ 516 713
= 6176 6177
spec 2209 506 2210
spec 6178 5722 6179
+ 293 6157
+ 514 6181
+ 354 6162
+ 583 6183
= 6184 713
= 6183 1
+ 293 6156
+ 506 6187
+ 354 6161
+ 516 6189
= 6190 678
= 6189 1
+ 515 297
+ 584 355
= 6194 720
spec 3485 296 3486
refl 6193
law 6197
subst 6195 297 555 6196 6198
+ 354 720
+ 584 3337
= 6200 6201
spec 3498 515 3499
spec 6202 296 6203
subst 6192 6193 5722 6199 6204
refl 6188
law 6206
subst 6191 6187 5722 6205 6207
+ 354 678
+ 516 3337
= 6209 6210
spec 3498 506 3499
spec 6211 6156 6212
subst 6186 6188 6174 6208 6213
refl 6182
law 6215
subst 6185 6181 6174 6214 6216
+ 6159 1
+ 583 3337
= 6218 6219
spec 3701 293 3702
spec 6220 6157 6221
subst 6173 6182 6175 6217 6222
subst 6173 6175 6165 6180 6223
refl 6169
law 6225
subst 6172 6168 6165 6224 6226
+ 6160 1
+ 582 6218
= 6228 6229
spec 3716 6154 3717
spec 6230 6157 6231
subst 6164 6169 6166 6227 6232
subst 6164 6166 5725 6167 6233
+ 6155 394
+ 6160 491
= 6236 6228
= 491 1
* 5 298
* 17 301
+ 6240 294
+ 6239 6241
* 6242 295
* 112 294
+ 6244 291
+ 6240 6245
* 6246 292
= 6247 1
* 6239 295
* 6241 295
+ 6249 6250
* 6240 292
* 6245 292
+ 6252 6253
= 6254 1
+ 506 6250
+ 516 6253
= 6257 678
= 6253 1
* 6240 295
+ 6260 296
* 6244 292
+ 6262 293
+ 1 293
= 6263 6264
* 6244 1
* 294 1
* 112 6267
= 6266 6268
spec 4096 301 4097
spec 6269 295 6270
refl 6261
law 6272
subst 6265 6260 515 6271 6273
* 6245 1
* 291 1
+ 6266 6276
= 6275 6277
* 127 291
+ 6279 5
* 6280 1
* 6279 1
+ 6282 59
= 6281 6283
all 6284
spec 80 6240 329
spec 6285 294 6286
spec 6278 295 6287
subst 6259 6261 6156 6274 6288
refl 6256
law 6290
subst 6258 6250 6156 6289 6291
+ 1 6253
= 6254 6293
* 6240 1
* 301 1
* 17 6296
= 6295 6297
spec 4137 298 4138
spec 6298 295 6299
refl 6251
law 6301
subst 6294 6249 506 6300 6302
subst 6255 6256 6157 6292 6303
* 6246 1
+ 6295 6275
= 6305 6306
+ 6244 5
* 6308 1
+ 6266 59
= 6309 6310
all 6311
spec 80 6239 329
spec 6312 6241 6313
spec 6307 295 6314
subst 6248 6251 6157 6304 6315
= 491 4011
= 453 1
+ 6239 6240
+ 294 6319
+ 6240 6244
+ 291 6321
= 6322 1
+ 294 6240
+ 6239 6324
+ 291 6244
+ 6240 6326
+ 6240 1
= 6327 6328
+ 291 1
+ 1 291
= 6330 6331
spec 15 294 329
spec 6332 6240 6333
refl 6325
law 6335
subst 6329 6324 6241 6334 6336
+ 291 6328
+ 6240 6330
= 6338 6339
+ 295 8
+ 295 1
+ 5 6342
= 6341 6343
all 6344
spec 34 294 329
spec 6345 6239 6346
spec 6340 6240 6347
subst 6323 6325 6242 6337 6348
= 453 6330
= 452 1
+ 6240 6239
+ 6244 1
+ 1 6244
= 6353 6354
spec 15 6240 329
spec 6355 6239 6356
+ 6240 391
+ 6244 390
= 6359 6353
= 6296 4158
spec 66 298 329
spec 6361 5 6362
refl 6358
law 6364
subst 6360 391 6239 6363 6365
+ 1 390
= 452 6367
= 6267 4453
spec 66 301 329
spec 6369 17 6370
refl 392
law 6372
subst 6368 390 6240 6371 6373
subst 6351 6358 6352 6366 6374
subst 6351 6352 6319 6357 6375
refl 393
law 6377
subst 6350 392 6319 6376 6378
subst 6318 6320 6242 6349 6379
refl 394
law 6381
subst 6317 393 6242 6380 6382
subst 6238 6243 6157 6316 6383
refl 6235
law 6385
subst 6237 394 6157 6384 6386
+ 1 491
= 492 6388
= 490 1
* 5 301
* 17 298
+ 6392 291
+ 6391 6393
* 6394 292
* 17 294
* 112 301
+ 6397 295
+ 6396 6398
* 6399 302
= 6400 1
* 6391 292
* 6393 292
+ 6402 6403
* 6396 302
* 6398 302
+ 6405 6406
= 6407 1
+ 512 6403
+ 582 6406
= 6410 699
= 6406 1
* 6392 292
+ 6413 293
* 6397 302
+ 6415 354
= 6416 3484
* 6397 1
* 112 6296
= 6418 6419
spec 4096 298 4097
spec 6420 292 6421
refl 6414
law 6423
subst 6417 6413 514 6422 6424
* 6398 1
* 295 1
+ 6418 6427
= 6426 6428
* 127 294
+ 6430 5
* 6431 1
* 6430 1
+ 6433 59
= 6432 6434
all 6435
spec 80 6392 329
spec 6436 291 6437
spec 6429 292 6438
subst 6412 6414 6154 6425 6439
refl 6409
law 6441
subst 6411 6403 6154 6440 6442
+ 1 6406
= 6407 6444
* 6396 1
* 17 6267
= 6446 6447
spec 4137 301 4138
spec 6448 292 6449
refl 6404
law 6451
subst 6445 6402 512 6450 6452
subst 6408 6409 6155 6443 6453
* 6399 1
+ 6446 6426
= 6455 6456
* 112 291
+ 6458 5
* 6459 1
* 6458 1
+ 6461 59
= 6460 6462
all 6463
spec 80 6391 329
spec 6464 6393 6465
spec 6457 292 6466
subst 6401 6404 6155 6454 6467
= 490 4041
= 458 1
+ 6391 6392
+ 291 6471
+ 6396 6397
+ 295 6473
= 6474 1
+ 291 6392
+ 6391 6476
+ 295 6397
+ 6396 6478
+ 6396 1
= 6479 6480
+ 1 295
= 6342 6482
spec 15 291 329
spec 6483 6392 6484
refl 6477
law 6486
subst 6481 6476 6393 6485 6487
+ 295 6480
+ 6396 6342
= 6489 6490
+ 292 8
+ 292 1
+ 5 6493
= 6492 6494
all 6495
spec 34 291 329
spec 6496 6391 6497
spec 6491 6392 6498
subst 6475 6477 6394 6488 6499
= 458 6342
= 457 1
+ 6392 6391
+ 6397 1
+ 1 6397
= 6504 6505
spec 15 6392 329
spec 6506 6391 6507
+ 6392 386
+ 6397 456
= 6510 6504
spec 6369 5 6370
refl 6509
law 6513
subst 6511 386 6391 6512 6514
+ 1 456
= 457 6516
spec 6361 17 6362
refl 387
law 6519
subst 6517 385 6392 6518 6520
subst 6502 6509 6503 6515 6521
subst 6502 6503 6471 6508 6522
refl 388
law 6524
subst 6501 387 6471 6523 6525
subst 6470 6472 6394 6500 6526
refl 389
law 6528
subst 6469 388 6394 6527 6529
subst 6390 6395 6155 6468 6530
refl 395
law 6532
subst 6389 389 6155 6531 6533
subst 6153 6235 6158 6387 6534
subst 6153 6158 5725 6234 6535
refl 6150
law 6537
subst 6152 395 5725 6536 6538
+ 1 492
= 493 6540
= 489 1
+ 521 300
+ 518 6543
+ 524 303
+ 519 6545
+ 6544 6546
+ 589 357
+ 586 6548
+ 592 358
+ 587 6550
+ 6549 6551
= 6552 1
+ 6543 6546
+ 518 6554
+ 6548 6551
+ 586 6556
= 6557 741
= 6556 1
+ 519 5718
+ 521 6560
+ 589 748
+ 587 762
= 6562 6563
spec 2661 519 2662
spec 6564 5718 6565
+ 300 6546
+ 521 6567
+ 357 6551
+ 589 6569
= 6570 762
= 6569 1
+ 300 6545
+ 519 6573
+ 357 6550
+ 587 6575
= 6576 748
+ 357 778
+ 592 1105
= 6578 6579
spec 2992 524 2993
spec 6580 303 6581
refl 6574
law 6583
subst 6577 6573 5718 6582 6584
+ 357 748
+ 587 1105
= 6586 6587
spec 2992 519 2993
spec 6588 6545 6589
subst 6572 6574 6560 6585 6590
refl 6568
law 6592
subst 6571 6567 6560 6591 6593
+ 6548 1
+ 589 1105
= 6595 6596
spec 3641 300 3642
spec 6597 6546 6598
subst 6559 6568 6561 6594 6599
subst 6559 6561 5720 6566 6600
refl 6555
law 6602
subst 6558 6554 5720 6601 6603
+ 6549 1
+ 586 6595
= 6605 6606
spec 3671 6543 3672
spec 6607 6546 6608
subst 6553 6555 5721 6604 6609
+ 6544 383
+ 6549 488
= 6612 6605
= 488 1
+ 4288 302
+ 4287 6615
* 6616 301
+ 312 299
+ 4288 6618
* 6619 294
= 6620 1
* 6615 301
+ 4321 6622
* 6618 294
+ 4324 6624
= 6625 1
+ 519 6622
+ 587 6624
= 6628 748
= 6624 1
+ 4322 4036
* 299 294
+ 4325 6632
= 6633 1
+ 524 4036
+ 592 6632
= 6636 778
* 299 1
* 1 299
= 6638 6639
spec 66 302 329
spec 6640 301 6641
refl 6635
law 6643
subst 6637 4036 303 6642 6644
+ 1 6632
= 6633 6646
refl 6631
law 6648
subst 6647 4322 524 4345 6649
subst 6634 6635 6545 6645 6650
* 6618 1
+ 4340 6638
= 6652 6653
+ 311 5
* 6655 1
* 311 1
+ 6657 59
= 6656 6658
all 6659
spec 80 4288 329
spec 6660 302 6661
spec 6654 301 6662
subst 6630 6631 6545 6651 6663
refl 6627
law 6665
subst 6629 6622 6545 6664 6666
+ 1 6624
= 6625 6668
refl 6623
law 6670
subst 6669 4321 519 4366 6671
subst 6626 6627 6546 6667 6672
* 6619 1
+ 4361 6652
= 6674 6675
spec 4378 6615 4379
spec 6676 301 6677
subst 6621 6623 6546 6673 6678
= 488 4453
= 443 1
+ 302 4289
+ 299 4294
= 6683 1
+ 302 4288
+ 4287 6685
+ 299 312
+ 4288 6687
= 6688 4484
+ 299 1
+ 1 299
= 6690 6691
spec 15 302 329
spec 6692 4288 6693
refl 6686
law 6695
subst 6689 6685 6615 6694 6696
+ 299 4484
+ 4288 6690
= 6698 6699
+ 356 8
+ 356 1
+ 5 6702
= 6701 6703
all 6704
spec 34 302 329
spec 6705 4287 6706
spec 6700 4288 6707
subst 6684 6686 6616 6697 6708
= 443 6690
= 442 1
+ 4288 4287
+ 1 312
= 4488 6713
spec 15 4288 329
spec 6714 4287 6715
+ 4288 380
+ 312 379
= 6718 4488
spec 4012 112 4013
refl 6717
law 6721
subst 6719 380 4287 6720 6722
+ 1 379
= 442 6724
spec 4042 127 4043
refl 381
law 6727
subst 6725 379 4288 6726 6728
subst 6711 6717 6712 6723 6729
subst 6711 6712 4289 6716 6730
refl 382
law 6732
subst 6710 381 4289 6731 6733
subst 6681 6682 6616 6709 6734
refl 383
law 6736
subst 6680 382 6616 6735 6737
subst 6614 6617 6546 6679 6738
refl 6611
law 6740
subst 6613 383 6546 6739 6741
+ 1 488
= 489 6743
= 487 1
+ 3959 299
+ 3958 6746
* 6747 298
+ 507 356
+ 3965 6749
* 6750 301
= 6751 1
* 6746 298
+ 3993 6753
* 6749 301
+ 3996 6755
= 6756 1
+ 518 6753
+ 586 6755
= 6759 741
= 6755 1
* 299 298
+ 3994 6762
* 356 301
+ 3997 6764
= 6765 1
+ 521 6762
+ 589 6764
= 6768 762
* 356 1
* 1 356
= 6770 6771
spec 66 299 329
spec 6772 298 6773
refl 6767
law 6775
subst 6769 6762 300 6774 6776
+ 1 6764
= 6765 6778
refl 6763
law 6780
subst 6779 3994 521 4028 6781
subst 6766 6767 6543 6777 6782
* 6749 1
+ 4018 6770
= 6784 6785
+ 303 5
* 6787 1
* 303 1
+ 6789 59
= 6788 6790
all 6791
spec 80 3959 329
spec 6792 299 6793
spec 6786 298 6794
subst 6761 6763 6543 6783 6795
refl 6758
law 6797
subst 6760 6753 6543 6796 6798
+ 1 6755
= 6756 6800
refl 6754
law 6802
subst 6801 3993 518 4058 6803
subst 6757 6758 6544 6799 6804
* 6750 1
+ 4048 6784
= 6806 6807
spec 4071 6746 4072
spec 6808 298 6809
subst 6752 6754 6544 6805 6810
= 487 4158
= 448 1
+ 299 3960
+ 356 3966
= 6815 1
+ 299 3959
+ 3958 6817
+ 356 507
+ 3965 6819
= 6820 4471
+ 1 356
= 6702 6822
spec 15 299 329
spec 6823 3959 6824
refl 6818
law 6826
subst 6821 6817 6746 6825 6827
+ 356 4471
+ 3965 6702
= 6829 6830
+ 424 8
+ 424 1
+ 5 6833
= 6832 6834
all 6835
spec 34 299 329
spec 6836 3958 6837
spec 6831 3959 6838
subst 6816 6818 6747 6828 6839
= 448 6702
= 447 1
+ 3959 375
+ 507 446
= 6844 4181
spec 4042 112 4043
refl 6843
law 6847
subst 6845 375 3958 6846 6848
+ 1 446
= 447 6850
spec 4012 127 4013
refl 376
law 6853
subst 6851 374 3959 6852 6854
subst 6842 6843 4175 6849 6855
subst 6842 4175 3960 4185 6856
refl 377
law 6858
subst 6841 376 3960 6857 6859
subst 6813 6814 6747 6840 6860
refl 378
law 6862
subst 6812 377 6747 6861 6863
subst 6745 6748 6544 6811 6864
refl 384
law 6866
subst 6744 378 6544 6865 6867
subst 6542 6611 6547 6742 6868
subst 6542 6547 5721 6610 6869
refl 396
law 6871
subst 6541 384 5721 6870 6872
subst 5717 6150 5726 6539 6873
subst 5717 5726 2025 6149 6874
subst 5716 396 2025 6875 500
subst 2018 3737 2035 5714 6876
subst 2018 2035 575 3736 6877
refl 2015
law 6879
subst 2017 400 575 6878 6880
+ 1 497
= 550 6882
= 368 1
+ 312 311
+ 310 6885
+ 311 366
+ 365 6887
= 6888 1
+ 311 309
+ 312 6890
+ 308 6891
+ 366 364
+ 311 6893
+ 363 6894
= 6895 1
+ 308 6890
+ 312 6897
+ 363 6893
+ 311 6899
= 6900 780
+ 363 784
+ 366 1460
= 6902 6903
spec 1468 311 1469
spec 6904 309 6905
refl 6898
law 6907
subst 6901 6897 553 6906 6908
+ 363 780
+ 311 1460
= 6910 6911
spec 1468 312 1469
spec 6912 6890 6913
subst 6896 6898 554 6909 6914
+ 309 6885
+ 308 6916
+ 364 6887
+ 363 6918
= 6919 1460
= 6918 1
+ 309 311
+ 312 6922
+ 364 366
+ 311 6924
= 6925 780
+ 1 364
= 1778 6927
spec 15 309 329
spec 6928 311 6929
refl 6923
law 6931
subst 6926 6922 6890 6930 6932
+ 364 780
+ 311 1778
= 6934 6935
spec 1786 312 1787
spec 6936 311 6937
subst 6921 6923 6891 6933 6938
refl 6917
law 6940
subst 6920 6916 6891 6939 6941
spec 1975 6885 1981
subst 6889 6917 6892 6942 6943
subst 6889 6892 554 6915 6944
= 368 1973
+ 1 366
= 784 6947
spec 15 311 329
spec 6948 312 6949
refl 314
law 6951
subst 6946 313 6885 6950 6952
subst 6884 6886 554 6945 6953
refl 484
law 6955
subst 6883 314 554 6954 6956
subst 552 2015 576 6881 6957
subst 552 576 549 2014 6958
subst 551 484 549 6959 6956
+ 1 557
+ 51 6961
+ 524 554
+ 523 6963
+ 522 6964
+ 521 6965
+ 520 6966
+ 519 6967
+ 518 6968
+ 517 6969
+ 516 6970
+ 515 6971
+ 514 6972
+ 513 6973
+ 512 6974
+ 510 6975
+ 508 6976
+ 506 6977
+ 6962 6978
+ 5 595
+ 51 6980
+ 592 578
+ 591 6982
+ 590 6983
+ 589 6984
+ 588 6985
+ 587 6986
+ 586 6987
+ 524 6988
+ 585 6989
+ 584 6990
+ 583 6991
+ 520 6992
+ 582 6993
+ 580 6994
+ 579 6995
+ 516 6996
+ 6981 6997
= 6998 1
+ 6961 6978
+ 51 7000
+ 6980 6997
+ 51 7002
= 7003 665
= 7002 1
+ 557 6978
+ 1 7006
+ 595 6997
+ 5 7008
= 7009 8
= 7008 1
+ 312 529
+ 524 7012
+ 523 7013
+ 522 7014
+ 521 7015
+ 520 7016
+ 519 7017
+ 518 7018
+ 517 7019
+ 516 7020
+ 515 7021
+ 514 7022
+ 513 7023
+ 512 7024
+ 510 7025
+ 508 7026
+ 506 7027
+ 300 7028
+ 311 639
+ 592 7030
+ 591 7031
+ 590 7032
+ 589 7033
+ 588 7034
+ 587 7035
+ 586 7036
+ 524 7037
+ 585 7038
+ 584 7039
+ 583 7040
+ 520 7041
+ 582 7042
+ 580 7043
+ 579 7044
+ 516 7045
+ 357 7046
= 7047 1
+ 300 7027
+ 506 7049
+ 357 7045
+ 516 7051
= 7052 678
= 7051 1
+ 300 7026
+ 508 7055
+ 357 7044
+ 579 7057
= 7058 685
= 7057 1
+ 300 7025
+ 510 7061
+ 357 7043
+ 580 7063
= 7064 692
= 7063 1
+ 300 7024
+ 512 7067
+ 357 7042
+ 582 7069
= 7070 699
= 7069 1
+ 300 7023
+ 513 7073
+ 357 7041
+ 520 7075
= 7076 706
= 7075 1
+ 300 7022
+ 514 7079
+ 357 7040
+ 583 7081
= 7082 713
= 7081 1
+ 300 7021
+ 515 7085
+ 357 7039
+ 584 7087
= 7088 720
= 7087 1
+ 300 7020
+ 516 7091
+ 357 7038
+ 585 7093
= 7094 727
= 7093 1
+ 300 7019
+ 517 7097
+ 357 7037
+ 524 7099
= 7100 734
= 7099 1
+ 300 7018
+ 518 7103
+ 357 7036
+ 586 7105
= 7106 741
= 7105 1
+ 300 7017
+ 519 7109
+ 357 7035
+ 587 7111
= 7112 748
= 7111 1
+ 300 7016
+ 520 7115
+ 357 7034
+ 588 7117
= 7118 755
= 7117 1
+ 300 7015
+ 521 7121
+ 357 7033
+ 589 7123
= 7124 762
= 7123 1
+ 300 7014
+ 522 7127
+ 357 7032
+ 590 7129
= 7130 769
= 7129 1
+ 300 7013
+ 523 7133
+ 357 7031
+ 591 7135
= 7136 776
= 7135 1
+ 300 7012
+ 524 7139
+ 357 7030
+ 592 7141
= 7142 778
+ 357 780
+ 311 1105
= 7144 7145
spec 2992 312 2993
spec 7146 529 7147
refl 7140
law 7149
subst 7143 7139 531 7148 7150
spec 6580 7012 6581
subst 7138 7140 532 7151 7152
refl 7134
law 7154
subst 7137 7133 532 7153 7155
spec 2987 7013 2994
subst 7132 7134 533 7156 7157
refl 7128
law 7159
subst 7131 7127 533 7158 7160
spec 3001 7014 3002
subst 7126 7128 534 7161 7162
refl 7122
law 7164
subst 7125 7121 534 7163 7165
+ 357 762
= 7167 6596
spec 2992 521 2993
spec 7168 7015 7169
subst 7120 7122 535 7166 7170
refl 7116
law 7172
subst 7119 7115 535 7171 7173
spec 3010 7016 3011
subst 7114 7116 536 7174 7175
refl 7110
law 7177
subst 7113 7109 536 7176 7178
spec 6588 7017 6589
subst 7108 7110 537 7179 7180
refl 7104
law 7182
subst 7107 7103 537 7181 7183
+ 357 741
+ 586 1105
= 7185 7186
spec 2992 518 2993
spec 7187 7018 7188
subst 7102 7104 538 7184 7189
refl 7098
law 7191
subst 7101 7097 538 7190 7192
spec 3019 7019 3020
subst 7096 7098 539 7193 7194
refl 7092
law 7196
subst 7095 7091 539 7195 7197
spec 3028 7020 3029
subst 7090 7092 540 7198 7199
refl 7086
law 7201
subst 7089 7085 540 7200 7202
spec 6015 7021 6016
subst 7084 7086 541 7203 7204
refl 7080
law 7206
subst 7083 7079 541 7205 7207
spec 6023 7022 6024
subst 7078 7080 542 7208 7209
refl 7074
law 7211
subst 7077 7073 542 7210 7212
spec 3037 7023 3038
subst 7072 7074 543 7213 7214
refl 7068
law 7216
subst 7071 7067 543 7215 7217
spec 6032 7024 6033
subst 7066 7068 544 7218 7219
refl 7062
law 7221
subst 7065 7061 544 7220 7222
spec 3046 7025 3047
subst 7060 7062 545 7223 7224
refl 7056
law 7226
subst 7059 7055 545 7225 7227
spec 3055 7026 3056
subst 7054 7056 546 7228 7229
refl 7050
law 7231
subst 7053 7049 546 7230 7232
spec 6041 7027 6042
subst 7048 7050 547 7233 7234
+ 556 6978
+ 300 7236
+ 594 6997
+ 357 7238
= 7239 1105
= 7238 1
+ 312 528
+ 524 7242
+ 523 7243
+ 522 7244
+ 521 7245
+ 520 7246
+ 519 7247
+ 518 7248
+ 517 7249
+ 516 7250
+ 515 7251
+ 514 7252
+ 513 7253
+ 512 7254
+ 510 7255
+ 508 7256
+ 506 7257
+ 303 7258
+ 311 638
+ 592 7260
+ 591 7261
+ 590 7262
+ 589 7263
+ 588 7264
+ 587 7265
+ 586 7266
+ 524 7267
+ 585 7268
+ 584 7269
+ 583 7270
+ 520 7271
+ 582 7272
+ 580 7273
+ 579 7274
+ 516 7275
+ 358 7276
= 7277 1
+ 303 7257
+ 506 7279
+ 358 7275
+ 516 7281
= 7282 678
= 7281 1
+ 303 7256
+ 508 7285
+ 358 7274
+ 579 7287
= 7288 685
= 7287 1
+ 303 7255
+ 510 7291
+ 358 7273
+ 580 7293
= 7294 692
= 7293 1
+ 303 7254
+ 512 7297
+ 358 7272
+ 582 7299
= 7300 699
= 7299 1
+ 303 7253
+ 513 7303
+ 358 7271
+ 520 7305
= 7306 706
= 7305 1
+ 303 7252
+ 514 7309
+ 358 7270
+ 583 7311
= 7312 713
= 7311 1
+ 303 7251
+ 515 7315
+ 358 7269
+ 584 7317
= 7318 720
= 7317 1
+ 303 7250
+ 516 7321
+ 358 7268
+ 585 7323
= 7324 727
= 7323 1
+ 303 7249
+ 517 7327
+ 358 7267
+ 524 7329
= 7330 734
= 7329 1
+ 303 7248
+ 518 7333
+ 358 7266
+ 586 7335
= 7336 741
= 7335 1
+ 303 7247
+ 519 7339
+ 358 7265
+ 587 7341
= 7342 748
= 7341 1
+ 303 7246
+ 520 7345
+ 358 7264
+ 588 7347
= 7348 755
= 7347 1
+ 303 7245
+ 521 7351
+ 358 7263
+ 589 7353
= 7354 762
= 7353 1
+ 303 7244
+ 522 7357
+ 358 7262
+ 590 7359
= 7360 769
= 7359 1
+ 303 7243
+ 523 7363
+ 358 7261
+ 591 7365
= 7366 776
= 7365 1
+ 303 7242
+ 524 7369
+ 358 7260
+ 592 7371
= 7372 778
+ 358 780
+ 311 1107
= 7374 7375
spec 3166 312 3167
spec 7376 528 7377
refl 7370
law 7379
subst 7373 7369 7012 7378 7380
+ 358 778
+ 592 1107
= 7382 7383
spec 3166 524 3167
spec 7384 7242 7385
subst 7368 7370 7013 7381 7386
refl 7364
law 7388
subst 7367 7363 7013 7387 7389
spec 3161 7243 3168
subst 7362 7364 7014 7390 7391
refl 7358
law 7393
subst 7361 7357 7014 7392 7394
spec 3175 7244 3176
subst 7356 7358 7015 7395 7396
refl 7352
law 7398
subst 7355 7351 7015 7397 7399
+ 358 762
+ 589 1107
= 7401 7402
spec 3166 521 3167
spec 7403 7245 7404
subst 7350 7352 7016 7400 7405
refl 7346
law 7407
subst 7349 7345 7016 7406 7408
spec 3184 7246 3185
subst 7344 7346 7017 7409 7410
refl 7340
law 7412
subst 7343 7339 7017 7411 7413
+ 358 748
+ 587 1107
= 7415 7416
spec 3166 519 3167
spec 7417 7247 7418
subst 7338 7340 7018 7414 7419
refl 7334
law 7421
subst 7337 7333 7018 7420 7422
+ 358 741
+ 586 1107
= 7424 7425
spec 3166 518 3167
spec 7426 7248 7427
subst 7332 7334 7019 7423 7428
refl 7328
law 7430
subst 7331 7327 7019 7429 7431
spec 3193 7249 3194
subst 7326 7328 7020 7432 7433
refl 7322
law 7435
subst 7325 7321 7020 7434 7436
spec 3202 7250 3203
subst 7320 7322 7021 7437 7438
refl 7316
law 7440
subst 7319 7315 7021 7439 7441
spec 6070 7251 6071
subst 7314 7316 7022 7442 7443
refl 7310
law 7445
subst 7313 7309 7022 7444 7446
spec 6078 7252 6079
subst 7308 7310 7023 7447 7448
refl 7304
law 7450
subst 7307 7303 7023 7449 7451
spec 3211 7253 3212
subst 7302 7304 7024 7452 7453
refl 7298
law 7455
subst 7301 7297 7024 7454 7456
spec 6087 7254 6088
subst 7296 7298 7025 7457 7458
refl 7292
law 7460
subst 7295 7291 7025 7459 7461
spec 3220 7255 3221
subst 7290 7292 7026 7462 7463
refl 7286
law 7465
subst 7289 7285 7026 7464 7466
spec 3229 7256 3230
subst 7284 7286 7027 7467 7468
refl 7280
law 7470
subst 7283 7279 7027 7469 7471
spec 6096 7257 6097
subst 7278 7280 7028 7472 7473
+ 555 6978
+ 303 7475
+ 593 6997
+ 358 7477
= 7478 1107
= 7477 1
+ 311 526
+ 312 7481
+ 524 7482
+ 523 7483
+ 522 7484
+ 521 7485
+ 520 7486
+ 519 7487
+ 518 7488
+ 517 7489
+ 516 7490
+ 515 7491
+ 514 7492
+ 513 7493
+ 512 7494
+ 510 7495
+ 508 7496
+ 506 7497
+ 296 7498
+ 366 636
+ 311 7500
+ 592 7501
+ 591 7502
+ 590 7503
+ 589 7504
+ 588 7505
+ 587 7506
+ 586 7507
+ 524 7508
+ 585 7509
+ 584 7510
+ 583 7511
+ 520 7512
+ 582 7513
+ 580 7514
+ 579 7515
+ 516 7516
+ 293 7517
= 7518 1
+ 296 7497
+ 506 7520
+ 293 7516
+ 516 7522
= 7523 678
= 7522 1
+ 296 7496
+ 508 7526
+ 293 7515
+ 579 7528
= 7529 685
= 7528 1
+ 296 7495
+ 510 7532
+ 293 7514
+ 580 7534
= 7535 692
= 7534 1
+ 296 7494
+ 512 7538
+ 293 7513
+ 582 7540
= 7541 699
= 7540 1
+ 296 7493
+ 513 7544
+ 293 7512
+ 520 7546
= 7547 706
= 7546 1
+ 296 7492
+ 514 7550
+ 293 7511
+ 583 7552
= 7553 713
= 7552 1
+ 296 7491
+ 515 7556
+ 293 7510
+ 584 7558
= 7559 720
= 7558 1
+ 296 7490
+ 516 7562
+ 293 7509
+ 585 7564
= 7565 727
= 7564 1
+ 296 7489
+ 517 7568
+ 293 7508
+ 524 7570
= 7571 734
= 7570 1
+ 296 7488
+ 518 7574
+ 293 7507
+ 586 7576
= 7577 741
= 7576 1
+ 296 7487
+ 519 7580
+ 293 7506
+ 587 7582
= 7583 748
= 7582 1
+ 296 7486
+ 520 7586
+ 293 7505
+ 588 7588
= 7589 755
= 7588 1
+ 296 7485
+ 521 7592
+ 293 7504
+ 589 7594
= 7595 762
= 7594 1
+ 296 7484
+ 522 7598
+ 293 7503
+ 590 7600
= 7601 769
= 7600 1
+ 296 7483
+ 523 7604
+ 293 7502
+ 591 7606
= 7607 776
= 7606 1
+ 296 7482
+ 524 7610
+ 293 7501
+ 592 7612
= 7613 778
= 7612 1
+ 296 7481
+ 312 7616
+ 293 7500
+ 311 7618
= 7619 780
+ 293 784
+ 366 1458
= 7621 7622
spec 3340 311 3341
spec 7623 526 7624
refl 7617
law 7626
subst 7620 7616 528 7625 7627
+ 293 780
+ 311 1458
= 7629 7630
spec 3340 312 3341
spec 7631 7481 7632
subst 7615 7617 7242 7628 7633
refl 7611
law 7635
subst 7614 7610 7242 7634 7636
+ 293 778
+ 592 1458
= 7638 7639
spec 3340 524 3341
spec 7640 7482 7641
subst 7609 7611 7243 7637 7642
refl 7605
law 7644
subst 7608 7604 7243 7643 7645
spec 3335 7483 3342
subst 7603 7605 7244 7646 7647
refl 7599
law 7649
subst 7602 7598 7244 7648 7650
spec 3349 7484 3350
subst 7597 7599 7245 7651 7652
refl 7593
law 7654
subst 7596 7592 7245 7653 7655
+ 293 762
+ 589 1458
= 7657 7658
spec 3340 521 3341
spec 7659 7485 7660
subst 7591 7593 7246 7656 7661
refl 7587
law 7663
subst 7590 7586 7246 7662 7664
spec 3358 7486 3359
subst 7585 7587 7247 7665 7666
refl 7581
law 7668
subst 7584 7580 7247 7667 7669
+ 293 748
+ 587 1458
= 7671 7672
spec 3340 519 3341
spec 7673 7487 7674
subst 7579 7581 7248 7670 7675
refl 7575
law 7677
subst 7578 7574 7248 7676 7678
+ 293 741
+ 586 1458
= 7680 7681
spec 3340 518 3341
spec 7682 7488 7683
subst 7573 7575 7249 7679 7684
refl 7569
law 7686
subst 7572 7568 7249 7685 7687
spec 3367 7489 3368
subst 7567 7569 7250 7688 7689
refl 7563
law 7691
subst 7566 7562 7250 7690 7692
spec 3376 7490 3377
subst 7561 7563 7251 7693 7694
refl 7557
law 7696
subst 7560 7556 7251 7695 7697
+ 293 720
+ 584 1458
= 7699 7700
spec 3340 515 3341
spec 7701 7491 7702
subst 7555 7557 7252 7698 7703
refl 7551
law 7705
subst 7554 7550 7252 7704 7706
+ 293 713
+ 583 1458
= 7708 7709
spec 3340 514 3341
spec 7710 7492 7711
subst 7549 7551 7253 7707 7712
refl 7545
law 7714
subst 7548 7544 7253 7713 7715
spec 3385 7493 3386
subst 7543 7545 7254 7716 7717
refl 7539
law 7719
subst 7542 7538 7254 7718 7720
+ 293 699
+ 582 1458
= 7722 7723
spec 3340 512 3341
spec 7724 7494 7725
subst 7537 7539 7255 7721 7726
refl 7533
law 7728
subst 7536 7532 7255 7727 7729
spec 3394 7495 3395
subst 7531 7533 7256 7730 7731
refl 7527
law 7733
subst 7530 7526 7256 7732 7734
spec 3403 7496 3404
subst 7525 7527 7257 7735 7736
refl 7521
law 7738
subst 7524 7520 7257 7737 7739
+ 293 678
+ 516 1458
= 7741 7742
spec 3340 506 3341
spec 7743 7497 7744
subst 7519 7521 7258 7740 7745
+ 293 6978
+ 296 7747
+ 354 6997
+ 293 7749
= 7750 1458
= 7749 1
+ 293 6977
+ 506 7753
+ 354 6996
+ 516 7755
= 7756 678
= 7755 1
+ 293 6976
+ 508 7759
+ 354 6995
+ 579 7761
= 7762 685
= 7761 1
+ 293 6975
+ 510 7765
+ 354 6994
+ 580 7767
= 7768 692
= 7767 1
+ 293 6974
+ 512 7771
+ 354 6993
+ 582 7773
= 7774 699
= 7773 1
+ 293 6973
+ 513 7777
+ 354 6992
+ 520 7779
= 7780 706
= 7779 1
+ 293 6972
+ 514 7783
+ 354 6991
+ 583 7785
= 7786 713
= 7785 1
+ 293 6971
+ 515 7789
+ 354 6990
+ 584 7791
= 7792 720
= 7791 1
+ 293 6970
+ 516 7795
+ 354 6989
+ 585 7797
= 7798 727
= 7797 1
+ 293 6969
+ 517 7801
+ 354 6988
+ 524 7803
= 7804 734
= 7803 1
+ 293 6968
+ 518 7807
+ 354 6987
+ 586 7809
= 7810 741
= 7809 1
+ 293 6967
+ 519 7813
+ 354 6986
+ 587 7815
= 7816 748
= 7815 1
+ 293 6966
+ 520 7819
+ 354 6985
+ 588 7821
= 7822 755
= 7821 1
+ 293 6965
+ 521 7825
+ 354 6984
+ 589 7827
= 7828 762
= 7827 1
+ 293 6964
+ 522 7831
+ 354 6983
+ 590 7833
= 7834 769
= 7833 1
+ 293 6963
+ 523 7837
+ 354 6982
+ 591 7839
= 7840 776
= 7839 1
+ 293 554
+ 524 7843
+ 354 578
+ 592 7845
= 7846 778
= 7845 1
+ 293 553
+ 312 7849
+ 354 577
+ 311 7851
= 7852 780
= 7851 1
+ 293 310
+ 311 7855
+ 354 365
+ 366 7857
= 7858 784
= 7857 1
+ 293 309
+ 308 7861
+ 354 364
+ 363 7863
= 7864 1460
spec 3485 309 3486
refl 7862
law 7867
subst 7865 7861 525 7866 7868
+ 354 1460
+ 363 3337
= 7870 7871
spec 3498 308 3499
spec 7872 309 7873
subst 7860 7862 526 7869 7874
refl 7856
law 7876
subst 7859 7855 526 7875 7877
+ 354 784
+ 366 3337
= 7879 7880
spec 3498 311 3499
spec 7881 310 7882
subst 7854 7856 7481 7878 7883
refl 7850
law 7885
subst 7853 7849 7481 7884 7886
+ 354 780
+ 311 3337
= 7888 7889
spec 3498 312 3499
spec 7890 553 7891
subst 7848 7850 7482 7887 7892
refl 7844
law 7894
subst 7847 7843 7482 7893 7895
+ 354 778
+ 592 3337
= 7897 7898
spec 3498 524 3499
spec 7899 554 7900
subst 7842 7844 7483 7896 7901
refl 7838
law 7903
subst 7841 7837 7483 7902 7904
+ 354 776
+ 591 3337
= 7906 7907
spec 3498 523 3499
spec 7908 6963 7909
subst 7836 7838 7484 7905 7910
refl 7832
law 7912
subst 7835 7831 7484 7911 7913
spec 3493 6964 3500
subst 7830 7832 7485 7914 7915
refl 7826
law 7917
subst 7829 7825 7485 7916 7918
+ 354 762
+ 589 3337
= 7920 7921
spec 3498 521 3499
spec 7922 6965 7923
subst 7824 7826 7486 7919 7924
refl 7820
law 7926
subst 7823 7819 7486 7925 7927
spec 3508 6966 3509
subst 7818 7820 7487 7928 7929
refl 7814
law 7931
subst 7817 7813 7487 7930 7932
+ 354 748
+ 587 3337
= 7934 7935
spec 3498 519 3499
spec 7936 6967 7937
subst 7812 7814 7488 7933 7938
refl 7808
law 7940
subst 7811 7807 7488 7939 7941
+ 354 741
+ 586 3337
= 7943 7944
spec 3498 518 3499
spec 7945 6968 7946
subst 7806 7808 7489 7942 7947
refl 7802
law 7949
subst 7805 7801 7489 7948 7950
spec 3517 6969 3518
subst 7800 7802 7490 7951 7952
refl 7796
law 7954
subst 7799 7795 7490 7953 7955
spec 3526 6970 3527
subst 7794 7796 7491 7956 7957
refl 7790
law 7959
subst 7793 7789 7491 7958 7960
spec 6202 6971 6203
subst 7788 7790 7492 7961 7962
refl 7784
law 7964
subst 7787 7783 7492 7963 7965
+ 354 713
= 7967 6219
spec 3498 514 3499
spec 7968 6972 7969
subst 7782 7784 7493 7966 7970
refl 7778
law 7972
subst 7781 7777 7493 7971 7973
spec 3535 6973 3536
subst 7776 7778 7494 7974 7975
refl 7772
law 7977
subst 7775 7771 7494 7976 7978
+ 354 699
+ 582 3337
= 7980 7981
spec 3498 512 3499
spec 7982 6974 7983
subst 7770 7772 7495 7979 7984
refl 7766
law 7986
subst 7769 7765 7495 7985 7987
spec 3544 6975 3545
subst 7764 7766 7496 7988 7989
refl 7760
law 7991
subst 7763 7759 7496 7990 7992
spec 3553 6976 3554
subst 7758 7760 7497 7993 7994
refl 7754
law 7996
subst 7757 7753 7497 7995 7997
spec 6211 6977 6212
subst 7752 7754 7498 7998 7999
refl 7748
law 8001
subst 7751 7747 7498 8000 8002
spec 3577 6978 3583
subst 7480 7748 7499 8003 8004
subst 7480 7499 7258 7746 8005
refl 7476
law 8007
subst 7479 7475 7258 8006 8008
spec 3592 6978 3598
subst 7241 7476 7259 8009 8010
subst 7241 7259 7028 7474 8011
refl 7237
law 8013
subst 7240 7236 7028 8012 8014
spec 3607 6978 3613
subst 7011 7237 7029 8015 8016
subst 7011 7029 547 7235 8017
refl 7007
law 8019
subst 7010 7006 547 8018 8020
+ 6980 1
+ 5 3605
= 8022 8023
spec 23 1 329
spec 22 557 8025
spec 8024 6978 8026
subst 7005 7007 548 8021 8027
refl 7001
law 8029
subst 7004 7000 548 8028 8030
+ 6981 1
+ 51 8022
= 8032 8033
spec 5113 6961 5114
spec 8034 6978 8035
subst 6999 7001 549 8031 8036
+ 6962 411
+ 6981 481
= 8039 8032
= 481 1
+ 523 554
+ 522 8042
+ 520 8043
+ 517 8044
+ 516 8045
+ 513 8046
+ 510 8047
+ 508 8048
+ 8049 3755
+ 591 578
+ 590 8051
+ 588 8052
+ 524 8053
+ 585 8054
+ 520 8055
+ 580 8056
+ 579 8057
+ 584 3795
+ 583 8059
+ 582 8060
+ 516 8061
+ 8058 8062
= 8063 1
+ 506 6976
+ 508 8065
+ 579 678
+ 516 685
= 8067 8068
spec 4890 506 4891
spec 8069 6976 8070
+ 8048 3755
+ 508 8072
+ 8057 8062
+ 579 8074
= 8075 685
= 8074 1
+ 506 6975
+ 510 8078
+ 580 678
+ 516 692
= 8080 8081
spec 4909 506 4910
spec 8082 6975 8083
+ 8047 3755
+ 510 8085
+ 8056 8062
+ 580 8087
= 8088 692
= 8087 1
+ 512 6973
+ 506 8091
+ 513 8092
+ 582 6992
+ 516 8094
+ 520 8095
= 8096 1
+ 513 8091
+ 506 8098
+ 520 8094
+ 516 8100
= 8101 678
+ 520 699
+ 582 706
= 8103 8104
spec 4927 512 4928
spec 8105 6973 8106
refl 8099
law 8108
subst 8102 8098 6975 8107 8109
+ 520 678
+ 516 706
= 8111 8112
spec 4927 506 4928
spec 8113 8091 8114
subst 8097 8099 8078 8110 8115
+ 8046 3755
+ 513 8117
+ 8055 8062
+ 520 8119
= 8120 706
= 8119 1
+ 515 6970
+ 514 8123
+ 512 8124
+ 506 8125
+ 516 8126
+ 584 6989
+ 583 8128
+ 582 8129
+ 516 8130
+ 585 8131
= 8132 1
+ 516 8125
+ 506 8134
+ 585 8130
+ 516 8136
= 8137 678
= 8136 1
+ 516 8124
+ 512 8140
+ 585 8129
+ 582 8142
= 8143 699
= 8142 1
+ 516 8123
+ 514 8146
+ 585 8128
+ 583 8148
= 8149 713
+ 585 720
+ 584 727
= 8151 8152
spec 4943 515 4944
spec 8153 6970 8154
refl 8147
law 8156
subst 8150 8146 6972 8155 8157
+ 585 713
+ 583 727
= 8159 8160
spec 4943 514 4944
spec 8161 8123 8162
subst 8145 8147 6973 8158 8163
refl 8141
law 8165
subst 8144 8140 6973 8164 8166
+ 585 699
+ 582 727
= 8168 8169
spec 4943 512 4944
spec 8170 8124 8171
subst 8139 8141 8091 8167 8172
refl 8135
law 8174
subst 8138 8134 8091 8173 8175
+ 585 678
+ 516 727
= 8177 8178
spec 4943 506 4944
spec 8179 8125 8180
subst 8133 8135 8092 8176 8181
+ 8045 3755
+ 516 8183
+ 8054 8062
+ 585 8185
= 8186 727
= 8185 1
+ 515 6969
+ 514 8189
+ 512 8190
+ 506 8191
+ 517 8192
+ 584 6988
+ 583 8194
+ 582 8195
+ 516 8196
+ 524 8197
= 8198 1
+ 517 8191
+ 506 8200
+ 524 8196
+ 516 8202
= 8203 678
= 8202 1
+ 517 8190
+ 512 8206
+ 524 8195
+ 582 8208
= 8209 699
= 8208 1
+ 517 8189
+ 514 8212
+ 524 8194
+ 583 8214
= 8215 713
+ 524 720
+ 584 734
= 8217 8218
spec 4958 515 4959
spec 8219 6969 8220
refl 8213
law 8222
subst 8216 8212 8123 8221 8223
+ 524 713
+ 583 734
= 8225 8226
spec 4958 514 4959
spec 8227 8189 8228
subst 8211 8213 8124 8224 8229
refl 8207
law 8231
subst 8210 8206 8124 8230 8232
+ 524 699
+ 582 734
= 8234 8235
spec 4958 512 4959
spec 8236 8190 8237
subst 8205 8207 8125 8233 8238
refl 8201
law 8240
subst 8204 8200 8125 8239 8241
+ 524 678
+ 516 734
= 8243 8244
spec 4958 506 4959
spec 8245 8191 8246
subst 8199 8201 8126 8242 8247
+ 8044 3755
+ 517 8249
+ 8053 8062
+ 524 8251
= 8252 734
= 8251 1
+ 519 6966
+ 518 8255
+ 515 8256
+ 514 8257
+ 512 8258
+ 506 8259
+ 520 8260
+ 587 6985
+ 586 8262
+ 584 8263
+ 583 8264
+ 582 8265
+ 516 8266
+ 588 8267
= 8268 1
+ 520 8259
+ 506 8270
+ 588 8266
+ 516 8272
= 8273 678
= 8272 1
+ 520 8258
+ 512 8276
+ 588 8265
+ 582 8278
= 8279 699
= 8278 1
+ 520 8257
+ 514 8282
+ 588 8264
+ 583 8284
= 8285 713
= 8284 1
+ 520 8256
+ 515 8288
+ 588 8263
+ 584 8290
= 8291 720
= 8290 1
+ 520 8255
+ 518 8294
+ 588 8262
+ 586 8296
= 8297 741
+ 588 748
+ 587 755
= 8299 8300
spec 4974 519 4975
spec 8301 6966 8302
refl 8295
law 8304
subst 8298 8294 6968 8303 8305
+ 588 741
+ 586 755
= 8307 8308
spec 4974 518 4975
spec 8309 8255 8310
subst 8293 8295 6969 8306 8311
refl 8289
law 8313
subst 8292 8288 6969 8312 8314
+ 588 720
+ 584 755
= 8316 8317
spec 4974 515 4975
spec 8318 8256 8319
subst 8287 8289 8189 8315 8320
refl 8283
law 8322
subst 8286 8282 8189 8321 8323
+ 588 713
+ 583 755
= 8325 8326
spec 4974 514 4975
spec 8327 8257 8328
subst 8281 8283 8190 8324 8329
refl 8277
law 8331
subst 8280 8276 8190 8330 8332
+ 588 699
+ 582 755
= 8334 8335
spec 4974 512 4975
spec 8336 8258 8337
subst 8275 8277 8191 8333 8338
refl 8271
law 8340
subst 8274 8270 8191 8339 8341
+ 588 678
+ 516 755
= 8343 8344
spec 4974 506 4975
spec 8345 8259 8346
subst 8269 8271 8192 8342 8347
+ 8043 3755
+ 520 8349
+ 8052 8062
+ 588 8351
= 8352 755
= 8351 1
+ 521 6964
+ 519 8355
+ 518 8356
+ 515 8357
+ 514 8358
+ 512 8359
+ 506 8360
+ 522 8361
+ 589 6983
+ 587 8363
+ 586 8364
+ 584 8365
+ 583 8366
+ 582 8367
+ 516 8368
+ 590 8369
= 8370 1
+ 522 8360
+ 506 8372
+ 590 8368
+ 516 8374
= 8375 678
= 8374 1
+ 522 8359
+ 512 8378
+ 590 8367
+ 582 8380
= 8381 699
= 8380 1
+ 522 8358
+ 514 8384
+ 590 8366
+ 583 8386
= 8387 713
= 8386 1
+ 522 8357
+ 515 8390
+ 590 8365
+ 584 8392
= 8393 720
= 8392 1
+ 522 8356
+ 518 8396
+ 590 8364
+ 586 8398
= 8399 741
= 8398 1
+ 522 8355
+ 519 8402
+ 590 8363
+ 587 8404
= 8405 748
+ 590 762
+ 589 769
= 8407 8408
spec 4993 521 4994
spec 8409 6964 8410
refl 8403
law 8412
subst 8406 8402 6966 8411 8413
+ 590 748
+ 587 769
= 8415 8416
spec 4993 519 4994
spec 8417 8355 8418
subst 8401 8403 8255 8414 8419
refl 8397
law 8421
subst 8400 8396 8255 8420 8422
+ 590 741
+ 586 769
= 8424 8425
spec 4993 518 4994
spec 8426 8356 8427
subst 8395 8397 8256 8423 8428
refl 8391
law 8430
subst 8394 8390 8256 8429 8431
+ 590 720
+ 584 769
= 8433 8434
spec 4993 515 4994
spec 8435 8357 8436
subst 8389 8391 8257 8432 8437
refl 8385
law 8439
subst 8388 8384 8257 8438 8440
+ 590 713
+ 583 769
= 8442 8443
spec 4993 514 4994
spec 8444 8358 8445
subst 8383 8385 8258 8441 8446
refl 8379
law 8448
subst 8382 8378 8258 8447 8449
+ 590 699
+ 582 769
= 8451 8452
spec 4993 512 4994
spec 8453 8359 8454
subst 8377 8379 8259 8450 8455
refl 8373
law 8457
subst 8376 8372 8259 8456 8458
+ 590 678
+ 516 769
= 8460 8461
spec 4993 506 4994
spec 8462 8360 8463
subst 8371 8373 8260 8459 8464
+ 8042 3755
+ 522 8466
+ 8051 8062
+ 590 8468
= 8469 769
= 8468 1
+ 521 6963
+ 519 8472
+ 518 8473
+ 515 8474
+ 514 8475
+ 512 8476
+ 506 8477
+ 523 8478
+ 589 6982
+ 587 8480
+ 586 8481
+ 584 8482
+ 583 8483
+ 582 8484
+ 516 8485
+ 591 8486
= 8487 1
+ 523 8477
+ 506 8489
+ 591 8485
+ 516 8491
= 8492 678
= 8491 1
+ 523 8476
+ 512 8495
+ 591 8484
+ 582 8497
= 8498 699
= 8497 1
+ 523 8475
+ 514 8501
+ 591 8483
+ 583 8503
= 8504 713
= 8503 1
+ 523 8474
+ 515 8507
+ 591 8482
+ 584 8509
= 8510 720
= 8509 1
+ 523 8473
+ 518 8513
+ 591 8481
+ 586 8515
= 8516 741
= 8515 1
+ 523 8472
+ 519 8519
+ 591 8480
+ 587 8521
= 8522 748
+ 591 762
+ 589 776
= 8524 8525
spec 5414 521 5415
spec 8526 6963 8527
refl 8520
law 8529
subst 8523 8519 8355 8528 8530
+ 591 748
+ 587 776
= 8532 8533
spec 5414 519 5415
spec 8534 8472 8535
subst 8518 8520 8356 8531 8536
refl 8514
law 8538
subst 8517 8513 8356 8537 8539
+ 591 741
+ 586 776
= 8541 8542
spec 5414 518 5415
spec 8543 8473 8544
subst 8512 8514 8357 8540 8545
refl 8508
law 8547
subst 8511 8507 8357 8546 8548
+ 591 720
+ 584 776
= 8550 8551
spec 5414 515 5415
spec 8552 8474 8553
subst 8506 8508 8358 8549 8554
refl 8502
law 8556
subst 8505 8501 8358 8555 8557
+ 591 713
+ 583 776
= 8559 8560
spec 5414 514 5415
spec 8561 8475 8562
subst 8500 8502 8359 8558 8563
refl 8496
law 8565
subst 8499 8495 8359 8564 8566
+ 591 699
+ 582 776
= 8568 8569
spec 5414 512 5415
spec 8570 8476 8571
subst 8494 8496 8360 8567 8572
refl 8490
law 8574
subst 8493 8489 8360 8573 8575
+ 591 678
+ 516 776
= 8577 8578
spec 5414 506 5415
spec 8579 8477 8580
subst 8488 8490 8361 8576 8581
+ 554 3755
+ 523 8583
+ 578 8062
+ 591 8585
= 8586 776
= 8585 1
+ 524 553
+ 521 8589
+ 519 8590
+ 518 8591
+ 515 8592
+ 514 8593
+ 512 8594
+ 506 8595
+ 312 8596
+ 592 577
+ 589 8598
+ 587 8599
+ 586 8600
+ 584 8601
+ 583 8602
+ 582 8603
+ 516 8604
+ 311 8605
= 8606 1
+ 312 8595
+ 506 8608
+ 311 8604
+ 516 8610
= 8611 678
= 8610 1
+ 312 8594
+ 512 8614
+ 311 8603
+ 582 8616
= 8617 699
= 8616 1
+ 312 8593
+ 514 8620
+ 311 8602
+ 583 8622
= 8623 713
= 8622 1
+ 312 8592
+ 515 8626
+ 311 8601
+ 584 8628
= 8629 720
= 8628 1
+ 312 8591
+ 518 8632
+ 311 8600
+ 586 8634
= 8635 741
= 8634 1
+ 312 8590
+ 519 8638
+ 311 8599
+ 587 8640
= 8641 748
= 8640 1
+ 312 8589
+ 521 8644
+ 311 8598
+ 589 8646
= 8647 762
spec 782 553 789
refl 8645
law 8650
subst 8648 8644 6963 8649 8651
spec 814 8589 815
subst 8643 8645 8472 8652 8653
refl 8639
law 8655
subst 8642 8638 8472 8654 8656
spec 832 8590 833
subst 8637 8639 8473 8657 8658
refl 8633
law 8660
subst 8636 8632 8473 8659 8661
spec 841 8591 842
subst 8631 8633 8474 8662 8663
refl 8627
law 8665
subst 8630 8626 8474 8664 8666
spec 868 8592 869
subst 8625 8627 8475 8667 8668
refl 8621
law 8670
subst 8624 8620 8475 8669 8671
spec 877 8593 878
subst 8619 8621 8476 8672 8673
refl 8615
law 8675
subst 8618 8614 8476 8674 8676
spec 895 8594 896
subst 8613 8615 8477 8677 8678
refl 8609
law 8680
subst 8612 8608 8477 8679 8681
spec 922 8595 923
subst 8607 8609 8478 8682 8683
+ 553 3755
+ 312 8685
+ 577 8062
+ 311 8687
= 8688 780
= 8687 1
+ 524 310
+ 521 8691
+ 519 8692
+ 518 8693
+ 515 8694
+ 514 8695
+ 512 8696
+ 506 8697
+ 311 8698
+ 592 365
+ 589 8700
+ 587 8701
+ 586 8702
+ 584 8703
+ 583 8704
+ 582 8705
+ 516 8706
+ 366 8707
= 8708 1
+ 311 8697
+ 506 8710
+ 366 8706
+ 516 8712
= 8713 678
= 8712 1
+ 311 8696
+ 512 8716
+ 366 8705
+ 582 8718
= 8719 699
= 8718 1
+ 311 8695
+ 514 8722
+ 366 8704
+ 583 8724
= 8725 713
= 8724 1
+ 311 8694
+ 515 8728
+ 366 8703
+ 584 8730
= 8731 720
= 8730 1
+ 311 8693
+ 518 8734
+ 366 8702
+ 586 8736
= 8737 741
= 8736 1
+ 311 8692
+ 519 8740
+ 366 8701
+ 587 8742
= 8743 748
= 8742 1
+ 311 8691
+ 521 8746
+ 366 8700
+ 589 8748
= 8749 762
spec 1134 310 1135
refl 8747
law 8752
subst 8750 8746 8589 8751 8753
spec 1161 8691 1162
subst 8745 8747 8590 8754 8755
refl 8741
law 8757
subst 8744 8740 8590 8756 8758
spec 1179 8692 1180
subst 8739 8741 8591 8759 8760
refl 8735
law 8762
subst 8738 8734 8591 8761 8763
spec 1188 8693 1189
subst 8733 8735 8592 8764 8765
refl 8729
law 8767
subst 8732 8728 8592 8766 8768
spec 1215 8694 1216
subst 8727 8729 8593 8769 8770
refl 8723
law 8772
subst 8726 8722 8593 8771 8773
spec 1224 8695 1225
subst 8721 8723 8594 8774 8775
refl 8717
law 8777
subst 8720 8716 8594 8776 8778
spec 1242 8696 1243
subst 8715 8717 8595 8779 8780
refl 8711
law 8782
subst 8714 8710 8595 8781 8783
spec 1269 8697 1270
subst 8709 8711 8596 8784 8785
+ 310 3755
+ 311 8787
+ 365 8062
+ 366 8789
= 8790 784
= 8789 1
+ 524 309
+ 521 8793
+ 519 8794
+ 518 8795
+ 515 8796
+ 514 8797
+ 512 8798
+ 506 8799
+ 308 8800
+ 592 364
+ 589 8802
+ 587 8803
+ 586 8804
+ 584 8805
+ 583 8806
+ 582 8807
+ 516 8808
+ 363 8809
= 8810 1
+ 308 8799
+ 506 8812
+ 363 8808
+ 516 8814
= 8815 678
= 8814 1
+ 308 8798
+ 512 8818
+ 363 8807
+ 582 8820
= 8821 699
= 8820 1
+ 308 8797
+ 514 8824
+ 363 8806
+ 583 8826
= 8827 713
= 8826 1
+ 308 8796
+ 515 8830
+ 363 8805
+ 584 8832
= 8833 720
= 8832 1
+ 308 8795
+ 518 8836
+ 363 8804
+ 586 8838
= 8839 741
= 8838 1
+ 308 8794
+ 519 8842
+ 363 8803
+ 587 8844
= 8845 748
= 8844 1
+ 308 8793
+ 521 8848
+ 363 8802
+ 589 8850
= 8851 762
spec 1495 309 1496
refl 8849
law 8854
subst 8852 8848 8691 8853 8855
spec 1522 8793 1523
subst 8847 8849 8692 8856 8857
refl 8843
law 8859
subst 8846 8842 8692 8858 8860
spec 1540 8794 1541
subst 8841 8843 8693 8861 8862
refl 8837
law 8864
subst 8840 8836 8693 8863 8865
spec 1549 8795 1550
subst 8835 8837 8694 8866 8867
refl 8831
law 8869
subst 8834 8830 8694 8868 8870
spec 1576 8796 1577
subst 8829 8831 8695 8871 8872
refl 8825
law 8874
subst 8828 8824 8695 8873 8875
spec 1585 8797 1586
subst 8823 8825 8696 8876 8877
refl 8819
law 8879
subst 8822 8818 8696 8878 8880
spec 1603 8798 1604
subst 8817 8819 8697 8881 8882
refl 8813
law 8884
subst 8816 8812 8697 8883 8885
spec 1630 8799 1631
subst 8811 8813 8698 8886 8887
+ 309 3755
+ 308 8889
+ 364 8062
+ 363 8891
= 8892 1460
= 8891 1
+ 309 3754
+ 506 8895
+ 364 8061
+ 516 8897
= 8898 678
= 8897 1
+ 309 3753
+ 512 8901
+ 364 8060
+ 582 8903
= 8904 699
= 8903 1
+ 309 3752
+ 514 8907
+ 364 8059
+ 583 8909
= 8910 713
= 8909 1
+ 309 3751
+ 515 8913
+ 364 3795
+ 584 8915
= 8916 720
= 8915 1
+ 309 3750
+ 518 8919
+ 364 3794
+ 586 8921
= 8922 741
= 8921 1
+ 309 3749
+ 519 8925
+ 364 3793
+ 587 8927
= 8928 748
= 8927 1
+ 309 524
+ 521 8931
+ 364 592
+ 589 8933
= 8934 762
spec 6928 524 6929
refl 8932
law 8937
subst 8935 8931 8793 8936 8938
spec 1840 524 1841
subst 8930 8932 8794 8939 8940
refl 8926
law 8942
subst 8929 8925 8794 8941 8943
spec 1858 3749 1859
subst 8924 8926 8795 8944 8945
refl 8920
law 8947
subst 8923 8919 8795 8946 8948
spec 1867 3750 1868
subst 8918 8920 8796 8949 8950
refl 8914
law 8952
subst 8917 8913 8796 8951 8953
spec 1894 3751 1895
subst 8912 8914 8797 8954 8955
refl 8908
law 8957
subst 8911 8907 8797 8956 8958
spec 1903 3752 1904
subst 8906 8908 8798 8959 8960
refl 8902
law 8962
subst 8905 8901 8798 8961 8963
spec 1921 3753 1922
subst 8900 8902 8799 8964 8965
refl 8896
law 8967
subst 8899 8895 8799 8966 8968
spec 1948 3754 1949
subst 8894 8896 8800 8969 8970
refl 8890
law 8972
subst 8893 8889 8800 8971 8973
spec 1975 3755 1981
subst 8792 8890 8801 8974 8975
subst 8792 8801 8698 8888 8976
refl 8788
law 8978
subst 8791 8787 8698 8977 8979
spec 1990 3755 1996
subst 8690 8788 8699 8980 8981
subst 8690 8699 8596 8786 8982
refl 8686
law 8984
subst 8689 8685 8596 8983 8985
spec 2005 3755 2011
subst 8588 8686 8597 8986 8987
subst 8588 8597 8478 8684 8988
refl 8584
law 8990
subst 8587 8583 8478 8989 8991
+ 8051 1
+ 591 2003
= 8993 8994
+ 5409 5
+ 8996 1
= 8997 5410
all 8998
spec 23 523 329
spec 8999 554 9000
spec 8995 3755 9001
subst 8471 8584 8479 8992 9002
subst 8471 8479 8361 8582 9003
refl 8467
law 9005
subst 8470 8466 8361 9004 9006
+ 8052 1
+ 590 8993
= 9008 9009
spec 5014 8042 5015
spec 9010 3755 9011
subst 8354 8467 8362 9007 9012
subst 8354 8362 8260 8465 9013
refl 8350
law 9015
subst 8353 8349 8260 9014 9016
+ 8053 1
+ 588 9008
= 9018 9019
spec 5028 8043 5029
spec 9020 3755 9021
subst 8254 8350 8261 9017 9022
subst 8254 8261 8192 8348 9023
refl 8250
law 9025
subst 8253 8249 8192 9024 9026
+ 8054 1
+ 524 9018
= 9028 9029
spec 5042 8044 5043
spec 9030 3755 9031
subst 8188 8250 8193 9027 9032
subst 8188 8193 8126 8248 9033
refl 8184
law 9035
subst 8187 8183 8126 9034 9036
+ 8055 1
+ 585 9028
= 9038 9039
spec 5056 8045 5057
spec 9040 3755 9041
subst 8122 8184 8127 9037 9042
subst 8122 8127 8092 8182 9043
refl 8118
law 9045
subst 8121 8117 8092 9044 9046
+ 8056 1
+ 520 9038
= 9048 9049
spec 5070 8046 5071
spec 9050 3755 9051
subst 8090 8118 8093 9047 9052
subst 8090 8093 8078 8116 9053
refl 8086
law 9055
subst 8089 8085 8078 9054 9056
+ 8057 1
+ 580 9048
= 9058 9059
spec 5084 8047 5085
spec 9060 3755 9061
subst 8077 8086 8079 9057 9062
subst 8077 8079 8065 8084 9063
refl 8073
law 9065
subst 8076 8072 8065 9064 9066
+ 8058 1
+ 579 9058
= 9068 9069
spec 5098 8048 5099
spec 9070 3755 9071
subst 8064 8073 8066 9067 9072
subst 8064 8066 6978 8071 9073
+ 8049 410
+ 8058 480
= 9076 9068
= 480 1
+ 3755 0
add0 3755
law 9080
+ 3755 409
+ 8062 479
+ 8062 1
= 9083 9084
= 479 1
* 2034 0
mul0 2034
law 9088
= 479 3759
refl 409
law 9091
subst 9090 346 2034 5702 9092
subst 9086 9087 0 9089 9093
refl 9082
law 9095
subst 9085 409 0 9094 9096
+ 1 479
= 480 9098
= 473 1
* 3755 51
* 8062 51
= 9102 1
* 506 51
* 3754 51
+ 9104 9105
* 8061 51
+ 4613 9107
= 9108 1
+ 506 9105
+ 516 9107
= 9111 678
= 9107 1
* 512 51
* 3753 51
+ 9114 9115
* 582 51
* 8060 51
+ 9117 9118
= 9119 1
+ 512 9115
+ 582 9118
= 9122 699
= 9118 1
* 514 51
* 3752 51
+ 9125 9126
* 583 51
* 8059 51
+ 9128 9129
= 9130 1
+ 514 9126
+ 583 9129
= 9133 713
= 9129 1
* 515 51
* 3751 51
+ 9136 9137
* 584 51
* 3795 51
+ 9139 9140
= 9141 1
+ 515 9137
+ 584 9140
= 9144 720
= 9140 1
* 518 51
* 3750 51
+ 9147 9148
* 586 51
* 3794 51
+ 9150 9151
= 9152 1
+ 518 9148
+ 586 9151
= 9155 741
= 9151 1
* 519 51
* 3749 51
+ 9158 9159
* 587 51
* 3793 51
+ 9161 9162
= 9163 1
+ 519 9159
+ 587 9162
= 9166 748
= 9162 1
* 521 51
+ 9169 4627
* 589 51
* 592 51
+ 9171 9172
= 9173 1
+ 521 4627
+ 589 9172
= 9176 762
spec 53 524 329
refl 9175
law 9179
subst 9177 4627 524 9178 9180
+ 1 9172
= 9173 9182
spec 53 521 329
refl 9170
law 9185
subst 9183 9169 521 9184 9186
subst 9174 9175 3749 9181 9187
* 3793 1
* 589 1
+ 9190 4723
= 9189 9191
* 3638 1
* 2656 1
+ 9194 59
= 9193 9195
all 9196
spec 80 521 329
spec 9197 524 9198
spec 9192 51 9199
subst 9168 9170 3749 9188 9200
refl 9165
law 9202
subst 9167 9159 3749 9201 9203
+ 1 9162
= 9163 9205
spec 53 519 329
refl 9160
law 9208
subst 9206 9158 519 9207 9209
subst 9164 9165 3750 9204 9210
* 3794 1
* 587 1
+ 9213 9189
= 9212 9214
* 3653 1
* 2524 1
+ 9217 59
= 9216 9218
all 9219
spec 80 519 329
spec 9220 3749 9221
spec 9215 51 9222
subst 9157 9160 3750 9211 9223
refl 9154
law 9225
subst 9156 9148 3750 9224 9226
+ 1 9151
= 9152 9228
spec 53 518 329
refl 9149
law 9231
subst 9229 9147 518 9230 9232
subst 9153 9154 3751 9227 9233
* 3795 1
* 586 1
+ 9236 9212
= 9235 9237
* 3668 1
* 2400 1
+ 9240 59
= 9239 9241
all 9242
spec 80 518 329
spec 9243 3750 9244
spec 9238 51 9245
subst 9146 9149 3751 9234 9246
refl 9143
law 9248
subst 9145 9137 3751 9247 9249
+ 1 9140
= 9141 9251
spec 53 515 329
refl 9138
law 9254
subst 9252 9136 515 9253 9255
subst 9142 9143 3752 9250 9256
* 8059 1
* 584 1
+ 9259 9235
= 9258 9260
* 3683 1
* 2294 1
+ 9263 59
= 9262 9264
all 9265
spec 80 515 329
spec 9266 3751 9267
spec 9261 51 9268
subst 9135 9138 3752 9257 9269
refl 9132
law 9271
subst 9134 9126 3752 9270 9272
+ 1 9129
= 9130 9274
spec 53 514 329
refl 9127
law 9277
subst 9275 9125 514 9276 9278
subst 9131 9132 3753 9273 9279
* 8060 1
* 583 1
+ 9282 9258
= 9281 9283
* 3698 1
* 2204 1
+ 9286 59
= 9285 9287
all 9288
spec 80 514 329
spec 9289 3752 9290
spec 9284 51 9291
subst 9124 9127 3753 9280 9292
refl 9121
law 9294
subst 9123 9115 3753 9293 9295
+ 1 9118
= 9119 9297
spec 53 512 329
refl 9116
law 9300
subst 9298 9114 512 9299 9301
subst 9120 9121 3754 9296 9302
* 8061 1
* 582 1
+ 9305 9281
= 9304 9306
* 3713 1
* 2123 1
+ 9309 59
= 9308 9310
all 9311
spec 80 512 329
spec 9312 3753 9313
spec 9307 51 9314
subst 9113 9116 3754 9303 9315
refl 9110
law 9317
subst 9112 9105 3754 9316 9318
+ 1 9107
= 9108 9320
spec 53 506 329
refl 9106
law 9323
subst 9321 9104 506 9322 9324
subst 9109 9110 3755 9319 9325
* 8062 1
* 516 1
+ 9328 9304
= 9327 9329
* 3728 1
+ 4742 59
= 9331 9332
all 9333
spec 80 506 329
spec 9334 3754 9335
spec 9330 51 9336
subst 9103 9106 3755 9326 9337
= 473 52
refl 408
law 9340
subst 9339 349 3755 4546 9341
subst 9100 9101 3755 9338 9342
refl 410
law 9344
subst 9099 408 3755 9343 9345
subst 9078 9082 9079 9097 9346
subst 9078 9079 3755 9081 9347
refl 9075
law 9349
subst 9077 410 3755 9348 9350
+ 1 480
= 481 9352
= 461 1
+ 523 6885
+ 522 9355
+ 520 9356
+ 517 9357
+ 516 310
+ 513 9359
+ 510 9360
+ 508 9361
+ 9358 9362
+ 591 6887
+ 590 9364
+ 588 9365
+ 524 9366
+ 585 365
+ 520 9368
+ 580 9369
+ 579 9370
+ 9367 9371
= 9372 1
+ 516 8044
+ 513 9374
+ 510 9375
+ 508 9376
+ 517 9377
+ 585 8053
+ 520 9379
+ 580 9380
+ 579 9381
+ 524 9382
= 9383 1
+ 517 9376
+ 508 9385
+ 524 9381
+ 579 9387
= 9388 685
= 9387 1
+ 517 9375
+ 510 9391
+ 524 9380
+ 580 9393
= 9394 692
= 9393 1
+ 517 9374
+ 513 9397
+ 524 9379
+ 520 9399
= 9400 706
+ 524 727
+ 585 734
= 9402 9403
spec 4958 516 4959
spec 9404 8044 9405
refl 9398
law 9407
subst 9401 9397 8046 9406 9408
+ 524 706
+ 520 734
= 9410 9411
spec 4958 513 4959
spec 9412 9374 9413
subst 9396 9398 8047 9409 9414
refl 9392
law 9416
subst 9395 9391 8047 9415 9417
+ 524 692
+ 580 734
= 9419 9420
spec 4958 510 4959
spec 9421 9375 9422
subst 9390 9392 8048 9418 9423
refl 9386
law 9425
subst 9389 9385 8048 9424 9426
+ 524 685
+ 579 734
= 9428 9429
spec 4958 508 4959
spec 9430 9376 9431
subst 9384 9386 8049 9427 9432
+ 9357 9362
+ 517 9434
+ 9366 9371
+ 524 9436
= 9437 734
= 9436 1
+ 516 8043
+ 513 9440
+ 510 9441
+ 508 9442
+ 520 9443
+ 585 8052
+ 520 9445
+ 580 9446
+ 579 9447
+ 588 9448
= 9449 1
+ 520 9442
+ 508 9451
+ 588 9447
+ 579 9453
= 9454 685
= 9453 1
+ 520 9441
+ 510 9457
+ 588 9446
+ 580 9459
= 9460 692
= 9459 1
+ 520 9440
+ 513 9463
+ 588 9445
+ 520 9465
= 9466 706
+ 588 727
+ 585 755
= 9468 9469
spec 4974 516 4975
spec 9470 8043 9471
refl 9464
law 9473
subst 9467 9463 9374 9472 9474
spec 5366 9440 5367
subst 9462 9464 9375 9475 9476
refl 9458
law 9478
subst 9461 9457 9375 9477 9479
+ 588 692
+ 580 755
= 9481 9482
spec 4974 510 4975
spec 9483 9441 9484
subst 9456 9458 9376 9480 9485
refl 9452
law 9487
subst 9455 9451 9376 9486 9488
spec 5375 9442 5376
subst 9450 9452 9377 9489 9490
+ 9356 9362
+ 520 9492
+ 9365 9371
+ 588 9494
= 9495 755
= 9494 1
+ 516 8042
+ 513 9498
+ 510 9499
+ 508 9500
+ 522 9501
+ 585 8051
+ 520 9503
+ 580 9504
+ 579 9505
+ 590 9506
= 9507 1
+ 522 9500
+ 508 9509
+ 590 9505
+ 579 9511
= 9512 685
= 9511 1
+ 522 9499
+ 510 9515
+ 590 9504
+ 580 9517
= 9518 692
= 9517 1
+ 522 9498
+ 513 9521
+ 590 9503
+ 520 9523
= 9524 706
+ 590 727
+ 585 769
= 9526 9527
spec 4993 516 4994
spec 9528 8042 9529
refl 9522
law 9531
subst 9525 9521 9440 9530 9532
+ 590 706
+ 520 769
= 9534 9535
spec 4993 513 4994
spec 9536 9498 9537
subst 9520 9522 9441 9533 9538
refl 9516
law 9540
subst 9519 9515 9441 9539 9541
+ 590 692
+ 580 769
= 9543 9544
spec 4993 510 4994
spec 9545 9499 9546
subst 9514 9516 9442 9542 9547
refl 9510
law 9549
subst 9513 9509 9442 9548 9550
+ 590 685
+ 579 769
= 9552 9553
spec 4993 508 4994
spec 9554 9500 9555
subst 9508 9510 9443 9551 9556
+ 9355 9362
+ 522 9558
+ 9364 9371
+ 590 9560
= 9561 769
= 9560 1
+ 516 554
+ 513 9564
+ 510 9565
+ 508 9566
+ 523 9567
+ 585 578
+ 520 9569
+ 580 9570
+ 579 9571
+ 591 9572
= 9573 1
+ 523 9566
+ 508 9575
+ 591 9571
+ 579 9577
= 9578 685
= 9577 1
+ 523 9565
+ 510 9581
+ 591 9570
+ 580 9583
= 9584 692
= 9583 1
+ 523 9564
+ 513 9587
+ 591 9569
+ 520 9589
= 9590 706
+ 591 727
+ 585 776
= 9592 9593
spec 5414 516 5415
spec 9594 554 9595
refl 9588
law 9597
subst 9591 9587 9498 9596 9598
spec 5424 9564 5425
subst 9586 9588 9499 9599 9600
refl 9582
law 9602
subst 9585 9581 9499 9601 9603
+ 591 692
+ 580 776
= 9605 9606
spec 5414 510 5415
spec 9607 9565 9608
subst 9580 9582 9500 9604 9609
refl 9576
law 9611
subst 9579 9575 9500 9610 9612
spec 5433 9566 5434
subst 9574 9576 9501 9613 9614
+ 6885 9362
+ 523 9616
+ 6887 9371
+ 591 9618
= 9619 776
= 9618 1
+ 516 553
+ 513 9622
+ 510 9623
+ 508 9624
+ 312 9625
+ 585 577
+ 520 9627
+ 580 9628
+ 579 9629
+ 311 9630
= 9631 1
+ 312 9624
+ 508 9633
+ 311 9629
+ 579 9635
= 9636 685
= 9635 1
+ 312 9623
+ 510 9639
+ 311 9628
+ 580 9641
= 9642 692
= 9641 1
+ 312 9622
+ 513 9645
+ 311 9627
+ 520 9647
= 9648 706
spec 859 553 860
refl 9646
law 9651
subst 9649 9645 9564 9650 9652
spec 886 9622 887
subst 9644 9646 9565 9653 9654
refl 9640
law 9656
subst 9643 9639 9565 9655 9657
spec 904 9623 905
subst 9638 9640 9566 9658 9659
refl 9634
law 9661
subst 9637 9633 9566 9660 9662
spec 913 9624 914
subst 9632 9634 9567 9663 9664
+ 311 9362
+ 312 9666
+ 366 9371
+ 311 9668
= 9669 780
= 9668 1
+ 311 9361
+ 508 9672
+ 366 9370
+ 579 9674
= 9675 685
= 9674 1
+ 311 9360
+ 510 9678
+ 366 9369
+ 580 9680
= 9681 692
= 9680 1
+ 311 9359
+ 513 9684
+ 366 9368
+ 520 9686
= 9687 706
spec 1206 310 1207
refl 9685
law 9690
subst 9688 9684 9622 9689 9691
spec 1233 9359 1234
subst 9683 9685 9623 9692 9693
refl 9679
law 9695
subst 9682 9678 9623 9694 9696
spec 1251 9360 1252
subst 9677 9679 9624 9697 9698
refl 9673
law 9700
subst 9676 9672 9624 9699 9701
spec 1260 9361 1261
subst 9671 9673 9625 9702 9703
refl 9667
law 9705
subst 9670 9666 9625 9704 9706
+ 6887 1
+ 311 784
= 9708 9709
spec 2009 311 2010
spec 9710 9362 9711
subst 9621 9667 9626 9707 9712
subst 9621 9626 9567 9665 9713
refl 9617
law 9715
subst 9620 9616 9567 9714 9716
+ 9364 1
+ 591 9708
= 9718 9719
spec 8999 6885 9000
spec 9720 9362 9721
subst 9563 9617 9568 9717 9722
subst 9563 9568 9501 9615 9723
refl 9559
law 9725
subst 9562 9558 9501 9724 9726
+ 9365 1
+ 590 9718
= 9728 9729
spec 5014 9355 5015
spec 9730 9362 9731
subst 9497 9559 9502 9727 9732
subst 9497 9502 9443 9557 9733
refl 9493
law 9735
subst 9496 9492 9443 9734 9736
+ 9366 1
+ 588 9728
= 9738 9739
spec 5028 9356 5029
spec 9740 9362 9741
subst 9439 9493 9444 9737 9742
subst 9439 9444 9377 9491 9743
refl 9435
law 9745
subst 9438 9434 9377 9744 9746
+ 9367 1
+ 524 9738
= 9748 9749
spec 5042 9357 5043
spec 9750 9362 9751
subst 9373 9435 9378 9747 9752
subst 9373 9378 8049 9433 9753
+ 9358 406
+ 9367 460
= 9756 9748
= 460 1
+ 516 308
+ 508 9759
+ 513 309
+ 510 9761
+ 9760 9762
+ 585 363
+ 579 9764
+ 520 364
+ 580 9766
+ 9765 9767
= 9768 1
+ 9759 9762
+ 508 9770
+ 9764 9767
+ 579 9772
= 9773 685
= 9772 1
+ 513 310
+ 510 9776
+ 516 9777
+ 520 365
+ 580 9779
+ 585 9780
= 9781 1
+ 516 9776
+ 510 9783
+ 585 9779
+ 580 9785
= 9786 692
spec 5318 310 5319
refl 9784
law 9789
subst 9787 9783 9360 9788 9790
+ 585 692
+ 580 727
= 9792 9793
spec 4943 510 4944
spec 9794 9776 9795
subst 9782 9784 9361 9791 9796
+ 308 9762
+ 516 9798
+ 363 9767
+ 585 9800
= 9801 727
= 9800 1
+ 308 9761
+ 510 9804
+ 363 9766
+ 580 9806
= 9807 692
spec 1594 309 1595
refl 9805
law 9810
subst 9808 9804 9776 9809 9811
spec 1612 9761 1613
subst 9803 9805 9777 9812 9813
refl 9799
law 9815
subst 9802 9798 9777 9814 9816
+ 9764 1
= 9818 1566
spec 5056 308 5057
spec 9819 9762 9820
subst 9775 9799 9778 9817 9821
subst 9775 9778 9361 9797 9822
refl 9771
law 9824
subst 9774 9770 9361 9823 9825
+ 9765 1
+ 579 9818
= 9827 9828
spec 5098 9759 5099
spec 9829 9762 9830
subst 9769 9771 9362 9826 9831
+ 9760 405
+ 9765 459
= 9834 9827
= 459 1
* 6394 295
* 6399 292
= 9838 1
* 6391 295
* 6393 295
+ 9840 9841
* 6396 292
* 6398 292
+ 9843 9844
= 9845 1
+ 510 9841
+ 580 9844
= 9848 692
= 9844 1
* 6392 295
+ 9851 309
* 6397 292
+ 9853 364
= 9854 6927
spec 6420 295 6421
refl 9852
law 9857
subst 9855 9851 513 9856 9858
spec 6429 295 6438
subst 9850 9852 9761 9859 9860
refl 9847
law 9862
subst 9849 9841 9761 9861 9863
+ 1 9844
= 9845 9865
spec 6448 295 6449
refl 9842
law 9868
subst 9866 9840 510 9867 9869
subst 9846 9847 9762 9864 9870
spec 6457 295 6466
subst 9839 9842 9762 9871 9872
= 459 4011
refl 405
law 9875
subst 9874 388 6394 6527 9876
subst 9836 9837 9762 9873 9877
refl 9833
law 9879
subst 9835 405 9762 9878 9880
+ 1 459
= 460 9882
= 454 1
* 6242 292
* 6246 302
= 9886 1
* 6239 292
* 6241 292
+ 9888 9889
* 6240 302
* 6245 302
+ 9891 9892
= 9893 1
+ 508 9889
+ 579 9892
= 9896 685
= 9892 1
+ 6252 308
* 6244 302
+ 9900 363
+ 1 363
= 9901 9902
spec 6269 292 6270
refl 9899
law 9905
subst 9903 6252 516 9904 9906
spec 6278 292 6287
subst 9898 9899 9759 9907 9908
refl 9895
law 9910
subst 9897 9889 9759 9909 9911
+ 1 9892
= 9893 9913
spec 6298 292 6299
refl 9890
law 9916
subst 9914 9888 508 9915 9917
subst 9894 9895 9760 9912 9918
spec 6307 292 6314
subst 9887 9890 9760 9919 9920
= 454 4041
refl 404
law 9923
subst 9922 393 6242 6380 9924
subst 9884 9885 9760 9921 9925
refl 406
law 9927
subst 9883 404 9760 9926 9928
subst 9758 9833 9763 9881 9929
subst 9758 9763 9362 9832 9930
refl 9755
law 9932
subst 9757 406 9362 9931 9933
+ 1 460
= 461 9935
= 450 1
+ 522 312
+ 517 9938
+ 523 311
+ 520 9940
+ 9939 9941
+ 590 311
+ 524 9943
+ 591 366
+ 588 9945
+ 9944 9946
= 9947 1
+ 9938 9941
+ 517 9949
+ 9943 9946
+ 524 9951
= 9952 734
= 9951 1
+ 520 9355
+ 522 9955
+ 590 755
+ 588 769
= 9957 9958
spec 4993 520 4994
spec 9959 9355 9960
+ 312 9941
+ 522 9962
+ 311 9946
+ 590 9964
= 9965 769
= 9964 1
+ 312 9940
+ 520 9968
+ 311 9945
+ 588 9970
= 9971 755
spec 796 311 797
refl 9969
law 9974
subst 9972 9968 9355 9973 9975
spec 823 9940 824
subst 9967 9969 9955 9976 9977
refl 9963
law 9979
subst 9966 9962 9955 9978 9980
+ 9943 1
= 9982 804
spec 5014 312 5015
spec 9983 9941 9984
subst 9954 9963 9956 9981 9985
subst 9954 9956 9357 9961 9986
refl 9950
law 9988
subst 9953 9949 9357 9987 9989
+ 9944 1
+ 524 9982
= 9991 9992
spec 5042 9938 5043
spec 9993 9941 9994
subst 9948 9950 9358 9990 9995
+ 9939 402
+ 9944 449
= 9998 9991
= 449 1
* 6747 301
* 6750 294
= 10002 1
* 6746 301
+ 5488 10004
* 6749 294
+ 5610 10006
= 10007 1
+ 520 10004
+ 588 10006
= 10010 755
= 10006 1
* 299 301
+ 5608 10013
* 356 294
+ 5611 10015
= 10016 1
+ 523 10013
+ 591 10015
= 10019 776
spec 6772 301 6773
refl 10018
law 10022
subst 10020 10013 311 10021 10023
+ 1 10015
= 10016 10025
refl 10014
law 10027
subst 10026 5608 523 5625 10028
subst 10017 10018 9940 10024 10029
spec 6786 301 6794
subst 10012 10014 9940 10030 10031
refl 10009
law 10033
subst 10011 10004 9940 10032 10034
+ 1 10006
= 10007 10036
refl 10005
law 10038
subst 10037 5488 520 5638 10039
subst 10008 10009 9941 10035 10040
spec 6808 301 6809
subst 10003 10005 9941 10041 10042
= 449 4453
refl 402
law 10045
subst 10044 377 6747 6861 10046
subst 10000 10001 9941 10043 10047
refl 9997
law 10049
subst 9999 402 9941 10048 10050
+ 1 449
= 450 10052
= 444 1
* 6616 298
* 6619 301
= 10056 1
* 6615 298
+ 5496 10058
* 6618 301
+ 4322 10060
= 10061 1
+ 517 10058
+ 524 10060
= 10064 734
= 10060 1
+ 5497 441
+ 5499 10013
= 10068 1
+ 522 441
+ 590 10013
= 10071 769
spec 6640 298 6641
refl 10070
law 10074
subst 10072 441 312 10073 10075
+ 1 10013
= 10068 10077
refl 10067
law 10079
subst 10078 5497 522 5513 10080
subst 10069 10070 9938 10076 10081
spec 6654 298 6662
subst 10066 10067 9938 10082 10083
refl 10063
law 10085
subst 10065 10058 9938 10084 10086
+ 1 10060
= 10061 10088
refl 10059
law 10090
subst 10089 5496 517 5526 10091
subst 10062 10063 9939 10087 10092
spec 6676 298 6677
subst 10057 10059 9939 10093 10094
= 444 4158
refl 401
law 10097
subst 10096 382 6616 6735 10098
subst 10054 10055 9939 10095 10099
refl 403
law 10101
subst 10053 401 9939 10100 10102
subst 9937 9997 9942 10051 10103
subst 9937 9942 9358 9996 10104
refl 407
law 10106
subst 9936 403 9358 10105 10107
subst 9354 9755 9363 9934 10108
subst 9354 9363 8049 9754 10109
refl 411
law 10111
subst 9353 407 8049 10110 10112
subst 8041 9075 8050 9351 10113
subst 8041 8050 6978 9074 10114
refl 8038
law 10116
subst 8040 411 6978 10115 10117
+ 1 481
= 482 10119
= 416 1
+ 51 557
+ 10122 1
+ 51 595
+ 10124 5
= 10125 1
+ 557 1
+ 51 10127
+ 595 5
+ 51 10129
= 10130 665
= 10129 1
+ 1 556
+ 300 10133
spec 3064 556 3065
+ 556 1
+ 300 10136
+ 594 5
+ 357 10138
= 10139 1105
= 10138 1
+ 1 555
+ 303 10142
spec 3238 555 3239
+ 555 1
+ 303 10145
+ 593 5
+ 358 10147
= 10148 1107
= 10147 1
+ 296 6264
spec 3412 293 3413
+ 296 1458
+ 293 3578
= 10154 1458
spec 3485 1 3486
refl 10153
law 10157
subst 10155 1458 6264 10156 10158
spec 3577 1 3583
subst 10150 10153 10151 10159 10160
subst 10150 10151 10142 10152 10161
refl 10146
law 10163
subst 10149 10145 10142 10162 10164
spec 3592 1 3598
subst 10141 10146 10143 10165 10166
subst 10141 10143 10133 10144 10167
refl 10137
law 10169
subst 10140 10136 10133 10168 10170
spec 3607 1 3613
subst 10132 10137 10134 10171 10172
subst 10132 10134 6961 10135 10173
refl 10128
law 10175
subst 10131 10127 6961 10174 10176
+ 10124 1
+ 51 3605
= 10178 10179
spec 5113 557 5114
spec 10180 1 10181
subst 10126 10128 6962 10177 10182
= 416 13
= 361 1
+ 557 51
+ 595 51
= 10187 1
+ 51 556
+ 300 10189
spec 3073 556 3074
+ 556 51
+ 300 10192
+ 594 51
+ 357 10194
= 10195 1105
= 10194 1
+ 51 555
+ 303 10198
spec 3247 555 3248
+ 555 51
+ 303 10201
+ 593 51
+ 358 10203
= 10204 1107
= 10203 1
+ 51 293
+ 296 10207
spec 3421 293 3422
+ 293 51
+ 296 10210
+ 354 51
+ 293 10212
= 10213 1458
spec 3485 51 3486
refl 10211
law 10216
subst 10214 10210 10207 10215 10217
spec 3577 51 3583
subst 10206 10211 10208 10218 10219
subst 10206 10208 10198 10209 10220
refl 10202
law 10222
subst 10205 10201 10198 10221 10223
spec 3592 51 3598
subst 10197 10202 10199 10224 10225
subst 10197 10199 10189 10200 10226
refl 10193
law 10228
subst 10196 10192 10189 10227 10229
spec 3607 51 3613
subst 10188 10193 10190 10230 10231
subst 10188 10190 10122 10191 10232
s 557
= 1 10187
+ 557 0
s 10236
+ 595 0
s 10238
= 10239 181
add0 557
law 10241
refl 10237
law 10243
subst 10240 10236 557 10242 10244
addS 557 0
law 10246
subst 10188 10237 10234 10245 10247
refl 10186
law 10249
subst 10235 10186 10234 10248 10250
= 361 181
= 360 1
+ 555 304
+ 593 359
= 10255 1
+ 303 293
+ 300 10257
+ 296 10258
+ 358 354
+ 357 10260
+ 293 10261
= 10262 1
+ 296 10257
+ 300 10264
+ 293 10260
+ 357 10266
= 10267 1105
+ 293 1107
+ 358 1458
= 10269 10270
spec 3340 303 3341
spec 10271 293 10272
refl 10265
law 10274
subst 10268 10264 556 10273 10275
+ 293 1105
+ 357 1458
= 10277 10278
spec 3340 300 3341
spec 10279 10257 10280
subst 10263 10265 557 10276 10281
+ 293 304
+ 296 10283
+ 354 359
+ 293 10285
= 10286 1458
= 10285 1
+ 293 303
+ 300 10289
+ 354 358
+ 357 10291
= 10292 1105
spec 3485 303 3486
refl 10290
law 10295
subst 10293 10289 10257 10294 10296
+ 354 1105
+ 357 3337
= 10298 10299
spec 3498 300 3499
spec 10300 303 10301
subst 10288 10290 10258 10297 10302
refl 10284
law 10304
subst 10287 10283 10258 10303 10305
spec 3577 304 3583
subst 10256 10284 10259 10306 10307
subst 10256 10259 557 10282 10308
+ 1 359
= 360 10310
refl 305
law 10312
subst 10311 297 555 6196 10313
subst 10253 10254 557 10309 10314
refl 306
law 10316
subst 10252 305 557 10315 10317
subst 10185 10234 10186 10251 10318
subst 10185 10186 10122 10233 10319
refl 307
law 10321
subst 10184 306 10122 10320 10322
subst 10121 10123 6962 10183 10323
refl 413
law 10325
subst 10120 307 6962 10324 10326
subst 483 8038 6979 10118 10327
subst 483 6979 549 8037 10328
subst 483 549 484 6960 10329
subst 483 484 414 504 10330
mp 415 440 10331
intro 10332
+ 52 495
+ 493 10334
+ 473 3759
+ 461 10336
= 10335 10337
= 1 478
subst 10339 346 349 329 5700
+ 4041 491
+ 489 10341
+ 473 495
+ 10342 10343
+ 454 4011
+ 450 10345
+ 10346 10343
= 10344 10347
= 1 458
subst 10349 388 393 329 6525
+ 4158 488
+ 454 491
+ 10351 10352
+ 10353 10343
+ 444 4453
+ 10355 10352
+ 10356 10343
= 10354 10357
= 1 448
subst 10359 377 382 329 6859
+ 401 383
+ 404 394
+ 10361 10362
+ 408 398
+ 10363 10364
refl 10365
law 10366
subst 10358 382 377 10360 10367
subst 10348 393 388 10350 10368
subst 10338 349 346 10340 10369
mp 412 10333 10370
mp 315 373 10371
intro 10372
mp 372 329 10373
intro 10374
gen 10375
mp 352 329 10376
intro 10377
dne 10378
intro 10379
s 298
+ 10381 1
= 10382 301
imp 10383 89
all 10384
imp 10385 89
s 301
+ 10387 1
= 10388 294
imp 10389 89
all 10390
imp 10391 89
s 470
+ 10393 1
= 10394 5
imp 10395 89
all 10396
imp 10397 89
+ 474 6391
s 10399
+ 10400 1
* 5 294
+ 10402 471
= 10401 10403
imp 10404 89
all 10405
imp 10406 89
imp 10398 10407
imp 10392 10408
* 18 291
* 113 295
+ 10410 10411
s 294
+ 10413 1
= 10414 291
imp 10415 89
all 10416
imp 10417 89
* 17 291
+ 10419 10402
s 10420
+ 10421 1
* 5 291
+ 10423 6396
= 10422 10424
imp 10425 89
all 10426
imp 10427 89
imp 174 10428
imp 10418 10429
all 10430
* 113 291
* 18 295
+ 10432 10433
= 246 295
imp 10435 89
all 10436
imp 10437 89
+ 4286 232
s 10439
+ 10440 1
+ 3956 255
= 10441 10442
imp 10443 89
all 10444
imp 10445 89
imp 174 10446
imp 10438 10447
all 10448
all 10449
spec 283 298 329
spec 10450 127 10451
spec 10431 10434 10452
spec 10409 10412 10453
= 7 294
imp 10455 89
all 10456
imp 10457 89
+ 0 127
= 1 298
+ 0 298
= 1 10461
spec 3 127 329
refl 10459
law 10464
subst 10462 10459 127 10463 10465
refl 127
law 10467
subst 10460 127 10459 10466 10468
+ 0 301
s 10470
+ 10471 1
= 10472 5
imp 10473 89
all 10474
imp 10475 89
= 1 301
= 1 10470
spec 3 298 329
refl 10461
law 10480
subst 10478 10461 298 10479 10481
refl 298
law 10483
subst 10477 298 10461 10482 10484
subst 10476 10461 298 10485 329
subst 10458 10459 127 10469 10486
mp 10386 10454 10487
mp 341 10488 329
mp 353 10380 10489
intro 10490
s 292
+ 10492 1
= 10493 295
imp 10494 89
all 10495
imp 10496 89
s 302
+ 10498 1
= 10499 292
imp 10500 89
all 10501
imp 10502 89
s 464
+ 10504 1
= 10505 5
imp 10506 89
all 10507
imp 10508 89
* 5 302
+ 468 10510
s 10511
+ 10512 1
+ 4285 465
= 10513 10514
imp 10515 89
all 10516
imp 10517 89
imp 10509 10518
imp 10503 10519
s 299
+ 10521 1
= 10522 302
imp 10523 89
all 10524
imp 10525 89
* 5 299
+ 4293 10527
s 10528
+ 10529 1
* 17 299
+ 10510 10531
= 10530 10532
imp 10533 89
all 10534
imp 10535 89
imp 174 10536
imp 10526 10537
all 10538
= 246 299
imp 10540 89
all 10541
imp 10542 89
+ 10531 232
s 10544
+ 10545 1
+ 10527 255
= 10546 10547
imp 10548 89
all 10549
imp 10550 89
imp 174 10551
imp 10543 10552
all 10553
all 10554
spec 283 291 329
spec 10555 295 10556
spec 10539 113 10557
spec 10520 18 10558
= 7 292
imp 10560 89
all 10561
imp 10562 89
+ 295 0
= 1 292
+ 292 0
= 1 10566
add0 295
law 10568
refl 10564
law 10570
subst 10567 10564 295 10569 10571
refl 295
law 10573
subst 10565 295 10564 10572 10574
+ 302 0
s 10576
+ 10577 1
= 10578 5
imp 10579 89
all 10580
imp 10581 89
+ 291 0
= 1 295
= 1 10564
add0 291
law 10586
refl 10583
law 10588
subst 10585 10583 291 10587 10589
refl 291
law 10591
subst 10584 291 10583 10590 10592
subst 10582 10583 291 10593 329
subst 10563 10564 295 10575 10594
mp 10497 10559 10595
mp 326 10596 329
mp 341 10491 10597
intro 10598
mp 328 329 10599
intro 329
imp 10518 10509
imp 10503 10602
imp 10536 174
imp 10526 10604
all 10605
imp 10551 174
imp 10543 10607
all 10608
all 10609
spec 289 291 329
spec 10610 295 10611
spec 10606 113 10612
spec 10603 18 10613
mp 10497 10614 10595
mp 341 10615 329
mp 326 10601 10616
intro 10617
imp 10407 10398
imp 10392 10619
imp 10428 174
imp 10418 10621
all 10622
imp 10446 174
imp 10438 10624
all 10625
all 10626
spec 289 298 329
spec 10627 127 10628
spec 10623 10434 10629
spec 10620 10412 10630
mp 10386 10631 10487
mp 353 10632 329
mp 341 10618 10633
intro 10634
+ 477 1
= 10636 472
imp 10637 89
all 10638
imp 10639 89
spec 10638 1 329
+ 402 401
+ 405 404
+ 10642 10643
* 307 51
* 314 0
+ 10645 10646
+ 10644 10647
+ 383 378
+ 394 389
+ 10649 10650
* 314 51
* 307 0
+ 10652 10653
+ 10651 10654
= 10648 10655
+ 346 10655
+ 349 10655
= 10657 10658
+ 478 1
+ 472 1
= 10660 10661
= 478 472
imp 10662 10663
+ 301 112
* 10665 302
+ 298 127
* 10667 299
+ 10666 10668
* 10669 291
* 10667 302
* 10665 299
+ 10671 10672
* 10673 294
+ 10670 10674
s 10675
+ 10676 17
+ 10677 1
= 10678 8
= 10677 5
imp 10679 10680
all 10681
spec 40 346 329
spec 10682 349 10683
spec 10664 10655 10684
mp 10659 10685 329
intro 10686
+ 488 487
+ 491 490
+ 10688 10689
* 368 51
* 416 0
+ 10691 10692
+ 10690 10693
+ 478 10694
= 10695 1
+ 349 10648
+ 472 10694
= 10661 10698
+ 449 444
+ 459 454
+ 10700 10701
* 416 51
* 368 0
+ 10703 10704
+ 10702 10705
= 1 10706
refl 10648
law 10708
subst 10707 10648 10655 329 10709
refl 10658
law 10711
subst 10699 10655 10648 10710 10712
+ 472 10706
= 1 10714
= 10714 1
+ 523 531
+ 522 10717
+ 520 10718
+ 517 10719
+ 516 10720
+ 513 10721
+ 510 10722
+ 508 10723
+ 1 10724
+ 51 10725
+ 3755 10726
+ 311 640
+ 591 10728
+ 590 10729
+ 588 10730
+ 524 10731
+ 585 10732
+ 520 10733
+ 580 10734
+ 579 10735
+ 5 10736
+ 51 10737
+ 8062 10738
= 10739 1
+ 1 546
+ 51 10741
+ 506 10742
+ 592 10728
+ 591 10744
+ 590 10745
+ 589 10746
+ 588 10747
+ 587 10748
+ 586 10749
+ 524 10750
+ 585 10751
+ 584 10752
+ 583 10753
+ 520 10754
+ 582 10755
+ 580 10756
+ 579 10757
+ 5 10758
+ 51 10759
+ 516 10760
= 10761 1
+ 506 10741
+ 51 10763
+ 516 10759
+ 51 10765
= 10766 665
spec 2068 546 2074
refl 10764
law 10769
subst 10767 10763 548 10768 10770
spec 2081 10741 2082
subst 10762 10764 549 10771 10772
+ 3754 10726
+ 506 10774
+ 8061 10738
+ 516 10776
= 10777 678
= 10776 1
+ 510 543
+ 508 10780
+ 1 10781
+ 51 10782
+ 512 10783
+ 580 10755
+ 579 10785
+ 5 10786
+ 51 10787
+ 582 10788
= 10789 1
+ 512 10782
+ 51 10791
+ 582 10787
+ 51 10793
= 10794 665
= 10793 1
+ 512 10781
+ 1 10797
+ 582 10786
+ 5 10799
= 10800 8
= 10799 1
+ 512 10780
+ 508 10803
+ 582 10785
+ 579 10805
= 10806 685
spec 2121 543 2130
refl 10804
law 10809
subst 10807 10803 545 10808 10810
spec 2137 10780 2138
subst 10802 10804 546 10811 10812
refl 10798
law 10814
subst 10801 10797 546 10813 10815
spec 2146 10781 2147
subst 10796 10798 10741 10816 10817
refl 10792
law 10819
subst 10795 10791 10741 10818 10820
spec 2155 10782 2156
subst 10790 10792 10742 10821 10822
+ 3753 10726
+ 512 10824
+ 8060 10738
+ 582 10826
= 10827 699
= 10826 1
+ 513 541
+ 510 10830
+ 508 10831
+ 1 10832
+ 51 10833
+ 514 10834
+ 520 10753
+ 580 10836
+ 579 10837
+ 5 10838
+ 51 10839
+ 583 10840
= 10841 1
+ 514 10833
+ 51 10843
+ 583 10839
+ 51 10845
= 10846 665
= 10845 1
+ 514 10832
+ 1 10849
+ 583 10838
+ 5 10851
= 10852 8
= 10851 1
+ 514 10831
+ 508 10855
+ 583 10837
+ 579 10857
= 10858 685
= 10857 1
+ 514 10830
+ 510 10861
+ 583 10836
+ 580 10863
= 10864 692
spec 2203 541 2211
refl 10862
law 10867
subst 10865 10861 543 10866 10868
spec 2218 10830 2219
subst 10860 10862 10780 10869 10870
refl 10856
law 10872
subst 10859 10855 10780 10871 10873
spec 2227 10831 2228
subst 10854 10856 10781 10874 10875
refl 10850
law 10877
subst 10853 10849 10781 10876 10878
spec 2236 10832 2237
subst 10848 10850 10782 10879 10880
refl 10844
law 10882
subst 10847 10843 10782 10881 10883
spec 2245 10833 2246
subst 10842 10844 10783 10884 10885
+ 3752 10726
+ 514 10887
+ 8059 10738
+ 583 10889
= 10890 713
= 10889 1
+ 513 540
+ 510 10893
+ 508 10894
+ 1 10895
+ 51 10896
+ 515 10897
+ 520 10752
+ 580 10899
+ 579 10900
+ 5 10901
+ 51 10902
+ 584 10903
= 10904 1
+ 515 10896
+ 51 10906
+ 584 10902
+ 51 10908
= 10909 665
= 10908 1
+ 515 10895
+ 1 10912
+ 584 10901
+ 5 10914
= 10915 8
= 10914 1
+ 515 10894
+ 508 10918
+ 584 10900
+ 579 10920
= 10921 685
= 10920 1
+ 515 10893
+ 510 10924
+ 584 10899
+ 580 10926
= 10927 692
spec 2293 540 2301
refl 10925
law 10930
subst 10928 10924 10830 10929 10931
spec 2308 10893 2309
subst 10923 10925 10831 10932 10933
refl 10919
law 10935
subst 10922 10918 10831 10934 10936
spec 2317 10894 2318
subst 10917 10919 10832 10937 10938
refl 10913
law 10940
subst 10916 10912 10832 10939 10941
spec 2326 10895 2327
subst 10911 10913 10833 10942 10943
refl 10907
law 10945
subst 10910 10906 10833 10944 10946
spec 2335 10896 2336
subst 10905 10907 10834 10947 10948
+ 3751 10726
+ 515 10950
+ 3795 10738
+ 584 10952
= 10953 720
= 10952 1
+ 517 537
+ 516 10956
+ 513 10957
+ 510 10958
+ 508 10959
+ 1 10960
+ 51 10961
+ 518 10962
+ 524 10749
+ 585 10964
+ 520 10965
+ 580 10966
+ 579 10967
+ 5 10968
+ 51 10969
+ 586 10970
= 10971 1
+ 518 10961
+ 51 10973
+ 586 10969
+ 51 10975
= 10976 665
= 10975 1
+ 518 10960
+ 1 10979
+ 586 10968
+ 5 10981
= 10982 8
= 10981 1
+ 518 10959
+ 508 10985
+ 586 10967
+ 579 10987
= 10988 685
= 10987 1
+ 518 10958
+ 510 10991
+ 586 10966
+ 580 10993
= 10994 692
= 10993 1
+ 518 10957
+ 513 10997
+ 586 10965
+ 520 10999
= 11000 706
= 10999 1
+ 518 10956
+ 516 11003
+ 586 10964
+ 585 11005
= 11006 727
spec 2399 537 2407
refl 11004
law 11009
subst 11007 11003 539 11008 11010
spec 2414 10956 2415
subst 11002 11004 540 11011 11012
refl 10998
law 11014
subst 11001 10997 540 11013 11015
spec 2423 10957 2424
subst 10996 10998 10893 11016 11017
refl 10992
law 11019
subst 10995 10991 10893 11018 11020
spec 2432 10958 2433
subst 10990 10992 10894 11021 11022
refl 10986
law 11024
subst 10989 10985 10894 11023 11025
spec 2441 10959 2442
subst 10984 10986 10895 11026 11027
refl 10980
law 11029
subst 10983 10979 10895 11028 11030
spec 2450 10960 2451
subst 10978 10980 10896 11031 11032
refl 10974
law 11034
subst 10977 10973 10896 11033 11035
spec 2459 10961 2460
subst 10972 10974 10897 11036 11037
+ 3750 10726
+ 518 11039
+ 3794 10738
+ 586 11041
= 11042 741
= 11041 1
+ 517 536
+ 516 11045
+ 513 11046
+ 510 11047
+ 508 11048
+ 1 11049
+ 51 11050
+ 519 11051
+ 524 10748
+ 585 11053
+ 520 11054
+ 580 11055
+ 579 11056
+ 5 11057
+ 51 11058
+ 587 11059
= 11060 1
+ 519 11050
+ 51 11062
+ 587 11058
+ 51 11064
= 11065 665
= 11064 1
+ 519 11049
+ 1 11068
+ 587 11057
+ 5 11070
= 11071 8
= 11070 1
+ 519 11048
+ 508 11074
+ 587 11056
+ 579 11076
= 11077 685
= 11076 1
+ 519 11047
+ 510 11080
+ 587 11055
+ 580 11082
= 11083 692
= 11082 1
+ 519 11046
+ 513 11086
+ 587 11054
+ 520 11088
= 11089 706
= 11088 1
+ 519 11045
+ 516 11092
+ 587 11053
+ 585 11094
= 11095 727
spec 2523 536 2531
refl 11093
law 11098
subst 11096 11092 10956 11097 11099
spec 2538 11045 2539
subst 11091 11093 10957 11100 11101
refl 11087
law 11103
subst 11090 11086 10957 11102 11104
spec 2547 11046 2548
subst 11085 11087 10958 11105 11106
refl 11081
law 11108
subst 11084 11080 10958 11107 11109
spec 2556 11047 2557
subst 11079 11081 10959 11110 11111
refl 11075
law 11113
subst 11078 11074 10959 11112 11114
spec 2565 11048 2566
subst 11073 11075 10960 11115 11116
refl 11069
law 11118
subst 11072 11068 10960 11117 11119
spec 2574 11049 2575
subst 11067 11069 10961 11120 11121
refl 11063
law 11123
subst 11066 11062 10961 11122 11124
spec 2583 11050 2584
subst 11061 11063 10962 11125 11126
+ 3749 10726
+ 519 11128
+ 3793 10738
+ 587 11130
= 11131 748
= 11130 1
+ 520 534
+ 517 11134
+ 516 11135
+ 513 11136
+ 510 11137
+ 508 11138
+ 1 11139
+ 51 11140
+ 521 11141
+ 588 10746
+ 524 11143
+ 585 11144
+ 520 11145
+ 580 11146
+ 579 11147
+ 5 11148
+ 51 11149
+ 589 11150
= 11151 1
+ 521 11140
+ 51 11153
+ 589 11149
+ 51 11155
= 11156 665
= 11155 1
+ 521 11139
+ 1 11159
+ 589 11148
+ 5 11161
= 11162 8
= 11161 1
+ 521 11138
+ 508 11165
+ 589 11147
+ 579 11167
= 11168 685
= 11167 1
+ 521 11137
+ 510 11171
+ 589 11146
+ 580 11173
= 11174 692
= 11173 1
+ 521 11136
+ 513 11177
+ 589 11145
+ 520 11179
= 11180 706
= 11179 1
+ 521 11135
+ 516 11183
+ 589 11144
+ 585 11185
= 11186 727
= 11185 1
+ 521 11134
+ 517 11189
+ 589 11143
+ 524 11191
= 11192 734
spec 2655 534 2663
refl 11190
law 11195
subst 11193 11189 536 11194 11196
spec 2670 11134 2671
subst 11188 11190 11045 11197 11198
refl 11184
law 11200
subst 11187 11183 11045 11199 11201
spec 2679 11135 2680
subst 11182 11184 11046 11202 11203
refl 11178
law 11205
subst 11181 11177 11046 11204 11206
spec 2688 11136 2689
subst 11176 11178 11047 11207 11208
refl 11172
law 11210
subst 11175 11171 11047 11209 11211
spec 2697 11137 2698
subst 11170 11172 11048 11212 11213
refl 11166
law 11215
subst 11169 11165 11048 11214 11216
spec 2706 11138 2707
subst 11164 11166 11049 11217 11218
refl 11160
law 11220
subst 11163 11159 11049 11219 11221
spec 2715 11139 2716
subst 11158 11160 11050 11222 11223
refl 11154
law 11225
subst 11157 11153 11050 11224 11226
spec 2724 11140 2725
subst 11152 11154 11051 11227 11228
+ 524 10726
+ 521 11230
+ 592 10738
+ 589 11232
= 11233 762
= 11232 1
+ 524 10725
+ 51 11236
+ 592 10737
+ 51 11238
= 11239 665
= 11238 1
+ 524 10724
+ 1 11242
+ 592 10736
+ 5 11244
= 11245 8
= 11244 1
+ 524 10723
+ 508 11248
+ 592 10735
+ 579 11250
= 11251 685
= 11250 1
+ 524 10722
+ 510 11254
+ 592 10734
+ 580 11256
= 11257 692
= 11256 1
+ 524 10721
+ 513 11260
+ 592 10733
+ 520 11262
= 11263 706
= 11262 1
+ 524 10720
+ 516 11266
+ 592 10732
+ 585 11268
= 11269 727
= 11268 1
+ 524 10719
+ 517 11272
+ 592 10731
+ 524 11274
= 11275 734
= 11274 1
+ 524 10718
+ 520 11278
+ 592 10730
+ 588 11280
= 11281 755
= 11280 1
+ 524 10717
+ 522 11284
+ 592 10729
+ 590 11286
= 11287 769
spec 2812 531 2820
refl 11285
law 11290
subst 11288 11284 533 11289 11291
spec 2827 10717 2828
subst 11283 11285 534 11292 11293
refl 11279
law 11295
subst 11282 11278 534 11294 11296
spec 2836 10718 2837
subst 11277 11279 11134 11297 11298
refl 11273
law 11300
subst 11276 11272 11134 11299 11301
spec 2845 10719 2846
subst 11271 11273 11135 11302 11303
refl 11267
law 11305
subst 11270 11266 11135 11304 11306
spec 2854 10720 2855
subst 11265 11267 11136 11307 11308
refl 11261
law 11310
subst 11264 11260 11136 11309 11311
spec 2863 10721 2864
subst 11259 11261 11137 11312 11313
refl 11255
law 11315
subst 11258 11254 11137 11314 11316
spec 2872 10722 2873
subst 11253 11255 11138 11317 11318
refl 11249
law 11320
subst 11252 11248 11138 11319 11321
spec 2881 10723 2882
subst 11247 11249 11139 11322 11323
refl 11243
law 11325
subst 11246 11242 11139 11324 11326
spec 2890 10724 2891
subst 11241 11243 11140 11327 11328
refl 11237
law 11330
subst 11240 11236 11140 11329 11331
spec 2899 10725 2900
subst 11235 11237 11141 11332 11333
refl 11231
law 11335
subst 11234 11230 11141 11334 11336
+ 3793 1
+ 589 778
= 11338 11339
spec 3641 524 3642
spec 11340 10726 11341
subst 11133 11231 11142 11337 11342
subst 11133 11142 11051 11229 11343
refl 11129
law 11345
subst 11132 11128 11051 11344 11346
+ 3794 1
+ 587 11338
= 11348 11349
spec 3656 3749 3657
spec 11350 10726 11351
subst 11044 11129 11052 11347 11352
subst 11044 11052 10962 11127 11353
refl 11040
law 11355
subst 11043 11039 10962 11354 11356
+ 3795 1
+ 586 11348
= 11358 11359
spec 3671 3750 3672
spec 11360 10726 11361
subst 10955 11040 10963 11357 11362
subst 10955 10963 10897 11038 11363
refl 10951
law 11365
subst 10954 10950 10897 11364 11366
+ 8059 1
+ 584 11358
= 11368 11369
spec 3686 3751 3687
spec 11370 10726 11371
subst 10892 10951 10898 11367 11372
subst 10892 10898 10834 10949 11373
refl 10888
law 11375
subst 10891 10887 10834 11374 11376
+ 8060 1
+ 583 11368
= 11378 11379
spec 3701 3752 3702
spec 11380 10726 11381
subst 10829 10888 10835 11377 11382
subst 10829 10835 10783 10886 11383
refl 10825
law 11385
subst 10828 10824 10783 11384 11386
+ 8061 1
+ 582 11378
= 11388 11389
spec 3716 3753 3717
spec 11390 10726 11391
subst 10779 10825 10784 11387 11392
subst 10779 10784 10742 10823 11393
refl 10775
law 11395
subst 10778 10774 10742 11394 11396
+ 516 11388
= 9084 11398
spec 3731 3754 3732
spec 11399 10726 11400
subst 10740 10775 10743 11397 11401
subst 10740 10743 549 10773 11402
+ 3755 10648
+ 8062 10706
= 11405 9084
= 10706 1
+ 8049 6962
+ 8058 6981
= 11409 1
+ 1 10723
+ 51 11411
+ 508 11412
+ 5 10735
+ 51 11414
+ 579 11415
= 11416 1
+ 508 11411
+ 51 11418
+ 579 11414
+ 51 11420
= 11421 665
spec 4885 10723 4892
refl 11419
law 11424
subst 11422 11418 10725 11423 11425
spec 5127 11411 5128
subst 11417 11419 10726 11426 11427
+ 8048 6962
+ 508 11429
+ 8057 6981
+ 579 11431
= 11432 685
= 11431 1
+ 1 10722
+ 51 11435
+ 510 11436
+ 5 10734
+ 51 11438
+ 580 11439
= 11440 1
+ 510 11435
+ 51 11442
+ 580 11438
+ 51 11444
= 11445 665
spec 4904 10722 4911
refl 11443
law 11448
subst 11446 11442 11411 11447 11449
spec 5140 11435 5141
subst 11441 11443 11412 11450 11451
+ 8047 6962
+ 510 11453
+ 8056 6981
+ 580 11455
= 11456 692
= 11455 1
+ 1 10721
+ 51 11459
+ 513 11460
+ 5 10733
+ 51 11462
+ 520 11463
= 11464 1
+ 513 11459
+ 51 11466
+ 520 11462
+ 51 11468
= 11469 665
spec 4923 10721 4929
refl 11467
law 11472
subst 11470 11466 11435 11471 11473
spec 5153 11459 5154
subst 11465 11467 11436 11474 11475
+ 8046 6962
+ 513 11477
+ 8055 6981
+ 520 11479
= 11480 706
= 11479 1
+ 1 10720
+ 51 11483
+ 516 11484
+ 5 10732
+ 51 11486
+ 585 11487
= 11488 1
+ 516 11483
+ 51 11490
+ 585 11486
+ 51 11492
= 11493 665
spec 2071 10720 4945
refl 11491
law 11496
subst 11494 11490 11459 11495 11497
spec 5166 11483 5167
subst 11489 11491 11460 11498 11499
+ 8045 6962
+ 516 11501
+ 8054 6981
+ 585 11503
= 11504 727
= 11503 1
+ 1 10719
+ 51 11507
+ 517 11508
+ 5 10731
+ 51 11510
+ 524 11511
= 11512 1
+ 517 11507
+ 51 11514
+ 524 11510
+ 51 11516
= 11517 665
spec 4957 10719 4960
refl 11515
law 11520
subst 11518 11514 11483 11519 11521
spec 5179 11507 5180
subst 11513 11515 11484 11522 11523
+ 8044 6962
+ 517 11525
+ 8053 6981
+ 524 11527
= 11528 734
= 11527 1
+ 1 10718
+ 51 11531
+ 520 11532
+ 5 10730
+ 51 11534
+ 588 11535
= 11536 1
+ 520 11531
+ 51 11538
+ 588 11534
+ 51 11540
= 11541 665
spec 4926 10718 4976
refl 11539
law 11544
subst 11542 11538 11507 11543 11545
spec 5192 11531 5193
subst 11537 11539 11508 11546 11547
+ 8043 6962
+ 520 11549
+ 8052 6981
+ 588 11551
= 11552 755
= 11551 1
+ 1 10717
+ 51 11555
+ 522 11556
+ 5 10729
+ 51 11558
+ 590 11559
= 11560 1
+ 522 11555
+ 51 11562
+ 590 11558
+ 51 11564
= 11565 665
spec 4988 10717 4995
refl 11563
law 11568
subst 11566 11562 11531 11567 11569
spec 5205 11555 5206
subst 11561 11563 11532 11570 11571
+ 8042 6962
+ 522 11573
+ 8051 6981
+ 590 11575
= 11576 769
= 11575 1
+ 1 531
+ 51 11579
+ 523 11580
+ 5 10728
+ 51 11582
+ 591 11583
= 11584 1
+ 523 11579
+ 51 11586
+ 591 11582
+ 51 11588
= 11589 665
+ 591 8
+ 5 776
= 11591 11592
spec 5414 1 5415
spec 11593 531 11594
refl 11587
law 11596
subst 11590 11586 11555 11595 11597
+ 591 665
+ 51 776
= 11599 11600
spec 5414 51 5415
spec 11601 11579 11602
subst 11585 11587 11556 11598 11603
+ 554 6962
+ 523 11605
+ 578 6981
+ 591 11607
= 11608 776
= 11607 1
+ 1 530
+ 51 11611
+ 312 11612
+ 5 640
+ 51 11614
+ 311 11615
= 11616 1
+ 312 11611
+ 51 11618
+ 311 11614
+ 51 11620
= 11621 665
spec 931 530 932
refl 11619
law 11624
subst 11622 11618 11579 11623 11625
spec 940 11611 941
subst 11617 11619 11580 11626 11627
+ 553 6962
+ 312 11629
+ 577 6981
+ 311 11631
= 11632 780
= 11631 1
+ 1 951
+ 51 11635
+ 311 11636
+ 5 972
+ 51 11638
+ 366 11639
= 11640 1
+ 311 11635
+ 51 11642
+ 366 11638
+ 51 11644
= 11645 665
= 11644 1
+ 1 1095
+ 5 1097
= 11649 8
refl 11648
law 11651
subst 11650 1095 530 1128 11652
spec 786 951 1276
subst 11647 11648 11611 11653 11654
refl 11643
law 11656
subst 11646 11642 11611 11655 11657
spec 1284 11635 1285
subst 11641 11643 11612 11658 11659
+ 310 6962
+ 311 11661
+ 365 6981
+ 366 11663
= 11664 784
= 11663 1
+ 1 1296
+ 51 11667
+ 308 11668
+ 5 1318
+ 51 11670
+ 363 11671
= 11672 1
+ 308 11667
+ 51 11674
+ 363 11670
+ 51 11676
= 11677 665
= 11676 1
+ 1 1441
+ 5 1443
= 11681 8
refl 11680
law 11683
subst 11682 1441 951 1489 11684
spec 1639 1296 1640
subst 11679 11680 11635 11685 11686
refl 11675
law 11688
subst 11678 11674 11635 11687 11689
spec 1648 11667 1649
subst 11673 11675 11636 11690 11691
+ 309 6962
+ 308 11693
+ 364 6981
+ 363 11695
= 11696 1460
= 11695 1
+ 309 6961
+ 51 11699
+ 364 6980
+ 51 11701
= 11702 665
= 11701 1
+ 1 1760
+ 5 1762
= 11706 8
refl 11705
law 11708
subst 11707 1760 1296 1807 11709
spec 1957 557 1958
subst 11704 11705 11667 11710 11711
refl 11700
law 11713
subst 11703 11699 11667 11712 11714
spec 1966 6961 1967
subst 11698 11700 11668 11715 11716
refl 11694
law 11718
subst 11697 11693 11668 11717 11719
spec 1975 6962 1981
subst 11666 11694 11669 11720 11721
subst 11666 11669 11636 11692 11722
refl 11662
law 11724
subst 11665 11661 11636 11723 11725
spec 1990 6962 1996
subst 11634 11662 11637 11726 11727
subst 11634 11637 11612 11660 11728
refl 11630
law 11730
subst 11633 11629 11612 11729 11731
spec 2005 6962 2011
subst 11610 11630 11613 11732 11733
subst 11610 11613 11580 11628 11734
refl 11606
law 11736
subst 11609 11605 11580 11735 11737
spec 8995 6962 9001
subst 11578 11606 11581 11738 11739
subst 11578 11581 11556 11604 11740
refl 11574
law 11742
subst 11577 11573 11556 11741 11743
spec 9010 6962 9011
subst 11554 11574 11557 11744 11745
subst 11554 11557 11532 11572 11746
refl 11550
law 11748
subst 11553 11549 11532 11747 11749
spec 9020 6962 9021
subst 11530 11550 11533 11750 11751
subst 11530 11533 11508 11548 11752
refl 11526
law 11754
subst 11529 11525 11508 11753 11755
spec 9030 6962 9031
subst 11506 11526 11509 11756 11757
subst 11506 11509 11484 11524 11758
refl 11502
law 11760
subst 11505 11501 11484 11759 11761
spec 9040 6962 9041
subst 11482 11502 11485 11762 11763
subst 11482 11485 11460 11500 11764
refl 11478
law 11766
subst 11481 11477 11460 11765 11767
spec 9050 6962 9051
subst 11458 11478 11461 11768 11769
subst 11458 11461 11436 11476 11770
refl 11454
law 11772
subst 11457 11453 11436 11771 11773
spec 9060 6962 9061
subst 11434 11454 11437 11774 11775
subst 11434 11437 11412 11452 11776
refl 11430
law 11778
subst 11433 11429 11412 11777 11779
spec 9070 6962 9071
subst 11410 11430 11413 11780 11781
subst 11410 11413 10726 11428 11782
+ 8049 10647
+ 8058 10705
= 11785 9068
= 10705 1
+ 6962 0
add0 6962
law 11789
+ 6962 10646
+ 6981 10704
= 11792 8032
= 10704 1
* 554 0
mul0 554
law 11796
= 10704 3759
refl 10646
law 11799
subst 11798 314 554 6954 11800
subst 11794 11795 0 11797 11801
refl 11791
law 11803
subst 11793 10646 0 11802 11804
+ 1 10704
= 10705 11806
= 10703 1
* 6962 51
* 6981 51
= 11810 1
* 6961 51
+ 4560 11812
* 6980 51
+ 4560 11814
= 11815 1
+ 51 11812
+ 51 11814
= 11818 665
= 11814 1
* 557 51
+ 52 11821
* 595 51
+ 4572 11823
= 11824 1
+ 1 11821
+ 5 11823
= 11827 8
= 11823 1
* 300 51
* 556 51
+ 11830 11831
* 357 51
* 594 51
+ 11833 11834
= 11835 1
+ 300 11831
+ 357 11834
= 11838 1105
= 11834 1
* 303 51
* 555 51
+ 11841 11842
* 358 51
* 593 51
+ 11844 11845
= 11846 1
+ 303 11842
+ 358 11845
= 11849 1107
= 11845 1
* 296 51
* 293 51
+ 11852 11853
* 354 51
+ 11853 11855
= 11856 1
+ 296 11853
+ 293 11855
= 11859 1458
spec 53 293 329
refl 11858
law 11862
subst 11860 11853 293 11861 11863
+ 1 11855
= 11856 11865
spec 53 296 329
refl 11854
law 11868
subst 11866 11852 296 11867 11869
subst 11857 11858 555 11864 11870
* 593 1
* 293 1
* 354 1
+ 11873 11874
= 11872 11875
* 3578 1
+ 11874 59
= 11877 11878
all 11879
spec 80 296 329
spec 11880 293 11881
spec 11876 51 11882
subst 11851 11854 555 11871 11883
refl 11848
law 11885
subst 11850 11842 555 11884 11886
+ 1 11845
= 11846 11888
spec 53 303 329
refl 11843
law 11891
subst 11889 11841 303 11890 11892
subst 11847 11848 556 11887 11893
* 594 1
* 358 1
+ 11896 11872
= 11895 11897
* 3593 1
* 426 1
+ 11900 59
= 11899 11901
all 11902
spec 80 303 329
spec 11903 555 11904
spec 11898 51 11905
subst 11840 11843 556 11894 11906
refl 11837
law 11908
subst 11839 11831 556 11907 11909
+ 1 11834
= 11835 11911
spec 53 300 329
refl 11832
law 11914
subst 11912 11830 300 11913 11915
subst 11836 11837 557 11910 11916
* 595 1
* 357 1
+ 11919 11895
= 11918 11920
* 3608 1
* 425 1
+ 11923 59
= 11922 11924
all 11925
spec 80 300 329
spec 11926 556 11927
spec 11921 51 11928
subst 11829 11832 557 11917 11929
refl 11826
law 11931
subst 11828 11821 557 11930 11932
+ 1 11823
= 11824 11934
refl 11822
law 11936
subst 11935 52 1 4834 11937
subst 11825 11826 6961 11933 11938
* 6980 1
+ 59 11918
= 11940 11941
spec 79 557 4842
spec 11942 51 11943
subst 11820 11822 6961 11939 11944
refl 11817
law 11946
subst 11819 11812 6961 11945 11947
+ 1 11814
= 11815 11949
refl 11813
law 11951
subst 11950 4560 51 4851 11952
subst 11816 11817 6962 11948 11953
* 6981 1
+ 55 11940
= 11955 11956
spec 4863 6961 4864
spec 11957 51 11958
subst 11811 11813 6962 11954 11959
= 10703 52
refl 10645
law 11962
subst 11961 307 6962 10324 11963
subst 11808 11809 6962 11960 11964
refl 10647
law 11966
subst 11807 10645 6962 11965 11967
subst 11787 11791 11788 11805 11968
subst 11787 11788 6962 11790 11969
refl 11784
law 11971
subst 11786 10647 6962 11970 11972
+ 1 10705
= 10706 11974
= 10702 1
+ 9358 10643
+ 9367 10701
= 11978 9748
= 10701 1
+ 9762 9760
+ 9767 9765
= 11982 1
+ 508 9360
+ 510 11984
spec 5295 9360 5296
+ 9761 9760
+ 510 11987
+ 9766 9765
+ 580 11989
= 11990 692
= 11989 1
+ 508 9359
+ 513 11993
+ 520 685
+ 579 706
= 11995 11996
spec 4927 508 4928
spec 11997 9359 11998
+ 309 9760
+ 513 12000
+ 364 9765
+ 520 12002
= 12003 706
= 12002 1
+ 309 9759
+ 508 12006
+ 364 9764
+ 579 12008
= 12009 685
= 12008 1
+ 309 308
+ 516 12012
+ 364 363
+ 585 12014
= 12015 727
spec 6928 308 6929
refl 12013
law 12018
subst 12016 12012 310 12017 12019
spec 1885 308 1886
subst 12011 12013 9359 12020 12021
refl 12007
law 12023
subst 12010 12006 9359 12022 12024
spec 1939 9759 1940
subst 12005 12007 11993 12025 12026
refl 12001
law 12028
subst 12004 12000 11993 12027 12029
+ 9766 1
= 12031 1911
spec 5070 309 5071
spec 12032 9760 12033
subst 11992 12001 11994 12030 12034
subst 11992 11994 11984 11999 12035
refl 11988
law 12037
subst 11991 11987 11984 12036 12038
+ 9767 1
+ 580 12031
= 12040 12041
spec 5084 9761 5085
spec 12042 9760 12043
subst 11983 11988 11985 12039 12044
subst 11983 11985 9362 11986 12045
+ 9762 404
+ 9767 454
= 12048 12040
refl 12047
law 12050
subst 12049 404 9760 9926 12051
+ 1 454
= 10701 12053
refl 10643
law 12055
subst 12054 405 9762 9878 12056
subst 11980 12047 11981 12052 12057
subst 11980 11981 9362 12046 12058
refl 11977
law 12060
subst 11979 10643 9362 12059 12061
+ 1 10701
= 10702 12063
= 10700 1
+ 9941 9939
+ 9946 9944
= 12067 1
+ 517 9356
+ 520 12069
spec 5358 9356 5359
+ 9940 9939
+ 520 12072
+ 9945 9944
+ 588 12074
= 12075 755
= 12074 1
+ 522 6885
+ 517 12078
+ 523 12079
+ 590 6887
+ 524 12081
+ 591 12082
= 12083 1
+ 523 12078
+ 517 12085
+ 591 12081
+ 524 12087
= 12088 734
+ 591 769
= 12090 5010
spec 5414 522 5415
spec 12091 6885 12092
refl 12086
law 12094
subst 12089 12085 9356 12093 12095
spec 5408 12078 5416
subst 12084 12086 12069 12096 12097
+ 311 9939
+ 523 12099
+ 366 9944
+ 591 12101
= 12102 776
= 12101 1
+ 311 9938
+ 517 12105
+ 366 9943
+ 524 12107
= 12108 734
= 12107 1
+ 522 313
+ 590 367
= 12112 769
refl 12111
law 12114
subst 12113 313 6885 6950 12115
spec 1152 312 1153
subst 12110 12111 12078 12116 12117
refl 12106
law 12119
subst 12109 12105 12078 12118 12120
spec 1197 9938 1198
subst 12104 12106 12079 12121 12122
refl 12100
law 12124
subst 12103 12099 12079 12123 12125
+ 9945 1
= 12127 1142
spec 8999 311 9000
spec 12128 9939 12129
subst 12077 12100 12080 12126 12130
subst 12077 12080 12069 12098 12131
refl 12073
law 12133
subst 12076 12072 12069 12132 12134
+ 9946 1
+ 588 12127
= 12136 12137
spec 5028 9940 5029
spec 12138 9939 12139
subst 12068 12073 12070 12135 12140
subst 12068 12070 9358 12071 12141
+ 9941 401
+ 9946 444
= 12144 12136
refl 12143
law 12146
subst 12145 401 9939 10100 12147
+ 1 444
= 10700 12149
refl 10642
law 12151
subst 12150 402 9941 10048 12152
subst 12065 12143 12066 12148 12153
subst 12065 12066 9358 12142 12154
refl 10644
law 12156
subst 12064 10642 9358 12155 12157
subst 11976 11977 9363 12062 12158
subst 11976 9363 8049 9754 12159
subst 11975 10644 8049 12160 10709
subst 11407 11784 11408 11973 12161
subst 11407 11408 10726 11783 12162
refl 11404
law 12164
subst 11406 10648 10726 12163 12165
+ 1 10706
= 10714 12167
refl 10697
law 12169
subst 12168 349 3755 4546 12170
subst 10716 11404 10727 12166 12171
subst 10716 10727 549 11403 12172
subst 10715 10697 549 12173 12170
+ 521 532
+ 519 12175
+ 518 12176
+ 515 12177
+ 514 12178
+ 512 12179
+ 506 12180
+ 2034 12181
+ 589 10744
+ 587 12183
+ 586 12184
+ 584 12185
+ 583 12186
+ 582 12187
+ 516 12188
+ 2051 12189
= 12190 1
+ 2033 12181
+ 51 12192
+ 2050 12189
+ 51 12194
= 12195 665
= 12194 1
+ 2032 12181
+ 1 12198
+ 2049 12189
+ 5 12200
= 12201 8
= 12200 1
+ 506 545
+ 508 12204
spec 8069 545 8070
+ 2031 12181
+ 508 12207
+ 2048 12189
+ 579 12209
= 12210 685
= 12209 1
+ 506 544
+ 510 12213
spec 8082 544 8083
+ 2030 12181
+ 510 12216
+ 2047 12189
+ 580 12218
= 12219 692
= 12218 1
+ 512 542
+ 506 12222
+ 513 12223
+ 582 10754
+ 516 12225
+ 520 12226
= 12227 1
+ 513 12222
+ 506 12229
+ 520 12225
+ 516 12231
= 12232 678
spec 8105 542 8106
refl 12230
law 12235
subst 12233 12229 544 12234 12236
spec 8113 12222 8114
subst 12228 12230 12213 12237 12238
+ 2029 12181
+ 513 12240
+ 2046 12189
+ 520 12242
= 12243 706
= 12242 1
+ 515 539
+ 514 12246
+ 512 12247
+ 506 12248
+ 516 12249
+ 584 10751
+ 583 12251
+ 582 12252
+ 516 12253
+ 585 12254
= 12255 1
+ 516 12248
+ 506 12257
+ 585 12253
+ 516 12259
= 12260 678
= 12259 1
+ 516 12247
+ 512 12263
+ 585 12252
+ 582 12265
= 12266 699
= 12265 1
+ 516 12246
+ 514 12269
+ 585 12251
+ 583 12271
= 12272 713
spec 8153 539 8154
refl 12270
law 12275
subst 12273 12269 541 12274 12276
spec 8161 12246 8162
subst 12268 12270 542 12277 12278
refl 12264
law 12280
subst 12267 12263 542 12279 12281
spec 8170 12247 8171
subst 12262 12264 12222 12282 12283
refl 12258
law 12285
subst 12261 12257 12222 12284 12286
spec 8179 12248 8180
subst 12256 12258 12223 12287 12288
+ 2028 12181
+ 516 12290
+ 2045 12189
+ 585 12292
= 12293 727
= 12292 1
+ 515 538
+ 514 12296
+ 512 12297
+ 506 12298
+ 517 12299
+ 584 10750
+ 583 12301
+ 582 12302
+ 516 12303
+ 524 12304
= 12305 1
+ 517 12298
+ 506 12307
+ 524 12303
+ 516 12309
= 12310 678
= 12309 1
+ 517 12297
+ 512 12313
+ 524 12302
+ 582 12315
= 12316 699
= 12315 1
+ 517 12296
+ 514 12319
+ 524 12301
+ 583 12321
= 12322 713
spec 8219 538 8220
refl 12320
law 12325
subst 12323 12319 12246 12324 12326
spec 8227 12296 8228
subst 12318 12320 12247 12327 12328
refl 12314
law 12330
subst 12317 12313 12247 12329 12331
spec 8236 12297 8237
subst 12312 12314 12248 12332 12333
refl 12308
law 12335
subst 12311 12307 12248 12334 12336
spec 8245 12298 8246
subst 12306 12308 12249 12337 12338
+ 2027 12181
+ 517 12340
+ 2044 12189
+ 524 12342
= 12343 734
= 12342 1
+ 519 535
+ 518 12346
+ 515 12347
+ 514 12348
+ 512 12349
+ 506 12350
+ 520 12351
+ 587 10747
+ 586 12353
+ 584 12354
+ 583 12355
+ 582 12356
+ 516 12357
+ 588 12358
= 12359 1
+ 520 12350
+ 506 12361
+ 588 12357
+ 516 12363
= 12364 678
= 12363 1
+ 520 12349
+ 512 12367
+ 588 12356
+ 582 12369
= 12370 699
= 12369 1
+ 520 12348
+ 514 12373
+ 588 12355
+ 583 12375
= 12376 713
= 12375 1
+ 520 12347
+ 515 12379
+ 588 12354
+ 584 12381
= 12382 720
= 12381 1
+ 520 12346
+ 518 12385
+ 588 12353
+ 586 12387
= 12388 741
spec 8301 535 8302
refl 12386
law 12391
subst 12389 12385 537 12390 12392
spec 8309 12346 8310
subst 12384 12386 538 12393 12394
refl 12380
law 12396
subst 12383 12379 538 12395 12397
spec 8318 12347 8319
subst 12378 12380 12296 12398 12399
refl 12374
law 12401
subst 12377 12373 12296 12400 12402
spec 8327 12348 8328
subst 12372 12374 12297 12403 12404
refl 12368
law 12406
subst 12371 12367 12297 12405 12407
spec 8336 12349 8337
subst 12366 12368 12298 12408 12409
refl 12362
law 12411
subst 12365 12361 12298 12410 12412
spec 8345 12350 8346
subst 12360 12362 12299 12413 12414
+ 2026 12181
+ 520 12416
+ 2043 12189
+ 588 12418
= 12419 755
= 12418 1
+ 521 533
+ 519 12422
+ 518 12423
+ 515 12424
+ 514 12425
+ 512 12426
+ 506 12427
+ 522 12428
+ 589 10745
+ 587 12430
+ 586 12431
+ 584 12432
+ 583 12433
+ 582 12434
+ 516 12435
+ 590 12436
= 12437 1
+ 522 12427
+ 506 12439
+ 590 12435
+ 516 12441
= 12442 678
= 12441 1
+ 522 12426
+ 512 12445
+ 590 12434
+ 582 12447
= 12448 699
= 12447 1
+ 522 12425
+ 514 12451
+ 590 12433
+ 583 12453
= 12454 713
= 12453 1
+ 522 12424
+ 515 12457
+ 590 12432
+ 584 12459
= 12460 720
= 12459 1
+ 522 12423
+ 518 12463
+ 590 12431
+ 586 12465
= 12466 741
= 12465 1
+ 522 12422
+ 519 12469
+ 590 12430
+ 587 12471
= 12472 748
spec 8409 533 8410
refl 12470
law 12475
subst 12473 12469 535 12474 12476
spec 8417 12422 8418
subst 12468 12470 12346 12477 12478
refl 12464
law 12480
subst 12467 12463 12346 12479 12481
spec 8426 12423 8427
subst 12462 12464 12347 12482 12483
refl 12458
law 12485
subst 12461 12457 12347 12484 12486
spec 8435 12424 8436
subst 12456 12458 12348 12487 12488
refl 12452
law 12490
subst 12455 12451 12348 12489 12491
spec 8444 12425 8445
subst 12450 12452 12349 12492 12493
refl 12446
law 12495
subst 12449 12445 12349 12494 12496
spec 8453 12426 8454
subst 12444 12446 12350 12497 12498
refl 12440
law 12500
subst 12443 12439 12350 12499 12501
spec 8462 12427 8463
subst 12438 12440 12351 12502 12503
+ 523 12181
+ 522 12505
+ 591 12189
+ 590 12507
= 12508 769
= 12507 1
+ 523 12180
+ 506 12511
+ 591 12188
+ 516 12513
= 12514 678
= 12513 1
+ 523 12179
+ 512 12517
+ 591 12187
+ 582 12519
= 12520 699
= 12519 1
+ 523 12178
+ 514 12523
+ 591 12186
+ 583 12525
= 12526 713
= 12525 1
+ 523 12177
+ 515 12529
+ 591 12185
+ 584 12531
= 12532 720
= 12531 1
+ 523 12176
+ 518 12535
+ 591 12184
+ 586 12537
= 12538 741
= 12537 1
+ 523 12175
+ 519 12541
+ 591 12183
+ 587 12543
= 12544 748
spec 8526 532 8527
refl 12542
law 12547
subst 12545 12541 12422 12546 12548
spec 8534 12175 8535
subst 12540 12542 12423 12549 12550
refl 12536
law 12552
subst 12539 12535 12423 12551 12553
spec 8543 12176 8544
subst 12534 12536 12424 12554 12555
refl 12530
law 12557
subst 12533 12529 12424 12556 12558
spec 8552 12177 8553
subst 12528 12530 12425 12559 12560
refl 12524
law 12562
subst 12527 12523 12425 12561 12563
spec 8561 12178 8562
subst 12522 12524 12426 12564 12565
refl 12518
law 12567
subst 12521 12517 12426 12566 12568
spec 8570 12179 8571
subst 12516 12518 12427 12569 12570
refl 12512
law 12572
subst 12515 12511 12427 12571 12573
spec 8579 12180 8580
subst 12510 12512 12428 12574 12575
refl 12506
law 12577
subst 12509 12505 12428 12576 12578
spec 5011 12181 5016
subst 12421 12506 12429 12579 12580
subst 12421 12429 12351 12504 12581
refl 12417
law 12583
subst 12420 12416 12351 12582 12584
spec 5025 12181 5030
subst 12345 12417 12352 12585 12586
subst 12345 12352 12299 12415 12587
refl 12341
law 12589
subst 12344 12340 12299 12588 12590
spec 5039 12181 5044
subst 12295 12341 12300 12591 12592
subst 12295 12300 12249 12339 12593
refl 12291
law 12595
subst 12294 12290 12249 12594 12596
spec 5053 12181 5058
subst 12245 12291 12250 12597 12598
subst 12245 12250 12223 12289 12599
refl 12241
law 12601
subst 12244 12240 12223 12600 12602
spec 5067 12181 5072
subst 12221 12241 12224 12603 12604
subst 12221 12224 12213 12239 12605
refl 12217
law 12607
subst 12220 12216 12213 12606 12608
spec 5081 12181 5086
subst 12212 12217 12214 12609 12610
subst 12212 12214 12204 12215 12611
refl 12208
law 12613
subst 12211 12207 12204 12612 12614
spec 5095 12181 5100
subst 12203 12208 12205 12615 12616
subst 12203 12205 547 12206 12617
refl 12199
law 12619
subst 12202 12198 547 12618 12620
+ 2050 1
+ 5 5093
= 12622 12623
spec 22 2032 8025
spec 12624 12181 12625
subst 12197 12199 548 12621 12626
refl 12193
law 12628
subst 12196 12192 548 12627 12629
+ 51 12622
= 3746 12631
spec 5113 2033 5114
spec 12632 12181 12633
subst 12191 12193 549 12630 12634
+ 2034 10655
+ 2051 10694
= 12637 3746
= 10694 1
+ 2025 554
+ 2042 578
= 12641 1
+ 2024 554
+ 506 12643
+ 2041 578
+ 516 12645
= 12646 678
= 12645 1
+ 2023 554
+ 512 12649
+ 2040 578
+ 582 12651
= 12652 699
= 12651 1
+ 2022 554
+ 514 12655
+ 2039 578
+ 583 12657
= 12658 713
= 12657 1
+ 2021 554
+ 515 12661
+ 2038 578
+ 584 12663
= 12664 720
= 12663 1
+ 2020 554
+ 518 12667
+ 2037 578
+ 586 12669
= 12670 741
= 12669 1
+ 2019 554
+ 519 12673
+ 2036 578
+ 587 12675
= 12676 748
= 12675 1
+ 558 554
+ 521 12679
+ 596 578
+ 589 12681
= 12682 762
= 12681 1
+ 557 554
+ 524 12685
+ 595 578
+ 592 12687
= 12688 778
= 12687 1
+ 556 554
+ 300 12691
+ 594 578
+ 357 12693
= 12694 1105
= 12693 1
+ 555 554
+ 303 12697
+ 593 578
+ 358 12699
= 12700 1107
= 12699 1
+ 296 7843
+ 293 7845
= 12704 1458
refl 12703
law 12706
subst 12705 7843 7482 7893 12707
spec 3577 554 3583
subst 12702 12703 7610 12708 12709
subst 12702 7610 7242 7634 12710
refl 12698
law 12712
subst 12701 12697 7242 12711 12713
spec 3592 554 3598
subst 12696 12698 7369 12714 12715
subst 12696 7369 7012 7378 12716
refl 12692
law 12718
subst 12695 12691 7012 12717 12719
spec 3607 554 3613
subst 12690 12692 7139 12720 12721
subst 12690 7139 531 7148 12722
refl 12686
law 12724
subst 12689 12685 531 12723 12725
spec 3622 554 3628
subst 12684 12686 532 12726 12727
refl 12680
law 12729
subst 12683 12679 532 12728 12730
spec 3637 554 3643
subst 12678 12680 12175 12731 12732
refl 12674
law 12734
subst 12677 12673 12175 12733 12735
spec 3652 554 3658
subst 12672 12674 12176 12736 12737
refl 12668
law 12739
subst 12671 12667 12176 12738 12740
spec 3667 554 3673
subst 12666 12668 12177 12741 12742
refl 12662
law 12744
subst 12665 12661 12177 12743 12745
spec 3682 554 3688
subst 12660 12662 12178 12746 12747
refl 12656
law 12749
subst 12659 12655 12178 12748 12750
spec 3697 554 3703
subst 12654 12656 12179 12751 12752
refl 12650
law 12754
subst 12653 12649 12179 12753 12755
spec 3712 554 3718
subst 12648 12650 12180 12756 12757
refl 12644
law 12759
subst 12647 12643 12180 12758 12760
spec 3727 554 3733
subst 12642 12644 12181 12761 12762
+ 2025 10654
+ 2042 10693
= 12765 3725
= 10693 1
+ 554 0
add0 554
law 12769
+ 554 10653
+ 578 10692
= 12772 2003
= 10692 1
* 6962 0
mul0 6962
law 12776
= 10692 3759
refl 10653
law 12779
subst 12778 307 6962 10324 12780
subst 12774 12775 0 12777 12781
refl 12771
law 12783
subst 12773 10653 0 12782 12784
+ 1 10692
= 10693 12786
= 10691 1
* 554 51
* 578 51
= 12790 1
* 312 51
* 553 51
+ 12792 12793
* 311 51
* 577 51
+ 12795 12796
= 12797 1
+ 312 12793
+ 311 12796
= 12800 780
= 12796 1
* 310 51
+ 12795 12803
* 366 51
* 365 51
+ 12805 12806
= 12807 1
+ 311 12803
+ 366 12806
= 12810 784
= 12806 1
* 308 51
* 309 51
+ 12813 12814
* 363 51
* 364 51
+ 12816 12817
= 12818 1
+ 308 12814
+ 363 12817
= 12821 1460
spec 53 309 329
refl 12820
law 12824
subst 12822 12814 309 12823 12825
+ 1 12817
= 12818 12827
spec 53 308 329
refl 12815
law 12830
subst 12828 12813 308 12829 12831
subst 12819 12820 310 12826 12832
* 365 1
* 363 1
* 364 1
+ 12835 12836
= 12834 12837
* 1976 1
* 1463 1
+ 12840 59
= 12839 12841
all 12842
spec 80 308 329
spec 12843 309 12844
spec 12838 51 12845
subst 12812 12815 310 12833 12846
refl 12809
law 12848
subst 12811 12803 310 12847 12849
+ 1 12806
= 12807 12851
spec 53 311 329
refl 12804
law 12854
subst 12852 12795 311 12853 12855
subst 12808 12809 553 12850 12856
* 577 1
* 366 1
+ 12859 12834
= 12858 12860
* 1991 1
* 1111 1
+ 12863 59
= 12862 12864
all 12865
spec 80 311 329
spec 12866 310 12867
spec 12861 51 12868
subst 12802 12804 553 12857 12869
refl 12799
law 12871
subst 12801 12793 553 12870 12872
+ 1 12796
= 12797 12874
spec 53 312 329
refl 12794
law 12877
subst 12875 12792 312 12876 12878
subst 12798 12799 554 12873 12879
* 578 1
+ 6657 12858
= 12881 12882
* 2006 1
+ 12859 59
= 12884 12885
all 12886
spec 80 312 329
spec 12887 553 12888
spec 12883 51 12889
subst 12791 12794 554 12880 12890
= 10691 52
refl 10652
law 12893
subst 12892 314 554 6954 12894
subst 12788 12789 554 12891 12895
refl 10654
law 12897
subst 12787 10652 554 12896 12898
subst 12767 12771 12768 12785 12899
subst 12767 12768 554 12770 12900
refl 12764
law 12902
subst 12766 10654 554 12901 12903
+ 1 10693
= 10694 12905
= 10690 1
+ 5721 10650
+ 5730 10689
= 12909 6143
= 10689 1
+ 6157 6155
+ 6162 6160
= 12913 1
+ 6156 6155
+ 506 12915
+ 6161 6160
+ 516 12917
= 12918 678
= 12917 1
+ 514 555
+ 512 12921
+ 515 12922
+ 583 593
+ 582 12924
+ 584 12925
= 12926 1
+ 515 12921
+ 512 12928
+ 584 12924
+ 582 12930
= 12931 699
spec 3807 555 3808
refl 12929
law 12934
subst 12932 12928 5723 12933 12935
+ 584 699
+ 582 720
= 12937 12938
spec 2299 512 2300
spec 12939 12921 12940
subst 12927 12929 5724 12936 12941
+ 296 6155
+ 515 12943
+ 293 6160
+ 584 12945
= 12946 720
= 12945 1
+ 296 6154
+ 512 12949
+ 293 6159
+ 582 12951
= 12952 699
spec 7710 293 7711
refl 12950
law 12955
subst 12953 12949 12921 12954 12956
spec 7724 6154 7725
subst 12948 12950 12922 12957 12958
refl 12944
law 12960
subst 12947 12943 12922 12959 12961
+ 6161 1
= 12963 7700
spec 3686 296 3687
spec 12964 6155 12965
subst 12920 12944 12923 12962 12966
subst 12920 12923 5724 12942 12967
refl 12916
law 12969
subst 12919 12915 5724 12968 12970
+ 6162 1
+ 516 12963
= 12972 12973
spec 3731 6156 3732
spec 12974 6155 12975
subst 12914 12916 5725 12971 12976
+ 6157 389
+ 6162 490
= 12979 12972
refl 12978
law 12981
subst 12980 389 6155 6531 12982
+ 1 490
= 10689 12984
refl 10650
law 12986
subst 12985 394 6157 6384 12987
subst 12911 12978 12912 12983 12988
subst 12911 12912 5725 12977 12989
refl 12908
law 12991
subst 12910 10650 5725 12990 12992
+ 1 10689
= 10690 12994
= 10688 1
+ 6546 6544
+ 6551 6549
= 12998 1
+ 518 5719
+ 519 13000
spec 3847 5719 3848
+ 6545 6544
+ 519 13003
+ 6550 6549
+ 587 13005
= 13006 748
= 13005 1
+ 521 304
+ 518 13009
+ 524 13010
+ 589 359
+ 586 13012
+ 592 13013
= 13014 1
+ 524 13009
+ 518 13016
+ 592 13012
+ 586 13018
= 13019 741
+ 592 762
= 13021 11339
spec 2818 521 2819
spec 13022 304 13023
refl 13017
law 13025
subst 13020 13016 5719 13024 13026
spec 3900 13009 3901
subst 13015 13017 13000 13027 13028
+ 303 6544
+ 524 13030
+ 358 6549
+ 592 13032
= 13033 778
= 13032 1
+ 303 6543
+ 518 13036
+ 358 6548
+ 586 13038
= 13039 741
= 13038 1
+ 303 300
+ 521 13042
+ 358 357
+ 589 13044
= 13045 762
+ 1 358
= 1107 13047
spec 15 303 329
spec 13048 300 13049
refl 13043
law 13051
subst 13046 13042 304 13050 13052
spec 7403 300 7404
subst 13041 13043 13009 13053 13054
refl 13037
law 13056
subst 13040 13036 13009 13055 13057
spec 7426 6543 7427
subst 13035 13037 13010 13058 13059
refl 13031
law 13061
subst 13034 13030 13010 13060 13062
+ 6550 1
= 13064 7383
spec 3626 303 3627
spec 13065 6544 13066
subst 13008 13031 13011 13063 13067
subst 13008 13011 13000 13029 13068
refl 13004
law 13070
subst 13007 13003 13000 13069 13071
+ 6551 1
+ 587 13064
= 13073 13074
spec 3656 6545 3657
spec 13075 6544 13076
subst 12999 13004 13001 13072 13077
subst 12999 13001 5721 13002 13078
+ 6546 378
+ 6551 487
= 13081 13073
refl 13080
law 13083
subst 13082 378 6544 6865 13084
+ 1 487
= 10688 13086
refl 10649
law 13088
subst 13087 383 6546 6739 13089
subst 12996 13080 12997 13085 13090
subst 12996 12997 5721 13079 13091
refl 10651
law 13093
subst 12995 10649 5721 13092 13094
subst 12907 12908 5726 12993 13095
subst 12907 5726 2025 6149 13096
refl 10655
law 13098
subst 12906 10651 2025 13097 13099
subst 12639 12764 12640 12904 13100
subst 12639 12640 12181 12763 13101
refl 12636
law 13103
subst 12638 10655 12181 13102 13104
+ 1 10694
= 10695 13106
refl 10657
law 13108
subst 13107 346 2034 5702 13109
subst 10696 12636 12182 13105 13110
subst 10696 12182 549 12635 13111
subst 10696 549 10697 12174 13112
subst 10696 10697 10658 10713 13113
mp 10659 10687 13114
intro 13115
+ 52 10704
+ 10702 13117
+ 10691 3759
+ 10690 13119
= 13118 13120
= 1 416
subst 13122 307 314 329 10322
+ 4011 454
+ 10700 13124
+ 10691 10704
+ 13125 13126
+ 491 4041
+ 10688 13128
+ 13129 13126
= 13127 13130
+ 4453 444
+ 491 454
+ 13132 13133
+ 13134 13126
+ 488 4158
+ 13136 13133
+ 13137 13126
= 13135 13138
+ 383 401
+ 394 404
+ 13140 13141
+ 10652 10646
+ 13142 13143
refl 13144
law 13145
subst 13139 382 377 10360 13146
subst 13131 393 388 10350 13147
subst 13121 314 307 13123 13148
mp 10656 13116 13149
mp 350 10641 13150
intro 13151
mp 10640 329 13152
intro 13153
gen 13154
mp 317 329 13155
intro 13156
dne 13157
mp 353 10635 13158
intro 13159
mp 327 10600 13160
intro 13161
intro 13162
intro 13163
intro 13164
intro 13165
gen 13166
gen 13167
gen 13168
gen 13169
gen 13170
gen 13171
gen 13172
gen 13173
gen 13174
gen 13175
gen 13176
gen 13177
intro 13178
= 17 1
imp 13180 89
= 246 5
imp 13182 89
all 13183
imp 13184 89
imp 13181 13185
imp 121 13186
spec 198 5 329
spec 13187 1 13188
mp 108 13189 329
* 112 298
+ 13191 251
s 13192
+ 13193 1
= 13194 5
imp 13195 89
all 13196
imp 13197 89
= 252 1
imp 13199 89
imp 13198 13200
spec 177 234 329
spec 13201 237 13202
mp 278 13203 329
* 1 127
+ 13205 232
+ 254 235
= 13206 13207
= 1 17
refl 5
law 13210
subst 13209 5 1 329 13211
+ 235 233
refl 13213
law 13214
subst 13208 1 5 13212 13215
mp 238 13204 13216
intro 13217
mp 175 13190 13218
intro 13219
s 127
+ 13221 1
= 13222 298
imp 13223 89
all 13224
imp 13225 89
+ 13191 254
+ 13227 1
* 112 127
+ 6239 13229
= 13228 13230
imp 13231 89
all 13232
imp 13233 89
imp 13234 121
imp 13226 13235
+ 6352 1
= 13237 6471
imp 13238 89
all 13239
imp 13240 89
imp 13241 108
imp 10386 13242
all 13243
= 246 294
imp 13245 89
all 13246
imp 13247 89
+ 6396 232
+ 13249 1
+ 10402 255
= 13250 13251
imp 13252 89
all 13253
imp 13254 89
imp 13255 108
imp 13248 13256
all 13257
all 13258
spec 271 112 329
spec 13259 17 13260
spec 13244 5 13261
spec 13236 1 13262
mp 250 13263 329
= 253 273
imp 13265 89
all 13266
imp 13267 89
+ 13192 1
= 13269 13193
imp 13270 89
all 13271
imp 13272 89
= 13269 5
imp 13274 89
all 13275
imp 13276 89
imp 13198 13277
imp 13273 13278
* 127 301
+ 13280 13191
+ 13281 1
= 13282 17
imp 13283 89
all 13284
imp 13285 89
= 13282 5
imp 13287 89
all 13288
imp 13289 89
imp 108 13290
imp 13286 13291
all 13292
s 234
spec 125 234 329
spec 13293 13294 13295
spec 13279 237 13296
spec 102 234 329
mp 13268 13297 13298
mp 278 13299 329
mp 260 13264 13300
mp 108 13220 13301
intro 13302
intro 13303
gen 13304
gen 13305
gen 13306
gen 13307
mp 290 13179 13308
intro 13309
imp 238 89
imp 13200 13198
imp 13277 13312
spec 198 234 329
spec 13313 237 13314
mp 260 13315 329
imp 13185 13181
spec 177 5 329
spec 13317 1 13318
mp 174 13319 329
= 127 112
imp 13321 89
+ 251 235
+ 13205 255
= 13323 13324
imp 13325 13180
imp 13322 13326
= 298 127
imp 13328 89
+ 6239 13205
* 1 298
+ 13331 254
= 13330 13332
imp 13333 104
imp 13329 13334
all 13335
= 301 17
imp 13337 89
+ 6391 233
+ 4158 236
= 13339 13340
imp 13341 104
imp 13338 13342
all 13343
all 13344
spec 243 112 329
spec 13345 17 13346
spec 13336 5 13347
spec 13327 1 13348
mp 231 13349 329
mp 238 13350 329
mp 104 13320 13351
intro 13352
mp 13311 13316 13353
intro 13354
imp 121 13234
imp 13226 13356
imp 108 13241
imp 10386 13358
all 13359
imp 108 13255
imp 13248 13361
all 13362
all 13363
spec 265 112 329
spec 13364 17 13365
spec 13360 5 13366
spec 13357 1 13367
mp 250 13368 329
= 25 156
imp 13370 89
all 13371
imp 13372 89
= 113 245
imp 13374 89
all 13375
imp 13376 89
imp 13185 121
imp 13377 13378
= 128 17
imp 13380 89
all 13381
imp 13382 89
= 128 5
imp 13384 89
all 13385
imp 13386 89
imp 108 13387
imp 13383 13388
all 13389
spec 125 5 329
spec 13390 6 13391
spec 13379 1 13392
spec 102 5 329
mp 13373 13393 13394
mp 174 13395 329
mp 108 13369 13396
mp 260 13355 13397
intro 13398
= 17 112
= 13222 5
imp 13401 89
all 13402
imp 13403 89
= 112 1
imp 13405 89
imp 13404 13406
spec 177 17 329
spec 13407 112 13408
mp 250 13409 329
= 1 127
refl 112
law 13412
subst 13411 112 17 329 13413
mp 13400 13410 13414
intro 13415
mp 231 13399 13416
intro 13417
intro 13418
gen 13419
gen 13420
gen 13421
gen 13422
mp 284 13310 13423
intro 13424
+ 112 181
= 13426 127
+ 255 232
+ 208 13428
= 13429 252
+ 209 13428
= 13431 256
+ 13229 251
+ 219 13433
+ 13434 1
+ 221 13433
= 13435 13436
imp 13437 89
all 13438
imp 13439 89
* 127 6
+ 13441 1
= 13442 219
imp 13443 89
all 13444
imp 13445 89
imp 13446 132
* 298 6
+ 13448 1
= 13449 221
imp 13450 89
all 13451
imp 13452 89
= 4261 17
imp 13454 89
all 13455
imp 13456 89
imp 13453 13457
all 13458
spec 228 17 329
spec 13459 5 13460
spec 13447 1 13461
mp 225 13462 329
intro 13463
* 127 156
+ 13465 5
+ 13466 1
* 112 156
+ 13468 5
= 13467 13469
imp 13470 89
all 13471
imp 13472 89
+ 13465 1
= 13474 13468
imp 13475 89
all 13476
imp 13477 89
imp 13473 13478
* 298 245
+ 13480 5
+ 13481 1
= 13482 18
imp 13483 89
all 13484
imp 13485 89
+ 13480 1
= 13487 17
imp 13488 89
all 13489
imp 13490 89
imp 13486 13491
all 13492
spec 154 208 329
spec 13493 209 13494
spec 13479 13428 13495
mp 13440 13496 329
mp 225 13464 13497
intro 13498
* 127 298
+ 13500 13191
+ 13468 13501
= 8 13502
imp 13503 89
all 13504
imp 13505 89
= 1 13434
refl 13429
law 13508
subst 13507 13429 252 329 13509
= 1 13436
refl 13431
law 13512
subst 13511 13431 256 329 13513
subst 13290 256 13431 13514 329
subst 13506 252 13429 13510 13515
mp 13440 13499 13516
intro 13517
+ 70 13229
= 13436 13519
+ 127 6
= 1 13521
refl 13426
law 13523
subst 13522 13426 127 329 13524
subst 10460 127 13426 13525 10468
= 13436 1
+ 232 255
+ 5 13528
+ 64 13529
* 5 13426
+ 13531 255
* 17 13521
+ 13533 13229
= 1 13534
= 13534 1
+ 5 232
+ 64 13537
+ 13538 255
+ 17 251
+ 236 13540
+ 13541 13229
= 13542 1
+ 13537 255
+ 64 13544
+ 13540 13229
+ 236 13546
+ 236 1
= 13547 13548
+ 13540 1
+ 251 1
+ 17 13551
= 13550 13552
+ 112 8
= 147 13554
all 13555
spec 23 5 329
spec 13556 232 13557
spec 13553 255 13558
refl 13545
law 13560
subst 13549 13544 13529 13559 13561
+ 13541 1
+ 236 13550
= 13563 13564
+ 255 5
+ 13566 1
+ 255 8
= 13567 13568
all 13569
spec 23 64 329
spec 13570 13537 13571
spec 13565 255 13572
subst 13543 13545 13530 13562 13573
+ 1 13229
= 13534 13575
= 13533 1
+ 1 112
+ 51 13578
* 5 13579
+ 51 4247
* 17 13581
= 13582 1
+ 64 232
+ 5 13584
+ 17 13548
+ 236 25
= 13586 13587
+ 5 113
= 13554 13589
all 13590
spec 34 5 329
spec 13591 64 13592
spec 13588 232 13593
* 5 13578
+ 4572 13595
* 17 51
* 17 4247
+ 13597 13598
= 13599 1
+ 5 13595
+ 17 13598
= 13602 25
= 13598 1
+ 59 232
+ 69 251
+ 1 251
= 13606 13607
= 70 233
spec 66 5 329
spec 13609 1 13610
refl 13605
law 13612
subst 13608 59 64 13611 13613
* 112 8
+ 135 4084
= 13615 13616
all 13617
spec 74 5 329
spec 13618 1 13619
spec 72 112 13620
subst 13604 13605 13584 13614 13621
refl 13601
law 13623
subst 13603 13595 13584 13622 13624
+ 1 13598
= 13599 13626
spec 53 5 329
refl 13596
law 13629
subst 13627 4572 5 13628 13630
subst 13600 13601 13585 13625 13631
* 17 665
+ 13597 70
= 13633 13634
spec 13618 51 13619
spec 13635 13578 13636
subst 13583 13596 13585 13632 13637
subst 13583 13585 13538 13594 13638
= 13533 70
= 13521 1
+ 112 665
+ 127 4859
= 13643 1
+ 51 113
+ 51 319
= 13646 665
spec 4234 1 4235
refl 13645
law 13649
subst 13647 113 13578 13648 13650
+ 127 665
+ 51 128
= 13652 13653
+ 298 8
+ 5 4261
= 13655 13656
all 13657
spec 34 112 329
spec 13658 51 13659
spec 13654 1 13660
subst 13644 13645 13579 13651 13661
= 13521 128
= 6 1
+ 1 51
spec 15 1 329
spec 14 51 13666
+ 5 51
= 1 13668
= 13668 1
+ 1 0
s 13671
+ 5 0
s 13673
= 13674 181
add0 1
law 13676
refl 13672
law 13678
subst 13675 13671 1 13677 13679
addS 1 0
law 13681
subst 13670 13672 181 13680 13682
refl 13665
law 13684
subst 13669 13665 181 13683 13685
subst 13664 13665 665 13667 13686
subst 13663 181 665 13687 13524
subst 13641 13642 13579 13662 13688
refl 13531
law 13690
subst 13640 13426 13579 13689 13691
subst 13577 13580 13538 13639 13692
refl 13532
law 13694
subst 13576 13531 13538 13693 13695
subst 13536 13539 13530 13574 13696
subst 13535 13532 13530 13697 13695
+ 64 5
+ 13699 13528
+ 236 17
+ 13701 1
= 13702 13587
spec 13570 5 13571
spec 13703 13528 13704
+ 13699 13428
+ 13701 13433
= 13707 13702
+ 13229 1
= 13709 13575
spec 15 255 329
spec 13710 232 13711
refl 13706
law 13713
subst 13708 13428 13528 13712 13714
+ 1 13433
= 13436 13716
= 221 1
* 5 665
* 17 4859
= 13720 1
+ 5 64
= 25 42
spec 15 5 329
spec 13723 64 13724
+ 4572 59
+ 13597 69
= 13727 1
+ 5 59
+ 17 69
= 13730 25
refl 13729
law 13732
subst 13731 59 64 13611 13733
+ 1 69
= 13727 13735
refl 13726
law 13737
subst 13736 4572 5 13628 13738
subst 13728 13729 13722 13734 13739
spec 13635 1 13636
subst 13721 13726 13722 13740 13741
subst 13721 13722 13699 13725 13742
= 221 70
refl 209
law 13745
subst 13744 181 665 13687 13746
subst 13718 13719 13699 13743 13747
subst 13717 209 13699 13748 13513
subst 13527 13706 13700 13715 13749
subst 13527 13700 13530 13705 13750
subst 13527 13530 13532 13698 13751
subst 13520 13426 127 13526 13752
mp 13432 13518 13753
intro 13754
+ 4084 251
= 13434 13756
= 13434 1
+ 17 255
+ 232 13759
+ 233 13760
* 17 13426
+ 13762 232
* 112 13521
+ 13764 251
= 1 13765
= 13765 1
+ 233 13759
+ 13768 232
+ 112 13229
+ 232 13770
+ 13771 251
= 13772 1
+ 13759 232
+ 233 13774
+ 13770 251
+ 232 13776
+ 232 1
= 13777 13778
= 13776 1
+ 17 13528
+ 112 13551
+ 251 113
= 13782 13783
+ 127 8
+ 5 128
= 13785 13786
all 13787
spec 34 17 329
spec 13788 232 13789
spec 13784 255 13790
+ 17 13428
+ 112 13433
= 13793 113
refl 13792
law 13795
subst 13794 13428 13528 13712 13796
+ 13770 1
+ 112 13709
= 13798 13799
+ 319 1
= 13801 13785
all 13802
spec 23 17 329
spec 13803 255 13804
spec 13800 232 13805
subst 13780 13792 13781 13797 13806
subst 13780 13781 13760 13791 13807
refl 13775
law 13809
subst 13779 13774 13760 13808 13810
+ 13771 1
+ 232 13798
= 13812 13813
+ 251 5
+ 13815 1
+ 251 8
= 13816 13817
all 13818
spec 23 233 329
spec 13819 13759 13820
spec 13814 232 13821
subst 13773 13775 13761 13811 13822
= 13765 13607
= 13764 1
* 17 13579
* 112 13581
= 13827 1
+ 233 255
+ 17 13829
+ 112 13778
+ 232 113
= 13831 13832
spec 13788 233 13789
spec 13833 255 13834
* 17 13578
+ 13597 13836
* 112 51
* 112 4247
+ 13838 13839
= 13840 1
+ 17 13836
+ 112 13839
= 13843 113
= 13839 1
+ 70 255
+ 135 13229
= 13847 13575
= 4084 235
spec 66 17 329
spec 13849 1 13850
refl 13846
law 13852
subst 13848 70 233 13851 13853
* 127 8
+ 4092 4038
= 13855 13856
all 13857
spec 74 17 329
spec 13858 1 13859
spec 13617 112 13860
subst 13845 13846 13829 13854 13861
refl 13842
law 13863
subst 13844 13836 13829 13862 13864
+ 1 13839
= 13840 13866
spec 53 17 329
refl 13837
law 13869
subst 13867 13597 17 13868 13870
subst 13841 13842 13830 13865 13871
* 112 665
+ 13838 4084
= 13873 13874
spec 13858 51 13859
spec 13875 13578 13876
subst 13828 13837 13830 13872 13877
subst 13828 13830 13768 13835 13878
= 13764 4084
refl 13762
law 13881
subst 13880 13426 13579 13689 13882
subst 13825 13826 13768 13879 13883
refl 13763
law 13885
subst 13824 13762 13768 13884 13886
subst 13767 13769 13761 13823 13887
subst 13766 13763 13761 13888 13886
+ 233 17
+ 13890 13528
+ 232 112
+ 251 13229
+ 13892 13893
= 13894 1
+ 233 13781
+ 112 13893
+ 232 13897
= 13898 13778
refl 13896
law 13900
subst 13899 13781 13760 13791 13901
+ 13892 1
= 13903 13832
spec 13819 17 13820
spec 13904 13528 13905
subst 13895 13896 13761 13902 13906
+ 13890 13428
+ 13892 13433
= 13909 13903
refl 13908
law 13911
subst 13910 13428 13528 13712 13912
= 13434 13716
= 219 1
* 112 4859
= 13916 1
+ 17 233
= 113 13578
spec 15 17 329
spec 13919 233 13920
+ 13838 135
= 13922 1
+ 17 70
+ 112 135
= 13925 113
refl 13924
law 13927
subst 13926 70 233 13851 13928
+ 1 135
= 13922 13930
refl 13634
law 13932
subst 13931 13597 17 13868 13933
subst 13923 13924 13918 13929 13934
spec 13875 1 13876
subst 13917 13634 13918 13935 13936
subst 13917 13918 13890 13921 13937
= 219 4084
refl 208
law 13940
subst 13939 181 665 13687 13941
subst 13915 13633 13890 13938 13942
subst 13914 208 13890 13943 13509
subst 13758 13908 13891 13913 13944
subst 13758 13891 13761 13907 13945
subst 13758 13761 13763 13889 13946
subst 13757 13426 127 13526 13947
mp 13430 13755 13948
intro 13949
+ 13221 5
= 1 13951
= 13951 1
+ 51 112
+ 13954 1
+ 51 127
+ 13956 5
= 13957 1
+ 13956 1
= 13959 13653
spec 5113 112 5114
spec 13960 1 13961
subst 13958 13645 13579 13651 13962
= 13951 13
= 13221 1
+ 112 51
spec 4234 51 4235
+ 127 51
= 1 13968
= 13968 1
+ 112 0
s 13971
+ 127 0
s 13973
= 13974 181
add0 112
law 13976
refl 13972
law 13978
subst 13975 13971 112 13977 13979
addS 112 0
law 13981
subst 13970 13972 245 13980 13982
refl 13966
law 13984
subst 13969 13966 245 13983 13985
subst 13965 13966 13954 13967 13986
refl 246
law 13988
subst 13964 245 13954 13987 13989
subst 13953 13955 13579 13963 13990
subst 13952 246 13579 13991 13989
subst 13641 13579 246 13992 13689
subst 13641 246 127 329 13993
mp 13427 13950 13994
mp 117 329 13995
intro 13996
gen 13997
mp 249 329 13998
intro 13999
dne 14000
intro 14001
intro 14002
gen 14003
gen 14004
gen 14005
gen 14006
mp 272 13425 14007
intro 14008
+ 6392 13229
= 13269 14010
imp 14011 89
all 14012
imp 14013 89
+ 6397 13500
= 13282 14015
imp 14016 89
all 14017
imp 14018 89
* 1 6
+ 13192 14020
= 14021 14010
spec 14017 14020 329
+ 4038 13191
* 5 156
+ 14024 14025
+ 4084 13500
= 14026 14027
+ 298 156
= 1 14029
refl 13521
law 14031
subst 14030 13521 298 329 14032
subst 10477 298 13521 14033 10484
* 127 14029
+ 14035 13331
+ 14036 14025
* 1 14029
+ 14038 13500
= 14037 14039
= 1 112
= 1 319
refl 113
law 14043
subst 14042 113 17 329 14044
refl 17
law 14046
subst 14041 17 113 14045 14047
* 319 298
+ 14035 14049
+ 14050 14025
= 14051 1
+ 13229 13229
+ 112 14053
+ 232 14054
+ 13205 14055
+ 64 14056
+ 1 14057
* 113 13521
+ 14059 13229
* 319 14029
+ 14061 13500
= 1 14062
= 14062 1
+ 13205 13771
+ 64 14065
+ 1 14066
+ 14067 13229
+ 127 13500
+ 251 14069
+ 6239 14070
+ 236 14071
+ 5 14072
+ 14073 13500
= 14074 1
+ 14066 13229
+ 1 14076
+ 14072 13500
+ 5 14078
= 14079 8
= 14078 1
+ 14065 13229
+ 64 14082
+ 14071 13500
+ 236 14084
= 14085 13548
= 14084 1
+ 13771 13229
+ 13205 14088
+ 14070 13500
+ 6239 14090
+ 6239 1
= 14091 14092
= 14090 1
+ 13770 13229
+ 232 14095
+ 14069 13500
+ 251 14097
= 14098 13551
+ 14069 1
+ 13500 1
+ 127 14101
= 14100 14102
+ 298 5
+ 14104 1
= 14105 13655
all 14106
spec 23 112 329
spec 14107 13229 14108
spec 14103 13229 14109
refl 14096
law 14111
subst 14099 14095 14054 14110 14112
+ 14070 1
+ 251 14100
= 14114 14115
+ 13191 5
+ 14117 1
+ 13191 8
= 14118 14119
all 14120
spec 23 232 329
spec 14121 13770 14122
spec 14116 13229 14123
subst 14094 14096 14055 14113 14124
refl 14089
law 14126
subst 14093 14088 14055 14125 14127
+ 14071 1
+ 6239 14114
= 14129 14130
+ 6240 5
+ 14132 1
+ 6240 8
= 14133 14134
all 14135
spec 23 13205 329
spec 14136 13771 14137
spec 14131 13229 14138
subst 14087 14089 14056 14128 14139
refl 14083
law 14141
subst 14086 14082 14056 14140 14142
+ 14072 1
+ 236 14129
= 14144 14145
spec 13570 14065 13571
spec 14146 13229 14147
subst 14081 14083 14057 14143 14148
refl 14077
law 14150
subst 14080 14076 14057 14149 14151
+ 14073 1
+ 5 14144
= 14153 14154
spec 22 14066 8025
spec 14155 13229 14156
subst 14075 14077 14058 14152 14157
+ 1 13500
= 14062 14159
= 14061 1
* 13578 13581
+ 51 4249
* 4247 14163
= 14164 1
+ 64 13205
+ 1 14166
+ 14167 13771
+ 236 6239
+ 5 14169
+ 14170 14070
= 14171 1
+ 14166 13771
+ 1 14173
+ 14169 14070
+ 5 14175
= 14176 8
+ 14169 1
+ 236 14092
= 14178 14179
spec 13570 13205 13571
spec 14180 13771 14181
refl 14174
law 14183
subst 14177 14173 14066 14182 14184
+ 14170 1
+ 5 14178
= 14186 14187
spec 22 14166 8025
spec 14188 13771 14189
subst 14172 14174 14067 14185 14190
* 1 13581
+ 14192 13827
* 5 14163
* 127 14163
+ 14194 14195
= 14196 1
+ 14167 13827
+ 14170 14195
= 14199 14186
= 14195 1
+ 232 13229
+ 112 14202
+ 127 13551
+ 251 128
= 14204 14205
spec 13658 232 13659
spec 14206 13229 14207
* 127 51
* 127 4249
+ 14209 14210
= 14211 1
+ 127 14210
= 14213 128
= 14210 1
+ 133 13500
= 14216 14159
= 4038 13205
spec 66 112 329
spec 14218 5 14219
refl 13847
law 14221
subst 14217 135 232 14220 14222
* 127 25
+ 133 4038
= 14224 14225
* 298 8
+ 391 4008
= 14227 14228
all 14229
spec 74 112 329
spec 14230 5 14231
spec 14226 127 14232
subst 14215 13847 14202 14223 14233
refl 13843
law 14235
subst 14214 13839 14202 14234 14236
+ 1 14210
= 14211 14238
spec 53 112 329
refl 13840
law 14241
subst 14239 13838 112 14240 14242
subst 14212 13843 14203 14237 14243
* 127 665
+ 14209 4038
= 14245 14246
spec 14230 51 14231
spec 14247 4247 14248
subst 14201 13840 14203 14244 14249
subst 14201 14203 13771 14208 14250
refl 14198
law 14252
subst 14200 13827 13771 14251 14253
+ 1 14195
= 14196 14255
= 14194 1
* 1 4247
+ 52 14258
* 5 4249
+ 4572 14260
= 14261 1
+ 1 14258
+ 5 14260
= 14264 8
* 5 25
+ 236 59
= 14266 14267
spec 74 1 329
spec 73 5 14269
spec 14268 127 14270
refl 14263
law 14272
subst 14265 14258 14166 14271 14273
+ 1 14260
= 14261 14275
refl 14259
law 14277
subst 14276 52 1 4834 14278
subst 14262 14263 14167 14274 14279
= 13719 13726
spec 73 51 14269
spec 14281 4247 14282
subst 14257 14259 14167 14280 14283
refl 14193
law 14285
subst 14256 14192 14167 14284 14286
subst 14197 14198 14168 14254 14287
* 4247 1
+ 59 4038
= 14289 14290
spec 79 112 4842
spec 14291 13581 14292
subst 14165 14193 14168 14288 14293
subst 14165 14168 14067 14191 14294
* 13578 13521
* 4247 14029
= 14297 14289
= 14029 1
+ 51 17
+ 298 14300
= 14301 1
+ 51 464
= 14303 665
refl 13646
law 14305
subst 14304 319 4247 4265 14306
+ 298 665
+ 51 4261
= 14308 14309
+ 301 8
+ 301 1
+ 5 14312
= 14311 14313
all 14314
spec 34 127 329
spec 14315 51 14316
spec 14310 5 14317
subst 14302 13646 13581 14307 14318
= 14029 4261
= 156 1
spec 13723 51 13724
+ 17 51
= 1 14323
= 14323 1
+ 17 0
s 14326
= 14327 181
add0 5
law 14329
refl 13674
law 14331
subst 14328 13673 5 14330 14332
addS 5 0
law 14334
subst 14325 13674 6 14333 14335
refl 13668
law 14337
subst 14324 13668 6 14336 14338
subst 14321 13668 4859 14322 14339
subst 14320 6 4859 14340 14032
subst 14299 13643 13581 14319 14341
refl 14296
law 14343
subst 14298 13521 13581 14342 14344
= 14061 14038
refl 14059
law 14347
subst 14346 113 13578 13648 14348
subst 14161 14296 14162 14345 14349
subst 14161 14162 14067 14295 14350
refl 14060
law 14352
subst 14160 14059 14067 14351 14353
subst 14064 14068 14058 14158 14354
subst 14063 14060 14058 14355 14353
+ 1 64
+ 14056 14357
+ 13500 13500
+ 127 14359
+ 251 14360
+ 6239 14361
+ 5 236
+ 14362 14363
= 14364 1
+ 64 14055
+ 1 14366
+ 13205 14367
+ 236 14361
+ 5 14369
+ 6239 14370
= 14371 1
+ 13205 14366
+ 1 14373
+ 6239 14369
+ 5 14375
= 14376 8
+ 6239 13548
= 14378 14179
+ 5 6328
= 14134 14380
all 14381
spec 34 13205 329
spec 14382 64 14383
spec 14379 14055 14384
refl 14374
law 14386
subst 14377 14373 14057 14385 14387
+ 6239 8
+ 5 14092
= 14389 14390
spec 14382 1 14383
spec 14391 14366 14392
subst 14372 14374 14058 14388 14393
+ 14055 14357
+ 13205 14395
+ 14361 14363
+ 6239 14397
= 14398 14092
= 14397 1
+ 64 14054
+ 1 14401
+ 232 14402
+ 236 14360
+ 5 14404
+ 251 14405
= 14406 1
+ 232 14401
+ 1 14408
+ 251 14404
+ 5 14410
= 14411 8
+ 251 13548
+ 236 13551
= 14413 14414
+ 13191 1
+ 5 14416
= 14119 14417
all 14418
spec 34 232 329
spec 14419 64 14420
spec 14415 14054 14421
refl 14409
law 14423
subst 14412 14408 14366 14422 14424
+ 5 13551
= 13817 14426
spec 14419 1 14420
spec 14427 14401 14428
subst 14407 14409 14367 14425 14429
+ 14054 14357
+ 232 14431
+ 14360 14363
+ 251 14433
= 14434 13551
= 14433 1
+ 64 14053
+ 1 14437
+ 112 14438
+ 236 14359
+ 5 14440
+ 127 14441
= 14442 1
+ 112 14437
+ 1 14444
+ 127 14440
+ 5 14446
= 14447 8
+ 127 13548
+ 236 128
= 14449 14450
spec 13658 64 13659
spec 14451 14053 14452
refl 14445
law 14454
subst 14448 14444 14401 14453 14455
spec 13658 1 13659
spec 13787 14437 14457
subst 14443 14445 14402 14456 14458
+ 14053 14357
+ 112 14460
+ 14359 14363
+ 127 14462
= 14463 128
= 14462 1
+ 64 13229
+ 1 14466
+ 13229 14467
+ 236 13500
+ 5 14469
+ 13500 14470
= 14471 1
+ 13229 14466
+ 1 14473
+ 13500 14469
+ 5 14475
= 14476 8
+ 13500 13548
+ 236 14101
= 14478 14479
* 298 301
+ 14481 8
+ 14481 1
+ 5 14483
= 14482 14484
all 14485
spec 34 13229 329
spec 14486 64 14487
spec 14480 13229 14488
refl 14474
law 14490
subst 14477 14473 14437 14489 14491
+ 13500 8
+ 5 14101
= 14493 14494
spec 14486 1 14487
spec 14495 14466 14496
subst 14472 14474 14438 14492 14497
+ 13229 14357
+ 13229 14499
+ 13500 14363
+ 13500 14501
= 14502 14101
= 14501 1
+ 13229 64
+ 1 14505
+ 13500 236
+ 5 14507
= 14508 8
= 14101 14159
spec 15 13229 329
spec 14510 64 14511
refl 14506
law 14513
subst 14509 14505 14466 14512 14514
spec 14495 64 14496
subst 14504 14506 14467 14515 14516
refl 14500
law 14518
subst 14503 14499 14467 14517 14519
+ 14359 1
+ 13500 14101
= 14521 14522
+ 14481 5
+ 14524 1
= 14525 14482
all 14526
spec 23 13229 329
spec 14527 13229 14528
spec 14523 14357 14529
subst 14465 14500 14468 14520 14530
subst 14465 14468 14438 14498 14531
refl 14461
law 14533
subst 14464 14460 14438 14532 14534
+ 14360 1
+ 127 14521
= 14536 14537
spec 14107 14053 14108
spec 14538 14357 14539
subst 14436 14461 14439 14535 14540
subst 14436 14439 14402 14459 14541
refl 14432
law 14543
subst 14435 14431 14402 14542 14544
+ 14361 1
+ 251 14536
= 14546 14547
spec 14121 14054 14122
spec 14548 14357 14549
subst 14400 14432 14403 14545 14550
subst 14400 14403 14367 14430 14551
refl 14396
law 14553
subst 14399 14395 14367 14552 14554
+ 14362 1
+ 6239 14546
= 14556 14557
spec 14136 14055 14137
spec 14558 14357 14559
subst 14365 14396 14368 14555 14560
subst 14365 14368 14058 14394 14561
+ 14056 14020
+ 14362 14025
= 14564 14556
= 14025 1
* 1 4859
* 5 14300
= 14568 1
+ 52 64
+ 4572 236
+ 1 236
= 14571 14572
refl 14570
law 14574
subst 14573 52 1 4834 14575
spec 14281 5 14282
subst 14569 14570 14357 14576 14577
= 14025 59
refl 14020
law 14580
subst 14579 6 4859 14340 14581
subst 14566 14567 14357 14578 14582
refl 14563
law 14584
subst 14565 14020 14357 14583 14585
+ 1 14025
= 14051 14587
* 113 127
+ 13764 14589
= 14050 1
+ 13205 13229
+ 13771 14592
+ 6239 13500
+ 14070 14594
= 14595 1
+ 13205 14054
+ 232 14597
+ 251 14092
+ 6239 13551
= 14599 14600
spec 14419 13205 14420
spec 14601 14054 14602
+ 13770 14592
+ 232 14604
+ 14069 14594
+ 251 14606
= 14607 13551
= 14606 1
+ 13205 14053
+ 112 14610
+ 127 14092
+ 6239 128
= 14612 14613
spec 13658 13205 13659
spec 14614 14053 14615
+ 13229 14592
+ 112 14617
+ 13500 14594
+ 127 14619
= 14620 128
+ 13500 14092
+ 6239 14101
= 14622 14623
spec 14486 13205 14487
spec 14624 13229 14625
refl 14618
law 14627
subst 14621 14617 14610 14626 14628
spec 14103 14592 14109
subst 14609 14618 14611 14629 14630
subst 14609 14611 14597 14616 14631
refl 14605
law 14633
subst 14608 14604 14597 14632 14634
spec 14116 14592 14123
subst 14596 14605 14598 14635 14636
subst 14596 14598 14056 14603 14637
+ 13771 14589
+ 14070 14049
= 14640 14114
= 14049 1
* 13578 127
spec 14291 127 14292
= 14049 13331
refl 14589
law 14646
subst 14645 113 13578 13648 14647
subst 14642 14643 14592 14644 14648
refl 14639
law 14650
subst 14641 14589 14592 14649 14651
+ 1 14049
= 14050 14653
= 14035 1
= 14035 4038
refl 13764
law 14657
subst 14656 13521 13581 14342 14658
subst 14655 13827 13771 14251 14659
refl 14590
law 14661
subst 14654 13764 13771 14660 14662
subst 14591 14639 14593 14652 14663
subst 14591 14593 14056 14638 14664
+ 14590 14020
refl 14666
law 14667
subst 14588 14590 14056 14665 14668
subst 14052 14563 14358 14586 14669
subst 14052 14358 14058 14562 14670
subst 14052 14058 14060 14356 14671
subst 14040 113 17 14048 14672
subst 14028 13521 298 14034 14673
mp 14022 14023 14674
intro 14675
mp 14019 329 14676
intro 14677
gen 14678
mp 116 329 14679
intro 14680
dne 14681
intro 14682
mp 13427 14683 13994
mp 14014 329 14684
intro 14685
gen 14686
mp 249 329 14687
intro 14688
dne 14689
intro 14690
intro 14691
gen 14692
gen 14693
gen 14694
gen 14695
mp 266 14009 14696
intro 14697
imp 132 89
= 113 127
imp 14700 89
all 14701
imp 14702 89
imp 13400 89
+ 233 232
+ 236 235
= 14705 14706
spec 186 1 329
mp 180 14708 329
+ 127 181
= 14710 298
* 112 181
+ 14712 13893
+ 208 13893
= 14713 14714
= 14712 208
* 127 181
= 14717 14712
imp 14718 13321
* 298 181
= 14720 209
= 298 5
imp 14721 14722
all 14723
spec 217 112 329
spec 14724 17 14725
spec 14719 1 14726
= 13442 220
= 13441 219
imp 14728 14729
* 298 156
+ 14731 1
= 14732 8
= 14731 5
imp 14733 14734
all 14735
spec 40 14712 329
spec 14736 208 14737
spec 14730 13893 14738
mp 14715 14739 329
mp 14716 14727 14740
intro 14741
+ 13191 13500
+ 13441 14743
= 14744 1
* 112 14710
+ 251 14746
+ 298 6
* 127 14748
+ 13191 14749
= 14750 1
* 17 14710
+ 13229 14752
* 112 14748
+ 13500 14754
= 14755 1
+ 17 13893
+ 233 14757
+ 219 14743
= 1 14759
= 14759 1
+ 13890 13893
spec 13904 13893 13905
+ 1 14743
= 14759 14764
refl 14714
law 14766
subst 14765 208 13890 13943 14767
subst 14761 14762 14758 14763 14768
subst 14760 14714 14758 14769 14767
+ 233 13540
+ 13229 14771
+ 112 13191
+ 232 14773
+ 13500 14774
= 14775 1
+ 13229 13540
+ 233 14777
+ 13500 14773
+ 232 14779
= 14780 13778
= 14779 1
+ 17 13433
+ 112 13501
= 14784 113
spec 14510 251 14511
refl 14783
law 14787
subst 14785 13433 13893 14786 14788
+ 13500 113
+ 112 14101
= 14790 14791
spec 14486 17 14487
spec 14792 251 14793
subst 14782 14783 14757 14789 14794
refl 14778
law 14796
subst 14781 14777 14757 14795 14797
+ 13500 13778
+ 232 14101
= 14799 14800
spec 14486 233 14487
spec 14801 13540 14802
subst 14776 14778 14758 14798 14803
= 14755 14101
= 14754 1
+ 51 4233
* 17 14807
+ 5 298
+ 51 14809
* 112 14810
= 14811 1
+ 233 251
+ 17 14813
spec 13833 251 13834
* 17 4233
+ 13597 14816
* 112 14809
+ 13838 14818
= 14819 1
+ 17 14816
+ 112 14818
= 14822 113
= 14818 1
+ 70 251
+ 135 13191
+ 1 13191
= 14826 14827
refl 14825
law 14829
subst 14828 70 233 13851 14830
spec 13617 127 13860
subst 14824 14825 14813 14831 14832
refl 14821
law 14834
subst 14823 14816 14813 14833 14835
+ 1 14818
= 14819 14837
refl 14817
law 14839
subst 14838 13597 17 13868 14840
subst 14820 14821 14814 14836 14841
spec 13875 4233 13876
subst 14812 14817 14814 14842 14843
subst 14812 14814 14771 14815 14844
= 14754 4084
= 14748 1
+ 298 4859
= 14848 1
+ 51 14104
= 14850 665
spec 4263 1 4264
refl 13653
law 14853
subst 14851 128 4233 14852 14854
spec 14310 1 14317
subst 14849 13653 14807 14855 14856
= 14748 4261
refl 14710
law 14859
subst 14858 181 665 13687 14860
subst 14847 13652 14807 14857 14861
refl 14752
law 14863
subst 14846 14710 14807 14862 14864
subst 14806 14808 14771 14845 14865
refl 14753
law 14867
subst 14805 14752 14771 14866 14868
subst 14756 14772 14758 14804 14869
subst 14756 14758 14714 14770 14870
+ 13191 4038
+ 13500 4084
= 14872 14873
= 1 14748
subst 14875 14710 298 329 14860
subst 14874 298 14710 14876 329
subst 14751 14753 14714 14871 14877
+ 251 13770
+ 235 14879
= 1 14750
+ 235 13770
+ 251 14882
+ 254 1
+ 13191 14884
+ 254 14416
= 14885 14886
+ 13280 8
+ 13280 1
+ 5 14889
= 14888 14890
all 14891
spec 34 251 329
spec 14892 235 14893
spec 14887 13770 14894
= 14750 14416
= 14749 1
* 112 14807
* 127 14810
= 14899 1
+ 235 13229
+ 112 14901
+ 127 14884
+ 254 128
= 14903 14904
spec 13658 235 13659
spec 14905 13229 14906
* 112 4233
+ 13838 14908
* 127 14809
+ 14209 14910
= 14911 1
+ 112 14908
+ 127 14910
= 14914 128
= 14910 1
+ 4084 13229
+ 4092 13500
= 14918 14159
spec 14218 1 14219
refl 14917
law 14921
subst 14919 4084 235 14920 14922
spec 14230 1 14231
spec 13857 127 14924
subst 14916 14917 14901 14923 14925
refl 14913
law 14927
subst 14915 14908 14901 14926 14928
+ 1 14910
= 14911 14930
refl 14909
law 14932
subst 14931 13838 112 14240 14933
subst 14912 14913 14902 14929 14934
spec 14247 4233 14248
subst 14900 14909 14902 14935 14936
subst 14900 14902 14882 14907 14937
= 14749 4038
refl 14746
law 14940
subst 14939 14710 14807 14862 14941
subst 14897 14898 14882 14938 14942
refl 14747
law 14944
subst 14896 14746 14882 14943 14945
subst 14751 14883 14880 14895 14946
subst 14881 14747 14880 14947 14945
+ 235 112
+ 14949 13893
+ 254 127
+ 14951 14743
= 14952 1
+ 235 13897
+ 127 14743
+ 254 14955
= 14956 14884
+ 127 14416
+ 13191 128
= 14958 14959
spec 13658 251 13659
spec 14960 13229 14961
refl 14954
law 14963
subst 14957 13897 14879 14962 14964
+ 14951 1
= 14966 14904
+ 6392 5
+ 14968 1
+ 6392 8
= 14969 14970
all 14971
spec 23 235 329
spec 14972 112 14973
spec 14967 13893 14974
subst 14953 14954 14880 14965 14975
= 14744 14764
= 13441 1
* 127 4859
= 14979 1
+ 112 235
spec 4234 235 4235
+ 14209 4092
= 14983 1
+ 112 4084
+ 127 4092
= 14986 128
refl 14985
law 14988
subst 14987 4084 235 14920 14989
+ 1 4092
= 14983 14991
refl 13874
law 14993
subst 14992 13838 112 14240 14994
subst 14984 14985 14981 14990 14995
spec 14247 1 14248
subst 14980 13874 14981 14996 14997
subst 14980 14981 14949 14982 14998
= 13441 4038
refl 14712
law 15001
subst 15000 181 665 13687 15002
subst 14978 13873 14949 14999 15003
refl 14713
law 15005
subst 14977 14712 14949 15004 15006
subst 14745 14950 14880 14976 15007
subst 14745 14880 14747 14948 15008
subst 14745 14747 14714 14878 15009
mp 14715 14742 15010
intro 15011
= 4261 301
= 1 6
subst 13209 5 181 329 13211
refl 181
law 15016
subst 15014 181 5 15015 15017
subst 15013 5 181 15018 329
mp 14711 15012 15019
mp 230 329 15020
intro 15021
gen 15022
mp 184 14709 15023
intro 15024
dne 15025
intro 15026
= 112 127
= 127 1
= 127 128
= 1 5
refl 1
law 15032
subst 15031 1 0 329 15033
= 1 13973
refl 13971
law 15036
subst 15035 13971 112 13977 15037
subst 15030 0 1 15034 15038
subst 15029 113 127 329 15039
mp 15028 329 15040
intro 15041
mp 180 15027 15042
mp 37 329 15043
intro 15044
gen 15045
mp 14702 329 15046
intro 15047
dne 15048
intro 15049
+ 232 251
= 15051 1
+ 255 254
= 1 15053
+ 255 1
+ 1 255
= 15055 15056
spec 15 236 329
spec 15057 235 15058
refl 14706
law 15060
subst 15054 14706 237 15059 15061
subst 13199 237 14706 15062 329
= 1 252
= 13551 13607
spec 15 232 329
spec 15065 233 15066
refl 234
law 15068
subst 15064 234 14705 15067 15069
subst 15052 234 14706 15063 15070
mp 14707 15050 15071
intro 15072
subst 14041 17 112 329 14047
mp 230 329 15074
intro 15075
mp 14704 15073 15076
intro 15077
= 4261 5
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
= 8 298
imp 15084 89
all 15085
imp 15086 89
imp 15083 15087
spec 194 112 329
spec 15088 17 15089
mp 14699 15090 329
mp 14703 15078 15091
mp 104 329 15092
intro 15093
+ 298 181
= 15095 127
+ 13191 6392
+ 208 15097
+ 14712 15097
= 15098 15099
= 208 14712
= 14712 14717
imp 15102 15028
= 14717 209
= 127 5
imp 15104 15105
all 15106
spec 217 17 329
spec 15107 112 15108
spec 15103 1 15109
= 220 13442
= 219 13441
imp 15111 15112
= 13474 8
= 13465 5
imp 15114 15115
all 15116
spec 40 208 329
spec 15117 14712 15118
spec 15113 15097 15119
mp 15100 15120 329
mp 15101 15110 15121
subst 14041 17 112 15122 14047
intro 15123
+ 13280 6397
+ 219 15125
= 15126 1
* 17 15095
+ 13191 15128
+ 301 6
* 112 15130
+ 13280 15131
= 15132 1
* 112 15095
+ 6392 15134
* 127 15130
+ 6397 15136
= 15137 1
+ 6392 14773
+ 235 15139
+ 13441 15125
= 1 15141
= 15141 1
+ 6392 13191
+ 14949 15144
+ 6397 13280
+ 14951 15146
= 15147 1
+ 112 15144
+ 235 15149
+ 127 15146
+ 254 15151
= 15152 14884
+ 127 6504
+ 6397 128
= 15154 15155
spec 13658 6392 13659
spec 15156 13191 15157
refl 15150
law 15159
subst 15153 15149 15139 15158 15160
spec 14967 15144 14974
subst 15148 15150 15140 15161 15162
+ 14949 15097
+ 14951 15125
= 15165 14966
+ 1 13280
= 14889 15167
spec 15 13191 329
spec 15168 6392 15169
refl 15164
law 15171
subst 15166 15097 15144 15170 15172
+ 1 15125
= 15141 15174
refl 15099
law 15176
subst 15175 14712 14949 15004 15177
subst 15143 15164 15145 15173 15178
subst 15143 15145 15140 15163 15179
subst 15142 15099 15140 15180 15177
+ 235 14773
+ 6392 15182
+ 6397 14884
+ 254 6504
= 15184 15185
+ 6430 8
+ 6430 1
+ 5 15188
= 15187 15189
all 15190
spec 34 6392 329
spec 15191 235 15192
spec 15186 14773 15193
= 15137 6504
= 15136 1
+ 51 4262
* 112 15197
+ 5 301
+ 51 15199
* 127 15200
= 15201 1
+ 235 13191
+ 112 15203
spec 14905 13191 14906
* 112 4262
+ 13838 15206
* 127 15199
+ 14209 15208
= 15209 1
+ 112 15206
+ 127 15208
= 15212 128
= 15208 1
+ 4084 13191
+ 4092 13280
= 15216 15167
refl 15215
law 15218
subst 15217 4084 235 14920 15219
spec 13857 298 14924
subst 15214 15215 15203 15220 15221
refl 15211
law 15223
subst 15213 15206 15203 15222 15224
+ 1 15208
= 15209 15226
refl 15207
law 15228
subst 15227 13838 112 14240 15229
subst 15210 15211 15204 15225 15230
spec 14247 4262 14248
subst 15202 15207 15204 15231 15232
subst 15202 15204 15182 15205 15233
= 15136 4038
= 15130 1
+ 301 4859
= 15237 1
+ 301 5
+ 51 15239
= 15240 665
+ 1 301
= 14312 15242
spec 15 298 329
spec 15243 1 15244
refl 14309
law 15246
subst 15241 4261 4262 15245 15247
+ 301 665
+ 51 14312
= 15249 15250
+ 294 8
+ 294 1
+ 5 15253
= 15252 15254
all 15255
spec 34 298 329
spec 15256 51 15257
spec 15251 1 15258
subst 15238 14309 15197 15248 15259
= 15130 14312
refl 15095
law 15262
subst 15261 181 665 13687 15263
subst 15236 14308 15197 15260 15264
refl 15134
law 15266
subst 15235 15095 15197 15265 15267
subst 15196 15198 15182 15234 15268
refl 15135
law 15270
subst 15195 15134 15182 15269 15271
subst 15138 15183 15140 15194 15272
subst 15138 15140 15099 15181 15273
+ 13280 4084
+ 6397 4038
= 15275 15276
= 1 15130
subst 15278 15095 127 329 15263
subst 15277 127 15095 15279 329
subst 15133 15135 15099 15274 15280
+ 17 15144
+ 233 15282
= 1 15132
+ 17 6392
+ 233 15285
+ 13191 15286
+ 112 6397
+ 232 15288
+ 13280 15289
= 15290 1
+ 13191 15285
+ 233 15292
+ 13280 15288
+ 232 15294
= 15295 13778
= 15294 1
+ 17 15097
+ 112 15125
= 15299 113
refl 15298
law 15301
subst 15300 15097 15144 15170 15302
+ 13280 113
+ 112 14889
= 15304 15305
* 298 294
+ 15307 8
+ 15307 1
+ 5 15309
= 15308 15310
all 15311
spec 34 13191 329
spec 15312 17 15313
spec 15306 6392 15314
subst 15297 15298 15282 15303 15315
refl 15293
law 15317
subst 15296 15292 15282 15316 15318
+ 13280 13778
+ 232 14889
= 15320 15321
spec 15312 233 15313
spec 15322 15285 15323
subst 15291 15293 15283 15319 15324
= 15132 14889
= 15131 1
* 17 15197
* 112 15200
= 15329 1
+ 233 6392
+ 17 15331
spec 13833 6392 13834
* 17 4262
+ 13597 15334
* 112 15199
+ 13838 15336
= 15337 1
+ 17 15334
+ 112 15336
= 15340 113
= 15336 1
+ 70 6392
+ 135 6397
= 15344 6505
refl 15343
law 15346
subst 15345 70 233 13851 15347
spec 13617 298 13860
subst 15342 15343 15331 15348 15349
refl 15339
law 15351
subst 15341 15334 15331 15350 15352
+ 1 15336
= 15337 15354
refl 15335
law 15356
subst 15355 13597 17 13868 15357
subst 15338 15339 15332 15353 15358
spec 13875 4262 13876
subst 15330 15335 15332 15359 15360
subst 15330 15332 15286 15333 15361
= 15131 4084
refl 15128
law 15364
subst 15363 15095 15197 15265 15365
subst 15327 15328 15286 15362 15366
refl 15129
law 15368
subst 15326 15128 15286 15367 15369
subst 15133 15287 15283 15325 15370
subst 15284 15129 15283 15371 15369
+ 13890 15144
spec 13904 15144 13905
+ 13890 15097
+ 13892 15125
= 15376 13903
refl 15375
law 15378
subst 15377 15097 15144 15170 15379
= 15126 15174
refl 15098
law 15382
subst 15381 208 13890 13943 15383
subst 15127 15375 15373 15380 15384
subst 15127 15373 15283 15374 15385
subst 15127 15283 15129 15372 15386
subst 15127 15129 15099 15281 15387
mp 15100 15124 15388
intro 15389
= 14312 298
subst 15391 5 181 15018 329
mp 15096 15390 15392
mp 230 329 15393
intro 15394
gen 15395
mp 184 14709 15396
intro 15397
dne 15398
intro 15399
= 298 1
= 298 4261
+ 298 0
= 1 15403
add0 127
law 15405
refl 13973
law 15407
subst 15404 13973 127 15406 15408
subst 15402 0 1 15034 15409
subst 15401 128 112 329 15410
mp 13321 329 15411
intro 15412
mp 180 15400 15413
mp 37 329 15414
intro 15415
gen 15416
mp 131 329 15417
intro 15418
dne 15419
mp 104 329 15420
intro 15421
mp 14699 15094 15422
intro 15423
dne 15424
intro 15425
intro 15426
gen 15427
gen 15428
gen 15429
gen 15430
mp 244 14698 15431
intro 15432
imp 117 89
imp 13405 13387
spec 110 17 329
spec 15435 5 15436
imp 14716 230
spec 15107 5 15108
spec 15438 1 15439
+ 221 1
= 15441 219
imp 15442 89
all 15443
imp 15444 89
= 13474 5
imp 15446 89
all 15447
imp 15448 89
= 8 13465
imp 15450 89
all 15451
imp 15452 89
imp 15453 13915
imp 15449 15454
spec 202 208 329
spec 15455 209 15456
mp 225 15457 329
= 7 6
imp 15459 89
all 15460
imp 15461 89
= 25 112
imp 15463 89
all 15464
imp 15465 89
+ 13468 1
= 15467 4092
imp 15468 89
all 15469
imp 15470 89
imp 174 15471
imp 14703 15472
= 128 298
imp 15474 89
all 15475
imp 15476 89
= 134 391
imp 15478 89
all 15479
imp 15480 89
imp 108 15481
imp 15477 15482
all 15483
= 4261 112
imp 15485 89
all 15486
imp 15487 89
+ 385 1
= 15489 135
imp 15490 89
all 15491
imp 15492 89
imp 108 15493
imp 15488 15494
all 15495
all 15496
spec 144 5 329
spec 15497 17 15498
spec 15484 181 15499
spec 15473 181 15500
imp 13387 89
= 8 127
imp 15503 89
all 15504
imp 15505 89
imp 15502 15506
spec 194 17 329
spec 15507 5 15508
mp 15434 15509 329
mp 15466 15501 15510
spec 92 181 329
mp 15462 15511 15512
mp 15445 15458 15513
mp 210 15440 15514
mp 37 15437 15515
mp 117 329 15516
intro 15517
mp 117 329 329
intro 15519
mp 15434 15518 15520
intro 15521
dne 15522
intro 15523
gen 15524
gen 15525
gen 15526
mp 229 15433 15527
intro 15528
= 209 208
imp 15101 13400
imp 14703 15531
= 14712 209
= 112 5
imp 15533 15534
imp 13383 15535
all 15536
spec 214 5 329
spec 15537 17 15538
spec 15532 1 15539
mp 15466 15540 15510
= 1 219
subst 15542 208 209 329 13941
mp 15530 15541 15543
subst 13209 5 17 15544 13211
mp 37 329 15545
intro 15546
imp 132 15438
imp 13457 15106
all 15549
spec 214 17 329
spec 15550 5 15551
spec 15548 1 15552
mp 117 15553 329
mp 210 15554 329
mp 37 329 15555
intro 15556
mp 15434 15547 15557
intro 15558
dne 15559
intro 15560
gen 15561
gen 15562
gen 15563
mp 218 15529 15564
intro 15565
= 14020 0
subst 15029 113 17 329 15039
intro 15568
+ 64 1
= 15570 0
= 13548 0
imp 15572 179
spec 206 64 329
spec 15573 1 15574
+ 236 5
= 15576 1
= 1 14025
mulS 1 5
law 15579
subst 15578 14020 15570 15580 14581
subst 15577 14020 0 329 15581
mp 15571 15575 15582
mp 179 15569 15583
intro 15584
+ 219 14020
+ 219 0
= 15586 15587
= 14587 13671
= 14025 0
imp 15589 15590
* 17 245
+ 1 15592
= 15593 13
= 15592 5
imp 15594 15595
all 15596
spec 46 14020 329
spec 15597 0 15598
spec 15591 219 15599
+ 13465 14025
= 15601 1
* 113 6
* 319 156
= 15604 1
= 13468 1
+ 13465 0
= 1 15607
add0 219
law 15609
refl 15587
law 15611
subst 15608 15587 219 15610 15612
= 1 13465
refl 219
law 15615
subst 15614 219 221 329 15616
subst 15606 219 15587 15613 15617
* 1 156
= 15604 15619
refl 15603
law 15621
subst 15620 113 17 329 15622
subst 15605 221 15587 15618 15623
+ 64 13892
+ 1 15625
= 1 15604
* 13578 4859
* 4247 14300
= 15629 1
+ 14357 13892
+ 14363 1
+ 5 13548
= 15632 15633
spec 22 64 8025
spec 15634 13892 15635
+ 14567 13916
* 127 14300
+ 14568 15638
= 15639 1
+ 14357 13916
+ 14363 15638
= 15642 15632
= 15638 1
+ 112 232
spec 4234 232 4235
+ 14209 133
= 15647 1
+ 127 133
= 15649 128
refl 13925
law 15651
subst 15650 135 232 14220 15652
+ 1 133
= 15647 15654
refl 13922
law 15656
subst 15655 13838 112 14240 15657
subst 15648 13925 15645 15653 15658
spec 14247 5 14248
subst 15644 13922 15645 15659 15660
subst 15644 15645 13892 15646 15661
refl 15641
law 15663
subst 15643 13916 13892 15662 15664
+ 1 15638
= 15639 15666
refl 15637
law 15668
subst 15667 14567 14357 14578 15669
subst 15640 15641 15631 15665 15670
spec 14291 4859 14292
subst 15630 15637 15631 15671 15672
subst 15630 15631 15626 15636 15673
* 13578 6
* 4247 156
= 15676 14289
refl 15675
law 15678
subst 15677 6 4859 14340 15679
subst 15620 113 13578 13648 15622
subst 15605 15675 15628 15680 15681
subst 15605 15628 15626 15674 15682
subst 15627 15603 15626 15683 15622
+ 13892 14357
+ 251 127
+ 15686 14363
= 15687 1
+ 64 112
+ 1 15689
+ 232 15690
+ 236 127
+ 5 15692
+ 251 15693
= 15694 1
+ 232 15689
+ 1 15696
+ 251 15692
+ 5 15698
= 15699 8
spec 14415 112 14421
refl 15697
law 15702
subst 15700 15696 15625 15701 15703
spec 14427 15689 14428
subst 15695 15697 15626 15704 15705
+ 112 14357
+ 232 15707
+ 127 14363
+ 251 15709
= 15710 13551
= 15709 1
+ 112 64
+ 1 15713
+ 127 236
+ 5 15715
= 15716 8
spec 4234 64 4235
refl 15714
law 15719
subst 15717 15713 15689 15718 15720
spec 13787 64 14457
subst 15712 15714 15690 15721 15722
refl 15708
law 15724
subst 15711 15707 15690 15723 15725
+ 15686 1
= 15727 14205
spec 14121 112 14122
spec 15728 14357 15729
subst 15688 15708 15691 15726 15730
subst 15688 15691 15626 15706 15731
+ 13892 14020
+ 15686 14025
= 15734 15727
refl 15733
law 15736
subst 15735 14020 14357 14583 15737
= 15601 14587
= 13465 1
= 13465 4038
subst 15741 6 4859 14340 15616
subst 15740 13916 13892 15662 15742
refl 15586
law 15744
subst 15739 219 13892 15743 15745
subst 15602 15733 15685 15738 15746
subst 15602 15685 15626 15732 15747
subst 15602 15626 15603 15684 15748
subst 15602 15603 15587 15624 15749
mp 15588 15600 15750
mp 15567 15585 15751
mp 230 329 15752
intro 15753
gen 15754
mp 116 329 15755
intro 15756
dne 15757
intro 15758
intro 15759
gen 15760
gen 15761
gen 15762
mp 215 15566 15763
intro 15764
+ 5 181
= 15766 0
= 181 0
imp 15767 15768
imp 205 15769
all 15770
= 13671 0
= 0 0
imp 15772 15773
ind 205
refl 0
law 15776
intro 15777
mp 15774 15775 15778
= 9 0
nz 8
law 15781
s 18
= 15783 1
+ 17 6
= 1 15785
addS 5 1
law 15787
refl 15766
law 15789
subst 15786 15766 9 15788 15790
subst 15784 15766 0 329 15791
mp 15780 15782 15792
intro 15793
dne 15794
intro 15795
intro 15796
gen 15797
mp 15771 15779 15798
gen 15799
mp 207 15765 15800
intro 15801
= 157 17
imp 15803 89
all 15804
imp 15805 89
spec 169 5 329
= 246 17
imp 15808 89
all 15809
imp 15810 89
imp 108 13185
imp 15811 15812
= 13222 17
imp 15814 89
all 15815
imp 15816 89
imp 108 13404
imp 15817 15818
all 15819
spec 125 6 329
spec 15820 1 15821
spec 15813 5 15822
mp 175 13190 329
mp 174 15823 15824
mp 192 15825 329
mp 15806 15807 15826
intro 15827
dne 15828
intro 15829
intro 15830
gen 15831
gen 15832
mp 203 15802 15833
intro 15834
= 13222 112
imp 15836 89
all 15837
imp 15838 89
spec 15837 1 329
+ 127 17
= 1 15841
refl 146
law 15843
subst 15842 146 17 329 15844
subst 14041 17 146 15845 14047
= 13951 128
subst 13522 13426 13579 13689 13524
subst 13953 13579 13426 15848 13991
subst 15847 181 5 15015 15849
subst 13953 146 17 15846 15850
mp 15808 15840 15851
intro 15852
mp 15839 329 15853
intro 15854
gen 15855
mp 184 14709 15856
intro 15857
dne 15858
mp 15811 329 15859
intro 15860
= 112 113
= 1 13971
add0 17
law 15864
refl 14326
law 15866
subst 15863 14326 17 15865 15867
subst 15862 0 1 15034 15868
subst 13405 25 5 329 15869
mp 37 329 15870
intro 15871
dne 15872
mp 15811 329 15873
intro 15874
mp 180 15861 15875
intro 15876
dne 15877
mp 15811 329 15878
intro 15879
gen 15880
mp 107 329 15881
intro 15882
dne 15883
intro 15884
intro 15885
gen 15886
gen 15887
mp 199 15835 15888
intro 15889
imp 174 89
= 8 156
imp 15892 89
all 15893
imp 15894 89
imp 15891 15895
all 15896
imp 194 15897
all 15898
imp 97 89
imp 204 89
all 15901
imp 15902 89
imp 15900 15903
all 15904
ind 194
spec 97 1 329
mp 97 329 15907
intro 15908
dne 15909
intro 15910
gen 15911
mp 15905 15906 15912
= 25 245
imp 15914 89
all 15915
imp 15916 89
= 8 13221
imp 15918 89
all 15919
imp 15920 89
= 8 112
imp 15922 89
all 15923
imp 15924 89
spec 163 1 329
spec 162 17 15926
imp 121 89
spec 15507 1 329
= 13222 6
imp 15930 89
all 15931
imp 15932 89
imp 13387 15933
spec 163 17 329
spec 15934 1 15935
mp 121 15936 329
subst 13404 181 5 15015 15937
mp 15811 329 15938
intro 15939
mp 15928 15929 15940
mp 15925 15927 15941
subst 15921 181 5 15015 15942
mp 15917 329 15943
intro 15944
gen 15945
mp 184 14709 15946
intro 15947
dne 15948
mp 15895 329 15949
intro 15950
= 8 245
imp 15952 89
all 15953
imp 15954 89
spec 97 6 329
subst 15955 0 1 15034 15956
mp 15895 329 15957
intro 15958
mp 180 15951 15959
intro 15960
dne 15961
intro 15962
gen 15963
intro 15964
gen 15965
mp 15899 15913 15966
mp 195 15890 15967
intro 15968
imp 15768 89
= 6 181
imp 15971 89
all 15972
imp 15973 89
imp 15970 15974
imp 186 15975
all 15976
imp 15773 89
= 0 181
imp 15979 89
all 15980
imp 15981 89
imp 15978 15982
ind 186
mp 15773 329 15777
intro 15985
dne 15986
intro 15987
mp 15983 15984 15988
= 181 181
spec 15972 1 329
mp 15990 15991 15017
intro 15992
intro 15993
intro 15994
gen 15995
mp 15977 15989 15996
mp 187 15969 15997
intro 15998
mp 174 15823 329
spec 110 1 329
spec 109 5 16001
mp 15031 16002 13212
mp 192 16000 16003
mp 15806 15807 16004
intro 16005
intro 16006
gen 16007
gen 16008
mp 178 15999 16009
intro 16010
nz 1
law 16012
= 15766 13673
+ 1 6
= 16015 13671
= 6 0
imp 16016 16017
+ 1 156
= 16019 13
= 156 5
imp 16020 16021
all 16022
spec 46 181 329
spec 16023 0 16024
spec 16018 5 16025
= 15785 1
+ 156 5
= 16028 1
= 1 14326
refl 13673
law 16031
subst 16030 13673 5 14330 16032
subst 16029 5 13673 16033 329
+ 51 13
= 1 16028
+ 14300 5
= 16037 1
+ 51 18
= 16039 665
spec 13723 1 13724
refl 5111
law 16042
subst 16040 8 13 16041 16043
+ 14300 1
+ 51 25
= 16045 16046
spec 5113 5 5114
spec 16047 1 16048
subst 16038 5111 16035 16044 16049
= 16028 13
refl 7
law 16052
subst 16051 6 4859 14340 16053
subst 16029 5110 16035 16050 16054
subst 16036 7 16035 16055 16053
+ 5 665
+ 17 4859
= 16058 1
+ 17 665
= 16060 16046
spec 13591 51 13592
spec 16061 1 16062
subst 16059 5111 16035 16044 16063
= 15785 25
subst 16065 181 665 13687 15790
subst 16027 16057 16035 16064 16066
subst 16027 16035 7 16056 16067
subst 16027 7 13673 16034 16068
mp 16014 16026 16069
mp 15768 16013 16070
mp 89 329 16071
intro 16072
gen 16073
mp 167 329 16074
intro 16075
dne 16076
intro 16077
gen 16078
mp 170 16011 16079
intro 16080
= 246 156
imp 16082 89
all 16083
imp 16084 89
spec 16083 1 329
+ 245 5
= 16087 181
= 1 146
refl 25
law 16090
subst 16089 25 5 329 16091
subst 13209 5 25 16092 13211
= 16087 1
+ 51 42
s 25
s 146
= 1 16097
= 16097 1
+ 42 51
+ 5 112
+ 16101 51
= 16102 1
+ 1 14300
= 16057 5111
spec 34 1 329
spec 33 51 16106
spec 16105 17 16107
+ 1 14323
+ 5 13966
= 16110 8
spec 13919 51 13920
refl 16109
law 16113
subst 16111 14323 14300 16112 16114
+ 16101 1
= 16116 13589
spec 22 17 8025
spec 16117 51 16118
subst 16103 16109 16104 16115 16119
subst 16103 16104 16095 16108 16120
s 42
= 1 16102
+ 42 0
s 16124
+ 16101 0
s 16126
= 16127 181
add0 42
law 16129
refl 16125
law 16131
subst 16128 16124 42 16130 16132
addS 42 0
law 16134
subst 16103 16125 16122 16133 16135
refl 16100
law 16137
subst 16123 16100 16122 16136 16138
= 16097 181
spec 13919 1 13920
refl 16096
law 16142
subst 16140 25 42 16141 16143
subst 16099 16122 16100 16139 16144
subst 16099 16100 16095 16121 16145
subst 16098 16096 16095 16146 16143
+ 13954 5
= 16148 1
+ 51 146
= 16150 665
refl 16046
law 16152
subst 16151 25 42 16141 16153
= 13955 13645
spec 5113 17 5114
spec 16155 1 16156
subst 16149 16046 16095 16154 16157
= 16087 13
= 245 1
= 1 13966
= 13966 1
= 13972 181
refl 14327
law 16164
subst 16163 14326 17 15865 16165
addS 17 0
law 16167
subst 16162 14327 156 16166 16168
refl 14323
law 16170
subst 16161 14323 156 16169 16171
subst 16160 14323 14300 16112 16172
refl 157
law 16174
subst 16159 156 14300 16173 16175
subst 16094 16045 16095 16158 16176
subst 16094 16095 16096 16147 16177
subst 16088 25 5 16093 16178
mp 158 16086 16179
intro 16180
mp 16085 329 16181
intro 16182
gen 16183
mp 107 329 16184
intro 16185
dne 16186
intro 16187
gen 16188
gen 16189
mp 164 16081 16190
intro 16191
spec 130 1 329
+ 113 5
= 16194 18
= 13801 113
= 319 112
imp 16196 16197
+ 464 1
= 16199 8
= 464 5
imp 16200 16201
all 16202
spec 40 113 329
spec 16203 17 16204
spec 16198 5 16205
+ 319 17
= 16207 1
+ 1 16101
+ 15841 5
= 1 16210
= 16210 1
+ 17 127
+ 16213 5
= 16214 1
+ 5 13578
spec 13591 1 13592
spec 32 112 16217
+ 17 319
= 16219 25
refl 13589
law 16221
subst 16220 113 13578 13648 16222
+ 16213 1
+ 17 128
= 16224 16225
spec 13556 112 13557
spec 16226 1 16227
subst 16215 13589 16216 16223 16228
subst 16215 16216 16209 16218 16229
= 16210 13
spec 4234 5 4235
refl 147
law 16233
subst 16231 146 16101 16232 16234
subst 16212 16116 16209 16230 16235
subst 16211 147 16209 16236 16234
+ 13578 5
+ 4247 17
= 16239 1
+ 1 146
+ 5 15841
= 16242 8
refl 16241
law 16244
subst 16243 146 16101 16232 16245
+ 4247 1
= 16247 13786
spec 22 112 8025
spec 16248 5 16249
subst 16240 16241 16209 16246 16250
= 16207 42
refl 16194
law 16253
subst 16252 113 13578 13648 16254
subst 16208 16238 16209 16251 16255
subst 16208 16209 147 16237 16256
subst 16208 147 18 329 16257
mp 16195 16206 16258
mp 114 16193 16259
intro 16260
mp 132 329 16261
intro 16262
gen 16263
mp 150 329 16264
intro 16265
dne 16266
intro 16267
gen 16268
gen 16269
gen 16270
mp 155 16192 16271
intro 16272
* 298 112
+ 16274 1
= 16275 133
imp 16276 89
all 16277
imp 16278 89
* 301 127
+ 16280 1
= 16281 16274
imp 16282 89
all 16283
imp 16284 89
+ 232 4038
+ 16274 16286
= 16287 133
spec 16283 16286 329
+ 251 64
+ 16280 16290
= 16291 235
+ 301 17
= 1 16293
refl 14104
law 16295
subst 16294 14104 127 329 16296
subst 10460 127 14104 16297 10468
* 16293 5
+ 251 16299
+ 16280 16300
* 16293 1
= 16301 16302
= 16301 1
+ 232 13191
+ 13331 16305
+ 64 16306
* 14104 113
* 16293 319
= 1 16309
= 16309 1
* 14809 13578
+ 17 301
* 16313 4247
= 16314 1
+ 13331 13191
+ 13584 16316
+ 236 251
+ 6391 13280
+ 16318 16319
= 16320 1
+ 232 16316
+ 64 16322
+ 251 16319
+ 236 16324
= 16325 13548
+ 6391 1
+ 251 16327
+ 6391 13551
= 16328 16329
spec 14419 13331 14420
spec 16330 13191 16331
refl 16323
law 16333
subst 16326 16322 16306 16332 16334
+ 16318 1
= 16336 14414
spec 13570 232 13571
spec 16337 16316 16338
subst 16321 16323 16307 16335 16339
* 298 13578
+ 13595 16341
* 301 4247
+ 13598 16343
= 16344 1
+ 13584 16341
+ 16318 16343
= 16347 16336
= 16343 1
+ 4008 16274
+ 386 16280
= 16351 1
+ 13331 16274
+ 6391 16280
= 16354 16327
spec 6361 112 6362
refl 16353
law 16357
subst 16355 16274 13191 16356 16358
+ 1 16280
= 16351 16360
spec 6361 1 6362
refl 16350
law 16363
subst 16361 4008 13331 16362 16364
subst 16352 16353 16316 16359 16365
* 301 8
+ 386 6296
= 16367 16368
* 294 8
* 294 5
+ 16371 6267
= 16370 16372
all 16373
spec 74 298 329
spec 16374 1 16375
spec 16369 112 16376
subst 16349 16350 16316 16366 16377
refl 16346
law 16379
subst 16348 16341 16316 16378 16380
+ 1 16343
= 16344 16382
refl 16342
law 16384
subst 16383 13595 13584 13622 16385
subst 16345 16346 16317 16381 16386
* 16313 1
+ 70 6296
= 16388 16389
spec 4256 298 4257
spec 16390 13578 16391
subst 16315 16342 16317 16387 16392
subst 16315 16317 16307 16340 16393
* 14809 113
* 16313 319
= 16396 16388
refl 16395
law 16398
subst 16397 113 13578 13648 16399
* 1 319
= 16309 16401
spec 15243 5 15244
refl 16308
law 16404
subst 16402 14104 14809 16403 16405
subst 16311 16395 16312 16400 16406
subst 16311 16312 16307 16394 16407
subst 16310 16308 16307 16408 16405
+ 13331 232
+ 64 16410
+ 13191 16411
+ 6391 251
+ 236 16413
+ 13280 16414
= 16415 1
+ 13191 16410
+ 64 16417
+ 13280 16413
+ 236 16419
= 16420 13548
= 16419 1
+ 13191 232
+ 13331 16423
+ 13280 251
+ 6391 16425
= 16426 16327
spec 15168 232 15169
refl 16424
law 16429
subst 16427 16423 16305 16428 16430
+ 13280 16327
+ 6391 14889
= 16432 16433
spec 15312 13331 15313
spec 16434 232 16435
subst 16422 16424 16306 16431 16436
refl 16418
law 16438
subst 16421 16417 16306 16437 16439
+ 13280 13548
+ 236 14889
= 16441 16442
spec 15312 64 15313
spec 16443 16410 16444
subst 16416 16418 16307 16440 16445
* 14104 1
+ 232 16447
+ 13191 16448
+ 13280 16300
= 16450 14889
= 16300 1
+ 64 13331
+ 232 16453
+ 236 6391
+ 251 16455
= 16456 1
+ 232 13331
+ 64 16458
+ 251 6391
+ 236 16460
= 16461 13548
spec 15065 13331 15066
refl 16459
law 16464
subst 16462 16458 16410 16463 16465
spec 14415 13331 14421
subst 16457 16459 16411 16466 16467
= 16300 13551
= 16299 1
* 14809 1
* 16313 5
= 16472 1
+ 59 4008
+ 69 386
= 16475 1
+ 64 4008
+ 236 386
= 16478 13548
refl 16477
law 16480
subst 16479 4008 13331 16362 16481
+ 1 386
= 16475 16483
refl 16474
law 16485
subst 16484 59 64 13611 16486
subst 16476 16477 16453 16482 16487
spec 16390 1 16391
subst 16473 16474 16453 16488 16489
= 16299 64
refl 16447
law 16492
subst 16491 14104 14809 16403 16493
subst 16470 16471 16453 16490 16494
refl 16448
law 16496
subst 16469 16447 16453 16495 16497
subst 16452 16454 16411 16468 16498
refl 16449
law 16500
subst 16451 16448 16411 16499 16501
+ 1 16300
= 16301 16503
+ 16274 16448
refl 16505
law 16506
subst 16504 16274 13191 16356 16507
subst 16304 16449 16412 16502 16508
subst 16304 16412 16307 16446 16509
subst 16304 16307 16308 16409 16510
subst 16303 113 17 14048 16511
subst 16292 14104 127 16298 16512
mp 16288 16289 16513
intro 16514
mp 16285 329 16515
intro 16516
gen 16517
mp 116 329 16518
intro 16519
dne 16520
mp 16279 329 16521
intro 16522
gen 16523
mp 131 329 16524
intro 16525
dne 16526
intro 16527
intro 16528
gen 16529
gen 16530
gen 16531
gen 16532
mp 145 16273 16533
intro 16534
= 13785 17
spec 15486 8 329
+ 298 18
= 16538 1
= 16538 13
= 1 464
refl 319
law 16542
subst 16541 319 112 329 16543
subst 13411 112 319 16544 13413
+ 1 4247
+ 464 5
= 1 16547
= 16547 1
+ 4249 5
= 16550 1
+ 5 4233
spec 32 127 16217
+ 17 14104
= 16554 25
refl 13786
law 16556
subst 16555 128 4233 14852 16557
+ 4249 1
+ 17 4261
= 16559 16560
spec 13556 127 13557
spec 16561 1 16562
subst 16551 13786 16552 16558 16563
subst 16551 16552 16546 16553 16564
= 16547 13
refl 13801
law 16567
subst 16566 319 4247 4265 16568
subst 16549 16247 16546 16565 16569
subst 16548 13801 16546 16570 16568
+ 127 13
+ 5 17
+ 298 16573
= 16574 1
+ 1 319
+ 5 464
= 16577 8
refl 16576
law 16579
subst 16578 319 4247 4265 16580
spec 14315 1 14316
spec 13657 5 16582
subst 16575 16576 16546 16581 16583
= 16538 4261
refl 13785
law 16586
subst 16585 8 13 16041 16587
subst 16539 16572 16546 16584 16588
subst 16539 16546 13801 16571 16589
subst 16540 319 112 16545 16590
subst 16539 113 17 14048 16591
mp 16536 16537 16592
intro 16593
mp 15488 329 16594
intro 16595
gen 16596
mp 116 329 16597
intro 16598
dne 16599
mp 13383 329 16600
intro 16601
gen 16602
mp 116 329 16603
intro 16604
dne 16605
intro 16606
intro 16607
gen 16608
gen 16609
gen 16610
mp 126 16535 16611
intro 16612
= 13673 1
spec 106 0 329
= 14326 1
subst 16616 5 1 329 14330
mp 16614 16615 16617
intro 16618
intro 16619
gen 16620
gen 16621
mp 111 16613 16622
intro 16623
= 13665 181
spec 100 51 329
subst 15014 181 665 13687 15017
subst 13670 665 181 16627 13667
mp 16625 16626 16628
intro 16629
gen 16630
mp 103 16624 16631
intro 16632
spec 95 1 329
spec 3 1 329
mp 3 16634 16635
intro 16636
gen 16637
mp 98 16633 16638
intro 16639
= 13671 1
spec 90 0 329
mp 16641 16642 13677
intro 16643
gen 16644
mp 93 16640 16645
intro 16646
* 69 181
* 17 209
= 16648 16649
imp 84 16650
all 16651
* 59 0
* 5 3759
= 16653 16654
ind 84
* 69 0
= 16657 1
= 0 1
* 5 0
* 17 0
= 16661 70
= 1 16660
mul0 1
law 16664
refl 3759
law 16666
subst 16663 3759 0 16665 16667
refl 16660
law 16669
subst 16662 0 3759 16668 16670
= 1 16661
mul0 5
law 16673
subst 16672 16660 0 16674 16670
subst 16659 16660 16654 16671 16675
mul0 59
law 16677
subst 16658 0 16654 16676 16678
mp 16655 16656 16679
* 112 17
* 16681 6
= 16682 1
+ 82 69
* 16681 5
+ 16685 16681
= 16686 1
+ 83 69
* 112 69
+ 16689 16681
= 16690 1
+ 59 5
* 17 16692
+ 69 17
* 112 16694
= 16695 4084
= 1 221
mulS 5 1
law 16698
subst 16697 209 16692 16699 13746
refl 16693
law 16701
subst 16696 16692 209 16700 16702
= 1 16695
+ 69 1
* 112 16705
+ 16689 4084
= 16706 16707
spec 13858 59 13859
spec 16708 5 16709
subst 16704 16693 16688 16710 16702
subst 16691 16693 16649 16703 16711
+ 1 16681
= 16686 16713
refl 16684
law 16715
subst 16714 82 83 329 16716
subst 16687 16688 16649 16712 16717
mulS 69 1
law 16719
subst 16683 16684 16649 16718 16720
intro 16721
gen 16722
mp 16652 16680 16723
gen 16724
gen 16725
mp 87 16647 16726
intro 16727
* 322 5
= 16729 1
* 1 18
* 5 322
= 16732 1
+ 233 64
+ 232 236
= 16735 1
+ 70 64
+ 135 236
+ 135 1
= 16738 16739
spec 66 1 329
spec 65 5 16741
refl 16737
law 16743
subst 16740 64 59 16742 16744
= 16735 14572
spec 65 17 16741
refl 16734
law 16748
subst 16746 233 70 16747 16749
subst 16736 16737 77 16745 16750
* 5 113
+ 232 59
= 16752 16753
spec 73 17 14269
spec 16754 5 16755
subst 16733 16734 77 16751 16756
* 322 1
* 1 322
= 16758 16759
spec 66 18 329
spec 16760 1 16761
subst 16730 16731 77 16757 16762
gen 16763
gen 16764
gen 16765
mp 81 16728 16766
intro 16767
* 17 15766
+ 69 208
= 16769 16770
imp 72 16771
all 16772
* 5 13671
+ 59 16660
= 16774 16775
ind 72
* 17 13673
= 16778 1
= 69 1
+ 59 0
+ 69 0
= 16782 16705
refl 16781
law 16784
subst 16783 0 16660 16675 16785
= 1 16782
add0 59
law 16788
subst 16787 16781 59 16789 16785
subst 16780 16781 16775 16786 16790
= 16778 70
refl 16774
law 16793
subst 16792 13671 1 13677 16794
subst 16779 59 16775 16791 16795
mp 16776 16777 16796
* 112 15785
= 16798 1
* 17 9
* 112 15783
= 16801 1
+ 68 17
* 112 18
+ 16804 112
= 16805 1
+ 71 17
+ 16681 135
+ 16808 112
= 16809 1
+ 70 17
+ 69 16811
+ 135 112
+ 16681 16813
+ 16681 1
= 16814 16815
mulS 17 1
law 16817
subst 15542 208 16811 16818 13941
refl 16812
law 16820
subst 16816 16811 208 16819 16821
+ 16808 1
+ 16681 16739
= 16823 16824
* 127 112
+ 16826 5
+ 16827 1
+ 16826 8
= 16828 16829
all 16830
spec 23 69 329
spec 16831 70 16832
spec 16825 17 16833
subst 16810 16812 16770 16822 16834
= 16805 13578
refl 16803
law 16837
subst 16836 68 71 329 16838
subst 16806 16807 16770 16835 16839
mulS 17 8
law 16841
subst 16802 16803 16770 16840 16842
= 16798 4084
refl 16769
law 16845
subst 16844 15766 9 15788 16846
subst 16799 16800 16770 16843 16847
intro 16848
gen 16849
mp 16773 16797 16850
gen 16851
gen 16852
mp 75 16768 16853
intro 16854
* 181 5
= 209 16856
imp 65 16857
all 16858
= 3759 48
ind 65
= 16660 1
* 0 5
= 1 16863
spec 49 1 329
refl 48
law 16866
subst 16864 48 0 16865 16867
subst 16862 0 48 16868 16665
mp 16860 16861 16869
= 16694 1
* 6 17
= 1 16872
spec 62 1 329
spec 61 5 16874
refl 16856
law 16876
subst 16873 16856 13699 16875 16877
= 16694 42
refl 16692
law 16880
subst 16879 59 64 329 16881
subst 16871 13699 16856 16878 16882
subst 13718 16692 16856 16883 16699
intro 16884
gen 16885
mp 16859 16870 16886
gen 16887
mp 67 16855 16888
intro 16889
* 6 181
+ 209 181
= 16891 16892
imp 61 16893
all 16894
* 181 0
+ 3759 0
= 16896 16897
ind 61
* 6 0
= 16900 1
+ 16660 0
= 1 16902
add0 3759
law 16904
refl 16897
law 16906
subst 16903 16897 3759 16905 16907
subst 16659 3759 16897 16908 16668
mul0 181
law 16910
subst 16901 0 16897 16909 16911
mp 16898 16899 16912
* 156 6
= 16914 1
+ 58 6
* 156 5
+ 16917 156
= 16918 1
+ 60 6
+ 69 5
+ 16921 156
= 16922 1
+ 60 5
s 16924
+ 16921 17
s 16926
= 16927 1
+ 16692 1
s 16929
+ 16694 5
s 16931
= 16932 1
+ 16692 181
+ 16694 6
= 16935 16015
refl 16934
law 16937
subst 16936 16692 209 16700 16938
= 1 16935
addS 16692 1
law 16941
subst 16940 16934 16930 16942 16938
subst 16933 16934 16892 16939 16943
= 16927 181
+ 16921 1
+ 16705 5
= 16946 16947
+ 16681 5
+ 16949 1
+ 16815 5
= 16950 16951
all 16952
spec 29 59 329
spec 16953 1 16954
spec 16948 5 16955
refl 16925
law 16957
subst 16945 16924 16929 16956 16958
subst 16928 16930 16892 16944 16959
addS 60 5
law 16961
subst 16923 16925 16892 16960 16962
= 16918 16019
refl 16916
law 16965
subst 16964 58 60 329 16966
subst 16919 16920 16892 16963 16967
mulS 6 1
law 16969
subst 16915 16916 16892 16968 16970
intro 16971
gen 16972
mp 16895 16913 16973
gen 16974
mp 63 16890 16975
intro 16976
* 51 181
= 16978 181
imp 56 16979
all 16980
* 51 0
= 16982 0
ind 56
mul0 51
law 16985
mp 16983 16984 16986
* 51 6
= 16988 1
+ 55 51
* 51 5
+ 16991 51
= 16992 1
+ 55 0
s 16994
+ 16991 0
s 16996
= 16997 1
s 55
s 16991
= 17000 181
refl 16999
law 17002
subst 17001 55 1 329 17003
= 16997 181
add0 55
law 17006
refl 16995
law 17008
subst 17005 16994 55 17007 17009
subst 16998 16999 181 17004 17010
addS 55 0
law 17012
subst 16993 16995 181 17011 17013
mulS 51 1
law 17015
subst 16989 16990 181 17014 17016
intro 17017
gen 17018
mp 16981 16987 17019
mp 57 16977 17020
intro 17021
= 4572 1
+ 3759 1
+ 16660 5
= 17025 1
= 17025 13
refl 17024
law 17028
subst 17027 3759 0 16665 17029
subst 17026 2 1 16635 17030
mulS 1 0
law 17032
subst 17023 17024 1 17031 17033
gen 17034
mp 54 17022 17035
intro 17036
* 0 181
= 17038 0
imp 49 17039
all 17040
* 0 0
= 17042 0
ind 49
mul0 0
law 17045
mp 17043 17044 17046
* 0 6
= 17048 1
+ 48 0
+ 16863 0
= 17051 1
add0 48
law 17053
subst 17052 48 0 329 17054
mulS 0 1
law 17056
subst 17049 17050 0 17055 17057
intro 17058
gen 17059
mp 17041 17047 17060
mp 50 17037 17061
intro 17062
= 113 25
imp 17064 230
= 128 8
imp 17066 15105
all 17067
spec 40 17 329
spec 17068 5 17069
spec 17065 1 17070
= 146 1
= 16101 1
spec 14 5 13666
subst 17073 13 8 17074 329
subst 17072 42 8 17075 16141
mp 36 17071 17076
intro 17077
gen 17078
gen 17079
gen 17080
mp 47 17063 17081
intro 17082
+ 17 181
= 17084 15766
imp 17085 37
imp 38 17086
all 17087
= 13673 13671
imp 17089 104
ind 38
subst 16616 13671 1 13677 329
subst 13180 13673 1 17092 16033
intro 17093
mp 17090 17091 17094
= 16096 9
inj 25 8
law 17097
+ 112 6
= 17099 1
subst 17100 15766 9 15788 329
= 1 17099
addS 17 1
law 17103
refl 17084
law 17105
subst 17102 17084 16096 17104 17106
subst 16099 17084 9 17101 17107
mp 17096 17098 17108
mp 36 329 17109
intro 17110
intro 17111
gen 17112
mp 17088 17095 17113
gen 17114
gen 17115
mp 41 17083 17116
intro 17117
+ 112 18
= 17119 1
+ 322 5
= 17121 1
+ 16573 1
+ 4219 1
+ 17 113
= 17124 17125
spec 13556 17 13557
spec 17126 1 17127
= 17121 13
spec 13919 5 13920
refl 19
law 17131
subst 17129 18 16573 17130 17132
subst 17122 17123 31 17128 17133
= 1 17121
+ 322 1
+ 112 25
= 17136 17137
spec 13803 5 13804
spec 17138 1 17139
subst 17135 19 20 17140 17132
subst 17120 19 31 17134 17141
gen 17142
gen 17143
gen 17144
mp 35 17118 17145
intro 17146
+ 17 13
+ 146 17
= 1 17149
spec 13803 1 13804
spec 13555 5 17151
refl 26
law 17153
subst 17150 26 17148 17152 17154
= 17119 113
refl 20
law 17157
subst 17156 8 13 16041 17158
subst 17120 17148 26 17155 17159
subst 17122 20 26 17160 17140
gen 17161
gen 17162
gen 17163
mp 30 17147 17164
intro 17165
+ 18 181
+ 17 15766
= 17167 17168
imp 21 17169
all 17170
+ 8 0
+ 5 13671
= 17172 17173
ind 21
+ 18 0
= 17176 1
= 18 25
= 1 13673
refl 13671
law 17180
subst 17179 13671 1 13677 17181
refl 8
law 17183
subst 17178 1 13671 17182 17184
add0 8
law 17186
subst 17177 8 17173 17185 17187
mp 17174 17175 17188
+ 322 6
= 17190 1
s 19
s 17121
= 17193 1
s 20
s 17119
= 17196 1
+ 17 9
+ 112 15783
= 17199 113
refl 17198
law 17201
subst 17200 9 15766 15791 17202
= 1 17199
addS 17 8
law 17205
subst 17204 17198 17195 17206 17202
subst 17197 17198 17168 17203 17207
= 17193 181
refl 17192
law 17210
subst 17209 19 20 329 17211
subst 17194 17195 17168 17208 17212
addS 18 1
law 17214
subst 17191 17192 17168 17213 17215
intro 17216
gen 17217
mp 17171 17189 17218
gen 17219
gen 17220
mp 24 17166 17221
intro 17222
+ 181 5
= 15766 17224
imp 14 17225
all 17226
= 13671 2
ind 14
+ 0 5
= 1 17230
refl 2
law 17232
subst 17231 2 1 16635 17233
subst 16614 1 2 17234 13677
mp 17228 17229 17235
s 13
+ 6 17
= 1 17238
spec 11 1 329
spec 10 5 17240
refl 17224
law 17242
subst 17239 17224 17237 17241 17243
= 15783 181
refl 9
law 17246
subst 17245 8 13 329 17247
subst 15784 17237 17224 17244 17248
subst 16027 9 17224 17249 15788
intro 17250
gen 17251
mp 17227 17236 17252
gen 17253
mp 16 17223 17254
intro 17255
+ 6 181
s 15766
= 17257 17258
imp 10 17259
all 17260
+ 181 0
= 17262 13672
ind 10
+ 6 0
= 17265 1
subst 15971 1 13671 17182 15017
add0 181
law 17268
subst 17266 181 13672 17267 17269
mp 17263 17264 17270
+ 156 6
= 17272 1
s 7
s 16028
= 17275 1
s 9
s 15783
= 17278 181
refl 17277
law 17280
subst 17279 9 15766 15791 17281
= 17275 181
refl 17274
law 17284
subst 17283 7 9 329 17285
subst 17276 17277 17258 17282 17286
addS 6 1
law 17288
subst 17273 17274 17258 17287 17289
intro 17290
gen 17291
mp 17261 17271 17292
gen 17293
mp 12 17256 17294
intro 17295
+ 0 181
= 17297 181
imp 3 17298
all 17299
+ 0 0
= 17301 0
ind 3
add0 0
law 17304
mp 17302 17303 17305
+ 0 6
= 17307 1
s 2
s 17230
= 17310 181
refl 17309
law 17312
subst 17311 2 1 329 17313
addS 0 1
law 17315
subst 17308 17309 181 17314 17316
intro 17317
gen 17318
mp 17300 17306 17319
mp 4 17296 17320"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (n2 + 0)) + n12) = (n3 + 0)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ (0 + n7)) + n12) = (0 + n6)) → False)) → False) → (((n0 + ((n3 * n8) + (n2 * n9))) = (n1 + ((n2 * n8) + (n3 * n9)))) → (((n4 + ((n7 * n10) + (n6 * n11))) = (n5 + ((n6 * n10) + (n7 * n11)))) → (((((∀ n12 : Nat, ((((Nat.succ (n8 + n11)) + n12) = (n9 + n10)) → False)) → False) → ((∀ n12 : Nat, ((((Nat.succ (((n4 * n2) + (n5 * n3)) + ((n7 * n0) + (n6 * n1)))) + n12) = (((n5 * n2) + (n4 * n3)) + ((n6 * n0) + (n7 * n1)))) → False)) → False)) → ((((∀ n12 : Nat, ((((Nat.succ (((n4 * n2) + (n5 * n3)) + ((n7 * n0) + (n6 * n1)))) + n12) = (((n5 * n2) + (n4 * n3)) + ((n6 * n0) + (n7 * n1)))) → False)) → False) → ((∀ n12 : Nat, ((((Nat.succ (n8 + n11)) + n12) = (n9 + n10)) → False)) → False)) → False)) → False))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (n2 + 0)) + n12) = (n3 + 0))) → ((∃ n12 : Nat, (((Nat.succ (0 + n7)) + n12) = (0 + n6))) → (((n0 + ((n3 * n8) + (n2 * n9))) = (n1 + ((n2 * n8) + (n3 * n9)))) → (((n4 + ((n7 * n10) + (n6 * n11))) = (n5 + ((n6 * n10) + (n7 * n11)))) → (((∃ n12 : Nat, (((Nat.succ (n8 + n11)) + n12) = (n9 + n10))) → (∃ n12 : Nat, (((Nat.succ (((n4 * n2) + (n5 * n3)) + ((n7 * n0) + (n6 * n1)))) + n12) = (((n5 * n2) + (n4 * n3)) + ((n6 * n0) + (n7 * n1)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (((n4 * n2) + (n5 * n3)) + ((n7 * n0) + (n6 * n1)))) + n12) = (((n5 * n2) + (n4 * n3)) + ((n6 * n0) + (n7 * n1))))) → (∃ n12 : Nat, (((Nat.succ (n8 + n11)) + n12) = (n9 + n10))))))))))))))))))))) :=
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
