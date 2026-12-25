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
+ 48 4
+ 25 27
= 49 50
imp 51 9
all 52
imp 53 9
v n12
* 13 55
* 17 23
+ 56 57
* 36 0
* 24 6
+ 59 60
+ 58 61
+ 62 4
* 17 55
* 13 23
+ 64 65
* 24 0
* 36 6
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
v n6
v n12
* 288 289
v n5
v n11
* 291 292
+ 290 293
v n7
v n10
* 295 296
v n8
v n9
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
* 315 299
* 317 296
+ 325 326
+ 327 1
* 317 299
* 315 296
+ 329 330
= 328 331
imp 332 86
all 333
imp 334 86
* 327 291
* 331 288
+ 336 337
+ 338 1
* 331 291
* 327 288
+ 340 341
= 339 342
imp 343 86
all 344
imp 345 86
v n13
* 295 347
+ 348 290
* 298 292
* 299 296
+ 350 351
+ 349 352
+ 353 1
* 288 347
* 295 289
+ 355 356
* 299 292
+ 358 307
+ 357 359
= 354 360
imp 361 86
all 362
imp 363 86
spec 362 1 324
* 299 124
* 296 109
+ 366 367
+ 289 368
* 369 288
* 296 124
* 299 109
+ 371 372
+ 292 373
* 374 291
+ 370 375
* 291 17
* 288 5
+ 377 378
+ 298 379
* 380 299
* 288 17
* 291 5
+ 382 383
+ 295 384
* 385 296
+ 381 386
+ 376 387
* 339 51
* 342 0
+ 389 390
+ 388 391
* 374 288
* 369 291
+ 393 394
* 385 299
* 380 296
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
v n14
* 298 414
+ 415 348
* 299 289
* 296 292
+ 417 418
+ 416 419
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
* 292 291
+ 432 371
+ 289 433
* 434 295
* 296 291
* 292 124
+ 436 437
+ 347 438
* 439 288
+ 435 440
* 295 109
+ 442 382
+ 298 443
* 444 296
* 288 109
* 295 17
+ 446 447
+ 299 448
* 449 292
+ 445 450
+ 441 451
+ 124 109
* 453 296
+ 291 17
* 455 292
+ 454 456
* 457 288
* 455 296
* 453 292
+ 459 460
* 461 295
+ 458 462
* 463 51
* 461 288
* 457 295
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
* 439 295
* 434 288
+ 477 478
* 449 296
* 444 292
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
* 291 299
* 5 495
* 291 296
* 5 497
* 288 299
* 5 499
* 288 296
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
+ 300 307
+ 297 515
+ 308 516
+ 290 517
+ 305 518
+ 304 519
+ 293 520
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
+ 308 307
+ 305 542
+ 304 543
+ 290 301
+ 293 545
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
+ 544 563
+ 307 358
+ 356 565
+ 355 566
* 17 305
* 17 297
* 295 292
* 17 570
* 109 305
* 109 297
* 109 570
* 124 305
* 124 297
* 124 570
* 291 501
* 291 305
* 291 297
* 291 570
+ 348 352
+ 290 582
+ 581 583
+ 580 584
+ 579 585
+ 578 586
+ 577 587
+ 576 588
+ 575 589
+ 514 590
+ 574 591
+ 573 592
+ 572 593
+ 510 594
+ 571 595
+ 569 596
+ 568 597
+ 506 598
+ 5 599
+ 567 600
= 601 1
+ 293 519
+ 514 603
+ 513 604
+ 512 605
+ 511 606
+ 510 607
+ 509 608
+ 508 609
+ 507 610
+ 506 611
+ 505 612
+ 504 613
+ 503 614
+ 502 615
+ 500 616
+ 498 617
+ 496 618
+ 1 619
+ 304 620
+ 351 358
+ 350 622
+ 307 623
+ 348 624
+ 356 625
+ 290 626
+ 581 627
+ 580 628
+ 579 629
+ 578 630
+ 577 631
+ 576 632
+ 575 633
+ 514 634
+ 574 635
+ 573 636
+ 572 637
+ 510 638
+ 571 639
+ 569 640
+ 568 641
+ 506 642
+ 5 643
+ 355 644
= 645 1
+ 304 619
+ 1 647
+ 355 643
+ 5 649
= 650 8
= 649 1
+ 304 618
+ 496 653
+ 355 642
+ 506 655
+ 506 1
= 656 657
= 655 1
+ 304 617
+ 498 660
+ 355 641
+ 568 662
+ 568 1
= 663 664
= 662 1
+ 304 616
+ 500 667
+ 355 640
+ 569 669
+ 569 1
= 670 671
= 669 1
+ 304 615
+ 502 674
+ 355 639
+ 571 676
+ 571 1
= 677 678
= 676 1
+ 304 614
+ 503 681
+ 355 638
+ 510 683
+ 510 1
= 684 685
= 683 1
+ 304 613
+ 504 688
+ 355 637
+ 572 690
+ 572 1
= 691 692
= 690 1
+ 304 612
+ 505 695
+ 355 636
+ 573 697
+ 573 1
= 698 699
= 697 1
+ 304 611
+ 506 702
+ 355 635
+ 574 704
+ 574 1
= 705 706
= 704 1
+ 304 610
+ 507 709
+ 355 634
+ 514 711
+ 514 1
= 712 713
= 711 1
+ 304 609
+ 508 716
+ 355 633
+ 575 718
+ 575 1
= 719 720
= 718 1
+ 304 608
+ 509 723
+ 355 632
+ 576 725
+ 576 1
= 726 727
= 725 1
+ 304 607
+ 510 730
+ 355 631
+ 577 732
+ 577 1
= 733 734
= 732 1
+ 304 606
+ 511 737
+ 355 630
+ 578 739
+ 578 1
= 740 741
= 739 1
+ 304 605
+ 512 744
+ 355 629
+ 579 746
+ 579 1
= 747 748
= 746 1
+ 304 604
+ 513 751
+ 355 628
+ 580 753
+ 580 1
= 754 755
= 753 1
+ 304 603
+ 514 758
+ 355 627
+ 581 760
+ 581 1
= 761 762
+ 290 1
+ 355 764
+ 355 1
+ 290 766
= 765 767
* 295 414
+ 769 8
+ 769 1
+ 5 771
= 770 772
all 773
spec 34 304 324
spec 774 293 775
spec 768 519 776
refl 759
law 778
subst 763 758 521 777 779
+ 355 762
+ 581 766
= 781 782
spec 774 514 775
spec 783 603 784
subst 757 759 522 780 785
refl 752
law 787
subst 756 751 522 786 788
+ 355 755
+ 580 766
= 790 791
spec 774 513 775
spec 792 604 793
subst 750 752 523 789 794
refl 745
law 796
subst 749 744 523 795 797
+ 355 748
+ 579 766
= 799 800
spec 774 512 775
spec 801 605 802
subst 743 745 524 798 803
refl 738
law 805
subst 742 737 524 804 806
+ 355 741
+ 578 766
= 808 809
spec 774 511 775
spec 810 606 811
subst 736 738 525 807 812
refl 731
law 814
subst 735 730 525 813 815
+ 355 734
+ 577 766
= 817 818
spec 774 510 775
spec 819 607 820
subst 729 731 526 816 821
refl 724
law 823
subst 728 723 526 822 824
+ 355 727
+ 576 766
= 826 827
spec 774 509 775
spec 828 608 829
subst 722 724 527 825 830
refl 717
law 832
subst 721 716 527 831 833
+ 355 720
+ 575 766
= 835 836
spec 774 508 775
spec 837 609 838
subst 715 717 528 834 839
refl 710
law 841
subst 714 709 528 840 842
+ 355 713
+ 514 766
= 844 845
spec 774 507 775
spec 846 610 847
subst 708 710 529 843 848
refl 703
law 850
subst 707 702 529 849 851
+ 355 706
+ 574 766
= 853 854
spec 774 506 775
spec 855 611 856
subst 701 703 530 852 857
refl 696
law 859
subst 700 695 530 858 860
+ 355 699
+ 573 766
= 862 863
spec 774 505 775
spec 864 612 865
subst 694 696 531 861 866
refl 689
law 868
subst 693 688 531 867 869
+ 355 692
+ 572 766
= 871 872
spec 774 504 775
spec 873 613 874
subst 687 689 532 870 875
refl 682
law 877
subst 686 681 532 876 878
+ 355 685
+ 510 766
= 880 881
spec 774 503 775
spec 882 614 883
subst 680 682 533 879 884
refl 675
law 886
subst 679 674 533 885 887
+ 355 678
+ 571 766
= 889 890
spec 774 502 775
spec 891 615 892
subst 673 675 534 888 893
refl 668
law 895
subst 672 667 534 894 896
+ 355 671
+ 569 766
= 898 899
spec 774 500 775
spec 900 616 901
subst 666 668 535 897 902
refl 661
law 904
subst 665 660 535 903 905
+ 355 664
+ 568 766
= 907 908
spec 774 498 775
spec 909 617 910
subst 659 661 536 906 911
refl 654
law 913
subst 658 653 536 912 914
+ 355 657
+ 506 766
= 916 917
spec 774 496 775
spec 918 618 919
subst 652 654 537 915 920
refl 648
law 922
subst 651 647 537 921 923
+ 355 8
+ 5 766
= 925 926
spec 774 1 775
spec 927 619 928
subst 646 648 538 924 929
+ 543 563
+ 304 931
+ 566 600
+ 355 933
= 934 766
= 933 1
+ 293 518
+ 514 937
+ 513 938
+ 512 939
+ 511 940
+ 510 941
+ 509 942
+ 508 943
+ 507 944
+ 506 945
+ 505 946
+ 504 947
+ 503 948
+ 502 949
+ 500 950
+ 498 951
+ 496 952
+ 1 953
+ 305 954
+ 290 625
+ 581 956
+ 580 957
+ 579 958
+ 578 959
+ 577 960
+ 576 961
+ 575 962
+ 514 963
+ 574 964
+ 573 965
+ 572 966
+ 510 967
+ 571 968
+ 569 969
+ 568 970
+ 506 971
+ 5 972
+ 356 973
= 974 1
+ 305 953
+ 1 976
+ 356 972
+ 5 978
= 979 8
= 978 1
+ 305 952
+ 496 982
+ 356 971
+ 506 984
= 985 657
= 984 1
+ 305 951
+ 498 988
+ 356 970
+ 568 990
= 991 664
= 990 1
+ 305 950
+ 500 994
+ 356 969
+ 569 996
= 997 671
= 996 1
+ 305 949
+ 502 1000
+ 356 968
+ 571 1002
= 1003 678
= 1002 1
+ 305 948
+ 503 1006
+ 356 967
+ 510 1008
= 1009 685
= 1008 1
+ 305 947
+ 504 1012
+ 356 966
+ 572 1014
= 1015 692
= 1014 1
+ 305 946
+ 505 1018
+ 356 965
+ 573 1020
= 1021 699
= 1020 1
+ 305 945
+ 506 1024
+ 356 964
+ 574 1026
= 1027 706
= 1026 1
+ 305 944
+ 507 1030
+ 356 963
+ 514 1032
= 1033 713
= 1032 1
+ 305 943
+ 508 1036
+ 356 962
+ 575 1038
= 1039 720
= 1038 1
+ 305 942
+ 509 1042
+ 356 961
+ 576 1044
= 1045 727
= 1044 1
+ 305 941
+ 510 1048
+ 356 960
+ 577 1050
= 1051 734
= 1050 1
+ 305 940
+ 511 1054
+ 356 959
+ 578 1056
= 1057 741
= 1056 1
+ 305 939
+ 512 1060
+ 356 958
+ 579 1062
= 1063 748
= 1062 1
+ 305 938
+ 513 1066
+ 356 957
+ 580 1068
= 1069 755
= 1068 1
+ 305 937
+ 514 1072
+ 356 956
+ 581 1074
= 1075 762
+ 356 764
+ 356 1
+ 290 1078
= 1077 1079
* 298 347
+ 1081 8
+ 1081 1
+ 5 1083
= 1082 1084
all 1085
spec 34 305 324
spec 1086 293 1087
spec 1080 518 1088
refl 1073
law 1090
subst 1076 1072 603 1089 1091
+ 356 762
+ 581 1078
= 1093 1094
spec 1086 514 1087
spec 1095 937 1096
subst 1071 1073 604 1092 1097
refl 1067
law 1099
subst 1070 1066 604 1098 1100
+ 356 755
+ 580 1078
= 1102 1103
spec 1086 513 1087
spec 1104 938 1105
subst 1065 1067 605 1101 1106
refl 1061
law 1108
subst 1064 1060 605 1107 1109
+ 356 748
+ 579 1078
= 1111 1112
spec 1086 512 1087
spec 1113 939 1114
subst 1059 1061 606 1110 1115
refl 1055
law 1117
subst 1058 1054 606 1116 1118
+ 356 741
+ 578 1078
= 1120 1121
spec 1086 511 1087
spec 1122 940 1123
subst 1053 1055 607 1119 1124
refl 1049
law 1126
subst 1052 1048 607 1125 1127
+ 356 734
+ 577 1078
= 1129 1130
spec 1086 510 1087
spec 1131 941 1132
subst 1047 1049 608 1128 1133
refl 1043
law 1135
subst 1046 1042 608 1134 1136
+ 356 727
+ 576 1078
= 1138 1139
spec 1086 509 1087
spec 1140 942 1141
subst 1041 1043 609 1137 1142
refl 1037
law 1144
subst 1040 1036 609 1143 1145
+ 356 720
+ 575 1078
= 1147 1148
spec 1086 508 1087
spec 1149 943 1150
subst 1035 1037 610 1146 1151
refl 1031
law 1153
subst 1034 1030 610 1152 1154
+ 356 713
+ 514 1078
= 1156 1157
spec 1086 507 1087
spec 1158 944 1159
subst 1029 1031 611 1155 1160
refl 1025
law 1162
subst 1028 1024 611 1161 1163
+ 356 706
+ 574 1078
= 1165 1166
spec 1086 506 1087
spec 1167 945 1168
subst 1023 1025 612 1164 1169
refl 1019
law 1171
subst 1022 1018 612 1170 1172
+ 356 699
+ 573 1078
= 1174 1175
spec 1086 505 1087
spec 1176 946 1177
subst 1017 1019 613 1173 1178
refl 1013
law 1180
subst 1016 1012 613 1179 1181
+ 356 692
+ 572 1078
= 1183 1184
spec 1086 504 1087
spec 1185 947 1186
subst 1011 1013 614 1182 1187
refl 1007
law 1189
subst 1010 1006 614 1188 1190
+ 356 685
+ 510 1078
= 1192 1193
spec 1086 503 1087
spec 1194 948 1195
subst 1005 1007 615 1191 1196
refl 1001
law 1198
subst 1004 1000 615 1197 1199
+ 356 678
+ 571 1078
= 1201 1202
spec 1086 502 1087
spec 1203 949 1204
subst 999 1001 616 1200 1205
refl 995
law 1207
subst 998 994 616 1206 1208
+ 356 671
+ 569 1078
= 1210 1211
spec 1086 500 1087
spec 1212 950 1213
subst 993 995 617 1209 1214
refl 989
law 1216
subst 992 988 617 1215 1217
+ 356 664
+ 568 1078
= 1219 1220
spec 1086 498 1087
spec 1221 951 1222
subst 987 989 618 1218 1223
refl 983
law 1225
subst 986 982 618 1224 1226
+ 356 657
+ 506 1078
= 1228 1229
spec 1086 496 1087
spec 1230 952 1231
subst 981 983 619 1227 1232
refl 977
law 1234
subst 980 976 619 1233 1235
+ 356 8
+ 5 1078
= 1237 1238
spec 1086 1 1087
spec 1239 953 1240
subst 975 977 620 1236 1241
+ 542 563
+ 305 1243
+ 565 600
+ 356 1245
= 1246 1078
= 1245 1
+ 290 516
+ 293 1249
+ 514 1250
+ 513 1251
+ 512 1252
+ 511 1253
+ 510 1254
+ 509 1255
+ 508 1256
+ 507 1257
+ 506 1258
+ 505 1259
+ 504 1260
+ 503 1261
+ 502 1262
+ 500 1263
+ 498 1264
+ 496 1265
+ 1 1266
+ 308 1267
+ 348 623
+ 290 1269
+ 581 1270
+ 580 1271
+ 579 1272
+ 578 1273
+ 577 1274
+ 576 1275
+ 575 1276
+ 514 1277
+ 574 1278
+ 573 1279
+ 572 1280
+ 510 1281
+ 571 1282
+ 569 1283
+ 568 1284
+ 506 1285
+ 5 1286
+ 307 1287
= 1288 1
+ 308 1266
+ 1 1290
+ 307 1286
+ 5 1292
= 1293 8
= 1292 1
+ 308 1265
+ 496 1296
+ 307 1285
+ 506 1298
= 1299 657
= 1298 1
+ 308 1264
+ 498 1302
+ 307 1284
+ 568 1304
= 1305 664
= 1304 1
+ 308 1263
+ 500 1308
+ 307 1283
+ 569 1310
= 1311 671
= 1310 1
+ 308 1262
+ 502 1314
+ 307 1282
+ 571 1316
= 1317 678
= 1316 1
+ 308 1261
+ 503 1320
+ 307 1281
+ 510 1322
= 1323 685
= 1322 1
+ 308 1260
+ 504 1326
+ 307 1280
+ 572 1328
= 1329 692
= 1328 1
+ 308 1259
+ 505 1332
+ 307 1279
+ 573 1334
= 1335 699
= 1334 1
+ 308 1258
+ 506 1338
+ 307 1278
+ 574 1340
= 1341 706
= 1340 1
+ 308 1257
+ 507 1344
+ 307 1277
+ 514 1346
= 1347 713
= 1346 1
+ 308 1256
+ 508 1350
+ 307 1276
+ 575 1352
= 1353 720
= 1352 1
+ 308 1255
+ 509 1356
+ 307 1275
+ 576 1358
= 1359 727
= 1358 1
+ 308 1254
+ 510 1362
+ 307 1274
+ 577 1364
= 1365 734
= 1364 1
+ 308 1253
+ 511 1368
+ 307 1273
+ 578 1370
= 1371 741
= 1370 1
+ 308 1252
+ 512 1374
+ 307 1272
+ 579 1376
= 1377 748
= 1376 1
+ 308 1251
+ 513 1380
+ 307 1271
+ 580 1382
= 1383 755
= 1382 1
+ 308 1250
+ 514 1386
+ 307 1270
+ 581 1388
= 1389 762
= 1388 1
+ 308 1249
+ 293 1392
+ 307 1269
+ 290 1394
= 1395 764
+ 348 1
+ 307 1397
+ 307 1
+ 348 1399
= 1398 1400
+ 358 8
+ 358 1
+ 5 1403
= 1402 1404
all 1405
spec 34 308 324
spec 1406 290 1407
spec 1401 516 1408
refl 1393
law 1410
subst 1396 1392 518 1409 1411
+ 307 764
+ 290 1399
= 1413 1414
spec 1406 293 1407
spec 1415 1249 1416
subst 1391 1393 937 1412 1417
refl 1387
law 1419
subst 1390 1386 937 1418 1420
+ 307 762
+ 581 1399
= 1422 1423
spec 1406 514 1407
spec 1424 1250 1425
subst 1385 1387 938 1421 1426
refl 1381
law 1428
subst 1384 1380 938 1427 1429
+ 307 755
+ 580 1399
= 1431 1432
spec 1406 513 1407
spec 1433 1251 1434
subst 1379 1381 939 1430 1435
refl 1375
law 1437
subst 1378 1374 939 1436 1438
+ 307 748
+ 579 1399
= 1440 1441
spec 1406 512 1407
spec 1442 1252 1443
subst 1373 1375 940 1439 1444
refl 1369
law 1446
subst 1372 1368 940 1445 1447
+ 307 741
+ 578 1399
= 1449 1450
spec 1406 511 1407
spec 1451 1253 1452
subst 1367 1369 941 1448 1453
refl 1363
law 1455
subst 1366 1362 941 1454 1456
+ 307 734
+ 577 1399
= 1458 1459
spec 1406 510 1407
spec 1460 1254 1461
subst 1361 1363 942 1457 1462
refl 1357
law 1464
subst 1360 1356 942 1463 1465
+ 307 727
+ 576 1399
= 1467 1468
spec 1406 509 1407
spec 1469 1255 1470
subst 1355 1357 943 1466 1471
refl 1351
law 1473
subst 1354 1350 943 1472 1474
+ 307 720
+ 575 1399
= 1476 1477
spec 1406 508 1407
spec 1478 1256 1479
subst 1349 1351 944 1475 1480
refl 1345
law 1482
subst 1348 1344 944 1481 1483
+ 307 713
+ 514 1399
= 1485 1486
spec 1406 507 1407
spec 1487 1257 1488
subst 1343 1345 945 1484 1489
refl 1339
law 1491
subst 1342 1338 945 1490 1492
+ 307 706
+ 574 1399
= 1494 1495
spec 1406 506 1407
spec 1496 1258 1497
subst 1337 1339 946 1493 1498
refl 1333
law 1500
subst 1336 1332 946 1499 1501
+ 307 699
+ 573 1399
= 1503 1504
spec 1406 505 1407
spec 1505 1259 1506
subst 1331 1333 947 1502 1507
refl 1327
law 1509
subst 1330 1326 947 1508 1510
+ 307 692
+ 572 1399
= 1512 1513
spec 1406 504 1407
spec 1514 1260 1515
subst 1325 1327 948 1511 1516
refl 1321
law 1518
subst 1324 1320 948 1517 1519
+ 307 685
+ 510 1399
= 1521 1522
spec 1406 503 1407
spec 1523 1261 1524
subst 1319 1321 949 1520 1525
refl 1315
law 1527
subst 1318 1314 949 1526 1528
+ 307 678
+ 571 1399
= 1530 1531
spec 1406 502 1407
spec 1532 1262 1533
subst 1313 1315 950 1529 1534
refl 1309
law 1536
subst 1312 1308 950 1535 1537
+ 307 671
+ 569 1399
= 1539 1540
spec 1406 500 1407
spec 1541 1263 1542
subst 1307 1309 951 1538 1543
refl 1303
law 1545
subst 1306 1302 951 1544 1546
+ 307 664
+ 568 1399
= 1548 1549
spec 1406 498 1407
spec 1550 1264 1551
subst 1301 1303 952 1547 1552
refl 1297
law 1554
subst 1300 1296 952 1553 1555
+ 307 657
+ 506 1399
= 1557 1558
spec 1406 496 1407
spec 1559 1265 1560
subst 1295 1297 953 1556 1561
refl 1291
law 1563
subst 1294 1290 953 1562 1564
+ 307 8
+ 5 1399
= 1566 1567
spec 1406 1 1407
spec 1568 1266 1569
subst 1289 1291 954 1565 1570
+ 307 563
+ 308 1572
+ 358 600
+ 307 1574
= 1575 1399
= 1574 1
+ 307 562
+ 1 1578
+ 358 599
+ 5 1580
= 1581 8
= 1580 1
+ 307 561
+ 496 1584
+ 358 598
+ 506 1586
= 1587 657
= 1586 1
+ 307 560
+ 498 1590
+ 358 597
+ 568 1592
= 1593 664
= 1592 1
+ 307 559
+ 500 1596
+ 358 596
+ 569 1598
= 1599 671
= 1598 1
+ 307 558
+ 502 1602
+ 358 595
+ 571 1604
= 1605 678
= 1604 1
+ 307 557
+ 503 1608
+ 358 594
+ 510 1610
= 1611 685
= 1610 1
+ 307 556
+ 504 1614
+ 358 593
+ 572 1616
= 1617 692
= 1616 1
+ 307 555
+ 505 1620
+ 358 592
+ 573 1622
= 1623 699
= 1622 1
+ 307 554
+ 506 1626
+ 358 591
+ 574 1628
= 1629 706
= 1628 1
+ 307 553
+ 507 1632
+ 358 590
+ 514 1634
= 1635 713
= 1634 1
+ 307 552
+ 508 1638
+ 358 589
+ 575 1640
= 1641 720
= 1640 1
+ 307 551
+ 509 1644
+ 358 588
+ 576 1646
= 1647 727
= 1646 1
+ 307 550
+ 510 1650
+ 358 587
+ 577 1652
= 1653 734
= 1652 1
+ 307 549
+ 511 1656
+ 358 586
+ 578 1658
= 1659 741
= 1658 1
+ 307 548
+ 512 1662
+ 358 585
+ 579 1664
= 1665 748
= 1664 1
+ 307 547
+ 513 1668
+ 358 584
+ 580 1670
= 1671 755
= 1670 1
+ 307 546
+ 514 1674
+ 358 583
+ 581 1676
= 1677 762
= 1676 1
+ 307 545
+ 293 1680
+ 358 582
+ 290 1682
= 1683 764
= 1682 1
+ 307 301
+ 290 1686
+ 358 352
+ 348 1688
= 1689 1397
= 1688 1
+ 307 300
+ 297 1692
+ 358 351
+ 350 1694
+ 350 1
= 1695 1696
+ 1 358
= 1403 1698
spec 15 307 324
spec 1699 300 1700
refl 1693
law 1702
subst 1697 1692 515 1701 1703
+ 358 1696
+ 350 1403
= 1705 1706
* 296 289
+ 1708 8
+ 1708 1
+ 5 1710
= 1709 1711
all 1712
spec 34 307 324
spec 1713 297 1714
spec 1707 300 1715
subst 1691 1693 516 1704 1716
refl 1687
law 1718
subst 1690 1686 516 1717 1719
+ 358 1397
+ 348 1403
= 1721 1722
spec 1713 290 1714
spec 1723 301 1724
subst 1685 1687 1249 1720 1725
refl 1681
law 1727
subst 1684 1680 1249 1726 1728
+ 358 764
+ 290 1403
= 1730 1731
spec 1713 293 1714
spec 1732 545 1733
subst 1679 1681 1250 1729 1734
refl 1675
law 1736
subst 1678 1674 1250 1735 1737
+ 358 762
+ 581 1403
= 1739 1740
spec 1713 514 1714
spec 1741 546 1742
subst 1673 1675 1251 1738 1743
refl 1669
law 1745
subst 1672 1668 1251 1744 1746
+ 358 755
+ 580 1403
= 1748 1749
spec 1713 513 1714
spec 1750 547 1751
subst 1667 1669 1252 1747 1752
refl 1663
law 1754
subst 1666 1662 1252 1753 1755
+ 358 748
+ 579 1403
= 1757 1758
spec 1713 512 1714
spec 1759 548 1760
subst 1661 1663 1253 1756 1761
refl 1657
law 1763
subst 1660 1656 1253 1762 1764
+ 358 741
+ 578 1403
= 1766 1767
spec 1713 511 1714
spec 1768 549 1769
subst 1655 1657 1254 1765 1770
refl 1651
law 1772
subst 1654 1650 1254 1771 1773
+ 358 734
+ 577 1403
= 1775 1776
spec 1713 510 1714
spec 1777 550 1778
subst 1649 1651 1255 1774 1779
refl 1645
law 1781
subst 1648 1644 1255 1780 1782
+ 358 727
+ 576 1403
= 1784 1785
spec 1713 509 1714
spec 1786 551 1787
subst 1643 1645 1256 1783 1788
refl 1639
law 1790
subst 1642 1638 1256 1789 1791
+ 358 720
+ 575 1403
= 1793 1794
spec 1713 508 1714
spec 1795 552 1796
subst 1637 1639 1257 1792 1797
refl 1633
law 1799
subst 1636 1632 1257 1798 1800
+ 358 713
+ 514 1403
= 1802 1803
spec 1713 507 1714
spec 1804 553 1805
subst 1631 1633 1258 1801 1806
refl 1627
law 1808
subst 1630 1626 1258 1807 1809
+ 358 706
+ 574 1403
= 1811 1812
spec 1713 506 1714
spec 1813 554 1814
subst 1625 1627 1259 1810 1815
refl 1621
law 1817
subst 1624 1620 1259 1816 1818
+ 358 699
+ 573 1403
= 1820 1821
spec 1713 505 1714
spec 1822 555 1823
subst 1619 1621 1260 1819 1824
refl 1615
law 1826
subst 1618 1614 1260 1825 1827
+ 358 692
+ 572 1403
= 1829 1830
spec 1713 504 1714
spec 1831 556 1832
subst 1613 1615 1261 1828 1833
refl 1609
law 1835
subst 1612 1608 1261 1834 1836
+ 358 685
+ 510 1403
= 1838 1839
spec 1713 503 1714
spec 1840 557 1841
subst 1607 1609 1262 1837 1842
refl 1603
law 1844
subst 1606 1602 1262 1843 1845
+ 358 678
+ 571 1403
= 1847 1848
spec 1713 502 1714
spec 1849 558 1850
subst 1601 1603 1263 1846 1851
refl 1597
law 1853
subst 1600 1596 1263 1852 1854
+ 358 671
+ 569 1403
= 1856 1857
spec 1713 500 1714
spec 1858 559 1859
subst 1595 1597 1264 1855 1860
refl 1591
law 1862
subst 1594 1590 1264 1861 1863
+ 358 664
+ 568 1403
= 1865 1866
spec 1713 498 1714
spec 1867 560 1868
subst 1589 1591 1265 1864 1869
refl 1585
law 1871
subst 1588 1584 1265 1870 1872
+ 358 657
+ 506 1403
= 1874 1875
spec 1713 496 1714
spec 1876 561 1877
subst 1583 1585 1266 1873 1878
refl 1579
law 1880
subst 1582 1578 1266 1879 1881
spec 1713 1 1714
spec 1405 562 1883
subst 1577 1579 1267 1882 1884
refl 1573
law 1886
subst 1576 1572 1267 1885 1887
+ 565 1
+ 307 1403
= 1889 1890
+ 358 5
+ 1892 1
= 1893 1402
all 1894
spec 23 308 324
spec 1895 307 1896
spec 1891 563 1897
subst 1248 1573 1268 1888 1898
subst 1248 1268 954 1571 1899
refl 1244
law 1901
subst 1247 1243 954 1900 1902
+ 566 1
+ 356 1889
= 1904 1905
+ 1081 5
+ 1907 1
= 1908 1082
all 1909
spec 23 305 324
spec 1910 542 1911
spec 1906 563 1912
subst 936 1244 955 1903 1913
subst 936 955 620 1242 1914
refl 932
law 1916
subst 935 931 620 1915 1917
+ 567 1
+ 355 1904
= 1919 1920
+ 769 5
+ 1922 1
= 1923 770
all 1924
spec 23 304 324
spec 1925 543 1926
spec 1921 563 1927
subst 602 932 621 1918 1928
subst 602 621 538 930 1929
+ 544 392
+ 567 487
= 1932 1919
= 487 1
+ 513 546
+ 512 1935
+ 510 1936
+ 507 1937
+ 506 1938
+ 503 1939
+ 500 1940
+ 498 1941
+ 511 514
+ 509 1943
+ 508 1944
+ 505 1945
+ 504 1946
+ 502 1947
+ 496 1948
+ 1 1949
+ 1942 1950
+ 580 583
+ 579 1952
+ 577 1953
+ 514 1954
+ 574 1955
+ 510 1956
+ 569 1957
+ 568 1958
+ 578 581
+ 576 1960
+ 575 1961
+ 573 1962
+ 572 1963
+ 571 1964
+ 506 1965
+ 5 1966
+ 1959 1967
= 1968 1
+ 496 560
+ 1 1970
+ 498 1971
+ 506 597
+ 5 1973
+ 568 1974
= 1975 1
+ 498 1970
+ 1 1977
+ 568 1973
+ 5 1979
= 1980 8
+ 568 657
+ 506 664
= 1982 1983
* 109 356
+ 1985 8
+ 1985 1
+ 5 1987
= 1986 1988
all 1989
spec 34 498 324
spec 1990 496 1991
spec 1984 560 1992
refl 1978
law 1994
subst 1981 1977 562 1993 1995
+ 568 8
+ 5 664
= 1997 1998
spec 1990 1 1991
spec 1999 1970 2000
subst 1976 1978 563 1996 2001
+ 1941 1950
+ 498 2003
+ 1958 1967
+ 568 2005
= 2006 664
= 2005 1
+ 496 559
+ 1 2009
+ 500 2010
+ 506 596
+ 5 2012
+ 569 2013
= 2014 1
+ 500 2009
+ 1 2016
+ 569 2012
+ 5 2018
= 2019 8
+ 569 657
+ 506 671
= 2021 2022
* 109 350
+ 2024 8
+ 2024 1
+ 5 2026
= 2025 2027
all 2028
spec 34 500 324
spec 2029 496 2030
spec 2023 559 2031
refl 2017
law 2033
subst 2020 2016 1970 2032 2034
+ 569 8
+ 5 671
= 2036 2037
spec 2029 1 2030
spec 2038 2009 2039
subst 2015 2017 1971 2035 2040
+ 1940 1950
+ 500 2042
+ 1957 1967
+ 569 2044
= 2045 671
= 2044 1
+ 502 557
+ 496 2048
+ 1 2049
+ 503 2050
+ 571 594
+ 506 2052
+ 5 2053
+ 510 2054
= 2055 1
+ 503 2049
+ 1 2057
+ 510 2053
+ 5 2059
= 2060 8
= 2059 1
+ 503 2048
+ 496 2063
+ 510 2052
+ 506 2065
= 2066 657
+ 510 678
+ 571 685
= 2068 2069
+ 577 8
+ 5 734
= 2071 2072
all 2073
spec 34 503 324
spec 2074 502 2075
spec 2070 557 2076
refl 2064
law 2078
subst 2067 2063 559 2077 2079
+ 510 657
+ 506 685
= 2081 2082
spec 2074 496 2075
spec 2083 2048 2084
subst 2062 2064 2009 2080 2085
refl 2058
law 2087
subst 2061 2057 2009 2086 2088
+ 510 8
+ 5 685
= 2090 2091
spec 2074 1 2075
spec 2092 2049 2093
subst 2056 2058 2010 2089 2094
+ 1939 1950
+ 503 2096
+ 1956 1967
+ 510 2098
= 2099 685
= 2098 1
+ 505 554
+ 504 2102
+ 502 2103
+ 496 2104
+ 1 2105
+ 506 2106
+ 573 591
+ 572 2108
+ 571 2109
+ 506 2110
+ 5 2111
+ 574 2112
= 2113 1
+ 506 2105
+ 1 2115
+ 574 2111
+ 5 2117
= 2118 8
= 2117 1
+ 506 2104
+ 496 2121
+ 574 2110
+ 506 2123
= 2124 657
= 2123 1
+ 506 2103
+ 502 2127
+ 574 2109
+ 571 2129
= 2130 678
= 2129 1
+ 506 2102
+ 504 2133
+ 574 2108
+ 572 2135
= 2136 692
+ 574 699
+ 573 706
= 2138 2139
* 298 289
* 124 2141
+ 2142 8
+ 2142 1
+ 5 2144
= 2143 2145
all 2146
spec 34 506 324
spec 2147 505 2148
spec 2140 554 2149
refl 2134
law 2151
subst 2137 2133 556 2150 2152
+ 574 692
+ 572 706
= 2154 2155
spec 2147 504 2148
spec 2156 2102 2157
subst 2132 2134 557 2153 2158
refl 2128
law 2160
subst 2131 2127 557 2159 2161
+ 574 678
+ 571 706
= 2163 2164
spec 2147 502 2148
spec 2165 2103 2166
subst 2126 2128 2048 2162 2167
refl 2122
law 2169
subst 2125 2121 2048 2168 2170
+ 574 657
+ 506 706
= 2172 2173
spec 2147 496 2148
spec 2174 2104 2175
subst 2120 2122 2049 2171 2176
refl 2116
law 2178
subst 2119 2115 2049 2177 2179
+ 574 8
+ 5 706
= 2181 2182
spec 2147 1 2148
spec 2183 2105 2184
subst 2114 2116 2050 2180 2185
+ 1938 1950
+ 506 2187
+ 1955 1967
+ 574 2189
= 2190 706
= 2189 1
+ 505 553
+ 504 2193
+ 502 2194
+ 496 2195
+ 1 2196
+ 507 2197
+ 573 590
+ 572 2199
+ 571 2200
+ 506 2201
+ 5 2202
+ 514 2203
= 2204 1
+ 507 2196
+ 1 2206
+ 514 2202
+ 5 2208
= 2209 8
= 2208 1
+ 507 2195
+ 496 2212
+ 514 2201
+ 506 2214
= 2215 657
= 2214 1
+ 507 2194
+ 502 2218
+ 514 2200
+ 571 2220
= 2221 678
= 2220 1
+ 507 2193
+ 504 2224
+ 514 2199
+ 572 2226
= 2227 692
+ 514 699
+ 573 713
= 2229 2230
+ 581 8
+ 5 762
= 2232 2233
all 2234
spec 34 507 324
spec 2235 505 2236
spec 2231 553 2237
refl 2225
law 2239
subst 2228 2224 2102 2238 2240
+ 514 692
+ 572 713
= 2242 2243
spec 2235 504 2236
spec 2244 2193 2245
subst 2223 2225 2103 2241 2246
refl 2219
law 2248
subst 2222 2218 2103 2247 2249
+ 514 678
+ 571 713
= 2251 2252
spec 2235 502 2236
spec 2253 2194 2254
subst 2217 2219 2104 2250 2255
refl 2213
law 2257
subst 2216 2212 2104 2256 2258
+ 514 657
+ 506 713
= 2260 2261
spec 2235 496 2236
spec 2262 2195 2263
subst 2211 2213 2105 2259 2264
refl 2207
law 2266
subst 2210 2206 2105 2265 2267
+ 514 8
+ 5 713
= 2269 2270
spec 2235 1 2236
spec 2271 2196 2272
subst 2205 2207 2106 2268 2273
+ 1937 1950
+ 507 2275
+ 1954 1967
+ 514 2277
= 2278 713
= 2277 1
+ 509 550
+ 508 2281
+ 505 2282
+ 504 2283
+ 502 2284
+ 496 2285
+ 1 2286
+ 510 2287
+ 576 587
+ 575 2289
+ 573 2290
+ 572 2291
+ 571 2292
+ 506 2293
+ 5 2294
+ 577 2295
= 2296 1
+ 510 2286
+ 1 2298
+ 577 2294
+ 5 2300
= 2301 8
= 2300 1
+ 510 2285
+ 496 2304
+ 577 2293
+ 506 2306
= 2307 657
= 2306 1
+ 510 2284
+ 502 2310
+ 577 2292
+ 571 2312
= 2313 678
= 2312 1
+ 510 2283
+ 504 2316
+ 577 2291
+ 572 2318
= 2319 692
= 2318 1
+ 510 2282
+ 505 2322
+ 577 2290
+ 573 2324
= 2325 699
= 2324 1
+ 510 2281
+ 508 2328
+ 577 2289
+ 575 2330
= 2331 720
+ 577 727
+ 576 734
= 2333 2334
* 291 2141
+ 2336 8
+ 2336 1
+ 5 2338
= 2337 2339
all 2340
spec 34 510 324
spec 2341 509 2342
spec 2335 550 2343
refl 2329
law 2345
subst 2332 2328 552 2344 2346
+ 577 720
+ 575 734
= 2348 2349
spec 2341 508 2342
spec 2350 2281 2351
subst 2327 2329 553 2347 2352
refl 2323
law 2354
subst 2326 2322 553 2353 2355
+ 577 699
+ 573 734
= 2357 2358
spec 2341 505 2342
spec 2359 2282 2360
subst 2321 2323 2193 2356 2361
refl 2317
law 2363
subst 2320 2316 2193 2362 2364
+ 577 692
+ 572 734
= 2366 2367
spec 2341 504 2342
spec 2368 2283 2369
subst 2315 2317 2194 2365 2370
refl 2311
law 2372
subst 2314 2310 2194 2371 2373
+ 577 678
+ 571 734
= 2375 2376
spec 2341 502 2342
spec 2377 2284 2378
subst 2309 2311 2195 2374 2379
refl 2305
law 2381
subst 2308 2304 2195 2380 2382
+ 577 657
+ 506 734
= 2384 2385
spec 2341 496 2342
spec 2386 2285 2387
subst 2303 2305 2196 2383 2388
refl 2299
law 2390
subst 2302 2298 2196 2389 2391
spec 2341 1 2342
spec 2073 2286 2393
subst 2297 2299 2197 2392 2394
+ 1936 1950
+ 510 2396
+ 1953 1967
+ 577 2398
= 2399 734
= 2398 1
+ 511 548
+ 509 2402
+ 508 2403
+ 505 2404
+ 504 2405
+ 502 2406
+ 496 2407
+ 1 2408
+ 512 2409
+ 578 585
+ 576 2411
+ 575 2412
+ 573 2413
+ 572 2414
+ 571 2415
+ 506 2416
+ 5 2417
+ 579 2418
= 2419 1
+ 512 2408
+ 1 2421
+ 579 2417
+ 5 2423
= 2424 8
= 2423 1
+ 512 2407
+ 496 2427
+ 579 2416
+ 506 2429
= 2430 657
= 2429 1
+ 512 2406
+ 502 2433
+ 579 2415
+ 571 2435
= 2436 678
= 2435 1
+ 512 2405
+ 504 2439
+ 579 2414
+ 572 2441
= 2442 692
= 2441 1
+ 512 2404
+ 505 2445
+ 579 2413
+ 573 2447
= 2448 699
= 2447 1
+ 512 2403
+ 508 2451
+ 579 2412
+ 575 2453
= 2454 720
= 2453 1
+ 512 2402
+ 509 2457
+ 579 2411
+ 576 2459
= 2460 727
+ 579 741
+ 578 748
= 2462 2463
* 288 356
+ 2465 8
+ 2465 1
+ 5 2467
= 2466 2468
all 2469
spec 34 512 324
spec 2470 511 2471
spec 2464 548 2472
refl 2458
law 2474
subst 2461 2457 550 2473 2475
+ 579 727
+ 576 748
= 2477 2478
spec 2470 509 2471
spec 2479 2402 2480
subst 2456 2458 2281 2476 2481
refl 2452
law 2483
subst 2455 2451 2281 2482 2484
+ 579 720
+ 575 748
= 2486 2487
spec 2470 508 2471
spec 2488 2403 2489
subst 2450 2452 2282 2485 2490
refl 2446
law 2492
subst 2449 2445 2282 2491 2493
+ 579 699
+ 573 748
= 2495 2496
spec 2470 505 2471
spec 2497 2404 2498
subst 2444 2446 2283 2494 2499
refl 2440
law 2501
subst 2443 2439 2283 2500 2502
+ 579 692
+ 572 748
= 2504 2505
spec 2470 504 2471
spec 2506 2405 2507
subst 2438 2440 2284 2503 2508
refl 2434
law 2510
subst 2437 2433 2284 2509 2511
+ 579 678
+ 571 748
= 2513 2514
spec 2470 502 2471
spec 2515 2406 2516
subst 2432 2434 2285 2512 2517
refl 2428
law 2519
subst 2431 2427 2285 2518 2520
+ 579 657
+ 506 748
= 2522 2523
spec 2470 496 2471
spec 2524 2407 2525
subst 2426 2428 2286 2521 2526
refl 2422
law 2528
subst 2425 2421 2286 2527 2529
+ 579 8
+ 5 748
= 2531 2532
spec 2470 1 2471
spec 2533 2408 2534
subst 2420 2422 2287 2530 2535
+ 1935 1950
+ 512 2537
+ 1952 1967
+ 579 2539
= 2540 748
= 2539 1
+ 511 547
+ 509 2543
+ 508 2544
+ 505 2545
+ 504 2546
+ 502 2547
+ 496 2548
+ 1 2549
+ 513 2550
+ 578 584
+ 576 2552
+ 575 2553
+ 573 2554
+ 572 2555
+ 571 2556
+ 506 2557
+ 5 2558
+ 580 2559
= 2560 1
+ 513 2549
+ 1 2562
+ 580 2558
+ 5 2564
= 2565 8
= 2564 1
+ 513 2548
+ 496 2568
+ 580 2557
+ 506 2570
= 2571 657
= 2570 1
+ 513 2547
+ 502 2574
+ 580 2556
+ 571 2576
= 2577 678
= 2576 1
+ 513 2546
+ 504 2580
+ 580 2555
+ 572 2582
= 2583 692
= 2582 1
+ 513 2545
+ 505 2586
+ 580 2554
+ 573 2588
= 2589 699
= 2588 1
+ 513 2544
+ 508 2592
+ 580 2553
+ 575 2594
= 2595 720
= 2594 1
+ 513 2543
+ 509 2598
+ 580 2552
+ 576 2600
= 2601 727
+ 580 741
+ 578 755
= 2603 2604
* 288 350
+ 2606 8
+ 2606 1
+ 5 2608
= 2607 2609
all 2610
spec 34 513 324
spec 2611 511 2612
spec 2605 547 2613
refl 2599
law 2615
subst 2602 2598 2402 2614 2616
+ 580 727
+ 576 755
= 2618 2619
spec 2611 509 2612
spec 2620 2543 2621
subst 2597 2599 2403 2617 2622
refl 2593
law 2624
subst 2596 2592 2403 2623 2625
+ 580 720
+ 575 755
= 2627 2628
spec 2611 508 2612
spec 2629 2544 2630
subst 2591 2593 2404 2626 2631
refl 2587
law 2633
subst 2590 2586 2404 2632 2634
+ 580 699
+ 573 755
= 2636 2637
spec 2611 505 2612
spec 2638 2545 2639
subst 2585 2587 2405 2635 2640
refl 2581
law 2642
subst 2584 2580 2405 2641 2643
+ 580 692
+ 572 755
= 2645 2646
spec 2611 504 2612
spec 2647 2546 2648
subst 2579 2581 2406 2644 2649
refl 2575
law 2651
subst 2578 2574 2406 2650 2652
+ 580 678
+ 571 755
= 2654 2655
spec 2611 502 2612
spec 2656 2547 2657
subst 2573 2575 2407 2653 2658
refl 2569
law 2660
subst 2572 2568 2407 2659 2661
+ 580 657
+ 506 755
= 2663 2664
spec 2611 496 2612
spec 2665 2548 2666
subst 2567 2569 2408 2662 2667
refl 2563
law 2669
subst 2566 2562 2408 2668 2670
+ 580 8
+ 5 755
= 2672 2673
spec 2611 1 2612
spec 2674 2549 2675
subst 2561 2563 2409 2671 2676
+ 546 1950
+ 513 2678
+ 583 1967
+ 580 2680
= 2681 755
= 2680 1
+ 514 545
+ 511 2684
+ 509 2685
+ 508 2686
+ 505 2687
+ 504 2688
+ 502 2689
+ 496 2690
+ 1 2691
+ 293 2692
+ 581 582
+ 578 2694
+ 576 2695
+ 575 2696
+ 573 2697
+ 572 2698
+ 571 2699
+ 506 2700
+ 5 2701
+ 290 2702
= 2703 1
+ 293 2691
+ 1 2705
+ 290 2701
+ 5 2707
= 2708 8
= 2707 1
+ 293 2690
+ 496 2711
+ 290 2700
+ 506 2713
= 2714 657
= 2713 1
+ 293 2689
+ 502 2717
+ 290 2699
+ 571 2719
= 2720 678
= 2719 1
+ 293 2688
+ 504 2723
+ 290 2698
+ 572 2725
= 2726 692
= 2725 1
+ 293 2687
+ 505 2729
+ 290 2697
+ 573 2731
= 2732 699
= 2731 1
+ 293 2686
+ 508 2735
+ 290 2696
+ 575 2737
= 2738 720
= 2737 1
+ 293 2685
+ 509 2741
+ 290 2695
+ 576 2743
= 2744 727
= 2743 1
+ 293 2684
+ 511 2747
+ 290 2694
+ 578 2749
= 2750 741
+ 290 762
+ 581 764
= 2752 2753
+ 348 8
+ 5 1397
= 2755 2756
all 2757
spec 34 293 324
spec 2758 514 2759
spec 2754 545 2760
refl 2748
law 2762
subst 2751 2747 547 2761 2763
+ 290 741
+ 578 764
= 2765 2766
spec 2758 511 2759
spec 2767 2684 2768
subst 2746 2748 2543 2764 2769
refl 2742
law 2771
subst 2745 2741 2543 2770 2772
+ 290 727
+ 576 764
= 2774 2775
spec 2758 509 2759
spec 2776 2685 2777
subst 2740 2742 2544 2773 2778
refl 2736
law 2780
subst 2739 2735 2544 2779 2781
+ 290 720
+ 575 764
= 2783 2784
spec 2758 508 2759
spec 2785 2686 2786
subst 2734 2736 2545 2782 2787
refl 2730
law 2789
subst 2733 2729 2545 2788 2790
+ 290 699
+ 573 764
= 2792 2793
spec 2758 505 2759
spec 2794 2687 2795
subst 2728 2730 2546 2791 2796
refl 2724
law 2798
subst 2727 2723 2546 2797 2799
+ 290 692
+ 572 764
= 2801 2802
spec 2758 504 2759
spec 2803 2688 2804
subst 2722 2724 2547 2800 2805
refl 2718
law 2807
subst 2721 2717 2547 2806 2808
+ 290 678
+ 571 764
= 2810 2811
spec 2758 502 2759
spec 2812 2689 2813
subst 2716 2718 2548 2809 2814
refl 2712
law 2816
subst 2715 2711 2548 2815 2817
+ 290 657
+ 506 764
= 2819 2820
spec 2758 496 2759
spec 2821 2690 2822
subst 2710 2712 2549 2818 2823
refl 2706
law 2825
subst 2709 2705 2549 2824 2826
+ 290 8
+ 5 764
= 2828 2829
spec 2758 1 2759
spec 2830 2691 2831
subst 2704 2706 2550 2827 2832
+ 545 1950
+ 293 2834
+ 582 1967
+ 290 2836
= 2837 764
= 2836 1
+ 514 301
+ 511 2840
+ 509 2841
+ 508 2842
+ 505 2843
+ 504 2844
+ 502 2845
+ 496 2846
+ 1 2847
+ 290 2848
+ 581 352
+ 578 2850
+ 576 2851
+ 575 2852
+ 573 2853
+ 572 2854
+ 571 2855
+ 506 2856
+ 5 2857
+ 348 2858
= 2859 1
+ 290 2847
+ 1 2861
+ 348 2857
+ 5 2863
= 2864 8
= 2863 1
+ 290 2846
+ 496 2867
+ 348 2856
+ 506 2869
= 2870 657
= 2869 1
+ 290 2845
+ 502 2873
+ 348 2855
+ 571 2875
= 2876 678
= 2875 1
+ 290 2844
+ 504 2879
+ 348 2854
+ 572 2881
= 2882 692
= 2881 1
+ 290 2843
+ 505 2885
+ 348 2853
+ 573 2887
= 2888 699
= 2887 1
+ 290 2842
+ 508 2891
+ 348 2852
+ 575 2893
= 2894 720
= 2893 1
+ 290 2841
+ 509 2897
+ 348 2851
+ 576 2899
= 2900 727
= 2899 1
+ 290 2840
+ 511 2903
+ 348 2850
+ 578 2905
= 2906 741
+ 348 762
+ 581 1397
= 2908 2909
+ 415 8
+ 415 1
+ 5 2912
= 2911 2913
all 2914
spec 34 290 324
spec 2915 514 2916
spec 2910 301 2917
refl 2904
law 2919
subst 2907 2903 2684 2918 2920
+ 348 741
+ 578 1397
= 2922 2923
spec 2915 511 2916
spec 2924 2840 2925
subst 2902 2904 2685 2921 2926
refl 2898
law 2928
subst 2901 2897 2685 2927 2929
+ 348 727
+ 576 1397
= 2931 2932
spec 2915 509 2916
spec 2933 2841 2934
subst 2896 2898 2686 2930 2935
refl 2892
law 2937
subst 2895 2891 2686 2936 2938
+ 348 720
+ 575 1397
= 2940 2941
spec 2915 508 2916
spec 2942 2842 2943
subst 2890 2892 2687 2939 2944
refl 2886
law 2946
subst 2889 2885 2687 2945 2947
+ 348 699
+ 573 1397
= 2949 2950
spec 2915 505 2916
spec 2951 2843 2952
subst 2884 2886 2688 2948 2953
refl 2880
law 2955
subst 2883 2879 2688 2954 2956
+ 348 692
+ 572 1397
= 2958 2959
spec 2915 504 2916
spec 2960 2844 2961
subst 2878 2880 2689 2957 2962
refl 2874
law 2964
subst 2877 2873 2689 2963 2965
+ 348 678
+ 571 1397
= 2967 2968
spec 2915 502 2916
spec 2969 2845 2970
subst 2872 2874 2690 2966 2971
refl 2868
law 2973
subst 2871 2867 2690 2972 2974
+ 348 657
+ 506 1397
= 2976 2977
spec 2915 496 2916
spec 2978 2846 2979
subst 2866 2868 2691 2975 2980
refl 2862
law 2982
subst 2865 2861 2691 2981 2983
spec 2915 1 2916
spec 2757 2847 2985
subst 2860 2862 2692 2984 2986
+ 301 1950
+ 290 2988
+ 352 1967
+ 348 2990
= 2991 1397
= 2990 1
+ 514 300
+ 511 2994
+ 509 2995
+ 508 2996
+ 505 2997
+ 504 2998
+ 502 2999
+ 496 3000
+ 1 3001
+ 297 3002
+ 581 351
+ 578 3004
+ 576 3005
+ 575 3006
+ 573 3007
+ 572 3008
+ 571 3009
+ 506 3010
+ 5 3011
+ 350 3012
= 3013 1
+ 297 3001
+ 1 3015
+ 350 3011
+ 5 3017
= 3018 8
= 3017 1
+ 297 3000
+ 496 3021
+ 350 3010
+ 506 3023
= 3024 657
= 3023 1
+ 297 2999
+ 502 3027
+ 350 3009
+ 571 3029
= 3030 678
= 3029 1
+ 297 2998
+ 504 3033
+ 350 3008
+ 572 3035
= 3036 692
= 3035 1
+ 297 2997
+ 505 3039
+ 350 3007
+ 573 3041
= 3042 699
= 3041 1
+ 297 2996
+ 508 3045
+ 350 3006
+ 575 3047
= 3048 720
= 3047 1
+ 297 2995
+ 509 3051
+ 350 3005
+ 576 3053
= 3054 727
= 3053 1
+ 297 2994
+ 511 3057
+ 350 3004
+ 578 3059
= 3060 741
+ 350 762
+ 581 1696
= 3062 3063
+ 417 8
+ 417 1
+ 5 3066
= 3065 3067
all 3068
spec 34 297 324
spec 3069 514 3070
spec 3064 300 3071
refl 3058
law 3073
subst 3061 3057 2840 3072 3074
+ 350 741
+ 578 1696
= 3076 3077
spec 3069 511 3070
spec 3078 2994 3079
subst 3056 3058 2841 3075 3080
refl 3052
law 3082
subst 3055 3051 2841 3081 3083
+ 350 727
+ 576 1696
= 3085 3086
spec 3069 509 3070
spec 3087 2995 3088
subst 3050 3052 2842 3084 3089
refl 3046
law 3091
subst 3049 3045 2842 3090 3092
+ 350 720
+ 575 1696
= 3094 3095
spec 3069 508 3070
spec 3096 2996 3097
subst 3044 3046 2843 3093 3098
refl 3040
law 3100
subst 3043 3039 2843 3099 3101
+ 350 699
+ 573 1696
= 3103 3104
spec 3069 505 3070
spec 3105 2997 3106
subst 3038 3040 2844 3102 3107
refl 3034
law 3109
subst 3037 3033 2844 3108 3110
+ 350 692
+ 572 1696
= 3112 3113
spec 3069 504 3070
spec 3114 2998 3115
subst 3032 3034 2845 3111 3116
refl 3028
law 3118
subst 3031 3027 2845 3117 3119
+ 350 678
+ 571 1696
= 3121 3122
spec 3069 502 3070
spec 3123 2999 3124
subst 3026 3028 2846 3120 3125
refl 3022
law 3127
subst 3025 3021 2846 3126 3128
+ 350 657
+ 506 1696
= 3130 3131
spec 3069 496 3070
spec 3132 3000 3133
subst 3020 3022 2847 3129 3134
refl 3016
law 3136
subst 3019 3015 2847 3135 3137
+ 350 8
+ 5 1696
= 3139 3140
spec 3069 1 3070
spec 3141 3001 3142
subst 3014 3016 2848 3138 3143
+ 300 1950
+ 297 3145
+ 351 1967
+ 350 3147
= 3148 1696
= 3147 1
+ 300 1949
+ 1 3151
+ 351 1966
+ 5 3153
= 3154 8
= 3153 1
+ 300 1948
+ 496 3157
+ 351 1965
+ 506 3159
= 3160 657
= 3159 1
+ 300 1947
+ 502 3163
+ 351 1964
+ 571 3165
= 3166 678
= 3165 1
+ 300 1946
+ 504 3169
+ 351 1963
+ 572 3171
= 3172 692
= 3171 1
+ 300 1945
+ 505 3175
+ 351 1962
+ 573 3177
= 3178 699
= 3177 1
+ 300 1944
+ 508 3181
+ 351 1961
+ 575 3183
= 3184 720
= 3183 1
+ 300 1943
+ 509 3187
+ 351 1960
+ 576 3189
= 3190 727
= 3189 1
+ 300 514
+ 511 3193
+ 351 581
+ 578 3195
= 3196 741
+ 351 1
+ 1 351
= 3198 3199
spec 15 300 324
spec 3200 514 3201
refl 3194
law 3203
subst 3197 3193 2994 3202 3204
+ 351 741
+ 578 3198
= 3206 3207
+ 418 8
+ 418 1
+ 5 3210
= 3209 3211
all 3212
spec 34 300 324
spec 3213 511 3214
spec 3208 514 3215
subst 3192 3194 2995 3205 3216
refl 3188
law 3218
subst 3191 3187 2995 3217 3219
+ 351 727
+ 576 3198
= 3221 3222
spec 3213 509 3214
spec 3223 1943 3224
subst 3186 3188 2996 3220 3225
refl 3182
law 3227
subst 3185 3181 2996 3226 3228
+ 351 720
+ 575 3198
= 3230 3231
spec 3213 508 3214
spec 3232 1944 3233
subst 3180 3182 2997 3229 3234
refl 3176
law 3236
subst 3179 3175 2997 3235 3237
+ 351 699
+ 573 3198
= 3239 3240
spec 3213 505 3214
spec 3241 1945 3242
subst 3174 3176 2998 3238 3243
refl 3170
law 3245
subst 3173 3169 2998 3244 3246
+ 351 692
+ 572 3198
= 3248 3249
spec 3213 504 3214
spec 3250 1946 3251
subst 3168 3170 2999 3247 3252
refl 3164
law 3254
subst 3167 3163 2999 3253 3255
+ 351 678
+ 571 3198
= 3257 3258
spec 3213 502 3214
spec 3259 1947 3260
subst 3162 3164 3000 3256 3261
refl 3158
law 3263
subst 3161 3157 3000 3262 3264
+ 351 657
+ 506 3198
= 3266 3267
spec 3213 496 3214
spec 3268 1948 3269
subst 3156 3158 3001 3265 3270
refl 3152
law 3272
subst 3155 3151 3001 3271 3273
+ 351 8
+ 5 3198
= 3275 3276
spec 3213 1 3214
spec 3277 1949 3278
subst 3150 3152 3002 3274 3279
refl 3146
law 3281
subst 3149 3145 3002 3280 3282
+ 352 1
+ 350 3198
= 3284 3285
+ 417 5
+ 3287 1
= 3288 3065
all 3289
spec 23 297 324
spec 3290 300 3291
spec 3286 1950 3292
subst 2993 3146 3003 3283 3293
subst 2993 3003 2848 3144 3294
refl 2989
law 3296
subst 2992 2988 2848 3295 3297
+ 582 1
+ 348 3284
= 3299 3300
+ 415 5
+ 3302 1
= 3303 2911
all 3304
spec 23 290 324
spec 3305 301 3306
spec 3301 1950 3307
subst 2839 2989 2849 3298 3308
subst 2839 2849 2692 2987 3309
refl 2835
law 3311
subst 2838 2834 2692 3310 3312
+ 583 1
+ 290 3299
= 3314 3315
+ 348 5
+ 3317 1
= 3318 2755
all 3319
spec 23 293 324
spec 3320 545 3321
spec 3316 1950 3322
subst 2683 2835 2693 3313 3323
subst 2683 2693 2550 2833 3324
refl 2679
law 3326
subst 2682 2678 2550 3325 3327
+ 1952 1
+ 580 3314
= 3329 3330
+ 2606 5
+ 3332 1
= 3333 2607
all 3334
spec 23 513 324
spec 3335 546 3336
spec 3331 1950 3337
subst 2542 2679 2551 3328 3338
subst 2542 2551 2409 2677 3339
refl 2538
law 3341
subst 2541 2537 2409 3340 3342
+ 1953 1
+ 579 3329
= 3344 3345
+ 2465 5
+ 3347 1
= 3348 2466
all 3349
spec 23 512 324
spec 3350 1935 3351
spec 3346 1950 3352
subst 2401 2538 2410 3343 3353
subst 2401 2410 2287 2536 3354
refl 2397
law 3356
subst 2400 2396 2287 3355 3357
+ 1954 1
+ 577 3344
= 3359 3360
+ 2336 5
+ 3362 1
= 3363 2337
all 3364
spec 23 510 324
spec 3365 1936 3366
spec 3361 1950 3367
subst 2280 2397 2288 3358 3368
subst 2280 2288 2197 2395 3369
refl 2276
law 3371
subst 2279 2275 2197 3370 3372
+ 1955 1
+ 514 3359
= 3374 3375
+ 581 5
+ 3377 1
= 3378 2232
all 3379
spec 23 507 324
spec 3380 1937 3381
spec 3376 1950 3382
subst 2192 2276 2198 3373 3383
subst 2192 2198 2106 2274 3384
refl 2188
law 3386
subst 2191 2187 2106 3385 3387
+ 1956 1
+ 574 3374
= 3389 3390
+ 2142 5
+ 3392 1
= 3393 2143
all 3394
spec 23 506 324
spec 3395 1938 3396
spec 3391 1950 3397
subst 2101 2188 2107 3388 3398
subst 2101 2107 2050 2186 3399
refl 2097
law 3401
subst 2100 2096 2050 3400 3402
+ 1957 1
+ 510 3389
= 3404 3405
+ 577 5
+ 3407 1
= 3408 2071
all 3409
spec 23 503 324
spec 3410 1939 3411
spec 3406 1950 3412
subst 2047 2097 2051 3403 3413
subst 2047 2051 2010 2095 3414
refl 2043
law 3416
subst 2046 2042 2010 3415 3417
+ 1958 1
+ 569 3404
= 3419 3420
+ 2024 5
+ 3422 1
= 3423 2025
all 3424
spec 23 500 324
spec 3425 1940 3426
spec 3421 1950 3427
subst 2008 2043 2011 3418 3428
subst 2008 2011 1971 2041 3429
refl 2004
law 3431
subst 2007 2003 1971 3430 3432
+ 1959 1
+ 568 3419
= 3434 3435
+ 1985 5
+ 3437 1
= 3438 1986
all 3439
spec 23 498 324
spec 3440 1941 3441
spec 3436 1950 3442
subst 1969 2004 1972 3433 3443
subst 1969 1972 563 2002 3444
+ 1942 391
+ 1959 486
= 3447 3434
= 486 1
+ 1950 0
add0 1950
law 3451
+ 1950 390
+ 1967 485
+ 1967 1
= 3454 3455
= 485 1
+ 512 513
+ 510 3458
+ 507 3459
+ 506 3460
+ 503 3461
+ 500 3462
+ 498 3463
* 3464 0
mul0 3464
law 3466
* 1 0
= 485 3468
= 463 1
+ 507 512
+ 503 3471
+ 498 3472
+ 510 513
+ 506 3474
+ 500 3475
+ 3473 3476
+ 514 579
+ 510 3478
+ 568 3479
+ 577 580
+ 574 3481
+ 569 3482
+ 3480 3483
= 3484 1
+ 3472 3476
+ 498 3486
+ 3479 3483
+ 568 3488
= 3489 664
= 3488 1
+ 500 3461
+ 503 3492
+ 510 671
+ 569 685
= 3494 3495
spec 2074 500 2075
spec 3496 3461 3497
+ 3471 3476
+ 503 3499
+ 3478 3483
+ 510 3501
= 3502 685
= 3501 1
+ 506 3459
+ 500 3505
+ 507 3506
+ 579 580
+ 577 3508
+ 574 3509
+ 569 3510
+ 514 3511
= 3512 1
+ 507 3505
+ 500 3514
+ 514 3510
+ 569 3516
= 3517 671
+ 514 706
+ 574 713
= 3519 3520
spec 2235 506 2236
spec 3521 3459 3522
refl 3515
law 3524
subst 3518 3514 3461 3523 3525
+ 514 671
+ 569 713
= 3527 3528
spec 2235 500 2236
spec 3529 3505 3530
subst 3513 3515 3492 3526 3531
+ 512 3476
+ 507 3533
+ 579 3483
+ 514 3535
= 3536 713
= 3535 1
+ 512 3475
+ 500 3539
+ 579 3482
+ 569 3541
= 3542 671
= 3541 1
+ 512 3474
+ 506 3545
+ 579 3481
+ 574 3547
= 3548 706
+ 579 734
+ 577 748
= 3550 3551
spec 2470 510 2471
spec 3552 513 3553
refl 3546
law 3555
subst 3549 3545 3459 3554 3556
+ 579 706
+ 574 748
= 3558 3559
spec 2470 506 2471
spec 3560 3474 3561
subst 3544 3546 3505 3557 3562
refl 3540
law 3564
subst 3543 3539 3505 3563 3565
+ 579 671
+ 569 748
= 3567 3568
spec 2470 500 2471
spec 3569 3475 3570
subst 3538 3540 3506 3566 3571
refl 3534
law 3573
subst 3537 3533 3506 3572 3574
+ 3478 1
+ 514 748
= 3576 3577
spec 3380 512 3381
spec 3578 3476 3579
subst 3504 3534 3507 3575 3580
subst 3504 3507 3492 3532 3581
refl 3500
law 3583
subst 3503 3499 3492 3582 3584
+ 3479 1
+ 510 3576
= 3586 3587
spec 3410 3471 3411
spec 3588 3476 3589
subst 3491 3500 3493 3585 3590
subst 3491 3493 3463 3498 3591
refl 3487
law 3593
subst 3490 3486 3463 3592 3594
+ 3480 1
+ 568 3586
= 3596 3597
spec 3440 3472 3441
spec 3598 3476 3599
subst 3485 3487 3464 3595 3600
+ 3473 341
+ 3480 462
= 3603 3596
= 462 1
* 5 299
* 17 296
* 109 296
* 124 299
+ 3608 3609
+ 3607 3610
+ 3606 3611
* 3612 288
* 109 292
* 124 292
+ 3615 497
+ 3614 3616
+ 3607 3617
* 3618 295
= 3619 1
* 3606 288
* 3611 288
+ 3621 3622
* 3607 295
* 3617 295
+ 3624 3625
= 3626 1
+ 500 3622
+ 569 3625
= 3629 671
= 3625 1
* 3607 288
* 3610 288
+ 3632 3633
* 3614 295
* 3616 295
+ 3635 3636
= 3637 1
+ 506 3633
+ 574 3636
= 3640 706
= 3636 1
* 3608 288
* 3609 288
+ 3643 3644
* 3615 295
* 497 295
+ 3646 3647
= 3648 1
+ 510 3644
+ 577 3647
= 3651 734
= 3647 1
* 299 288
* 124 3654
* 296 295
* 291 3656
* 291 1
= 3657 3658
* 296 1
* 1 296
= 3660 3661
spec 63 299 324
spec 3662 288 3663
refl 3655
law 3665
subst 3659 3654 499 3664 3666
* 497 1
* 291 3660
= 3668 3669
* 378 1
* 288 56
= 3671 3672
all 3673
spec 83 124 324
spec 3674 299 3675
spec 3670 288 3676
subst 3653 3655 513 3667 3677
refl 3650
law 3679
subst 3652 3644 513 3678 3680
+ 1 3647
= 3648 3682
= 3646 1
* 296 288
* 109 3685
* 292 295
* 124 3687
* 124 1
= 3688 3689
* 292 1
* 1 292
= 3691 3692
spec 63 296 324
spec 3693 288 3694
refl 3686
law 3696
subst 3690 3685 501 3695 3697
* 3615 1
* 124 3691
= 3699 3700
* 383 1
* 291 56
= 3702 3703
all 3704
spec 83 109 324
spec 3705 296 3706
spec 3701 288 3707
subst 3684 3686 510 3698 3708
refl 3645
law 3710
subst 3683 3643 510 3709 3711
subst 3649 3650 3474 3681 3712
* 3616 1
+ 3699 3668
= 3714 3715
+ 304 5
* 3717 1
* 304 1
+ 3719 56
= 3718 3720
all 3721
spec 77 3608 324
spec 3722 3609 3723
spec 3716 288 3724
subst 3642 3645 3474 3713 3725
refl 3639
law 3727
subst 3641 3633 3474 3726 3728
+ 1 3636
= 3637 3730
= 3635 1
* 17 3685
* 109 3687
* 109 1
= 3734 3735
refl 3733
law 3737
subst 3736 3685 501 3695 3738
* 3614 1
* 109 3691
= 3740 3741
* 124 5
* 3743 1
* 124 56
= 3744 3745
all 3746
spec 83 17 324
spec 3747 296 3748
spec 3742 288 3749
subst 3732 3733 506 3739 3750
refl 3634
law 3752
subst 3731 3632 506 3751 3753
subst 3638 3639 3475 3729 3754
* 3617 1
+ 3740 3714
= 3756 3757
* 124 289
+ 3759 5
* 3760 1
* 3759 1
+ 3762 56
= 3761 3763
all 3764
spec 77 3607 324
spec 3765 3610 3766
spec 3758 288 3767
subst 3631 3634 3475 3755 3768
refl 3628
law 3770
subst 3630 3622 3475 3769 3771
+ 1 3625
= 3626 3773
= 3624 1
* 5 3654
* 17 3656
= 3777 67
refl 3776
law 3779
subst 3778 3654 499 3664 3780
* 3607 1
* 17 3660
= 3782 3783
* 132 1
* 109 56
= 3785 3786
all 3787
spec 83 5 324
spec 3788 299 3789
spec 3784 288 3790
subst 3775 3776 500 3781 3791
refl 3623
law 3793
subst 3774 3621 500 3792 3794
subst 3627 3628 3476 3772 3795
* 3618 1
+ 3782 3756
= 3797 3798
+ 3614 5
* 3800 1
+ 3740 56
= 3801 3802
all 3803
spec 77 3606 324
spec 3804 3611 3805
spec 3799 288 3806
subst 3620 3623 3476 3796 3807
* 1 295
= 462 3809
= 461 1
+ 3606 3609
+ 3607 3608
+ 3812 3813
+ 3607 497
+ 3614 3615
+ 3815 3816
= 3817 1
+ 3609 3813
+ 3606 3819
+ 497 3816
+ 3607 3821
+ 3607 1
= 3822 3823
= 3821 1
+ 3609 3608
+ 3607 3826
+ 497 3615
+ 3614 3828
+ 3614 1
= 3829 3830
+ 497 1
+ 1 497
= 3832 3833
spec 15 3609 324
spec 3834 3608 3835
refl 3827
law 3837
subst 3831 3826 3610 3836 3838
+ 497 3830
+ 3614 3832
= 3840 3841
+ 305 8
+ 305 1
+ 5 3844
= 3843 3845
all 3846
spec 34 3609 324
spec 3847 3607 3848
spec 3842 3608 3849
subst 3825 3827 3611 3839 3850
refl 3820
law 3852
subst 3824 3819 3611 3851 3853
+ 3815 1
+ 3607 3832
= 3855 3856
+ 3800 1
+ 3614 8
= 3858 3859
all 3860
spec 23 3606 324
spec 3861 3609 3862
spec 3857 3813 3863
subst 3818 3820 3612 3854 3864
+ 3812 326
+ 3815 460
= 3867 3855
= 460 1
+ 17 109
* 3870 296
+ 109 124
* 3872 1
+ 3735 3689
= 3873 3874
* 315 1
+ 3689 56
= 3876 3877
all 3878
spec 77 17 324
spec 3879 109 3880
spec 3875 296 3881
= 460 3692
+ 1 124
= 125 3884
spec 15 109 324
spec 3885 17 3886
refl 326
law 3888
subst 3883 317 3870 3887 3889
subst 3869 3871 3813 3882 3890
refl 3866
law 3892
subst 3868 326 3813 3891 3893
+ 1 460
= 461 3895
= 459 1
+ 5 124
* 3898 299
+ 17 291
* 3900 1
+ 67 3658
= 3901 3902
* 143 1
+ 3735 56
= 3904 3905
all 3906
spec 77 5 324
spec 3907 124 3908
spec 3903 299 3909
= 459 3661
+ 291 1
+ 1 291
= 3912 3913
spec 15 124 324
spec 3914 5 3915
refl 325
law 3917
subst 3911 315 3898 3916 3918
subst 3897 3899 3812 3910 3919
refl 327
law 3921
subst 3896 325 3812 3920 3922
subst 3811 3866 3814 3894 3923
subst 3811 3814 3612 3865 3924
refl 341
law 3926
subst 3810 327 3612 3925 3927
subst 3605 3613 3476 3808 3928
refl 3602
law 3930
subst 3604 341 3476 3929 3931
+ 1 462
= 463 3933
= 458 1
* 5 296
* 17 299
* 109 299
* 124 296
+ 3938 3939
+ 3937 3940
+ 3936 3941
* 3942 291
* 17 292
+ 3939 293
+ 3608 3945
+ 3944 3946
* 3947 288
= 3948 1
* 3936 291
* 3941 291
+ 3950 3951
* 3944 288
* 3946 288
+ 3953 3954
= 3955 1
+ 498 3951
+ 568 3954
= 3958 664
= 3954 1
* 3937 291
* 3940 291
+ 3961 3962
* 3945 288
+ 3643 3964
= 3965 1
+ 503 3962
+ 510 3964
= 3968 685
= 3964 1
* 3938 291
* 3939 291
+ 3971 3972
* 3939 288
* 293 288
+ 3974 3975
= 3976 1
+ 507 3972
+ 514 3975
= 3979 713
= 3975 1
* 124 436
* 292 288
* 291 3983
= 3984 3658
spec 3693 291 3694
refl 3982
law 3987
subst 3985 436 497 3986 3988
* 293 1
* 291 3691
= 3990 3991
spec 3674 296 3675
spec 3992 291 3993
subst 3981 3982 512 3989 3994
refl 3978
law 3996
subst 3980 3972 512 3995 3997
+ 1 3975
= 3976 3999
= 3974 1
* 299 291
* 109 4002
* 124 3685
= 4004 3689
spec 3662 291 3663
refl 4003
law 4007
subst 4005 4002 495 4006 4008
* 3939 1
* 124 3660
= 4010 4011
spec 3705 299 3706
spec 4012 291 4013
subst 4001 4003 507 4009 4014
refl 3973
law 4016
subst 4000 3971 507 4015 4017
subst 3977 3978 3471 3998 4018
* 3945 1
+ 4010 3990
= 4020 4021
+ 293 5
* 4023 1
+ 3990 56
= 4024 4025
all 4026
spec 77 3938 324
spec 4027 3939 4028
spec 4022 291 4029
subst 3970 3973 3471 4019 4030
refl 3967
law 4032
subst 3969 3962 3471 4031 4033
+ 1 3964
= 3965 4035
= 3643 1
* 17 4002
= 3686 3735
refl 4038
law 4040
subst 4039 4002 495 4006 4041
* 3608 1
* 109 3660
= 4043 4044
spec 3747 299 3748
spec 4045 291 4046
subst 4037 4038 503 4042 4047
refl 3963
law 4049
subst 4036 3961 503 4048 4050
subst 3966 3967 3472 4034 4051
* 3946 1
+ 4043 4020
= 4053 4054
+ 3615 5
* 4056 1
+ 3699 56
= 4057 4058
all 4059
spec 77 3937 324
spec 4060 3940 4061
spec 4055 291 4062
subst 3960 3963 3472 4052 4063
refl 3957
law 4065
subst 3959 3951 3472 4064 4066
+ 1 3954
= 3955 4068
= 3953 1
* 5 436
* 17 3983
= 4072 67
refl 4071
law 4074
subst 4073 436 497 3986 4075
* 3944 1
* 17 3691
= 4077 4078
spec 3788 296 3789
spec 4079 291 4080
subst 4070 4071 498 4076 4081
refl 3952
law 4083
subst 4069 3950 498 4082 4084
subst 3956 3957 3473 4067 4085
* 3947 1
+ 4077 4053
= 4087 4088
* 109 289
+ 4090 5
* 4091 1
* 4090 1
+ 4093 56
= 4092 4094
all 4095
spec 77 3936 324
spec 4096 3941 4097
spec 4089 291 4098
subst 3949 3952 3473 4086 4099
* 1 288
= 458 4101
= 457 1
+ 3937 3938
+ 3936 3939
+ 4104 4105
+ 3608 3939
+ 3944 293
+ 4107 4108
= 4109 1
+ 3936 3940
+ 3937 4111
+ 3944 1
+ 3608 4113
+ 3608 1
+ 3944 4115
= 4114 4116
+ 3615 8
+ 3615 1
+ 5 4119
= 4118 4120
all 4121
spec 34 3937 324
spec 4122 3936 4123
spec 4117 3940 4124
+ 3938 4105
+ 3937 4126
+ 3939 4108
+ 3608 4128
= 4129 4115
+ 3939 4113
+ 3939 1
+ 3944 4132
= 4131 4133
+ 293 8
+ 293 1
+ 5 4136
= 4135 4137
all 4138
spec 34 3938 324
spec 4139 3936 4140
spec 4134 3939 4141
refl 4127
law 4143
subst 4130 4126 4111 4142 4144
+ 4107 1
+ 3608 4132
= 4146 4147
+ 4056 1
= 4149 4118
all 4150
spec 23 3937 324
spec 4151 3938 4152
spec 4148 4105 4153
subst 4110 4127 4112 4145 4154
subst 4110 4112 3942 4125 4155
+ 4104 330
+ 4107 456
= 4158 4146
= 456 1
* 3898 296
spec 3903 296 3909
= 456 3692
refl 330
law 4164
subst 4163 315 3898 3916 4165
subst 4160 4161 4105 4162 4166
refl 4157
law 4168
subst 4159 330 4105 4167 4169
+ 1 456
= 457 4171
= 454 1
* 3870 299
spec 3875 299 3881
= 454 3661
refl 329
law 4177
subst 4176 317 3870 3887 4178
subst 4173 4174 4104 4175 4179
refl 331
law 4181
subst 4172 329 4104 4180 4182
subst 4103 4157 4106 4170 4183
subst 4103 4106 3942 4156 4184
refl 340
law 4186
subst 4102 331 3942 4185 4187
subst 3935 3943 3473 4100 4188
refl 342
law 4190
subst 3934 340 3473 4189 4191
subst 3470 3602 3477 3932 4192
subst 3470 3477 3464 3601 4193
refl 390
law 4195
subst 3469 342 3464 4194 4196
subst 3457 3465 0 3467 4197
refl 3453
law 4199
subst 3456 390 0 4198 4200
+ 1 485
= 486 4202
= 484 1
* 1950 51
* 1967 51
= 4206 1
* 1949 51
+ 52 4208
* 5 51
* 1966 51
+ 4210 4211
= 4212 1
+ 1 4208
+ 5 4211
= 4215 8
= 4211 1
* 496 51
* 1948 51
+ 4218 4219
* 506 51
* 1965 51
+ 4221 4222
= 4223 1
+ 496 4219
+ 506 4222
= 4226 657
= 4222 1
* 502 51
* 1947 51
+ 4229 4230
* 571 51
* 1964 51
+ 4232 4233
= 4234 1
+ 502 4230
+ 571 4233
= 4237 678
= 4233 1
* 504 51
* 1946 51
+ 4240 4241
* 572 51
* 1963 51
+ 4243 4244
= 4245 1
+ 504 4241
+ 572 4244
= 4248 692
= 4244 1
* 505 51
* 1945 51
+ 4251 4252
* 573 51
* 1962 51
+ 4254 4255
= 4256 1
+ 505 4252
+ 573 4255
= 4259 699
= 4255 1
* 508 51
* 1944 51
+ 4262 4263
* 575 51
* 1961 51
+ 4265 4266
= 4267 1
+ 508 4263
+ 575 4266
= 4270 720
= 4266 1
* 509 51
* 1943 51
+ 4273 4274
* 576 51
* 1960 51
+ 4276 4277
= 4278 1
+ 509 4274
+ 576 4277
= 4281 727
= 4277 1
* 511 51
* 514 51
+ 4284 4285
* 578 51
* 581 51
+ 4287 4288
= 4289 1
+ 511 4285
+ 578 4288
= 4292 741
spec 53 514 324
refl 4291
law 4295
subst 4293 4285 514 4294 4296
+ 1 4288
= 4289 4298
spec 53 511 324
refl 4286
law 4301
subst 4299 4284 511 4300 4302
subst 4290 4291 1943 4297 4303
* 1960 1
* 578 1
* 581 1
+ 4306 4307
= 4305 4308
* 288 570
+ 4310 5
* 4311 1
* 4310 1
+ 4313 56
= 4312 4314
all 4315
spec 77 511 324
spec 4316 514 4317
spec 4309 51 4318
subst 4283 4286 1943 4304 4319
refl 4280
law 4321
subst 4282 4274 1943 4320 4322
+ 1 4277
= 4278 4324
spec 53 509 324
refl 4275
law 4327
subst 4325 4273 509 4326 4328
subst 4279 4280 1944 4323 4329
* 1961 1
* 576 1
+ 4332 4305
= 4331 4333
* 291 350
+ 4335 5
* 4336 1
* 4335 1
+ 4338 56
= 4337 4339
all 4340
spec 77 509 324
spec 4341 1943 4342
spec 4334 51 4343
subst 4272 4275 1944 4330 4344
refl 4269
law 4346
subst 4271 4263 1944 4345 4347
+ 1 4266
= 4267 4349
spec 53 508 324
refl 4264
law 4352
subst 4350 4262 508 4351 4353
subst 4268 4269 1945 4348 4354
* 1962 1
* 575 1
+ 4357 4331
= 4356 4358
* 291 356
+ 4360 5
* 4361 1
* 4360 1
+ 4363 56
= 4362 4364
all 4365
spec 77 508 324
spec 4366 1944 4367
spec 4359 51 4368
subst 4261 4264 1945 4355 4369
refl 4258
law 4371
subst 4260 4252 1945 4370 4372
+ 1 4255
= 4256 4374
spec 53 505 324
refl 4253
law 4377
subst 4375 4251 505 4376 4378
subst 4257 4258 1946 4373 4379
* 1963 1
* 573 1
+ 4382 4356
= 4381 4383
* 124 350
+ 4385 5
* 4386 1
* 4385 1
+ 4388 56
= 4387 4389
all 4390
spec 77 505 324
spec 4391 1945 4392
spec 4384 51 4393
subst 4250 4253 1946 4380 4394
refl 4247
law 4396
subst 4249 4241 1946 4395 4397
+ 1 4244
= 4245 4399
spec 53 504 324
refl 4242
law 4402
subst 4400 4240 504 4401 4403
subst 4246 4247 1947 4398 4404
* 1964 1
* 572 1
+ 4407 4381
= 4406 4408
* 124 356
+ 4410 5
* 4411 1
* 4410 1
+ 4413 56
= 4412 4414
all 4415
spec 77 504 324
spec 4416 1946 4417
spec 4409 51 4418
subst 4239 4242 1947 4405 4419
refl 4236
law 4421
subst 4238 4230 1947 4420 4422
+ 1 4233
= 4234 4424
spec 53 502 324
refl 4231
law 4427
subst 4425 4229 502 4426 4428
subst 4235 4236 1948 4423 4429
* 1965 1
* 571 1
+ 4432 4406
= 4431 4433
* 109 2141
+ 4435 5
* 4436 1
* 4435 1
+ 4438 56
= 4437 4439
all 4440
spec 77 502 324
spec 4441 1947 4442
spec 4434 51 4443
subst 4228 4231 1948 4430 4444
refl 4225
law 4446
subst 4227 4219 1948 4445 4447
+ 1 4222
= 4223 4449
spec 53 496 324
refl 4220
law 4452
subst 4450 4218 496 4451 4453
subst 4224 4225 1949 4448 4454
* 1966 1
* 506 1
+ 4457 4431
= 4456 4458
+ 574 5
* 4460 1
* 574 1
+ 4462 56
= 4461 4463
all 4464
spec 77 496 324
spec 4465 1948 4466
spec 4459 51 4467
subst 4217 4220 1949 4455 4468
refl 4214
law 4470
subst 4216 4208 1949 4469 4471
+ 1 4211
= 4212 4473
spec 53 1 324
refl 4209
law 4476
subst 4474 52 1 4475 4477
subst 4213 4214 1950 4472 4478
* 1967 1
+ 56 4456
= 4480 4481
spec 77 1 324
spec 76 1949 4483
spec 4482 51 4484
subst 4207 4209 1950 4479 4485
= 484 52
= 468 1
+ 1949 1
+ 1966 5
= 4490 1
+ 1 1948
+ 496 4492
+ 506 8
+ 5 657
= 4494 4495
all 2183
spec 34 496 324
spec 4497 1 4498
spec 4496 1948 4499
+ 1948 1
+ 496 4501
+ 1965 5
+ 506 4503
= 4504 657
= 4503 1
+ 1 1947
+ 502 4507
+ 571 8
+ 5 678
= 4509 4510
+ 4435 8
+ 4435 1
+ 5 4513
= 4512 4514
all 4515
spec 34 502 324
spec 4516 1 4517
spec 4511 1947 4518
+ 1947 1
+ 502 4520
+ 1964 5
+ 571 4522
= 4523 678
= 4522 1
+ 1 1946
+ 504 4526
+ 572 8
+ 5 692
= 4528 4529
+ 4410 8
+ 4410 1
+ 5 4532
= 4531 4533
all 4534
spec 34 504 324
spec 4535 1 4536
spec 4530 1946 4537
+ 1946 1
+ 504 4539
+ 1963 5
+ 572 4541
= 4542 692
= 4541 1
+ 1 1945
+ 505 4545
+ 573 8
+ 5 699
= 4547 4548
+ 4385 8
+ 4385 1
+ 5 4551
= 4550 4552
all 4553
spec 34 505 324
spec 4554 1 4555
spec 4549 1945 4556
+ 1945 1
+ 505 4558
+ 1962 5
+ 573 4560
= 4561 699
= 4560 1
+ 1 1944
+ 508 4564
+ 575 8
+ 5 720
= 4566 4567
+ 4360 8
+ 4360 1
+ 5 4570
= 4569 4571
all 4572
spec 34 508 324
spec 4573 1 4574
spec 4568 1944 4575
+ 1944 1
+ 508 4577
+ 1961 5
+ 575 4579
= 4580 720
= 4579 1
+ 1 1943
+ 509 4583
+ 576 8
+ 5 727
= 4585 4586
+ 4335 8
+ 4335 1
+ 5 4589
= 4588 4590
all 4591
spec 34 509 324
spec 4592 1 4593
spec 4587 1943 4594
+ 1943 1
+ 509 4596
+ 1960 5
+ 576 4598
= 4599 727
= 4598 1
+ 1 514
+ 511 4602
+ 578 8
+ 5 741
= 4604 4605
+ 4310 8
+ 4310 1
+ 5 4608
= 4607 4609
all 4610
spec 34 511 324
spec 4611 1 4612
spec 4606 514 4613
+ 511 713
+ 578 3377
= 4616 741
+ 1 581
= 762 4618
spec 15 514 324
spec 4619 1 4620
refl 4615
law 4622
subst 4617 713 4602 4621 4623
+ 1960 1
+ 578 762
= 4625 4626
+ 4311 1
= 4628 4607
all 4629
spec 23 511 324
spec 4630 514 4631
spec 4627 1 4632
subst 4601 4615 4603 4624 4633
subst 4601 4603 4583 4614 4634
refl 4597
law 4636
subst 4600 4596 4583 4635 4637
+ 1961 1
+ 576 4625
= 4639 4640
+ 4336 1
= 4642 4588
all 4643
spec 23 509 324
spec 4644 1943 4645
spec 4641 1 4646
subst 4582 4597 4584 4638 4647
subst 4582 4584 4564 4595 4648
refl 4578
law 4650
subst 4581 4577 4564 4649 4651
+ 1962 1
+ 575 4639
= 4653 4654
+ 4361 1
= 4656 4569
all 4657
spec 23 508 324
spec 4658 1944 4659
spec 4655 1 4660
subst 4563 4578 4565 4652 4661
subst 4563 4565 4545 4576 4662
refl 4559
law 4664
subst 4562 4558 4545 4663 4665
+ 1963 1
+ 573 4653
= 4667 4668
+ 4386 1
= 4670 4550
all 4671
spec 23 505 324
spec 4672 1945 4673
spec 4669 1 4674
subst 4544 4559 4546 4666 4675
subst 4544 4546 4526 4557 4676
refl 4540
law 4678
subst 4543 4539 4526 4677 4679
+ 1964 1
+ 572 4667
= 4681 4682
+ 4411 1
= 4684 4531
all 4685
spec 23 504 324
spec 4686 1946 4687
spec 4683 1 4688
subst 4525 4540 4527 4680 4689
subst 4525 4527 4507 4538 4690
refl 4521
law 4692
subst 4524 4520 4507 4691 4693
+ 1965 1
+ 571 4681
= 4695 4696
+ 4436 1
= 4698 4512
all 4699
spec 23 502 324
spec 4700 1947 4701
spec 4697 1 4702
subst 4506 4521 4508 4694 4703
subst 4506 4508 4492 4519 4704
refl 4502
law 4706
subst 4505 4501 4492 4705 4707
+ 1966 1
+ 506 4695
= 4709 4710
+ 4460 1
= 4712 2181
all 4713
spec 23 496 324
spec 4714 1948 4715
spec 4711 1 4716
subst 4491 4502 4493 4708 4717
subst 4491 4493 1950 4500 4718
= 468 13
= 467 1
+ 508 511
+ 504 4722
+ 496 4723
+ 509 514
+ 505 4725
+ 502 4726
+ 4724 4727
+ 575 578
+ 572 4729
+ 506 4730
+ 576 581
+ 573 4732
+ 571 4733
+ 4731 4734
= 4735 1
+ 4723 4727
+ 496 4737
+ 4730 4734
+ 506 4739
= 4740 657
= 4739 1
+ 502 1946
+ 504 4743
+ 572 678
+ 571 692
= 4745 4746
spec 4535 502 4536
spec 4747 1946 4748
+ 4722 4727
+ 504 4750
+ 4729 4734
+ 572 4752
= 4753 692
= 4752 1
+ 505 1944
+ 502 4756
+ 508 4757
+ 573 1961
+ 571 4759
+ 575 4760
= 4761 1
+ 508 4756
+ 502 4763
+ 575 4759
+ 571 4765
= 4766 678
+ 575 699
+ 573 720
= 4768 4769
spec 4573 505 4574
spec 4770 1944 4771
refl 4764
law 4773
subst 4767 4763 1946 4772 4774
+ 575 678
+ 571 720
= 4776 4777
spec 4573 502 4574
spec 4778 4756 4779
subst 4762 4764 4743 4775 4780
+ 511 4727
+ 508 4782
+ 578 4734
+ 575 4784
= 4785 720
= 4784 1
+ 511 4726
+ 502 4788
+ 578 4733
+ 571 4790
= 4791 678
= 4790 1
+ 511 4725
+ 505 4794
+ 578 4732
+ 573 4796
= 4797 699
+ 578 727
+ 576 741
= 4799 4800
spec 4611 509 4612
spec 4801 514 4802
refl 4795
law 4804
subst 4798 4794 1944 4803 4805
+ 578 699
+ 573 741
= 4807 4808
spec 4611 505 4612
spec 4809 4725 4810
subst 4793 4795 4756 4806 4811
refl 4789
law 4813
subst 4792 4788 4756 4812 4814
+ 578 678
+ 571 741
= 4816 4817
spec 4611 502 4612
spec 4818 4726 4819
subst 4787 4789 4757 4815 4820
refl 4783
law 4822
subst 4786 4782 4757 4821 4823
+ 4729 1
+ 575 741
= 4825 4826
spec 4658 511 4659
spec 4827 4727 4828
subst 4755 4783 4758 4824 4829
subst 4755 4758 4743 4781 4830
refl 4751
law 4832
subst 4754 4750 4743 4831 4833
+ 4730 1
+ 572 4825
= 4835 4836
spec 4686 4722 4687
spec 4837 4727 4838
subst 4742 4751 4744 4834 4839
subst 4742 4744 1948 4749 4840
refl 4738
law 4842
subst 4741 4737 1948 4841 4843
+ 4731 1
+ 506 4835
= 4845 4846
spec 4714 4723 4715
spec 4847 4727 4848
subst 4736 4738 1949 4844 4849
+ 4724 337
+ 4731 466
= 4852 4845
= 466 1
* 3942 288
* 3947 295
= 4856 1
* 3936 288
* 3941 288
+ 4858 4859
* 3944 295
* 3946 295
+ 4861 4862
= 4863 1
+ 502 4859
+ 571 4862
= 4866 678
= 4862 1
* 3937 288
* 3940 288
+ 4869 4870
* 3608 295
* 3945 295
+ 4872 4873
= 4874 1
+ 505 4870
+ 573 4873
= 4877 699
= 4873 1
* 3938 288
+ 4880 3974
* 3939 295
* 293 295
+ 4882 4883
= 4884 1
+ 509 3974
+ 576 4883
= 4887 727
= 4883 1
* 291 3687
= 4890 3658
refl 4004
law 4892
subst 4891 3685 501 3695 4893
spec 3992 288 3993
subst 4889 4004 514 4894 4895
refl 4886
law 4897
subst 4888 3974 514 4896 4898
+ 1 4883
= 4884 4900
= 4882 1
* 109 3654
* 124 3656
= 4904 3689
refl 4903
law 4906
subst 4905 3654 499 3664 4907
spec 4012 288 4013
subst 4902 4903 509 4908 4909
refl 4881
law 4911
subst 4901 4880 509 4910 4912
subst 4885 4886 4725 4899 4913
spec 4022 288 4029
subst 4879 4881 4725 4914 4915
refl 4876
law 4917
subst 4878 4870 4725 4916 4918
+ 1 4873
= 4874 4920
= 4872 1
* 17 3654
* 109 3656
= 4924 3735
refl 4923
law 4926
subst 4925 3654 499 3664 4927
spec 4045 288 4046
subst 4922 4923 505 4928 4929
refl 4871
law 4931
subst 4921 4869 505 4930 4932
subst 4875 4876 4726 4919 4933
spec 4055 288 4062
subst 4868 4871 4726 4934 4935
refl 4865
law 4937
subst 4867 4859 4726 4936 4938
+ 1 4862
= 4863 4940
= 4861 1
* 5 3685
* 17 3687
= 4944 67
refl 4943
law 4946
subst 4945 3685 501 3695 4947
spec 4079 288 4080
subst 4942 4943 502 4948 4949
refl 4860
law 4951
subst 4941 4858 502 4950 4952
subst 4864 4865 4727 4939 4953
spec 4089 288 4098
subst 4857 4860 4727 4954 4955
= 466 3809
refl 337
law 4958
subst 4957 331 3942 4185 4959
subst 4854 4855 4727 4956 4960
refl 4851
law 4962
subst 4853 337 4727 4961 4963
+ 1 466
= 467 4965
= 465 1
* 3612 291
* 3618 288
= 4969 1
* 3606 291
* 3611 291
+ 4971 4972
* 3617 288
+ 3632 4974
= 4975 1
+ 496 4972
+ 506 4974
= 4978 657
= 4974 1
* 3607 291
* 3610 291
+ 4981 4982
* 3614 288
* 3616 288
+ 4984 4985
= 4986 1
+ 504 4982
+ 572 4985
= 4989 692
= 4985 1
* 3608 291
* 3609 291
+ 4992 4993
* 3615 288
* 497 288
+ 4995 4996
= 4997 1
+ 508 4993
+ 575 4996
= 5000 720
= 4996 1
* 124 4002
* 291 3685
= 5004 3658
refl 5003
law 5006
subst 5005 4002 495 4006 5007
spec 3670 291 3676
subst 5002 5003 511 5008 5009
refl 4999
law 5011
subst 5001 4993 511 5010 5012
+ 1 4996
= 4997 5014
= 4995 1
* 109 436
* 124 3983
= 5018 3689
refl 5017
law 5020
subst 5019 436 497 3986 5021
spec 3701 291 3707
subst 5016 5017 508 5022 5023
refl 4994
law 5025
subst 5015 4992 508 5024 5026
subst 4998 4999 4722 5013 5027
spec 3716 291 3724
subst 4991 4994 4722 5028 5029
refl 4988
law 5031
subst 4990 4982 4722 5030 5032
+ 1 4985
= 4986 5034
= 4984 1
* 17 436
* 109 3983
= 5038 3735
refl 5037
law 5040
subst 5039 436 497 3986 5041
spec 3742 291 3749
subst 5036 5037 504 5042 5043
refl 4983
law 5045
subst 5035 4981 504 5044 5046
subst 4987 4988 4723 5033 5047
spec 3758 291 3767
subst 4980 4983 4723 5048 5049
refl 4977
law 5051
subst 4979 4972 4723 5050 5052
+ 1 4974
= 4975 5054
= 3632 1
* 5 4002
= 3733 67
refl 5057
law 5059
subst 5058 4002 495 4006 5060
spec 3784 291 3790
subst 5056 5057 496 5061 5062
refl 4973
law 5064
subst 5055 4971 496 5063 5065
subst 4976 4977 4724 5053 5066
spec 3799 291 3806
subst 4970 4973 4724 5067 5068
= 465 4101
refl 336
law 5071
subst 5070 327 3612 3925 5072
subst 4967 4968 4724 5069 5073
refl 338
law 5075
subst 4966 336 4724 5074 5076
subst 4721 4851 4728 4964 5077
subst 4721 4728 1949 4850 5078
refl 339
law 5080
subst 4720 338 1949 5079 5081
subst 4488 4489 1950 4719 5082
refl 389
law 5084
subst 4487 339 1950 5083 5085
subst 4204 4205 1950 4486 5086
refl 391
law 5088
subst 4203 389 1950 5087 5089
subst 3449 3453 3450 4201 5090
subst 3449 3450 1950 3452 5091
refl 3446
law 5093
subst 3448 391 1950 5092 5094
+ 1 486
= 487 5096
= 483 1
+ 293 290
+ 513 5099
+ 512 5100
+ 510 5101
+ 507 5102
+ 506 301
+ 503 5104
+ 500 5105
+ 498 5106
+ 5103 5107
+ 290 348
+ 580 5109
+ 579 5110
+ 577 5111
+ 514 5112
+ 574 352
+ 510 5114
+ 569 5115
+ 568 5116
+ 5113 5117
= 5118 1
+ 506 1937
+ 503 5120
+ 500 5121
+ 498 5122
+ 507 5123
+ 574 1954
+ 510 5125
+ 569 5126
+ 568 5127
+ 514 5128
= 5129 1
+ 507 5122
+ 498 5131
+ 514 5127
+ 568 5133
= 5134 664
= 5133 1
+ 507 5121
+ 500 5137
+ 514 5126
+ 569 5139
= 5140 671
= 5139 1
+ 507 5120
+ 503 5143
+ 514 5125
+ 510 5145
= 5146 685
spec 3521 1937 3522
refl 5144
law 5149
subst 5147 5143 1939 5148 5150
+ 514 685
+ 510 713
= 5152 5153
spec 2235 503 2236
spec 5154 5120 5155
subst 5142 5144 1940 5151 5156
refl 5138
law 5158
subst 5141 5137 1940 5157 5159
spec 3529 5121 3530
subst 5136 5138 1941 5160 5161
refl 5132
law 5163
subst 5135 5131 1941 5162 5164
+ 514 664
+ 568 713
= 5166 5167
spec 2235 498 2236
spec 5168 5122 5169
subst 5130 5132 1942 5165 5170
+ 5102 5107
+ 507 5172
+ 5112 5117
+ 514 5174
= 5175 713
= 5174 1
+ 506 1936
+ 503 5178
+ 500 5179
+ 498 5180
+ 510 5181
+ 574 1953
+ 510 5183
+ 569 5184
+ 568 5185
+ 577 5186
= 5187 1
+ 510 5180
+ 498 5189
+ 577 5185
+ 568 5191
= 5192 664
= 5191 1
+ 510 5179
+ 500 5195
+ 577 5184
+ 569 5197
= 5198 671
= 5197 1
+ 510 5178
+ 503 5201
+ 577 5183
+ 510 5203
= 5204 685
+ 577 706
+ 574 734
= 5206 5207
spec 2341 506 2342
spec 5208 1936 5209
refl 5202
law 5211
subst 5205 5201 5120 5210 5212
+ 577 685
+ 510 734
= 5214 5215
spec 2341 503 2342
spec 5216 5178 5217
subst 5200 5202 5121 5213 5218
refl 5196
law 5220
subst 5199 5195 5121 5219 5221
+ 577 671
+ 569 734
= 5223 5224
spec 2341 500 2342
spec 5225 5179 5226
subst 5194 5196 5122 5222 5227
refl 5190
law 5229
subst 5193 5189 5122 5228 5230
+ 577 664
+ 568 734
= 5232 5233
spec 2341 498 2342
spec 5234 5180 5235
subst 5188 5190 5123 5231 5236
+ 5101 5107
+ 510 5238
+ 5111 5117
+ 577 5240
= 5241 734
= 5240 1
+ 506 1935
+ 503 5244
+ 500 5245
+ 498 5246
+ 512 5247
+ 574 1952
+ 510 5249
+ 569 5250
+ 568 5251
+ 579 5252
= 5253 1
+ 512 5246
+ 498 5255
+ 579 5251
+ 568 5257
= 5258 664
= 5257 1
+ 512 5245
+ 500 5261
+ 579 5250
+ 569 5263
= 5264 671
= 5263 1
+ 512 5244
+ 503 5267
+ 579 5249
+ 510 5269
= 5270 685
spec 3560 1935 3561
refl 5268
law 5273
subst 5271 5267 5178 5272 5274
+ 579 685
+ 510 748
= 5276 5277
spec 2470 503 2471
spec 5278 5244 5279
subst 5266 5268 5179 5275 5280
refl 5262
law 5282
subst 5265 5261 5179 5281 5283
spec 3569 5245 3570
subst 5260 5262 5180 5284 5285
refl 5256
law 5287
subst 5259 5255 5180 5286 5288
+ 579 664
+ 568 748
= 5290 5291
spec 2470 498 2471
spec 5292 5246 5293
subst 5254 5256 5181 5289 5294
+ 5100 5107
+ 512 5296
+ 5110 5117
+ 579 5298
= 5299 748
= 5298 1
+ 506 546
+ 503 5302
+ 500 5303
+ 498 5304
+ 513 5305
+ 574 583
+ 510 5307
+ 569 5308
+ 568 5309
+ 580 5310
= 5311 1
+ 513 5304
+ 498 5313
+ 580 5309
+ 568 5315
= 5316 664
= 5315 1
+ 513 5303
+ 500 5319
+ 580 5308
+ 569 5321
= 5322 671
= 5321 1
+ 513 5302
+ 503 5325
+ 580 5307
+ 510 5327
= 5328 685
+ 580 706
+ 574 755
= 5330 5331
spec 2611 506 2612
spec 5332 546 5333
refl 5326
law 5335
subst 5329 5325 5244 5334 5336
+ 580 685
+ 510 755
= 5338 5339
spec 2611 503 2612
spec 5340 5302 5341
subst 5324 5326 5245 5337 5342
refl 5320
law 5344
subst 5323 5319 5245 5343 5345
+ 580 671
+ 569 755
= 5347 5348
spec 2611 500 2612
spec 5349 5303 5350
subst 5318 5320 5246 5346 5351
refl 5314
law 5353
subst 5317 5313 5246 5352 5354
+ 580 664
+ 568 755
= 5356 5357
spec 2611 498 2612
spec 5358 5304 5359
subst 5312 5314 5247 5355 5360
+ 5099 5107
+ 513 5362
+ 5109 5117
+ 580 5364
= 5365 755
= 5364 1
+ 506 545
+ 503 5368
+ 500 5369
+ 498 5370
+ 293 5371
+ 574 582
+ 510 5373
+ 569 5374
+ 568 5375
+ 290 5376
= 5377 1
+ 293 5370
+ 498 5379
+ 290 5375
+ 568 5381
= 5382 664
= 5381 1
+ 293 5369
+ 500 5385
+ 290 5374
+ 569 5387
= 5388 671
= 5387 1
+ 293 5368
+ 503 5391
+ 290 5373
+ 510 5393
= 5394 685
+ 290 706
+ 574 764
= 5396 5397
spec 2758 506 2759
spec 5398 545 5399
refl 5392
law 5401
subst 5395 5391 5302 5400 5402
+ 290 685
+ 510 764
= 5404 5405
spec 2758 503 2759
spec 5406 5368 5407
subst 5390 5392 5303 5403 5408
refl 5386
law 5410
subst 5389 5385 5303 5409 5411
+ 290 671
+ 569 764
= 5413 5414
spec 2758 500 2759
spec 5415 5369 5416
subst 5384 5386 5304 5412 5417
refl 5380
law 5419
subst 5383 5379 5304 5418 5420
+ 290 664
+ 568 764
= 5422 5423
spec 2758 498 2759
spec 5424 5370 5425
subst 5378 5380 5305 5421 5426
+ 290 5107
+ 293 5428
+ 348 5117
+ 290 5430
= 5431 764
= 5430 1
+ 290 5106
+ 498 5434
+ 348 5116
+ 568 5436
= 5437 664
= 5436 1
+ 290 5105
+ 500 5440
+ 348 5115
+ 569 5442
= 5443 671
= 5442 1
+ 290 5104
+ 503 5446
+ 348 5114
+ 510 5448
= 5449 685
+ 348 706
+ 574 1397
= 5451 5452
spec 2915 506 2916
spec 5453 301 5454
refl 5447
law 5456
subst 5450 5446 5368 5455 5457
+ 348 685
+ 510 1397
= 5459 5460
spec 2915 503 2916
spec 5461 5104 5462
subst 5445 5447 5369 5458 5463
refl 5441
law 5465
subst 5444 5440 5369 5464 5466
+ 348 671
+ 569 1397
= 5468 5469
spec 2915 500 2916
spec 5470 5105 5471
subst 5439 5441 5370 5467 5472
refl 5435
law 5474
subst 5438 5434 5370 5473 5475
+ 348 664
+ 568 1397
= 5477 5478
spec 2915 498 2916
spec 5479 5106 5480
subst 5433 5435 5371 5476 5481
refl 5429
law 5483
subst 5432 5428 5371 5482 5484
+ 5109 1
+ 290 1397
= 5486 5487
spec 3320 290 3321
spec 5488 5107 5489
subst 5367 5429 5372 5485 5490
subst 5367 5372 5305 5427 5491
refl 5363
law 5493
subst 5366 5362 5305 5492 5494
+ 5110 1
+ 580 5486
= 5496 5497
spec 3335 5099 3336
spec 5498 5107 5499
subst 5301 5363 5306 5495 5500
subst 5301 5306 5247 5361 5501
refl 5297
law 5503
subst 5300 5296 5247 5502 5504
+ 5111 1
+ 579 5496
= 5506 5507
spec 3350 5100 3351
spec 5508 5107 5509
subst 5243 5297 5248 5505 5510
subst 5243 5248 5181 5295 5511
refl 5239
law 5513
subst 5242 5238 5181 5512 5514
+ 5112 1
+ 577 5506
= 5516 5517
spec 3365 5101 3366
spec 5518 5107 5519
subst 5177 5239 5182 5515 5520
subst 5177 5182 5123 5237 5521
refl 5173
law 5523
subst 5176 5172 5123 5522 5524
+ 5113 1
+ 514 5516
= 5526 5527
spec 3380 5102 3381
spec 5528 5107 5529
subst 5119 5173 5124 5525 5530
subst 5119 5124 1942 5171 5531
+ 5103 387
+ 5113 482
= 5534 5526
= 482 1
+ 503 300
+ 500 5537
+ 506 297
+ 498 5539
+ 5538 5540
+ 510 351
+ 569 5542
+ 574 350
+ 568 5544
+ 5543 5545
= 5546 1
+ 498 5105
+ 500 5548
+ 569 664
+ 568 671
= 5550 5551
spec 2029 498 2030
spec 5552 5105 5553
+ 5537 5540
+ 500 5555
+ 5542 5545
+ 569 5557
= 5558 671
= 5557 1
+ 498 5104
+ 503 5561
+ 510 664
+ 568 685
= 5563 5564
spec 2074 498 2075
spec 5565 5104 5566
+ 300 5540
+ 503 5568
+ 351 5545
+ 510 5570
= 5571 685
= 5570 1
+ 300 5539
+ 498 5574
+ 351 5544
+ 568 5576
= 5577 664
= 5576 1
+ 300 297
+ 506 5580
+ 351 350
+ 574 5582
= 5583 706
spec 3200 297 3201
refl 5581
law 5586
subst 5584 5580 301 5585 5587
+ 351 706
+ 574 3198
= 5589 5590
spec 3213 506 3214
spec 5591 297 5592
subst 5579 5581 5104 5588 5593
refl 5575
law 5595
subst 5578 5574 5104 5594 5596
+ 351 664
+ 568 3198
= 5598 5599
spec 3213 498 3214
spec 5600 5539 5601
subst 5573 5575 5561 5597 5602
refl 5569
law 5604
subst 5572 5568 5561 5603 5605
+ 5542 1
+ 510 3198
= 5607 5608
spec 3410 300 3411
spec 5609 5540 5610
subst 5560 5569 5562 5606 5611
subst 5560 5562 5548 5567 5612
refl 5556
law 5614
subst 5559 5555 5548 5613 5615
+ 5543 1
+ 569 5607
= 5617 5618
spec 3425 5537 3426
spec 5619 5540 5620
subst 5547 5556 5549 5616 5621
subst 5547 5549 5107 5554 5622
+ 5538 386
+ 5543 481
= 5625 5617
= 481 1
* 5 291
* 17 288
+ 5629 295
+ 5628 5630
* 5631 296
* 109 295
+ 5633 298
+ 5629 5634
* 5635 292
= 5636 1
* 5628 296
* 5630 296
+ 5638 5639
* 5629 292
* 5634 292
+ 5641 5642
= 5643 1
+ 498 5639
+ 568 5642
= 5646 664
= 5642 1
* 5629 296
+ 5649 297
* 5633 292
+ 5651 350
+ 1 350
= 5652 5653
* 5633 1
* 295 1
* 109 5656
= 5655 5657
spec 3747 288 3748
spec 5658 296 5659
refl 5650
law 5661
subst 5654 5649 506 5660 5662
* 5634 1
* 298 1
+ 5655 5665
= 5664 5666
* 124 298
+ 5668 5
* 5669 1
* 5668 1
+ 5671 56
= 5670 5672
all 5673
spec 77 5629 324
spec 5674 295 5675
spec 5667 296 5676
subst 5648 5650 5539 5663 5677
refl 5645
law 5679
subst 5647 5639 5539 5678 5680
+ 1 5642
= 5643 5682
* 5629 1
* 288 1
* 17 5685
= 5684 5686
spec 3788 291 3789
spec 5687 296 5688
refl 5640
law 5690
subst 5683 5638 498 5689 5691
subst 5644 5645 5540 5681 5692
* 5635 1
+ 5684 5664
= 5694 5695
+ 5633 5
* 5697 1
+ 5655 56
= 5698 5699
all 5700
spec 77 5628 324
spec 5701 5630 5702
spec 5696 296 5703
subst 5637 5640 5540 5693 5704
= 481 3692
= 444 1
+ 5628 5629
+ 295 5708
+ 5629 5633
+ 298 5710
= 5711 1
+ 295 5629
+ 5628 5713
+ 298 5633
+ 5629 5715
+ 5629 1
= 5716 5717
+ 298 1
+ 1 298
= 5719 5720
spec 15 295 324
spec 5721 5629 5722
refl 5714
law 5724
subst 5718 5713 5630 5723 5725
+ 298 5717
+ 5629 5719
= 5727 5728
+ 299 8
+ 299 1
+ 5 5731
= 5730 5732
all 5733
spec 34 295 324
spec 5734 5628 5735
spec 5729 5629 5736
subst 5712 5714 5631 5726 5737
= 444 5719
= 443 1
+ 5629 5628
+ 5633 1
+ 1 5633
= 5742 5743
spec 15 5629 324
spec 5744 5628 5745
+ 5629 383
+ 5633 382
= 5748 5742
= 5685 4101
spec 63 291 324
spec 5750 5 5751
refl 5747
law 5753
subst 5749 383 5628 5752 5754
+ 1 382
= 443 5756
= 5656 3809
spec 63 288 324
spec 5758 17 5759
refl 384
law 5761
subst 5757 382 5629 5760 5762
subst 5740 5747 5741 5755 5763
subst 5740 5741 5708 5746 5764
refl 385
law 5766
subst 5739 384 5708 5765 5767
subst 5707 5709 5631 5738 5768
refl 386
law 5770
subst 5706 385 5631 5769 5771
subst 5627 5632 5540 5705 5772
refl 5624
law 5774
subst 5626 386 5540 5773 5775
+ 1 481
= 482 5777
= 480 1
* 5 288
* 17 291
+ 5781 298
+ 5780 5782
* 5783 299
* 17 295
* 109 288
+ 5786 299
+ 5785 5787
* 5788 296
= 5789 1
* 5780 299
* 5782 299
+ 5791 5792
* 5785 296
* 5787 296
+ 5794 5795
= 5796 1
+ 500 5792
+ 569 5795
= 5799 671
= 5795 1
* 5781 299
+ 5802 300
* 5786 296
+ 5804 351
= 5805 3199
* 5786 1
* 109 5685
= 5807 5808
spec 3747 291 3748
spec 5809 299 5810
refl 5803
law 5812
subst 5806 5802 503 5811 5813
* 5787 1
* 299 1
+ 5807 5816
= 5815 5817
* 124 295
+ 5819 5
* 5820 1
* 5819 1
+ 5822 56
= 5821 5823
all 5824
spec 77 5781 324
spec 5825 298 5826
spec 5818 299 5827
subst 5801 5803 5537 5814 5828
refl 5798
law 5830
subst 5800 5792 5537 5829 5831
+ 1 5795
= 5796 5833
* 5785 1
* 17 5656
= 5835 5836
spec 3788 288 3789
spec 5837 299 5838
refl 5793
law 5840
subst 5834 5791 500 5839 5841
subst 5797 5798 5538 5832 5842
* 5788 1
+ 5835 5815
= 5844 5845
* 109 298
+ 5847 5
* 5848 1
* 5847 1
+ 5850 56
= 5849 5851
all 5852
spec 77 5780 324
spec 5853 5782 5854
spec 5846 299 5855
subst 5790 5793 5538 5843 5856
= 480 3661
= 449 1
+ 5780 5781
+ 298 5860
+ 5785 5786
+ 299 5862
= 5863 1
+ 298 5781
+ 5780 5865
+ 299 5786
+ 5785 5867
+ 5785 1
= 5868 5869
+ 1 299
= 5731 5871
spec 15 298 324
spec 5872 5781 5873
refl 5866
law 5875
subst 5870 5865 5782 5874 5876
+ 299 5869
+ 5785 5731
= 5878 5879
+ 296 8
+ 296 1
+ 5 5882
= 5881 5883
all 5884
spec 34 298 324
spec 5885 5780 5886
spec 5880 5781 5887
subst 5864 5866 5783 5877 5888
= 449 5731
= 448 1
+ 5781 5780
+ 5786 1
+ 1 5786
= 5893 5894
spec 15 5781 324
spec 5895 5780 5896
+ 5781 378
+ 5786 447
= 5899 5893
spec 5758 5 5759
refl 5898
law 5902
subst 5900 378 5780 5901 5903
+ 1 447
= 448 5905
spec 5750 17 5751
refl 379
law 5908
subst 5906 377 5781 5907 5909
subst 5891 5898 5892 5904 5910
subst 5891 5892 5860 5897 5911
refl 380
law 5913
subst 5890 379 5860 5912 5914
subst 5859 5861 5783 5889 5915
refl 381
law 5917
subst 5858 380 5783 5916 5918
subst 5779 5784 5538 5857 5919
refl 387
law 5921
subst 5778 381 5538 5920 5922
subst 5536 5624 5541 5776 5923
subst 5536 5541 5107 5623 5924
refl 5533
law 5926
subst 5535 387 5107 5925 5927
+ 1 482
= 483 5929
= 479 1
+ 513 290
+ 510 5932
+ 512 293
+ 507 5934
+ 5933 5935
+ 580 348
+ 577 5937
+ 579 290
+ 514 5939
+ 5938 5940
= 5941 1
+ 507 5101
+ 510 5943
+ 577 713
+ 514 734
= 5945 5946
spec 2341 507 2342
spec 5947 5101 5948
+ 5932 5935
+ 510 5950
+ 5937 5940
+ 577 5952
= 5953 734
= 5952 1
+ 512 5099
+ 507 5956
+ 513 5957
+ 579 5109
+ 514 5959
+ 580 5960
= 5961 1
+ 513 5956
+ 507 5963
+ 580 5959
+ 514 5965
= 5966 713
+ 580 748
+ 579 755
= 5968 5969
spec 2611 512 2612
spec 5970 5099 5971
refl 5964
law 5973
subst 5967 5963 5101 5972 5974
+ 580 713
+ 514 755
= 5976 5977
spec 2611 507 2612
spec 5978 5956 5979
subst 5962 5964 5943 5975 5980
+ 290 5935
+ 513 5982
+ 348 5940
+ 580 5984
= 5985 755
= 5984 1
+ 290 5934
+ 507 5988
+ 348 5939
+ 514 5990
= 5991 713
= 5990 1
+ 512 294
+ 579 349
= 5995 748
+ 1 348
= 1397 5997
spec 15 290 324
spec 5998 293 5999
refl 5994
law 6001
subst 5996 294 5099 6000 6002
+ 348 748
+ 579 1397
= 6004 6005
spec 2915 512 2916
spec 6006 293 6007
subst 5993 5994 5956 6003 6008
refl 5989
law 6010
subst 5992 5988 5956 6009 6011
+ 348 713
+ 514 1397
= 6013 6014
spec 2915 507 2916
spec 6015 5934 6016
subst 5987 5989 5957 6012 6017
refl 5983
law 6019
subst 5986 5982 5957 6018 6020
+ 5937 1
+ 580 1397
= 6022 6023
spec 3335 290 3336
spec 6024 5935 6025
subst 5955 5983 5958 6021 6026
subst 5955 5958 5943 5981 6027
refl 5951
law 6029
subst 5954 5950 5943 6028 6030
+ 5938 1
+ 577 6022
= 6032 6033
spec 3365 5932 3366
spec 6034 5935 6035
subst 5942 5951 5944 6031 6036
subst 5942 5944 5103 5949 6037
+ 5933 375
+ 5938 478
= 6040 6032
= 478 1
+ 3939 292
+ 3938 6043
* 6044 291
+ 293 289
+ 3939 6046
* 6047 288
= 6048 1
* 6043 291
+ 3971 6050
* 6046 288
+ 3974 6052
= 6053 1
+ 507 6050
+ 514 6052
= 6056 713
= 6052 1
+ 3972 432
* 289 288
+ 3975 6060
= 6061 1
+ 512 432
+ 579 6060
= 6064 748
* 289 1
* 1 289
= 6066 6067
spec 63 292 324
spec 6068 291 6069
refl 6063
law 6071
subst 6065 432 293 6070 6072
+ 1 6060
= 6061 6074
refl 6059
law 6076
subst 6075 3972 512 3995 6077
subst 6062 6063 5934 6073 6078
* 6046 1
+ 3990 6066
= 6080 6081
+ 290 5
* 6083 1
* 290 1
+ 6085 56
= 6084 6086
all 6087
spec 77 3939 324
spec 6088 292 6089
spec 6082 291 6090
subst 6058 6059 5934 6079 6091
refl 6055
law 6093
subst 6057 6050 5934 6092 6094
+ 1 6052
= 6053 6096
refl 6051
law 6098
subst 6097 3971 507 4015 6099
subst 6054 6055 5935 6095 6100
* 6047 1
+ 4010 6080
= 6102 6103
spec 4027 6043 4028
spec 6104 291 6105
subst 6049 6051 5935 6101 6106
= 478 4101
= 434 1
+ 292 3940
+ 289 3945
= 6111 1
+ 292 3939
+ 3938 6113
+ 289 293
+ 3939 6115
= 6116 4132
+ 289 1
+ 1 289
= 6118 6119
spec 15 292 324
spec 6120 3939 6121
refl 6114
law 6123
subst 6117 6113 6043 6122 6124
+ 289 4132
+ 3939 6118
= 6126 6127
+ 347 8
+ 347 1
+ 5 6130
= 6129 6131
all 6132
spec 34 292 324
spec 6133 3938 6134
spec 6128 3939 6135
subst 6112 6114 6044 6125 6136
= 434 6118
= 433 1
+ 3939 3938
+ 1 293
= 4136 6141
spec 15 3939 324
spec 6142 3938 6143
+ 3939 372
+ 293 371
= 6146 4136
spec 3662 109 3663
refl 6145
law 6149
subst 6147 372 3938 6148 6150
+ 1 371
= 433 6152
spec 3693 124 3694
refl 373
law 6155
subst 6153 371 3939 6154 6156
subst 6139 6145 6140 6151 6157
subst 6139 6140 3940 6144 6158
refl 374
law 6160
subst 6138 373 3940 6159 6161
subst 6109 6110 6044 6137 6162
refl 375
law 6164
subst 6108 374 6044 6163 6165
subst 6042 6045 5935 6107 6166
refl 6039
law 6168
subst 6041 375 5935 6167 6169
+ 1 478
= 479 6171
= 477 1
+ 3609 289
+ 3608 6174
* 6175 288
+ 497 347
+ 3615 6177
* 6178 295
= 6179 1
* 6174 288
+ 3643 6181
* 6177 295
+ 3646 6183
= 6184 1
+ 510 6181
+ 577 6183
= 6187 734
= 6183 1
+ 3644 6060
* 347 295
+ 3647 6191
= 6192 1
+ 513 6060
+ 580 6191
= 6195 755
* 347 1
* 1 347
= 6197 6198
spec 63 289 324
spec 6199 288 6200
refl 6194
law 6202
subst 6196 6060 290 6201 6203
+ 1 6191
= 6192 6205
refl 6190
law 6207
subst 6206 3644 513 3678 6208
subst 6193 6194 5932 6204 6209
* 6177 1
+ 3668 6197
= 6211 6212
+ 305 5
* 6214 1
* 305 1
+ 6216 56
= 6215 6217
all 6218
spec 77 3609 324
spec 6219 289 6220
spec 6213 288 6221
subst 6189 6190 5932 6210 6222
refl 6186
law 6224
subst 6188 6181 5932 6223 6225
+ 1 6183
= 6184 6227
refl 6182
law 6229
subst 6228 3643 510 3709 6230
subst 6185 6186 5933 6226 6231
* 6178 1
+ 3699 6211
= 6233 6234
spec 3722 6174 3723
spec 6235 288 6236
subst 6180 6182 5933 6232 6237
= 477 3809
= 439 1
+ 289 3610
+ 347 3616
= 6242 1
+ 289 3609
+ 3608 6244
+ 347 497
+ 3615 6246
= 6247 4119
+ 1 347
= 6130 6249
spec 15 289 324
spec 6250 3609 6251
refl 6245
law 6253
subst 6248 6244 6174 6252 6254
+ 347 4119
+ 3615 6130
= 6256 6257
+ 414 8
+ 414 1
+ 5 6260
= 6259 6261
all 6262
spec 34 289 324
spec 6263 3608 6264
spec 6258 3609 6265
subst 6243 6245 6175 6255 6266
= 439 6130
= 438 1
+ 3609 367
+ 497 437
= 6271 3832
spec 3693 109 3694
refl 6270
law 6274
subst 6272 367 3608 6273 6275
+ 1 437
= 438 6277
spec 3662 124 3663
refl 368
law 6280
subst 6278 366 3609 6279 6281
subst 6269 6270 3826 6276 6282
subst 6269 3826 3610 3836 6283
refl 369
law 6285
subst 6268 368 3610 6284 6286
subst 6240 6241 6175 6267 6287
refl 370
law 6289
subst 6239 369 6175 6288 6290
subst 6173 6176 5933 6238 6291
refl 376
law 6293
subst 6172 370 5933 6292 6294
subst 5931 6039 5936 6170 6295
subst 5931 5936 5103 6038 6296
refl 388
law 6298
subst 5930 376 5103 6297 6299
subst 5098 5533 5108 5928 6300
subst 5098 5108 1942 5532 6301
subst 5097 388 1942 6302 490
subst 1934 3446 1951 5095 6303
subst 1934 1951 563 3445 6304
refl 1931
law 6306
subst 1933 392 563 6305 6307
+ 1 487
= 539 6309
= 360 1
+ 306 542
+ 357 1
+ 355 1078
= 6313 6314
spec 1925 305 1926
spec 6315 542 6316
= 360 6313
spec 1699 308 1700
refl 310
law 6320
subst 6318 309 542 6319 6321
subst 6311 6312 544 6317 6322
refl 474
law 6324
subst 6310 310 544 6323 6325
subst 541 1931 564 6308 6326
subst 541 564 538 1930 6327
subst 540 474 538 6328 6325
+ 1 546
+ 514 544
+ 513 6331
+ 512 6332
+ 511 6333
+ 510 6334
+ 509 6335
+ 508 6336
+ 507 6337
+ 506 6338
+ 505 6339
+ 504 6340
+ 503 6341
+ 502 6342
+ 500 6343
+ 498 6344
+ 496 6345
+ 6330 6346
+ 5 583
+ 581 567
+ 580 6349
+ 579 6350
+ 578 6351
+ 577 6352
+ 576 6353
+ 575 6354
+ 514 6355
+ 574 6356
+ 573 6357
+ 572 6358
+ 510 6359
+ 571 6360
+ 569 6361
+ 568 6362
+ 506 6363
+ 6348 6364
= 6365 1
+ 546 6346
+ 1 6367
+ 583 6364
+ 5 6369
= 6370 8
= 6369 1
+ 514 520
+ 513 6373
+ 512 6374
+ 511 6375
+ 510 6376
+ 509 6377
+ 508 6378
+ 507 6379
+ 506 6380
+ 505 6381
+ 504 6382
+ 503 6383
+ 502 6384
+ 500 6385
+ 498 6386
+ 496 6387
+ 293 6388
+ 355 626
+ 581 6390
+ 580 6391
+ 579 6392
+ 578 6393
+ 577 6394
+ 576 6395
+ 575 6396
+ 514 6397
+ 574 6398
+ 573 6399
+ 572 6400
+ 510 6401
+ 571 6402
+ 569 6403
+ 568 6404
+ 506 6405
+ 290 6406
= 6407 1
+ 293 6387
+ 496 6409
+ 290 6405
+ 506 6411
= 6412 657
= 6411 1
+ 293 6386
+ 498 6415
+ 290 6404
+ 568 6417
= 6418 664
= 6417 1
+ 293 6385
+ 500 6421
+ 290 6403
+ 569 6423
= 6424 671
= 6423 1
+ 293 6384
+ 502 6427
+ 290 6402
+ 571 6429
= 6430 678
= 6429 1
+ 293 6383
+ 503 6433
+ 290 6401
+ 510 6435
= 6436 685
= 6435 1
+ 293 6382
+ 504 6439
+ 290 6400
+ 572 6441
= 6442 692
= 6441 1
+ 293 6381
+ 505 6445
+ 290 6399
+ 573 6447
= 6448 699
= 6447 1
+ 293 6380
+ 506 6451
+ 290 6398
+ 574 6453
= 6454 706
= 6453 1
+ 293 6379
+ 507 6457
+ 290 6397
+ 514 6459
= 6460 713
= 6459 1
+ 293 6378
+ 508 6463
+ 290 6396
+ 575 6465
= 6466 720
= 6465 1
+ 293 6377
+ 509 6469
+ 290 6395
+ 576 6471
= 6472 727
= 6471 1
+ 293 6376
+ 510 6475
+ 290 6394
+ 577 6477
= 6478 734
= 6477 1
+ 293 6375
+ 511 6481
+ 290 6393
+ 578 6483
= 6484 741
= 6483 1
+ 293 6374
+ 512 6487
+ 290 6392
+ 579 6489
= 6490 748
= 6489 1
+ 293 6373
+ 513 6493
+ 290 6391
+ 580 6495
= 6496 755
spec 2754 520 2760
refl 6494
law 6499
subst 6497 6493 522 6498 6500
+ 290 755
+ 580 764
= 6502 6503
spec 2758 513 2759
spec 6504 6373 6505
subst 6492 6494 523 6501 6506
refl 6488
law 6508
subst 6491 6487 523 6507 6509
+ 290 748
+ 579 764
= 6511 6512
spec 2758 512 2759
spec 6513 6374 6514
subst 6486 6488 524 6510 6515
refl 6482
law 6517
subst 6485 6481 524 6516 6518
spec 2767 6375 2768
subst 6480 6482 525 6519 6520
refl 6476
law 6522
subst 6479 6475 525 6521 6523
+ 290 734
+ 577 764
= 6525 6526
spec 2758 510 2759
spec 6527 6376 6528
subst 6474 6476 526 6524 6529
refl 6470
law 6531
subst 6473 6469 526 6530 6532
spec 2776 6377 2777
subst 6468 6470 527 6533 6534
refl 6464
law 6536
subst 6467 6463 527 6535 6537
spec 2785 6378 2786
subst 6462 6464 528 6538 6539
refl 6458
law 6541
subst 6461 6457 528 6540 6542
+ 290 713
+ 514 764
= 6544 6545
spec 2758 507 2759
spec 6546 6379 6547
subst 6456 6458 529 6543 6548
refl 6452
law 6550
subst 6455 6451 529 6549 6551
spec 5398 6380 5399
subst 6450 6452 530 6552 6553
refl 6446
law 6555
subst 6449 6445 530 6554 6556
spec 2794 6381 2795
subst 6444 6446 531 6557 6558
refl 6440
law 6560
subst 6443 6439 531 6559 6561
spec 2803 6382 2804
subst 6438 6440 532 6562 6563
refl 6434
law 6565
subst 6437 6433 532 6564 6566
spec 5406 6383 5407
subst 6432 6434 533 6567 6568
refl 6428
law 6570
subst 6431 6427 533 6569 6571
spec 2812 6384 2813
subst 6426 6428 534 6572 6573
refl 6422
law 6575
subst 6425 6421 534 6574 6576
spec 5415 6385 5416
subst 6420 6422 535 6577 6578
refl 6416
law 6580
subst 6419 6415 535 6579 6581
spec 5424 6386 5425
subst 6414 6416 536 6582 6583
refl 6410
law 6585
subst 6413 6409 536 6584 6586
spec 2821 6387 2822
subst 6408 6410 537 6587 6588
+ 545 6346
+ 293 6590
+ 582 6364
+ 290 6592
= 6593 764
= 6592 1
+ 305 517
+ 304 6596
+ 514 6597
+ 513 6598
+ 512 6599
+ 511 6600
+ 510 6601
+ 509 6602
+ 508 6603
+ 507 6604
+ 506 6605
+ 505 6606
+ 504 6607
+ 503 6608
+ 502 6609
+ 500 6610
+ 498 6611
+ 496 6612
+ 290 6613
+ 356 624
+ 355 6615
+ 581 6616
+ 580 6617
+ 579 6618
+ 578 6619
+ 577 6620
+ 576 6621
+ 575 6622
+ 514 6623
+ 574 6624
+ 573 6625
+ 572 6626
+ 510 6627
+ 571 6628
+ 569 6629
+ 568 6630
+ 506 6631
+ 348 6632
= 6633 1
+ 290 6612
+ 496 6635
+ 348 6631
+ 506 6637
= 6638 657
= 6637 1
+ 290 6611
+ 498 6641
+ 348 6630
+ 568 6643
= 6644 664
= 6643 1
+ 290 6610
+ 500 6647
+ 348 6629
+ 569 6649
= 6650 671
= 6649 1
+ 290 6609
+ 502 6653
+ 348 6628
+ 571 6655
= 6656 678
= 6655 1
+ 290 6608
+ 503 6659
+ 348 6627
+ 510 6661
= 6662 685
= 6661 1
+ 290 6607
+ 504 6665
+ 348 6626
+ 572 6667
= 6668 692
= 6667 1
+ 290 6606
+ 505 6671
+ 348 6625
+ 573 6673
= 6674 699
= 6673 1
+ 290 6605
+ 506 6677
+ 348 6624
+ 574 6679
= 6680 706
= 6679 1
+ 290 6604
+ 507 6683
+ 348 6623
+ 514 6685
= 6686 713
= 6685 1
+ 290 6603
+ 508 6689
+ 348 6622
+ 575 6691
= 6692 720
= 6691 1
+ 290 6602
+ 509 6695
+ 348 6621
+ 576 6697
= 6698 727
= 6697 1
+ 290 6601
+ 510 6701
+ 348 6620
+ 577 6703
= 6704 734
= 6703 1
+ 290 6600
+ 511 6707
+ 348 6619
+ 578 6709
= 6710 741
= 6709 1
+ 290 6599
+ 512 6713
+ 348 6618
+ 579 6715
= 6716 748
= 6715 1
+ 290 6598
+ 513 6719
+ 348 6617
+ 580 6721
= 6722 755
= 6721 1
+ 290 6597
+ 514 6725
+ 348 6616
+ 581 6727
= 6728 762
= 6727 1
+ 290 6596
+ 304 6731
+ 348 6615
+ 355 6733
= 6734 766
+ 348 1078
+ 356 1397
= 6736 6737
spec 2915 305 2916
spec 6738 517 6739
refl 6732
law 6741
subst 6735 6731 519 6740 6742
+ 348 766
+ 355 1397
= 6744 6745
spec 2915 304 2916
spec 6746 6596 6747
subst 6730 6732 520 6743 6748
refl 6726
law 6750
subst 6729 6725 520 6749 6751
spec 2910 6597 2917
subst 6724 6726 6373 6752 6753
refl 6720
law 6755
subst 6723 6719 6373 6754 6756
+ 348 755
= 6758 6023
spec 2915 513 2916
spec 6759 6598 6760
subst 6718 6720 6374 6757 6761
refl 6714
law 6763
subst 6717 6713 6374 6762 6764
spec 6006 6599 6007
subst 6712 6714 6375 6765 6766
refl 6708
law 6768
subst 6711 6707 6375 6767 6769
spec 2924 6600 2925
subst 6706 6708 6376 6770 6771
refl 6702
law 6773
subst 6705 6701 6376 6772 6774
+ 348 734
+ 577 1397
= 6776 6777
spec 2915 510 2916
spec 6778 6601 6779
subst 6700 6702 6377 6775 6780
refl 6696
law 6782
subst 6699 6695 6377 6781 6783
spec 2933 6602 2934
subst 6694 6696 6378 6784 6785
refl 6690
law 6787
subst 6693 6689 6378 6786 6788
spec 2942 6603 2943
subst 6688 6690 6379 6789 6790
refl 6684
law 6792
subst 6687 6683 6379 6791 6793
spec 6015 6604 6016
subst 6682 6684 6380 6794 6795
refl 6678
law 6797
subst 6681 6677 6380 6796 6798
spec 5453 6605 5454
subst 6676 6678 6381 6799 6800
refl 6672
law 6802
subst 6675 6671 6381 6801 6803
spec 2951 6606 2952
subst 6670 6672 6382 6804 6805
refl 6666
law 6807
subst 6669 6665 6382 6806 6808
spec 2960 6607 2961
subst 6664 6666 6383 6809 6810
refl 6660
law 6812
subst 6663 6659 6383 6811 6813
spec 5461 6608 5462
subst 6658 6660 6384 6814 6815
refl 6654
law 6817
subst 6657 6653 6384 6816 6818
spec 2969 6609 2970
subst 6652 6654 6385 6819 6820
refl 6648
law 6822
subst 6651 6647 6385 6821 6823
spec 5470 6610 5471
subst 6646 6648 6386 6824 6825
refl 6642
law 6827
subst 6645 6641 6386 6826 6828
spec 5479 6611 5480
subst 6640 6642 6387 6829 6830
refl 6636
law 6832
subst 6639 6635 6387 6831 6833
spec 2978 6612 2979
subst 6634 6636 6388 6834 6835
+ 301 6346
+ 290 6837
+ 352 6364
+ 348 6839
= 6840 1397
= 6839 1
+ 308 515
+ 305 6843
+ 304 6844
+ 514 6845
+ 513 6846
+ 512 6847
+ 511 6848
+ 510 6849
+ 509 6850
+ 508 6851
+ 507 6852
+ 506 6853
+ 505 6854
+ 504 6855
+ 503 6856
+ 502 6857
+ 500 6858
+ 498 6859
+ 496 6860
+ 297 6861
+ 307 622
+ 356 6863
+ 355 6864
+ 581 6865
+ 580 6866
+ 579 6867
+ 578 6868
+ 577 6869
+ 576 6870
+ 575 6871
+ 514 6872
+ 574 6873
+ 573 6874
+ 572 6875
+ 510 6876
+ 571 6877
+ 569 6878
+ 568 6879
+ 506 6880
+ 350 6881
= 6882 1
+ 297 6860
+ 496 6884
+ 350 6880
+ 506 6886
= 6887 657
= 6886 1
+ 297 6859
+ 498 6890
+ 350 6879
+ 568 6892
= 6893 664
= 6892 1
+ 297 6858
+ 500 6896
+ 350 6878
+ 569 6898
= 6899 671
= 6898 1
+ 297 6857
+ 502 6902
+ 350 6877
+ 571 6904
= 6905 678
= 6904 1
+ 297 6856
+ 503 6908
+ 350 6876
+ 510 6910
= 6911 685
= 6910 1
+ 297 6855
+ 504 6914
+ 350 6875
+ 572 6916
= 6917 692
= 6916 1
+ 297 6854
+ 505 6920
+ 350 6874
+ 573 6922
= 6923 699
= 6922 1
+ 297 6853
+ 506 6926
+ 350 6873
+ 574 6928
= 6929 706
= 6928 1
+ 297 6852
+ 507 6932
+ 350 6872
+ 514 6934
= 6935 713
= 6934 1
+ 297 6851
+ 508 6938
+ 350 6871
+ 575 6940
= 6941 720
= 6940 1
+ 297 6850
+ 509 6944
+ 350 6870
+ 576 6946
= 6947 727
= 6946 1
+ 297 6849
+ 510 6950
+ 350 6869
+ 577 6952
= 6953 734
= 6952 1
+ 297 6848
+ 511 6956
+ 350 6868
+ 578 6958
= 6959 741
= 6958 1
+ 297 6847
+ 512 6962
+ 350 6867
+ 579 6964
= 6965 748
= 6964 1
+ 297 6846
+ 513 6968
+ 350 6866
+ 580 6970
= 6971 755
= 6970 1
+ 297 6845
+ 514 6974
+ 350 6865
+ 581 6976
= 6977 762
= 6976 1
+ 297 6844
+ 304 6980
+ 350 6864
+ 355 6982
= 6983 766
= 6982 1
+ 297 6843
+ 305 6986
+ 350 6863
+ 356 6988
= 6989 1078
+ 350 1399
+ 307 1696
= 6991 6992
spec 3069 308 3070
spec 6993 515 6994
refl 6987
law 6996
subst 6990 6986 517 6995 6997
+ 350 1078
+ 356 1696
= 6999 7000
spec 3069 305 3070
spec 7001 6843 7002
subst 6985 6987 6596 6998 7003
refl 6981
law 7005
subst 6984 6980 6596 7004 7006
+ 350 766
+ 355 1696
= 7008 7009
spec 3069 304 3070
spec 7010 6844 7011
subst 6979 6981 6597 7007 7012
refl 6975
law 7014
subst 6978 6974 6597 7013 7015
spec 3064 6845 3071
subst 6973 6975 6598 7016 7017
refl 6969
law 7019
subst 6972 6968 6598 7018 7020
+ 350 755
+ 580 1696
= 7022 7023
spec 3069 513 3070
spec 7024 6846 7025
subst 6967 6969 6599 7021 7026
refl 6963
law 7028
subst 6966 6962 6599 7027 7029
+ 350 748
+ 579 1696
= 7031 7032
spec 3069 512 3070
spec 7033 6847 7034
subst 6961 6963 6600 7030 7035
refl 6957
law 7037
subst 6960 6956 6600 7036 7038
spec 3078 6848 3079
subst 6955 6957 6601 7039 7040
refl 6951
law 7042
subst 6954 6950 6601 7041 7043
+ 350 734
+ 577 1696
= 7045 7046
spec 3069 510 3070
spec 7047 6849 7048
subst 6949 6951 6602 7044 7049
refl 6945
law 7051
subst 6948 6944 6602 7050 7052
spec 3087 6850 3088
subst 6943 6945 6603 7053 7054
refl 6939
law 7056
subst 6942 6938 6603 7055 7057
spec 3096 6851 3097
subst 6937 6939 6604 7058 7059
refl 6933
law 7061
subst 6936 6932 6604 7060 7062
+ 350 713
+ 514 1696
= 7064 7065
spec 3069 507 3070
spec 7066 6852 7067
subst 6931 6933 6605 7063 7068
refl 6927
law 7070
subst 6930 6926 6605 7069 7071
+ 350 706
+ 574 1696
= 7073 7074
spec 3069 506 3070
spec 7075 6853 7076
subst 6925 6927 6606 7072 7077
refl 6921
law 7079
subst 6924 6920 6606 7078 7080
spec 3105 6854 3106
subst 6919 6921 6607 7081 7082
refl 6915
law 7084
subst 6918 6914 6607 7083 7085
spec 3114 6855 3115
subst 6913 6915 6608 7086 7087
refl 6909
law 7089
subst 6912 6908 6608 7088 7090
+ 350 685
+ 510 1696
= 7092 7093
spec 3069 503 3070
spec 7094 6856 7095
subst 6907 6909 6609 7091 7096
refl 6903
law 7098
subst 6906 6902 6609 7097 7099
spec 3123 6857 3124
subst 6901 6903 6610 7100 7101
refl 6897
law 7103
subst 6900 6896 6610 7102 7104
+ 350 671
+ 569 1696
= 7106 7107
spec 3069 500 3070
spec 7108 6858 7109
subst 6895 6897 6611 7105 7110
refl 6891
law 7112
subst 6894 6890 6611 7111 7113
+ 350 664
+ 568 1696
= 7115 7116
spec 3069 498 3070
spec 7117 6859 7118
subst 6889 6891 6612 7114 7119
refl 6885
law 7121
subst 6888 6884 6612 7120 7122
spec 3132 6860 3133
subst 6883 6885 6613 7123 7124
+ 300 6346
+ 297 7126
+ 351 6364
+ 350 7128
= 7129 1696
= 7128 1
+ 300 6345
+ 496 7132
+ 351 6363
+ 506 7134
= 7135 657
= 7134 1
+ 300 6344
+ 498 7138
+ 351 6362
+ 568 7140
= 7141 664
= 7140 1
+ 300 6343
+ 500 7144
+ 351 6361
+ 569 7146
= 7147 671
= 7146 1
+ 300 6342
+ 502 7150
+ 351 6360
+ 571 7152
= 7153 678
= 7152 1
+ 300 6341
+ 503 7156
+ 351 6359
+ 510 7158
= 7159 685
= 7158 1
+ 300 6340
+ 504 7162
+ 351 6358
+ 572 7164
= 7165 692
= 7164 1
+ 300 6339
+ 505 7168
+ 351 6357
+ 573 7170
= 7171 699
= 7170 1
+ 300 6338
+ 506 7174
+ 351 6356
+ 574 7176
= 7177 706
= 7176 1
+ 300 6337
+ 507 7180
+ 351 6355
+ 514 7182
= 7183 713
= 7182 1
+ 300 6336
+ 508 7186
+ 351 6354
+ 575 7188
= 7189 720
= 7188 1
+ 300 6335
+ 509 7192
+ 351 6353
+ 576 7194
= 7195 727
= 7194 1
+ 300 6334
+ 510 7198
+ 351 6352
+ 577 7200
= 7201 734
= 7200 1
+ 300 6333
+ 511 7204
+ 351 6351
+ 578 7206
= 7207 741
= 7206 1
+ 300 6332
+ 512 7210
+ 351 6350
+ 579 7212
= 7213 748
= 7212 1
+ 300 6331
+ 513 7216
+ 351 6349
+ 580 7218
= 7219 755
= 7218 1
+ 300 544
+ 514 7222
+ 351 567
+ 581 7224
= 7225 762
= 7224 1
+ 300 543
+ 304 7228
+ 351 566
+ 355 7230
= 7231 766
= 7230 1
+ 300 542
+ 305 7234
+ 351 565
+ 356 7236
= 7237 1078
+ 351 1399
+ 307 3198
= 7239 7240
spec 3213 308 3214
spec 7241 307 7242
refl 7235
law 7244
subst 7238 7234 6843 7243 7245
+ 351 1078
+ 356 3198
= 7247 7248
spec 3213 305 3214
spec 7249 542 7250
subst 7233 7235 6844 7246 7251
refl 7229
law 7253
subst 7232 7228 6844 7252 7254
+ 351 766
+ 355 3198
= 7256 7257
spec 3213 304 3214
spec 7258 543 7259
subst 7227 7229 6845 7255 7260
refl 7223
law 7262
subst 7226 7222 6845 7261 7263
+ 351 762
+ 581 3198
= 7265 7266
spec 3213 514 3214
spec 7267 544 7268
subst 7221 7223 6846 7264 7269
refl 7217
law 7271
subst 7220 7216 6846 7270 7272
+ 351 755
+ 580 3198
= 7274 7275
spec 3213 513 3214
spec 7276 6331 7277
subst 7215 7217 6847 7273 7278
refl 7211
law 7280
subst 7214 7210 6847 7279 7281
+ 351 748
+ 579 3198
= 7283 7284
spec 3213 512 3214
spec 7285 6332 7286
subst 7209 7211 6848 7282 7287
refl 7205
law 7289
subst 7208 7204 6848 7288 7290
spec 3208 6333 3215
subst 7203 7205 6849 7291 7292
refl 7199
law 7294
subst 7202 7198 6849 7293 7295
+ 351 734
+ 577 3198
= 7297 7298
spec 3213 510 3214
spec 7299 6334 7300
subst 7197 7199 6850 7296 7301
refl 7193
law 7303
subst 7196 7192 6850 7302 7304
spec 3223 6335 3224
subst 7191 7193 6851 7305 7306
refl 7187
law 7308
subst 7190 7186 6851 7307 7309
spec 3232 6336 3233
subst 7185 7187 6852 7310 7311
refl 7181
law 7313
subst 7184 7180 6852 7312 7314
+ 351 713
+ 514 3198
= 7316 7317
spec 3213 507 3214
spec 7318 6337 7319
subst 7179 7181 6853 7315 7320
refl 7175
law 7322
subst 7178 7174 6853 7321 7323
spec 5591 6338 5592
subst 7173 7175 6854 7324 7325
refl 7169
law 7327
subst 7172 7168 6854 7326 7328
spec 3241 6339 3242
subst 7167 7169 6855 7329 7330
refl 7163
law 7332
subst 7166 7162 6855 7331 7333
spec 3250 6340 3251
subst 7161 7163 6856 7334 7335
refl 7157
law 7337
subst 7160 7156 6856 7336 7338
+ 351 685
= 7340 5608
spec 3213 503 3214
spec 7341 6341 7342
subst 7155 7157 6857 7339 7343
refl 7151
law 7345
subst 7154 7150 6857 7344 7346
spec 3259 6342 3260
subst 7149 7151 6858 7347 7348
refl 7145
law 7350
subst 7148 7144 6858 7349 7351
+ 351 671
+ 569 3198
= 7353 7354
spec 3213 500 3214
spec 7355 6343 7356
subst 7143 7145 6859 7352 7357
refl 7139
law 7359
subst 7142 7138 6859 7358 7360
spec 5600 6344 5601
subst 7137 7139 6860 7361 7362
refl 7133
law 7364
subst 7136 7132 6860 7363 7365
spec 3268 6345 3269
subst 7131 7133 6861 7366 7367
refl 7127
law 7369
subst 7130 7126 6861 7368 7370
spec 3286 6346 3292
subst 6842 7127 6862 7371 7372
subst 6842 6862 6613 7125 7373
refl 6838
law 7375
subst 6841 6837 6613 7374 7376
spec 3301 6346 3307
subst 6595 6838 6614 7377 7378
subst 6595 6614 6388 6836 7379
refl 6591
law 7381
subst 6594 6590 6388 7380 7382
spec 3316 6346 3322
subst 6372 6591 6389 7383 7384
subst 6372 6389 537 6589 7385
refl 6368
law 7387
subst 6371 6367 537 7386 7388
+ 6348 1
+ 5 3314
= 7390 7391
spec 23 1 324
spec 22 546 7393
spec 7392 6346 7394
subst 6366 6368 538 7389 7395
+ 6330 403
+ 6348 471
= 7398 7390
= 471 1
+ 511 6331
+ 509 7401
+ 508 7402
+ 505 7403
+ 504 7404
+ 502 7405
+ 496 7406
+ 7407 3464
+ 578 6349
+ 576 7409
+ 575 7410
+ 573 7411
+ 572 7412
+ 571 7413
+ 506 7414
+ 514 3509
+ 574 7416
+ 510 7417
+ 569 7418
+ 568 7419
+ 7415 7420
= 7421 1
+ 7406 3464
+ 496 7423
+ 7414 7420
+ 506 7425
= 7426 657
= 7425 1
+ 500 6342
+ 498 7429
+ 502 7430
+ 569 6360
+ 568 7432
+ 571 7433
= 7434 1
+ 502 7429
+ 498 7436
+ 571 7432
+ 568 7438
= 7439 664
+ 571 671
+ 569 678
= 7441 7442
spec 4516 500 4517
spec 7443 6342 7444
refl 7437
law 7446
subst 7440 7436 6344 7445 7447
+ 571 664
+ 568 678
= 7449 7450
spec 4516 498 4517
spec 7451 7429 7452
subst 7435 7437 6345 7448 7453
+ 7405 3464
+ 502 7455
+ 7413 7420
+ 571 7457
= 7458 678
= 7457 1
+ 503 6340
+ 500 7461
+ 498 7462
+ 504 7463
+ 510 6358
+ 569 7465
+ 568 7466
+ 572 7467
= 7468 1
+ 504 7462
+ 498 7470
+ 572 7466
+ 568 7472
= 7473 664
= 7472 1
+ 504 7461
+ 500 7476
+ 572 7465
+ 569 7478
= 7479 671
+ 572 685
+ 510 692
= 7481 7482
spec 4535 503 4536
spec 7483 6340 7484
refl 7477
law 7486
subst 7480 7476 6342 7485 7487
+ 572 671
+ 569 692
= 7489 7490
spec 4535 500 4536
spec 7491 7461 7492
subst 7475 7477 7429 7488 7493
refl 7471
law 7495
subst 7474 7470 7429 7494 7496
+ 572 664
+ 568 692
= 7498 7499
spec 4535 498 4536
spec 7500 7462 7501
subst 7469 7471 7430 7497 7502
+ 7404 3464
+ 504 7504
+ 7412 7420
+ 572 7506
= 7507 692
= 7506 1
+ 503 6339
+ 500 7510
+ 498 7511
+ 505 7512
+ 510 6357
+ 569 7514
+ 568 7515
+ 573 7516
= 7517 1
+ 505 7511
+ 498 7519
+ 573 7515
+ 568 7521
= 7522 664
= 7521 1
+ 505 7510
+ 500 7525
+ 573 7514
+ 569 7527
= 7528 671
+ 573 685
+ 510 699
= 7530 7531
spec 4554 503 4555
spec 7532 6339 7533
refl 7526
law 7535
subst 7529 7525 7461 7534 7536
+ 573 671
+ 569 699
= 7538 7539
spec 4554 500 4555
spec 7540 7510 7541
subst 7524 7526 7462 7537 7542
refl 7520
law 7544
subst 7523 7519 7462 7543 7545
+ 573 664
+ 568 699
= 7547 7548
spec 4554 498 4555
spec 7549 7511 7550
subst 7518 7520 7463 7546 7551
+ 7403 3464
+ 505 7553
+ 7411 7420
+ 573 7555
= 7556 699
= 7555 1
+ 507 6336
+ 506 7559
+ 503 7560
+ 500 7561
+ 498 7562
+ 508 7563
+ 514 6354
+ 574 7565
+ 510 7566
+ 569 7567
+ 568 7568
+ 575 7569
= 7570 1
+ 508 7562
+ 498 7572
+ 575 7568
+ 568 7574
= 7575 664
= 7574 1
+ 508 7561
+ 500 7578
+ 575 7567
+ 569 7580
= 7581 671
= 7580 1
+ 508 7560
+ 503 7584
+ 575 7566
+ 510 7586
= 7587 685
= 7586 1
+ 508 7559
+ 506 7590
+ 575 7565
+ 574 7592
= 7593 706
+ 575 713
+ 514 720
= 7595 7596
spec 4573 507 4574
spec 7597 6336 7598
refl 7591
law 7600
subst 7594 7590 6338 7599 7601
+ 575 706
+ 574 720
= 7603 7604
spec 4573 506 4574
spec 7605 7559 7606
subst 7589 7591 6339 7602 7607
refl 7585
law 7609
subst 7588 7584 6339 7608 7610
+ 575 685
+ 510 720
= 7612 7613
spec 4573 503 4574
spec 7614 7560 7615
subst 7583 7585 7510 7611 7616
refl 7579
law 7618
subst 7582 7578 7510 7617 7619
+ 575 671
+ 569 720
= 7621 7622
spec 4573 500 4574
spec 7623 7561 7624
subst 7577 7579 7511 7620 7625
refl 7573
law 7627
subst 7576 7572 7511 7626 7628
+ 575 664
+ 568 720
= 7630 7631
spec 4573 498 4574
spec 7632 7562 7633
subst 7571 7573 7512 7629 7634
+ 7402 3464
+ 508 7636
+ 7410 7420
+ 575 7638
= 7639 720
= 7638 1
+ 507 6335
+ 506 7642
+ 503 7643
+ 500 7644
+ 498 7645
+ 509 7646
+ 514 6353
+ 574 7648
+ 510 7649
+ 569 7650
+ 568 7651
+ 576 7652
= 7653 1
+ 509 7645
+ 498 7655
+ 576 7651
+ 568 7657
= 7658 664
= 7657 1
+ 509 7644
+ 500 7661
+ 576 7650
+ 569 7663
= 7664 671
= 7663 1
+ 509 7643
+ 503 7667
+ 576 7649
+ 510 7669
= 7670 685
= 7669 1
+ 509 7642
+ 506 7673
+ 576 7648
+ 574 7675
= 7676 706
+ 576 713
+ 514 727
= 7678 7679
spec 4592 507 4593
spec 7680 6335 7681
refl 7674
law 7683
subst 7677 7673 7559 7682 7684
+ 576 706
+ 574 727
= 7686 7687
spec 4592 506 4593
spec 7688 7642 7689
subst 7672 7674 7560 7685 7690
refl 7668
law 7692
subst 7671 7667 7560 7691 7693
+ 576 685
+ 510 727
= 7695 7696
spec 4592 503 4593
spec 7697 7643 7698
subst 7666 7668 7561 7694 7699
refl 7662
law 7701
subst 7665 7661 7561 7700 7702
+ 576 671
+ 569 727
= 7704 7705
spec 4592 500 4593
spec 7706 7644 7707
subst 7660 7662 7562 7703 7708
refl 7656
law 7710
subst 7659 7655 7562 7709 7711
+ 576 664
+ 568 727
= 7713 7714
spec 4592 498 4593
spec 7715 7645 7716
subst 7654 7656 7563 7712 7717
+ 7401 3464
+ 509 7719
+ 7409 7420
+ 576 7721
= 7722 727
= 7721 1
+ 510 6333
+ 507 7725
+ 506 7726
+ 503 7727
+ 500 7728
+ 498 7729
+ 511 7730
+ 577 6351
+ 514 7732
+ 574 7733
+ 510 7734
+ 569 7735
+ 568 7736
+ 578 7737
= 7738 1
+ 511 7729
+ 498 7740
+ 578 7736
+ 568 7742
= 7743 664
= 7742 1
+ 511 7728
+ 500 7746
+ 578 7735
+ 569 7748
= 7749 671
= 7748 1
+ 511 7727
+ 503 7752
+ 578 7734
+ 510 7754
= 7755 685
= 7754 1
+ 511 7726
+ 506 7758
+ 578 7733
+ 574 7760
= 7761 706
= 7760 1
+ 511 7725
+ 507 7764
+ 578 7732
+ 514 7766
= 7767 713
+ 578 734
+ 577 741
= 7769 7770
spec 4611 510 4612
spec 7771 6333 7772
refl 7765
law 7774
subst 7768 7764 6335 7773 7775
+ 578 713
+ 514 741
= 7777 7778
spec 4611 507 4612
spec 7779 7725 7780
subst 7763 7765 7642 7776 7781
refl 7759
law 7783
subst 7762 7758 7642 7782 7784
+ 578 706
+ 574 741
= 7786 7787
spec 4611 506 4612
spec 7788 7726 7789
subst 7757 7759 7643 7785 7790
refl 7753
law 7792
subst 7756 7752 7643 7791 7793
+ 578 685
+ 510 741
= 7795 7796
spec 4611 503 4612
spec 7797 7727 7798
subst 7751 7753 7644 7794 7799
refl 7747
law 7801
subst 7750 7746 7644 7800 7802
+ 578 671
+ 569 741
= 7804 7805
spec 4611 500 4612
spec 7806 7728 7807
subst 7745 7747 7645 7803 7808
refl 7741
law 7810
subst 7744 7740 7645 7809 7811
+ 578 664
+ 568 741
= 7813 7814
spec 4611 498 4612
spec 7815 7729 7816
subst 7739 7741 7646 7812 7817
+ 6331 3464
+ 511 7819
+ 6349 7420
+ 578 7821
= 7822 741
= 7821 1
+ 513 544
+ 512 7825
+ 510 7826
+ 507 7827
+ 506 7828
+ 503 7829
+ 500 7830
+ 498 7831
+ 514 7832
+ 580 567
+ 579 7834
+ 577 7835
+ 514 7836
+ 574 7837
+ 510 7838
+ 569 7839
+ 568 7840
+ 581 7841
= 7842 1
+ 514 7831
+ 498 7844
+ 581 7840
+ 568 7846
= 7847 664
= 7846 1
+ 514 7830
+ 500 7850
+ 581 7839
+ 569 7852
= 7853 671
= 7852 1
+ 514 7829
+ 503 7856
+ 581 7838
+ 510 7858
= 7859 685
= 7858 1
+ 514 7828
+ 506 7862
+ 581 7837
+ 574 7864
= 7865 706
= 7864 1
+ 514 7827
+ 507 7868
+ 581 7836
+ 514 7870
= 7871 713
= 7870 1
+ 514 7826
+ 510 7874
+ 581 7835
+ 577 7876
= 7877 734
= 7876 1
+ 514 7825
+ 512 7880
+ 581 7834
+ 579 7882
= 7883 748
+ 581 755
+ 580 762
= 7885 7886
* 288 2141
+ 7888 8
+ 7888 1
+ 5 7890
= 7889 7891
all 7892
spec 34 514 324
spec 7893 513 7894
spec 7887 544 7895
refl 7881
law 7897
subst 7884 7880 6332 7896 7898
+ 581 748
+ 579 762
= 7900 7901
spec 7893 512 7894
spec 7902 7825 7903
subst 7879 7881 6333 7899 7904
refl 7875
law 7906
subst 7878 7874 6333 7905 7907
+ 581 734
+ 577 762
= 7909 7910
spec 7893 510 7894
spec 7911 7826 7912
subst 7873 7875 7725 7908 7913
refl 7869
law 7915
subst 7872 7868 7725 7914 7916
+ 581 713
+ 514 762
= 7918 7919
spec 7893 507 7894
spec 7920 7827 7921
subst 7867 7869 7726 7917 7922
refl 7863
law 7924
subst 7866 7862 7726 7923 7925
+ 581 706
+ 574 762
= 7927 7928
spec 7893 506 7894
spec 7929 7828 7930
subst 7861 7863 7727 7926 7931
refl 7857
law 7933
subst 7860 7856 7727 7932 7934
+ 581 685
+ 510 762
= 7936 7937
spec 7893 503 7894
spec 7938 7829 7939
subst 7855 7857 7728 7935 7940
refl 7851
law 7942
subst 7854 7850 7728 7941 7943
+ 581 671
+ 569 762
= 7945 7946
spec 7893 500 7894
spec 7947 7830 7948
subst 7849 7851 7729 7944 7949
refl 7845
law 7951
subst 7848 7844 7729 7950 7952
+ 581 664
+ 568 762
= 7954 7955
spec 7893 498 7894
spec 7956 7831 7957
subst 7843 7845 7730 7953 7958
+ 544 3464
+ 514 7960
+ 567 7420
+ 581 7962
= 7963 762
= 7962 1
+ 513 543
+ 512 7966
+ 510 7967
+ 507 7968
+ 506 7969
+ 503 7970
+ 500 7971
+ 498 7972
+ 304 7973
+ 580 566
+ 579 7975
+ 577 7976
+ 514 7977
+ 574 7978
+ 510 7979
+ 569 7980
+ 568 7981
+ 355 7982
= 7983 1
+ 304 7972
+ 498 7985
+ 355 7981
+ 568 7987
= 7988 664
= 7987 1
+ 304 7971
+ 500 7991
+ 355 7980
+ 569 7993
= 7994 671
= 7993 1
+ 304 7970
+ 503 7997
+ 355 7979
+ 510 7999
= 8000 685
= 7999 1
+ 304 7969
+ 506 8003
+ 355 7978
+ 574 8005
= 8006 706
= 8005 1
+ 304 7968
+ 507 8009
+ 355 7977
+ 514 8011
= 8012 713
= 8011 1
+ 304 7967
+ 510 8015
+ 355 7976
+ 577 8017
= 8018 734
= 8017 1
+ 304 7966
+ 512 8021
+ 355 7975
+ 579 8023
= 8024 748
spec 792 543 793
refl 8022
law 8027
subst 8025 8021 7825 8026 8028
spec 801 7966 802
subst 8020 8022 7826 8029 8030
refl 8016
law 8032
subst 8019 8015 7826 8031 8033
spec 819 7967 820
subst 8014 8016 7827 8034 8035
refl 8010
law 8037
subst 8013 8009 7827 8036 8038
spec 846 7968 847
subst 8008 8010 7828 8039 8040
refl 8004
law 8042
subst 8007 8003 7828 8041 8043
spec 855 7969 856
subst 8002 8004 7829 8044 8045
refl 7998
law 8047
subst 8001 7997 7829 8046 8048
spec 882 7970 883
subst 7996 7998 7830 8049 8050
refl 7992
law 8052
subst 7995 7991 7830 8051 8053
spec 900 7971 901
subst 7990 7992 7831 8054 8055
refl 7986
law 8057
subst 7989 7985 7831 8056 8058
spec 909 7972 910
subst 7984 7986 7832 8059 8060
+ 543 3464
+ 304 8062
+ 566 7420
+ 355 8064
= 8065 766
= 8064 1
+ 513 542
+ 512 8068
+ 510 8069
+ 507 8070
+ 506 8071
+ 503 8072
+ 500 8073
+ 498 8074
+ 305 8075
+ 580 565
+ 579 8077
+ 577 8078
+ 514 8079
+ 574 8080
+ 510 8081
+ 569 8082
+ 568 8083
+ 356 8084
= 8085 1
+ 305 8074
+ 498 8087
+ 356 8083
+ 568 8089
= 8090 664
= 8089 1
+ 305 8073
+ 500 8093
+ 356 8082
+ 569 8095
= 8096 671
= 8095 1
+ 305 8072
+ 503 8099
+ 356 8081
+ 510 8101
= 8102 685
= 8101 1
+ 305 8071
+ 506 8105
+ 356 8080
+ 574 8107
= 8108 706
= 8107 1
+ 305 8070
+ 507 8111
+ 356 8079
+ 514 8113
= 8114 713
= 8113 1
+ 305 8069
+ 510 8117
+ 356 8078
+ 577 8119
= 8120 734
= 8119 1
+ 305 8068
+ 512 8123
+ 356 8077
+ 579 8125
= 8126 748
spec 1104 542 1105
refl 8124
law 8129
subst 8127 8123 7966 8128 8130
spec 1113 8068 1114
subst 8122 8124 7967 8131 8132
refl 8118
law 8134
subst 8121 8117 7967 8133 8135
spec 1131 8069 1132
subst 8116 8118 7968 8136 8137
refl 8112
law 8139
subst 8115 8111 7968 8138 8140
spec 1158 8070 1159
subst 8110 8112 7969 8141 8142
refl 8106
law 8144
subst 8109 8105 7969 8143 8145
spec 1167 8071 1168
subst 8104 8106 7970 8146 8147
refl 8100
law 8149
subst 8103 8099 7970 8148 8150
spec 1194 8072 1195
subst 8098 8100 7971 8151 8152
refl 8094
law 8154
subst 8097 8093 7971 8153 8155
spec 1212 8073 1213
subst 8092 8094 7972 8156 8157
refl 8088
law 8159
subst 8091 8087 7972 8158 8160
spec 1221 8074 1222
subst 8086 8088 7973 8161 8162
+ 542 3464
+ 305 8164
+ 565 7420
+ 356 8166
= 8167 1078
= 8166 1
+ 513 307
+ 512 8170
+ 510 8171
+ 507 8172
+ 506 8173
+ 503 8174
+ 500 8175
+ 498 8176
+ 308 8177
+ 580 358
+ 579 8179
+ 577 8180
+ 514 8181
+ 574 8182
+ 510 8183
+ 569 8184
+ 568 8185
+ 307 8186
= 8187 1
+ 308 8176
+ 498 8189
+ 307 8185
+ 568 8191
= 8192 664
= 8191 1
+ 308 8175
+ 500 8195
+ 307 8184
+ 569 8197
= 8198 671
= 8197 1
+ 308 8174
+ 503 8201
+ 307 8183
+ 510 8203
= 8204 685
= 8203 1
+ 308 8173
+ 506 8207
+ 307 8182
+ 574 8209
= 8210 706
= 8209 1
+ 308 8172
+ 507 8213
+ 307 8181
+ 514 8215
= 8216 713
= 8215 1
+ 308 8171
+ 510 8219
+ 307 8180
+ 577 8221
= 8222 734
= 8221 1
+ 308 8170
+ 512 8225
+ 307 8179
+ 579 8227
= 8228 748
spec 1433 307 1434
refl 8226
law 8231
subst 8229 8225 8068 8230 8232
spec 1442 8170 1443
subst 8224 8226 8069 8233 8234
refl 8220
law 8236
subst 8223 8219 8069 8235 8237
spec 1460 8171 1461
subst 8218 8220 8070 8238 8239
refl 8214
law 8241
subst 8217 8213 8070 8240 8242
spec 1487 8172 1488
subst 8212 8214 8071 8243 8244
refl 8208
law 8246
subst 8211 8207 8071 8245 8247
spec 1496 8173 1497
subst 8206 8208 8072 8248 8249
refl 8202
law 8251
subst 8205 8201 8072 8250 8252
spec 1523 8174 1524
subst 8200 8202 8073 8253 8254
refl 8196
law 8256
subst 8199 8195 8073 8255 8257
spec 1541 8175 1542
subst 8194 8196 8074 8258 8259
refl 8190
law 8261
subst 8193 8189 8074 8260 8262
spec 1550 8176 1551
subst 8188 8190 8075 8263 8264
+ 307 3464
+ 308 8266
+ 358 7420
+ 307 8268
= 8269 1399
= 8268 1
+ 307 3463
+ 498 8272
+ 358 7419
+ 568 8274
= 8275 664
= 8274 1
+ 307 3462
+ 500 8278
+ 358 7418
+ 569 8280
= 8281 671
= 8280 1
+ 307 3461
+ 503 8284
+ 358 7417
+ 510 8286
= 8287 685
= 8286 1
+ 307 3460
+ 506 8290
+ 358 7416
+ 574 8292
= 8293 706
= 8292 1
+ 307 3459
+ 507 8296
+ 358 3509
+ 514 8298
= 8299 713
= 8298 1
+ 307 3458
+ 510 8302
+ 358 3508
+ 577 8304
= 8305 734
= 8304 1
+ 307 513
+ 512 8308
+ 358 580
+ 579 8310
= 8311 748
spec 1699 513 1700
refl 8309
law 8314
subst 8312 8308 8170 8313 8315
spec 1759 513 1760
subst 8307 8309 8171 8316 8317
refl 8303
law 8319
subst 8306 8302 8171 8318 8320
spec 1777 3458 1778
subst 8301 8303 8172 8321 8322
refl 8297
law 8324
subst 8300 8296 8172 8323 8325
spec 1804 3459 1805
subst 8295 8297 8173 8326 8327
refl 8291
law 8329
subst 8294 8290 8173 8328 8330
spec 1813 3460 1814
subst 8289 8291 8174 8331 8332
refl 8285
law 8334
subst 8288 8284 8174 8333 8335
spec 1840 3461 1841
subst 8283 8285 8175 8336 8337
refl 8279
law 8339
subst 8282 8278 8175 8338 8340
spec 1858 3462 1859
subst 8277 8279 8176 8341 8342
refl 8273
law 8344
subst 8276 8272 8176 8343 8345
spec 1867 3463 1868
subst 8271 8273 8177 8346 8347
refl 8267
law 8349
subst 8270 8266 8177 8348 8350
spec 1891 3464 1897
subst 8169 8267 8178 8351 8352
subst 8169 8178 8075 8265 8353
refl 8165
law 8355
subst 8168 8164 8075 8354 8356
spec 1906 3464 1912
subst 8067 8165 8076 8357 8358
subst 8067 8076 7973 8163 8359
refl 8063
law 8361
subst 8066 8062 7973 8360 8362
spec 1921 3464 1927
subst 7965 8063 7974 8363 8364
subst 7965 7974 7832 8061 8365
refl 7961
law 8367
subst 7964 7960 7832 8366 8368
+ 6349 1
+ 581 1919
= 8370 8371
+ 7888 5
+ 8373 1
= 8374 7889
all 8375
spec 23 514 324
spec 8376 544 8377
spec 8372 3464 8378
subst 7824 7961 7833 8369 8379
subst 7824 7833 7730 7959 8380
refl 7820
law 8382
subst 7823 7819 7730 8381 8383
+ 7409 1
+ 578 8370
= 8385 8386
spec 4630 6331 4631
spec 8387 3464 8388
subst 7724 7820 7731 8384 8389
subst 7724 7731 7646 7818 8390
refl 7720
law 8392
subst 7723 7719 7646 8391 8393
+ 7410 1
+ 576 8385
= 8395 8396
spec 4644 7401 4645
spec 8397 3464 8398
subst 7641 7720 7647 8394 8399
subst 7641 7647 7563 7718 8400
refl 7637
law 8402
subst 7640 7636 7563 8401 8403
+ 7411 1
+ 575 8395
= 8405 8406
spec 4658 7402 4659
spec 8407 3464 8408
subst 7558 7637 7564 8404 8409
subst 7558 7564 7512 7635 8410
refl 7554
law 8412
subst 7557 7553 7512 8411 8413
+ 7412 1
+ 573 8405
= 8415 8416
spec 4672 7403 4673
spec 8417 3464 8418
subst 7509 7554 7513 8414 8419
subst 7509 7513 7463 7552 8420
refl 7505
law 8422
subst 7508 7504 7463 8421 8423
+ 7413 1
+ 572 8415
= 8425 8426
spec 4686 7404 4687
spec 8427 3464 8428
subst 7460 7505 7464 8424 8429
subst 7460 7464 7430 7503 8430
refl 7456
law 8432
subst 7459 7455 7430 8431 8433
+ 7414 1
+ 571 8425
= 8435 8436
spec 4700 7405 4701
spec 8437 3464 8438
subst 7428 7456 7431 8434 8439
subst 7428 7431 6345 7454 8440
refl 7424
law 8442
subst 7427 7423 6345 8441 8443
+ 7415 1
+ 506 8435
= 8445 8446
spec 4714 7406 4715
spec 8447 3464 8448
subst 7422 7424 6346 8444 8449
+ 7407 402
+ 7415 470
= 8452 8445
= 470 1
+ 3464 0
add0 3464
law 8456
+ 3464 401
+ 7420 469
+ 7420 1
= 8459 8460
= 469 1
* 1950 0
mul0 1950
law 8464
= 469 3468
refl 401
law 8467
subst 8466 339 1950 5083 8468
subst 8462 8463 0 8465 8469
refl 8458
law 8471
subst 8461 401 0 8470 8472
+ 1 469
= 470 8474
= 464 1
* 3464 51
* 7420 51
= 8478 1
* 498 51
* 3463 51
+ 8480 8481
* 568 51
* 7419 51
+ 8483 8484
= 8485 1
+ 498 8481
+ 568 8484
= 8488 664
= 8484 1
* 500 51
* 3462 51
+ 8491 8492
* 569 51
* 7418 51
+ 8494 8495
= 8496 1
+ 500 8492
+ 569 8495
= 8499 671
= 8495 1
* 503 51
* 3461 51
+ 8502 8503
* 510 51
* 7417 51
+ 8505 8506
= 8507 1
+ 503 8503
+ 510 8506
= 8510 685
= 8506 1
* 3460 51
+ 4221 8513
* 574 51
* 7416 51
+ 8515 8516
= 8517 1
+ 506 8513
+ 574 8516
= 8520 706
= 8516 1
* 507 51
* 3459 51
+ 8523 8524
* 3509 51
+ 4285 8526
= 8527 1
+ 507 8524
+ 514 8526
= 8530 713
= 8526 1
* 3458 51
+ 8505 8533
* 577 51
* 3508 51
+ 8535 8536
= 8537 1
+ 510 8533
+ 577 8536
= 8540 734
= 8536 1
* 512 51
* 513 51
+ 8543 8544
* 579 51
* 580 51
+ 8546 8547
= 8548 1
+ 512 8544
+ 579 8547
= 8551 748
spec 53 513 324
refl 8550
law 8554
subst 8552 8544 513 8553 8555
+ 1 8547
= 8548 8557
spec 53 512 324
refl 8545
law 8560
subst 8558 8543 512 8559 8561
subst 8549 8550 3458 8556 8562
* 3508 1
* 579 1
* 580 1
+ 8565 8566
= 8564 8567
* 3347 1
* 2465 1
+ 8570 56
= 8569 8571
all 8572
spec 77 512 324
spec 8573 513 8574
spec 8568 51 8575
subst 8542 8545 3458 8563 8576
refl 8539
law 8578
subst 8541 8533 3458 8577 8579
+ 1 8536
= 8537 8581
spec 53 510 324
refl 8534
law 8584
subst 8582 8505 510 8583 8585
subst 8538 8539 3459 8580 8586
* 3509 1
* 577 1
+ 8589 8564
= 8588 8590
* 3362 1
* 2336 1
+ 8593 56
= 8592 8594
all 8595
spec 77 510 324
spec 8596 3458 8597
spec 8591 51 8598
subst 8532 8534 3459 8587 8599
refl 8529
law 8601
subst 8531 8524 3459 8600 8602
+ 1 8526
= 8527 8604
spec 53 507 324
refl 8525
law 8607
subst 8605 8523 507 8606 8608
subst 8528 8529 3460 8603 8609
* 7416 1
* 514 1
+ 8612 8588
= 8611 8613
* 3377 1
+ 4307 56
= 8615 8616
all 8617
spec 77 507 324
spec 8618 3459 8619
spec 8614 51 8620
subst 8522 8525 3460 8610 8621
refl 8519
law 8623
subst 8521 8513 3460 8622 8624
+ 1 8516
= 8517 8626
spec 53 506 324
refl 8514
law 8629
subst 8627 4221 506 8628 8630
subst 8518 8519 3461 8625 8631
* 7417 1
+ 4462 8611
= 8633 8634
* 3392 1
* 2142 1
+ 8637 56
= 8636 8638
all 8639
spec 77 506 324
spec 8640 3460 8641
spec 8635 51 8642
subst 8512 8514 3461 8632 8643
refl 8509
law 8645
subst 8511 8503 3461 8644 8646
+ 1 8506
= 8507 8648
spec 53 503 324
refl 8504
law 8651
subst 8649 8502 503 8650 8652
subst 8508 8509 3462 8647 8653
* 7418 1
* 510 1
+ 8656 8633
= 8655 8657
* 3407 1
+ 8589 56
= 8659 8660
all 8661
spec 77 503 324
spec 8662 3461 8663
spec 8658 51 8664
subst 8501 8504 3462 8654 8665
refl 8498
law 8667
subst 8500 8492 3462 8666 8668
+ 1 8495
= 8496 8670
spec 53 500 324
refl 8493
law 8673
subst 8671 8491 500 8672 8674
subst 8497 8498 3463 8669 8675
* 7419 1
* 569 1
+ 8678 8655
= 8677 8679
* 3422 1
* 2024 1
+ 8682 56
= 8681 8683
all 8684
spec 77 500 324
spec 8685 3462 8686
spec 8680 51 8687
subst 8490 8493 3463 8676 8688
refl 8487
law 8690
subst 8489 8481 3463 8689 8691
+ 1 8484
= 8485 8693
spec 53 498 324
refl 8482
law 8696
subst 8694 8480 498 8695 8697
subst 8486 8487 3464 8692 8698
* 7420 1
* 568 1
+ 8701 8677
= 8700 8702
* 3437 1
* 1985 1
+ 8705 56
= 8704 8706
all 8707
spec 77 498 324
spec 8708 3463 8709
spec 8703 51 8710
subst 8479 8482 3464 8699 8711
= 464 52
refl 400
law 8714
subst 8713 342 3464 4194 8715
subst 8476 8477 3464 8712 8716
refl 402
law 8718
subst 8475 400 3464 8717 8719
subst 8454 8458 8455 8473 8720
subst 8454 8455 3464 8457 8721
refl 8451
law 8723
subst 8453 402 3464 8722 8724
+ 1 470
= 471 8726
= 452 1
+ 514 306
+ 511 8729
+ 509 8730
+ 508 8731
+ 505 542
+ 504 8733
+ 502 8734
+ 496 8735
+ 8732 8736
+ 581 357
+ 578 8738
+ 576 8739
+ 575 8740
+ 573 565
+ 572 8742
+ 571 8743
+ 506 8744
+ 8741 8745
= 8746 1
+ 505 7402
+ 504 8748
+ 502 8749
+ 496 8750
+ 508 8751
+ 573 7410
+ 572 8753
+ 571 8754
+ 506 8755
+ 575 8756
= 8757 1
+ 508 8750
+ 496 8759
+ 575 8755
+ 506 8761
= 8762 657
= 8761 1
+ 508 8749
+ 502 8765
+ 575 8754
+ 571 8767
= 8768 678
= 8767 1
+ 508 8748
+ 504 8771
+ 575 8753
+ 572 8773
= 8774 692
spec 4770 7402 4771
refl 8772
law 8777
subst 8775 8771 7404 8776 8778
+ 575 692
+ 572 720
= 8780 8781
spec 4573 504 4574
spec 8782 8748 8783
subst 8770 8772 7405 8779 8784
refl 8766
law 8786
subst 8769 8765 7405 8785 8787
spec 4778 8749 4779
subst 8764 8766 7406 8788 8789
refl 8760
law 8791
subst 8763 8759 7406 8790 8792
+ 575 657
+ 506 720
= 8794 8795
spec 4573 496 4574
spec 8796 8750 8797
subst 8758 8760 7407 8793 8798
+ 8731 8736
+ 508 8800
+ 8740 8745
+ 575 8802
= 8803 720
= 8802 1
+ 505 7401
+ 504 8806
+ 502 8807
+ 496 8808
+ 509 8809
+ 573 7409
+ 572 8811
+ 571 8812
+ 506 8813
+ 576 8814
= 8815 1
+ 509 8808
+ 496 8817
+ 576 8813
+ 506 8819
= 8820 657
= 8819 1
+ 509 8807
+ 502 8823
+ 576 8812
+ 571 8825
= 8826 678
= 8825 1
+ 509 8806
+ 504 8829
+ 576 8811
+ 572 8831
= 8832 692
+ 576 699
+ 573 727
= 8834 8835
spec 4592 505 4593
spec 8836 7401 8837
refl 8830
law 8839
subst 8833 8829 8748 8838 8840
+ 576 692
+ 572 727
= 8842 8843
spec 4592 504 4593
spec 8844 8806 8845
subst 8828 8830 8749 8841 8846
refl 8824
law 8848
subst 8827 8823 8749 8847 8849
+ 576 678
+ 571 727
= 8851 8852
spec 4592 502 4593
spec 8853 8807 8854
subst 8822 8824 8750 8850 8855
refl 8818
law 8857
subst 8821 8817 8750 8856 8858
+ 576 657
+ 506 727
= 8860 8861
spec 4592 496 4593
spec 8862 8808 8863
subst 8816 8818 8751 8859 8864
+ 8730 8736
+ 509 8866
+ 8739 8745
+ 576 8868
= 8869 727
= 8868 1
+ 505 6331
+ 504 8872
+ 502 8873
+ 496 8874
+ 511 8875
+ 573 6349
+ 572 8877
+ 571 8878
+ 506 8879
+ 578 8880
= 8881 1
+ 511 8874
+ 496 8883
+ 578 8879
+ 506 8885
= 8886 657
= 8885 1
+ 511 8873
+ 502 8889
+ 578 8878
+ 571 8891
= 8892 678
= 8891 1
+ 511 8872
+ 504 8895
+ 578 8877
+ 572 8897
= 8898 692
spec 4809 6331 4810
refl 8896
law 8901
subst 8899 8895 8806 8900 8902
+ 578 692
+ 572 741
= 8904 8905
spec 4611 504 4612
spec 8906 8872 8907
subst 8894 8896 8807 8903 8908
refl 8890
law 8910
subst 8893 8889 8807 8909 8911
spec 4818 8873 4819
subst 8888 8890 8808 8912 8913
refl 8884
law 8915
subst 8887 8883 8808 8914 8916
+ 578 657
+ 506 741
= 8918 8919
spec 4611 496 4612
spec 8920 8874 8921
subst 8882 8884 8809 8917 8922
+ 8729 8736
+ 511 8924
+ 8738 8745
+ 578 8926
= 8927 741
= 8926 1
+ 505 544
+ 504 8930
+ 502 8931
+ 496 8932
+ 514 8933
+ 573 567
+ 572 8935
+ 571 8936
+ 506 8937
+ 581 8938
= 8939 1
+ 514 8932
+ 496 8941
+ 581 8937
+ 506 8943
= 8944 657
= 8943 1
+ 514 8931
+ 502 8947
+ 581 8936
+ 571 8949
= 8950 678
= 8949 1
+ 514 8930
+ 504 8953
+ 581 8935
+ 572 8955
= 8956 692
+ 581 699
+ 573 762
= 8958 8959
spec 7893 505 7894
spec 8960 544 8961
refl 8954
law 8963
subst 8957 8953 8872 8962 8964
+ 581 692
+ 572 762
= 8966 8967
spec 7893 504 7894
spec 8968 8930 8969
subst 8952 8954 8873 8965 8970
refl 8948
law 8972
subst 8951 8947 8873 8971 8973
+ 581 678
+ 571 762
= 8975 8976
spec 7893 502 7894
spec 8977 8931 8978
subst 8946 8948 8874 8974 8979
refl 8942
law 8981
subst 8945 8941 8874 8980 8982
+ 581 657
+ 506 762
= 8984 8985
spec 7893 496 7894
spec 8986 8932 8987
subst 8940 8942 8875 8983 8988
+ 306 8736
+ 514 8990
+ 357 8745
+ 581 8992
= 8993 762
= 8992 1
+ 505 543
+ 504 8996
+ 502 8997
+ 496 8998
+ 304 8999
+ 573 566
+ 572 9001
+ 571 9002
+ 506 9003
+ 355 9004
= 9005 1
+ 304 8998
+ 496 9007
+ 355 9003
+ 506 9009
= 9010 657
= 9009 1
+ 304 8997
+ 502 9013
+ 355 9002
+ 571 9015
= 9016 678
= 9015 1
+ 304 8996
+ 504 9019
+ 355 9001
+ 572 9021
= 9022 692
spec 864 543 865
refl 9020
law 9025
subst 9023 9019 8930 9024 9026
spec 873 8996 874
subst 9018 9020 8931 9027 9028
refl 9014
law 9030
subst 9017 9013 8931 9029 9031
spec 891 8997 892
subst 9012 9014 8932 9032 9033
refl 9008
law 9035
subst 9011 9007 8932 9034 9036
spec 918 8998 919
subst 9006 9008 8933 9037 9038
+ 305 8736
+ 304 9040
+ 356 8745
+ 355 9042
= 9043 766
= 9042 1
+ 305 8735
+ 496 9046
+ 356 8744
+ 506 9048
= 9049 657
= 9048 1
+ 305 8734
+ 502 9052
+ 356 8743
+ 571 9054
= 9055 678
= 9054 1
+ 305 8733
+ 504 9058
+ 356 8742
+ 572 9060
= 9061 692
spec 1176 542 1177
refl 9059
law 9064
subst 9062 9058 8996 9063 9065
spec 1185 8733 1186
subst 9057 9059 8997 9066 9067
refl 9053
law 9069
subst 9056 9052 8997 9068 9070
spec 1203 8734 1204
subst 9051 9053 8998 9071 9072
refl 9047
law 9074
subst 9050 9046 8998 9073 9075
spec 1230 8735 1231
subst 9045 9047 8999 9076 9077
refl 9041
law 9079
subst 9044 9040 8999 9078 9080
spec 6315 8736 6316
subst 8995 9041 9000 9081 9082
subst 8995 9000 8933 9039 9083
refl 8991
law 9085
subst 8994 8990 8933 9084 9086
+ 8738 1
+ 581 6313
= 9088 9089
spec 8376 306 8377
spec 9090 8736 9091
subst 8929 8991 8934 9087 9092
subst 8929 8934 8875 8989 9093
refl 8925
law 9095
subst 8928 8924 8875 9094 9096
+ 8739 1
+ 578 9088
= 9098 9099
spec 4630 8729 4631
spec 9100 8736 9101
subst 8871 8925 8876 9097 9102
subst 8871 8876 8809 8923 9103
refl 8867
law 9105
subst 8870 8866 8809 9104 9106
+ 8740 1
+ 576 9098
= 9108 9109
spec 4644 8730 4645
spec 9110 8736 9111
subst 8805 8867 8810 9107 9112
subst 8805 8810 8751 8865 9113
refl 8801
law 9115
subst 8804 8800 8751 9114 9116
+ 8741 1
+ 575 9108
= 9118 9119
spec 4658 8731 4659
spec 9120 8736 9121
subst 8747 8801 8752 9117 9122
subst 8747 8752 7407 8799 9123
+ 8732 398
+ 8741 451
= 9126 9118
= 451 1
+ 505 308
+ 496 9129
+ 504 307
+ 502 9131
+ 9130 9132
+ 573 307
+ 506 9134
+ 572 358
+ 571 9136
+ 9135 9137
= 9138 1
+ 9129 9132
+ 496 9140
+ 9134 9137
+ 506 9142
= 9143 657
= 9142 1
+ 504 542
+ 502 9146
+ 505 9147
+ 572 565
+ 571 9149
+ 573 9150
= 9151 1
+ 505 9146
+ 502 9153
+ 573 9149
+ 571 9155
= 9156 678
+ 573 692
+ 572 699
= 9158 9159
spec 4554 504 4555
spec 9160 542 9161
refl 9154
law 9163
subst 9157 9153 8734 9162 9164
+ 573 678
+ 571 699
= 9166 9167
spec 4554 502 4555
spec 9168 9146 9169
subst 9152 9154 8735 9165 9170
+ 308 9132
+ 505 9172
+ 307 9137
+ 573 9174
= 9175 699
= 9174 1
+ 308 9131
+ 502 9178
+ 307 9136
+ 571 9180
= 9181 678
spec 1514 307 1515
refl 9179
law 9184
subst 9182 9178 9146 9183 9185
spec 1532 9131 1533
subst 9177 9179 9147 9186 9187
refl 9173
law 9189
subst 9176 9172 9147 9188 9190
+ 9134 1
= 9192 1504
spec 4672 308 4673
spec 9193 9132 9194
subst 9145 9173 9148 9191 9195
subst 9145 9148 8735 9171 9196
refl 9141
law 9198
subst 9144 9140 8735 9197 9199
+ 9135 1
+ 506 9192
= 9201 9202
spec 4714 9129 4715
spec 9203 9132 9204
subst 9139 9141 8736 9200 9205
+ 9130 397
+ 9135 450
= 9208 9201
= 450 1
* 5783 296
* 5788 292
= 9212 1
* 5780 296
* 5782 296
+ 9214 9215
* 5785 292
* 5787 292
+ 9217 9218
= 9219 1
+ 502 9215
+ 571 9218
= 9222 678
= 9218 1
* 5781 296
+ 9225 307
* 5786 292
+ 9227 358
= 9228 1698
spec 5809 296 5810
refl 9226
law 9231
subst 9229 9225 504 9230 9232
spec 5818 296 5827
subst 9224 9226 9131 9233 9234
refl 9221
law 9236
subst 9223 9215 9131 9235 9237
+ 1 9218
= 9219 9239
spec 5837 296 5838
refl 9216
law 9242
subst 9240 9214 502 9241 9243
subst 9220 9221 9132 9238 9244
spec 5846 296 5855
subst 9213 9216 9132 9245 9246
= 450 3692
refl 397
law 9249
subst 9248 380 5783 5916 9250
subst 9210 9211 9132 9247 9251
refl 9207
law 9253
subst 9209 397 9132 9252 9254
+ 1 450
= 451 9256
= 445 1
* 5631 299
* 5635 296
= 9260 1
* 5628 299
* 5630 299
+ 9262 9263
* 5634 296
+ 5649 9265
= 9266 1
+ 496 9263
+ 506 9265
= 9269 657
= 9265 1
* 5629 299
+ 9272 308
* 5633 296
+ 9274 307
+ 1 307
= 9275 9276
spec 5658 299 5659
refl 9273
law 9279
subst 9277 9272 505 9278 9280
spec 5667 299 5676
subst 9271 9273 9129 9281 9282
refl 9268
law 9284
subst 9270 9263 9129 9283 9285
+ 1 9265
= 9266 9287
spec 5687 299 5688
refl 9264
law 9290
subst 9288 9262 496 9289 9291
subst 9267 9268 9130 9286 9292
spec 5696 299 5703
subst 9261 9264 9130 9293 9294
= 445 3661
refl 396
law 9297
subst 9296 385 5631 5769 9298
subst 9258 9259 9130 9295 9299
refl 398
law 9301
subst 9257 396 9130 9300 9302
subst 9128 9207 9133 9255 9303
subst 9128 9133 8736 9206 9304
refl 9125
law 9306
subst 9127 398 8736 9305 9307
+ 1 451
= 452 9309
= 441 1
+ 514 305
+ 509 9312
+ 511 304
+ 508 9314
+ 9313 9315
+ 581 356
+ 576 9317
+ 578 355
+ 575 9319
+ 9318 9320
= 9321 1
+ 508 8730
+ 509 9323
+ 576 720
+ 575 727
= 9325 9326
spec 4592 508 4593
spec 9327 8730 9328
+ 9312 9315
+ 509 9330
+ 9317 9320
+ 576 9332
= 9333 727
= 9332 1
+ 511 306
+ 508 9336
+ 514 9337
+ 578 357
+ 575 9339
+ 581 9340
= 9341 1
+ 514 9336
+ 508 9343
+ 581 9339
+ 575 9345
= 9346 720
+ 581 741
= 9348 4626
spec 7893 511 7894
spec 9349 306 9350
refl 9344
law 9352
subst 9347 9343 8730 9351 9353
+ 581 720
+ 575 762
= 9355 9356
spec 7893 508 7894
spec 9357 9336 9358
subst 9342 9344 9323 9354 9359
+ 305 9315
+ 514 9361
+ 356 9320
+ 581 9363
= 9364 762
= 9363 1
+ 305 9314
+ 508 9367
+ 356 9319
+ 575 9369
= 9370 720
= 9369 1
+ 305 304
+ 511 9373
+ 356 355
+ 578 9375
= 9376 741
+ 1 356
= 1078 9378
spec 15 305 324
spec 9379 304 9380
refl 9374
law 9382
subst 9377 9373 306 9381 9383
spec 1122 304 1123
subst 9372 9374 9336 9384 9385
refl 9368
law 9387
subst 9371 9367 9336 9386 9388
spec 1149 9314 1150
subst 9366 9368 9337 9389 9390
refl 9362
law 9392
subst 9365 9361 9337 9391 9393
+ 9317 1
= 9395 1094
spec 8376 305 8377
spec 9396 9315 9397
subst 9335 9362 9338 9394 9398
subst 9335 9338 9323 9360 9399
refl 9331
law 9401
subst 9334 9330 9323 9400 9402
+ 9318 1
+ 576 9395
= 9404 9405
spec 4644 9312 4645
spec 9406 9315 9407
subst 9322 9331 9324 9403 9408
subst 9322 9324 8732 9329 9409
+ 9313 394
+ 9318 440
= 9412 9404
= 440 1
* 6175 291
* 6178 288
= 9416 1
* 6174 291
+ 4992 9418
* 6177 288
+ 4995 9420
= 9421 1
+ 508 9418
+ 575 9420
= 9424 720
= 9420 1
* 289 291
+ 4993 9427
* 347 288
+ 4996 9429
= 9430 1
+ 511 9427
+ 578 9429
= 9433 741
spec 6199 291 6200
refl 9432
law 9436
subst 9434 9427 304 9435 9437
+ 1 9429
= 9430 9439
refl 9428
law 9441
subst 9440 4993 511 5010 9442
subst 9431 9432 9314 9438 9443
spec 6213 291 6221
subst 9426 9428 9314 9444 9445
refl 9423
law 9447
subst 9425 9418 9314 9446 9448
+ 1 9420
= 9421 9450
refl 9419
law 9452
subst 9451 4992 508 5024 9453
subst 9422 9423 9315 9449 9454
spec 6235 291 6236
subst 9417 9419 9315 9455 9456
= 440 4101
refl 394
law 9459
subst 9458 369 6175 6288 9460
subst 9414 9415 9315 9457 9461
refl 9411
law 9463
subst 9413 394 9315 9462 9464
+ 1 440
= 441 9466
= 435 1
* 6044 288
* 6047 295
= 9470 1
* 6043 288
+ 4880 9472
* 6046 295
+ 4882 9474
= 9475 1
+ 509 9472
+ 576 9474
= 9478 727
= 9474 1
+ 3974 3983
* 289 295
+ 4883 9482
= 9483 1
+ 514 3983
+ 581 9482
= 9486 762
spec 6068 288 6069
refl 9485
law 9489
subst 9487 3983 305 9488 9490
+ 1 9482
= 9483 9492
refl 9481
law 9494
subst 9493 3974 514 4896 9495
subst 9484 9485 9312 9491 9496
spec 6082 288 6090
subst 9480 9481 9312 9497 9498
refl 9477
law 9500
subst 9479 9472 9312 9499 9501
+ 1 9474
= 9475 9503
refl 9473
law 9505
subst 9504 4880 509 4910 9506
subst 9476 9477 9313 9502 9507
spec 6104 288 6105
subst 9471 9473 9313 9508 9509
= 435 3809
refl 393
law 9512
subst 9511 374 6044 6163 9513
subst 9468 9469 9313 9510 9514
refl 395
law 9516
subst 9467 393 9313 9515 9517
subst 9311 9411 9316 9465 9518
subst 9311 9316 8732 9410 9519
refl 399
law 9521
subst 9310 395 8732 9520 9522
subst 8728 9125 8737 9308 9523
subst 8728 8737 7407 9124 9524
refl 403
law 9526
subst 8727 399 7407 9525 9527
subst 7400 8451 7408 8725 9528
subst 7400 7408 6346 8450 9529
refl 7397
law 9531
subst 7399 403 6346 9530 9532
+ 1 471
= 472 9534
= 408 1
+ 546 1
+ 583 5
= 9538 1
+ 1 545
+ 293 9540
spec 2830 545 2831
+ 545 1
+ 293 9543
+ 582 5
+ 290 9545
= 9546 764
= 9545 1
+ 1 301
+ 290 9549
spec 2757 301 2985
+ 301 1
+ 290 9552
+ 352 5
+ 348 9554
= 9555 1397
= 9554 1
+ 1 300
+ 297 9558
spec 3141 300 3142
+ 300 1
+ 297 9561
+ 351 5
+ 350 9563
= 9564 1696
spec 3200 1 3201
refl 9562
law 9567
subst 9565 9561 9558 9566 9568
spec 3286 1 3292
subst 9557 9562 9559 9569 9570
subst 9557 9559 9549 9560 9571
refl 9553
law 9573
subst 9556 9552 9549 9572 9574
spec 3301 1 3307
subst 9548 9553 9550 9575 9576
subst 9548 9550 9540 9551 9577
refl 9544
law 9579
subst 9547 9543 9540 9578 9580
spec 3316 1 3322
subst 9539 9544 9541 9581 9582
subst 9539 9541 6330 9542 9583
= 408 13
= 353 1
+ 5099 301
spec 5488 301 5489
+ 1 352
= 353 9589
refl 302
law 9591
subst 9590 294 5099 6000 9592
subst 9586 9587 546 9588 9593
refl 303
law 9595
subst 9585 302 546 9594 9596
subst 9536 9537 6330 9584 9597
refl 405
law 9599
subst 9535 303 6330 9598 9600
subst 473 7397 6347 9533 9601
subst 473 6347 538 7396 9602
subst 473 538 474 6329 9603
subst 473 474 406 494 9604
mp 407 431 9605
intro 9606
+ 52 485
+ 483 9608
+ 464 3468
+ 452 9610
= 9609 9611
= 1 468
subst 9613 339 342 324 5081
+ 3661 481
+ 479 9615
+ 464 485
+ 9616 9617
+ 445 3692
+ 441 9619
+ 9620 9617
= 9618 9621
= 1 449
subst 9623 380 385 324 5914
+ 3809 478
+ 445 481
+ 9625 9626
+ 9627 9617
+ 435 4101
+ 9629 9626
+ 9630 9617
= 9628 9631
= 1 439
subst 9633 369 374 324 6286
+ 393 375
+ 396 386
+ 9635 9636
+ 400 390
+ 9637 9638
refl 9639
law 9640
subst 9632 374 369 9634 9641
subst 9622 385 380 9624 9642
subst 9612 342 339 9614 9643
mp 404 9607 9644
mp 311 365 9645
intro 9646
mp 364 324 9647
intro 9648
gen 9649
mp 345 324 9650
intro 9651
dne 9652
intro 9653
s 288
+ 9655 1
= 9656 291
imp 9657 86
all 9658
imp 9659 86
s 295
+ 9661 1
= 9662 288
imp 9663 86
all 9664
imp 9665 86
+ 461 1
= 9667 5
imp 9668 86
all 9669
imp 9670 86
* 5 295
+ 465 9672
+ 9673 1
+ 5780 462
= 9674 9675
imp 9676 86
all 9677
imp 9678 86
imp 9671 9679
imp 9666 9680
* 18 298
* 110 299
+ 9682 9683
s 298
+ 9685 1
= 9686 295
imp 9687 86
all 9688
imp 9689 86
* 5 298
+ 5785 9691
+ 9692 1
* 17 298
+ 9672 9694
= 9693 9695
imp 9696 86
all 9697
imp 9698 86
imp 105 9699
imp 9690 9700
all 9701
* 110 298
* 18 299
+ 9703 9704
= 243 298
imp 9706 86
all 9707
imp 9708 86
+ 9694 229
+ 9710 1
+ 9691 252
= 9711 9712
imp 9713 86
all 9714
imp 9715 86
imp 105 9716
imp 9709 9717
all 9718
all 9719
spec 262 124 324
spec 9720 291 9721
spec 9702 9705 9722
spec 9681 9684 9723
= 7 288
imp 9725 86
all 9726
imp 9727 86
+ 291 0
= 1 288
+ 288 0
= 1 9731
add0 291
law 9733
refl 9729
law 9735
subst 9732 9729 291 9734 9736
refl 291
law 9738
subst 9730 291 9729 9737 9739
+ 295 0
s 9741
+ 9742 1
= 9743 5
imp 9744 86
all 9745
imp 9746 86
+ 124 0
= 1 291
= 1 9729
add0 124
law 9751
refl 9748
law 9753
subst 9750 9748 124 9752 9754
refl 124
law 9756
subst 9749 124 9748 9755 9757
subst 9747 9748 124 9758 324
subst 9728 9729 291 9740 9759
mp 9660 9724 9760
mp 335 9761 324
mp 346 9654 9762
intro 9763
s 296
+ 9765 1
= 9766 299
imp 9767 86
all 9768
imp 9769 86
s 292
+ 9771 1
= 9772 296
imp 9773 86
all 9774
imp 9775 86
+ 455 1
= 9777 5
imp 9778 86
all 9779
imp 9780 86
* 5 292
+ 459 9782
+ 9783 1
+ 3936 456
= 9784 9785
imp 9786 86
all 9787
imp 9788 86
imp 9781 9789
imp 9776 9790
s 289
+ 9792 1
= 9793 292
imp 9794 86
all 9795
imp 9796 86
* 5 289
+ 3944 9798
+ 9799 1
* 17 289
+ 9782 9801
= 9800 9802
imp 9803 86
all 9804
imp 9805 86
imp 105 9806
imp 9797 9807
all 9808
= 243 289
imp 9810 86
all 9811
imp 9812 86
+ 9801 229
+ 9814 1
+ 9798 252
= 9815 9816
imp 9817 86
all 9818
imp 9819 86
imp 105 9820
imp 9813 9821
all 9822
all 9823
spec 262 298 324
spec 9824 299 9825
spec 9809 110 9826
spec 9791 18 9827
= 7 296
imp 9829 86
all 9830
imp 9831 86
+ 299 0
= 1 296
+ 296 0
= 1 9835
add0 299
law 9837
refl 9833
law 9839
subst 9836 9833 299 9838 9840
refl 299
law 9842
subst 9834 299 9833 9841 9843
+ 292 0
s 9845
+ 9846 1
= 9847 5
imp 9848 86
all 9849
imp 9850 86
+ 298 0
= 1 299
= 1 9833
add0 298
law 9855
refl 9852
law 9857
subst 9854 9852 298 9856 9858
refl 298
law 9860
subst 9853 298 9852 9859 9861
subst 9851 9852 298 9862 324
subst 9832 9833 299 9844 9863
mp 9770 9828 9864
mp 321 9865 324
mp 335 9764 9866
intro 9867
mp 323 324 9868
intro 324
imp 9789 9781
imp 9776 9871
imp 9806 105
imp 9797 9873
all 9874
imp 9820 105
imp 9813 9876
all 9877
all 9878
spec 268 298 324
spec 9879 299 9880
spec 9875 110 9881
spec 9872 18 9882
mp 9770 9883 9864
mp 335 9884 324
mp 321 9870 9885
intro 9886
imp 9679 9671
imp 9666 9888
imp 9699 105
imp 9690 9890
all 9891
imp 9716 105
imp 9709 9893
all 9894
all 9895
spec 268 124 324
spec 9896 291 9897
spec 9892 9705 9898
spec 9889 9684 9899
mp 9660 9900 9760
mp 346 9901 324
mp 335 9887 9902
intro 9903
+ 467 1
= 9905 463
imp 9906 86
all 9907
imp 9908 86
spec 9907 1 324
+ 394 393
+ 397 396
+ 9911 9912
* 303 51
* 310 0
+ 9914 9915
+ 9913 9916
+ 375 370
+ 386 381
+ 9918 9919
* 310 51
* 303 0
+ 9921 9922
+ 9920 9923
= 9917 9924
+ 339 9924
+ 342 9924
= 9926 9927
+ 468 1
+ 463 1
= 9929 9930
= 468 463
imp 9931 9932
+ 288 109
* 9934 292
+ 291 124
* 9936 289
+ 9935 9937
* 9938 295
* 9936 292
* 9934 289
+ 9940 9941
* 9942 298
+ 9939 9943
+ 9944 17
+ 9945 1
= 9946 8
= 9945 5
imp 9947 9948
all 9949
spec 40 339 324
spec 9950 342 9951
spec 9933 9924 9952
mp 9928 9953 324
intro 9954
+ 478 477
+ 481 480
+ 9956 9957
* 360 51
* 408 0
+ 9959 9960
+ 9958 9961
+ 468 9962
= 9963 1
+ 342 9917
+ 463 9962
= 9930 9966
+ 440 435
+ 450 445
+ 9968 9969
* 408 51
* 360 0
+ 9971 9972
+ 9970 9973
= 1 9974
refl 9917
law 9976
subst 9975 9917 9924 324 9977
refl 9927
law 9979
subst 9967 9924 9917 9978 9980
+ 463 9974
= 1 9982
= 9982 1
+ 511 522
+ 509 9985
+ 508 9986
+ 505 9987
+ 504 9988
+ 502 9989
+ 496 9990
+ 1 9991
+ 3464 9992
+ 290 6390
+ 581 9994
+ 578 9995
+ 576 9996
+ 575 9997
+ 573 9998
+ 572 9999
+ 571 10000
+ 506 10001
+ 5 10002
+ 7420 10003
= 10004 1
+ 496 535
+ 1 10006
+ 498 10007
+ 580 9995
+ 579 10009
+ 578 10010
+ 577 10011
+ 576 10012
+ 575 10013
+ 514 10014
+ 574 10015
+ 573 10016
+ 572 10017
+ 510 10018
+ 571 10019
+ 569 10020
+ 506 10021
+ 5 10022
+ 568 10023
= 10024 1
+ 498 10006
+ 1 10026
+ 568 10022
+ 5 10028
= 10029 8
spec 1984 535 1992
refl 10027
law 10032
subst 10030 10026 537 10031 10033
spec 1999 10006 2000
subst 10025 10027 538 10034 10035
+ 3463 9992
+ 498 10037
+ 7419 10003
+ 568 10039
= 10040 664
= 10039 1
+ 496 534
+ 1 10043
+ 500 10044
+ 506 10020
+ 5 10046
+ 569 10047
= 10048 1
+ 500 10043
+ 1 10050
+ 569 10046
+ 5 10052
= 10053 8
spec 2023 534 2031
refl 10051
law 10056
subst 10054 10050 10006 10055 10057
spec 2038 10043 2039
subst 10049 10051 10007 10058 10059
+ 3462 9992
+ 500 10061
+ 7418 10003
+ 569 10063
= 10064 671
= 10063 1
+ 502 532
+ 496 10067
+ 1 10068
+ 503 10069
+ 571 10018
+ 506 10071
+ 5 10072
+ 510 10073
= 10074 1
+ 503 10068
+ 1 10076
+ 510 10072
+ 5 10078
= 10079 8
= 10078 1
+ 503 10067
+ 496 10082
+ 510 10071
+ 506 10084
= 10085 657
spec 2070 532 2076
refl 10083
law 10088
subst 10086 10082 534 10087 10089
spec 2083 10067 2084
subst 10081 10083 10043 10090 10091
refl 10077
law 10093
subst 10080 10076 10043 10092 10094
spec 2092 10068 2093
subst 10075 10077 10044 10095 10096
+ 3461 9992
+ 503 10098
+ 7417 10003
+ 510 10100
= 10101 685
= 10100 1
+ 505 529
+ 504 10104
+ 502 10105
+ 496 10106
+ 1 10107
+ 506 10108
+ 573 10015
+ 572 10110
+ 571 10111
+ 506 10112
+ 5 10113
+ 574 10114
= 10115 1
+ 506 10107
+ 1 10117
+ 574 10113
+ 5 10119
= 10120 8
= 10119 1
+ 506 10106
+ 496 10123
+ 574 10112
+ 506 10125
= 10126 657
= 10125 1
+ 506 10105
+ 502 10129
+ 574 10111
+ 571 10131
= 10132 678
= 10131 1
+ 506 10104
+ 504 10135
+ 574 10110
+ 572 10137
= 10138 692
spec 2140 529 2149
refl 10136
law 10141
subst 10139 10135 531 10140 10142
spec 2156 10104 2157
subst 10134 10136 532 10143 10144
refl 10130
law 10146
subst 10133 10129 532 10145 10147
spec 2165 10105 2166
subst 10128 10130 10067 10148 10149
refl 10124
law 10151
subst 10127 10123 10067 10150 10152
spec 2174 10106 2175
subst 10122 10124 10068 10153 10154
refl 10118
law 10156
subst 10121 10117 10068 10155 10157
spec 2183 10107 2184
subst 10116 10118 10069 10158 10159
+ 3460 9992
+ 506 10161
+ 7416 10003
+ 574 10163
= 10164 706
= 10163 1
+ 505 528
+ 504 10167
+ 502 10168
+ 496 10169
+ 1 10170
+ 507 10171
+ 573 10014
+ 572 10173
+ 571 10174
+ 506 10175
+ 5 10176
+ 514 10177
= 10178 1
+ 507 10170
+ 1 10180
+ 514 10176
+ 5 10182
= 10183 8
= 10182 1
+ 507 10169
+ 496 10186
+ 514 10175
+ 506 10188
= 10189 657
= 10188 1
+ 507 10168
+ 502 10192
+ 514 10174
+ 571 10194
= 10195 678
= 10194 1
+ 507 10167
+ 504 10198
+ 514 10173
+ 572 10200
= 10201 692
spec 2231 528 2237
refl 10199
law 10204
subst 10202 10198 10104 10203 10205
spec 2244 10167 2245
subst 10197 10199 10105 10206 10207
refl 10193
law 10209
subst 10196 10192 10105 10208 10210
spec 2253 10168 2254
subst 10191 10193 10106 10211 10212
refl 10187
law 10214
subst 10190 10186 10106 10213 10215
spec 2262 10169 2263
subst 10185 10187 10107 10216 10217
refl 10181
law 10219
subst 10184 10180 10107 10218 10220
spec 2271 10170 2272
subst 10179 10181 10108 10221 10222
+ 3459 9992
+ 507 10224
+ 3509 10003
+ 514 10226
= 10227 713
= 10226 1
+ 509 525
+ 508 10230
+ 505 10231
+ 504 10232
+ 502 10233
+ 496 10234
+ 1 10235
+ 510 10236
+ 576 10011
+ 575 10238
+ 573 10239
+ 572 10240
+ 571 10241
+ 506 10242
+ 5 10243
+ 577 10244
= 10245 1
+ 510 10235
+ 1 10247
+ 577 10243
+ 5 10249
= 10250 8
= 10249 1
+ 510 10234
+ 496 10253
+ 577 10242
+ 506 10255
= 10256 657
= 10255 1
+ 510 10233
+ 502 10259
+ 577 10241
+ 571 10261
= 10262 678
= 10261 1
+ 510 10232
+ 504 10265
+ 577 10240
+ 572 10267
= 10268 692
= 10267 1
+ 510 10231
+ 505 10271
+ 577 10239
+ 573 10273
= 10274 699
= 10273 1
+ 510 10230
+ 508 10277
+ 577 10238
+ 575 10279
= 10280 720
spec 2335 525 2343
refl 10278
law 10283
subst 10281 10277 527 10282 10284
spec 2350 10230 2351
subst 10276 10278 528 10285 10286
refl 10272
law 10288
subst 10275 10271 528 10287 10289
spec 2359 10231 2360
subst 10270 10272 10167 10290 10291
refl 10266
law 10293
subst 10269 10265 10167 10292 10294
spec 2368 10232 2369
subst 10264 10266 10168 10295 10296
refl 10260
law 10298
subst 10263 10259 10168 10297 10299
spec 2377 10233 2378
subst 10258 10260 10169 10300 10301
refl 10254
law 10303
subst 10257 10253 10169 10302 10304
spec 2386 10234 2387
subst 10252 10254 10170 10305 10306
refl 10248
law 10308
subst 10251 10247 10170 10307 10309
spec 2073 10235 2393
subst 10246 10248 10171 10310 10311
+ 3458 9992
+ 510 10313
+ 3508 10003
+ 577 10315
= 10316 734
= 10315 1
+ 511 523
+ 509 10319
+ 508 10320
+ 505 10321
+ 504 10322
+ 502 10323
+ 496 10324
+ 1 10325
+ 512 10326
+ 578 10009
+ 576 10328
+ 575 10329
+ 573 10330
+ 572 10331
+ 571 10332
+ 506 10333
+ 5 10334
+ 579 10335
= 10336 1
+ 512 10325
+ 1 10338
+ 579 10334
+ 5 10340
= 10341 8
= 10340 1
+ 512 10324
+ 496 10344
+ 579 10333
+ 506 10346
= 10347 657
= 10346 1
+ 512 10323
+ 502 10350
+ 579 10332
+ 571 10352
= 10353 678
= 10352 1
+ 512 10322
+ 504 10356
+ 579 10331
+ 572 10358
= 10359 692
= 10358 1
+ 512 10321
+ 505 10362
+ 579 10330
+ 573 10364
= 10365 699
= 10364 1
+ 512 10320
+ 508 10368
+ 579 10329
+ 575 10370
= 10371 720
= 10370 1
+ 512 10319
+ 509 10374
+ 579 10328
+ 576 10376
= 10377 727
spec 2464 523 2472
refl 10375
law 10380
subst 10378 10374 525 10379 10381
spec 2479 10319 2480
subst 10373 10375 10230 10382 10383
refl 10369
law 10385
subst 10372 10368 10230 10384 10386
spec 2488 10320 2489
subst 10367 10369 10231 10387 10388
refl 10363
law 10390
subst 10366 10362 10231 10389 10391
spec 2497 10321 2498
subst 10361 10363 10232 10392 10393
refl 10357
law 10395
subst 10360 10356 10232 10394 10396
spec 2506 10322 2507
subst 10355 10357 10233 10397 10398
refl 10351
law 10400
subst 10354 10350 10233 10399 10401
spec 2515 10323 2516
subst 10349 10351 10234 10402 10403
refl 10345
law 10405
subst 10348 10344 10234 10404 10406
spec 2524 10324 2525
subst 10343 10345 10235 10407 10408
refl 10339
law 10410
subst 10342 10338 10235 10409 10411
spec 2533 10325 2534
subst 10337 10339 10236 10412 10413
+ 513 9992
+ 512 10415
+ 580 10003
+ 579 10417
= 10418 748
= 10417 1
+ 513 9991
+ 1 10421
+ 580 10002
+ 5 10423
= 10424 8
= 10423 1
+ 513 9990
+ 496 10427
+ 580 10001
+ 506 10429
= 10430 657
= 10429 1
+ 513 9989
+ 502 10433
+ 580 10000
+ 571 10435
= 10436 678
= 10435 1
+ 513 9988
+ 504 10439
+ 580 9999
+ 572 10441
= 10442 692
= 10441 1
+ 513 9987
+ 505 10445
+ 580 9998
+ 573 10447
= 10448 699
= 10447 1
+ 513 9986
+ 508 10451
+ 580 9997
+ 575 10453
= 10454 720
= 10453 1
+ 513 9985
+ 509 10457
+ 580 9996
+ 576 10459
= 10460 727
spec 2605 522 2613
refl 10458
law 10463
subst 10461 10457 10319 10462 10464
spec 2620 9985 2621
subst 10456 10458 10320 10465 10466
refl 10452
law 10468
subst 10455 10451 10320 10467 10469
spec 2629 9986 2630
subst 10450 10452 10321 10470 10471
refl 10446
law 10473
subst 10449 10445 10321 10472 10474
spec 2638 9987 2639
subst 10444 10446 10322 10475 10476
refl 10440
law 10478
subst 10443 10439 10322 10477 10479
spec 2647 9988 2648
subst 10438 10440 10323 10480 10481
refl 10434
law 10483
subst 10437 10433 10323 10482 10484
spec 2656 9989 2657
subst 10432 10434 10324 10485 10486
refl 10428
law 10488
subst 10431 10427 10324 10487 10489
spec 2665 9990 2666
subst 10426 10428 10325 10490 10491
refl 10422
law 10493
subst 10425 10421 10325 10492 10494
spec 2674 9991 2675
subst 10420 10422 10326 10495 10496
refl 10416
law 10498
subst 10419 10415 10326 10497 10499
+ 3508 1
= 10501 5969
spec 3350 513 3351
spec 10502 9992 10503
subst 10318 10416 10327 10500 10504
subst 10318 10327 10236 10414 10505
refl 10314
law 10507
subst 10317 10313 10236 10506 10508
+ 3509 1
+ 577 10501
= 10510 10511
spec 3365 3458 3366
spec 10512 9992 10513
subst 10229 10314 10237 10509 10514
subst 10229 10237 10171 10312 10515
refl 10225
law 10517
subst 10228 10224 10171 10516 10518
+ 7416 1
+ 514 10510
= 10520 10521
spec 3380 3459 3381
spec 10522 9992 10523
subst 10166 10225 10172 10519 10524
subst 10166 10172 10108 10223 10525
refl 10162
law 10527
subst 10165 10161 10108 10526 10528
+ 7417 1
+ 574 10520
= 10530 10531
spec 3395 3460 3396
spec 10532 9992 10533
subst 10103 10162 10109 10529 10534
subst 10103 10109 10069 10160 10535
refl 10099
law 10537
subst 10102 10098 10069 10536 10538
+ 7418 1
+ 510 10530
= 10540 10541
spec 3410 3461 3411
spec 10542 9992 10543
subst 10066 10099 10070 10539 10544
subst 10066 10070 10044 10097 10545
refl 10062
law 10547
subst 10065 10061 10044 10546 10548
+ 7419 1
+ 569 10540
= 10550 10551
spec 3425 3462 3426
spec 10552 9992 10553
subst 10042 10062 10045 10549 10554
subst 10042 10045 10007 10060 10555
refl 10038
law 10557
subst 10041 10037 10007 10556 10558
+ 568 10550
= 8460 10560
spec 3440 3463 3441
spec 10561 9992 10562
subst 10005 10038 10008 10559 10563
subst 10005 10008 538 10036 10564
+ 3464 9917
+ 7420 9974
= 10567 8460
= 9974 1
+ 7407 6330
+ 7415 6348
= 10571 1
+ 1 9990
+ 496 10573
spec 4496 9990 4499
+ 7406 6330
+ 496 10576
+ 7414 6348
+ 506 10578
= 10579 657
= 10578 1
+ 1 9989
+ 502 10582
spec 4511 9989 4518
+ 7405 6330
+ 502 10585
+ 7413 6348
+ 571 10587
= 10588 678
= 10587 1
+ 1 9988
+ 504 10591
spec 4530 9988 4537
+ 7404 6330
+ 504 10594
+ 7412 6348
+ 572 10596
= 10597 692
= 10596 1
+ 1 9987
+ 505 10600
spec 4549 9987 4556
+ 7403 6330
+ 505 10603
+ 7411 6348
+ 573 10605
= 10606 699
= 10605 1
+ 1 9986
+ 508 10609
spec 4568 9986 4575
+ 7402 6330
+ 508 10612
+ 7410 6348
+ 575 10614
= 10615 720
= 10614 1
+ 1 9985
+ 509 10618
spec 4587 9985 4594
+ 7401 6330
+ 509 10621
+ 7409 6348
+ 576 10623
= 10624 727
= 10623 1
+ 1 522
+ 511 10627
spec 4606 522 4613
+ 6331 6330
+ 511 10630
+ 6349 6348
+ 578 10632
= 10633 741
= 10632 1
+ 1 521
+ 514 10636
spec 7893 1 7894
spec 2234 521 10638
+ 544 6330
+ 514 10640
+ 567 6348
+ 581 10642
= 10643 762
= 10642 1
+ 1 603
+ 304 10646
+ 5 627
+ 355 10648
= 10649 1
+ 1 758
+ 5 760
= 10652 8
refl 10651
law 10654
subst 10653 758 521 777 10655
spec 927 603 928
subst 10650 10651 10636 10656 10657
+ 543 6330
+ 304 10659
+ 566 6348
+ 355 10661
= 10662 766
= 10661 1
+ 1 937
+ 305 10665
+ 5 956
+ 356 10667
= 10668 1
+ 1 1072
+ 5 1074
= 10671 8
refl 10670
law 10673
subst 10672 1072 603 1089 10674
spec 1239 937 1240
subst 10669 10670 10646 10675 10676
+ 542 6330
+ 305 10678
+ 565 6348
+ 356 10680
= 10681 1078
= 10680 1
+ 1 1250
+ 308 10684
+ 5 1270
+ 307 10686
= 10687 1
+ 1 1386
+ 5 1388
= 10690 8
refl 10689
law 10692
subst 10691 1386 937 1418 10693
spec 1568 1250 1569
subst 10688 10689 10665 10694 10695
+ 307 6330
+ 308 10697
+ 358 6348
+ 307 10699
= 10700 1399
= 10699 1
+ 1 1674
+ 5 1676
= 10704 8
refl 10703
law 10706
subst 10705 1674 1250 1735 10707
spec 1405 546 1883
subst 10702 10703 10684 10708 10709
refl 10698
law 10711
subst 10701 10697 10684 10710 10712
spec 1891 6330 1897
subst 10683 10698 10685 10713 10714
subst 10683 10685 10665 10696 10715
refl 10679
law 10717
subst 10682 10678 10665 10716 10718
spec 1906 6330 1912
subst 10664 10679 10666 10719 10720
subst 10664 10666 10646 10677 10721
refl 10660
law 10723
subst 10663 10659 10646 10722 10724
spec 1921 6330 1927
subst 10645 10660 10647 10725 10726
subst 10645 10647 10636 10658 10727
refl 10641
law 10729
subst 10644 10640 10636 10728 10730
spec 8372 6330 8378
subst 10635 10641 10637 10731 10732
subst 10635 10637 10627 10639 10733
refl 10631
law 10735
subst 10634 10630 10627 10734 10736
spec 8387 6330 8388
subst 10626 10631 10628 10737 10738
subst 10626 10628 10618 10629 10739
refl 10622
law 10741
subst 10625 10621 10618 10740 10742
spec 8397 6330 8398
subst 10617 10622 10619 10743 10744
subst 10617 10619 10609 10620 10745
refl 10613
law 10747
subst 10616 10612 10609 10746 10748
spec 8407 6330 8408
subst 10608 10613 10610 10749 10750
subst 10608 10610 10600 10611 10751
refl 10604
law 10753
subst 10607 10603 10600 10752 10754
spec 8417 6330 8418
subst 10599 10604 10601 10755 10756
subst 10599 10601 10591 10602 10757
refl 10595
law 10759
subst 10598 10594 10591 10758 10760
spec 8427 6330 8428
subst 10590 10595 10592 10761 10762
subst 10590 10592 10582 10593 10763
refl 10586
law 10765
subst 10589 10585 10582 10764 10766
spec 8437 6330 8438
subst 10581 10586 10583 10767 10768
subst 10581 10583 10573 10584 10769
refl 10577
law 10771
subst 10580 10576 10573 10770 10772
spec 8447 6330 8448
subst 10572 10577 10574 10773 10774
subst 10572 10574 9992 10575 10775
+ 7407 9916
+ 7415 9973
= 10778 8445
= 9973 1
+ 6330 0
add0 6330
law 10782
+ 6330 9915
+ 6348 9972
= 10785 7390
= 9972 1
* 544 0
mul0 544
law 10789
= 9972 3468
refl 9915
law 10792
subst 10791 310 544 6323 10793
subst 10787 10788 0 10790 10794
refl 10784
law 10796
subst 10786 9915 0 10795 10797
+ 1 9972
= 9973 10799
= 9971 1
* 6330 51
* 6348 51
= 10803 1
* 546 51
+ 52 10805
* 583 51
+ 4210 10807
= 10808 1
+ 1 10805
+ 5 10807
= 10811 8
= 10807 1
* 293 51
* 545 51
+ 10814 10815
* 290 51
* 582 51
+ 10817 10818
= 10819 1
+ 293 10815
+ 290 10818
= 10822 764
= 10818 1
* 301 51
+ 10817 10825
* 348 51
* 352 51
+ 10827 10828
= 10829 1
+ 290 10825
+ 348 10828
= 10832 1397
= 10828 1
* 297 51
* 300 51
+ 10835 10836
* 350 51
* 351 51
+ 10838 10839
= 10840 1
+ 297 10836
+ 350 10839
= 10843 1696
spec 53 300 324
refl 10842
law 10846
subst 10844 10836 300 10845 10847
+ 1 10839
= 10840 10849
spec 53 297 324
refl 10837
law 10852
subst 10850 10835 297 10851 10853
subst 10841 10842 301 10848 10854
* 352 1
* 350 1
* 351 1
+ 10857 10858
= 10856 10859
* 3287 1
* 417 1
+ 10862 56
= 10861 10863
all 10864
spec 77 297 324
spec 10865 300 10866
spec 10860 51 10867
subst 10834 10837 301 10855 10868
refl 10831
law 10870
subst 10833 10825 301 10869 10871
+ 1 10828
= 10829 10873
spec 53 290 324
refl 10826
law 10876
subst 10874 10817 290 10875 10877
subst 10830 10831 545 10872 10878
* 582 1
* 348 1
+ 10881 10856
= 10880 10882
* 3302 1
* 415 1
+ 10885 56
= 10884 10886
all 10887
spec 77 290 324
spec 10888 301 10889
spec 10883 51 10890
subst 10824 10826 545 10879 10891
refl 10821
law 10893
subst 10823 10815 545 10892 10894
+ 1 10818
= 10819 10896
spec 53 293 324
refl 10816
law 10899
subst 10897 10814 293 10898 10900
subst 10820 10821 546 10895 10901
* 583 1
+ 6085 10880
= 10903 10904
* 3317 1
+ 10881 56
= 10906 10907
all 10908
spec 77 293 324
spec 10909 545 10910
spec 10905 51 10911
subst 10813 10816 546 10902 10912
refl 10810
law 10914
subst 10812 10805 546 10913 10915
+ 1 10807
= 10808 10917
refl 10806
law 10919
subst 10918 52 1 4475 10920
subst 10809 10810 6330 10916 10921
* 6348 1
+ 56 10903
= 10923 10924
spec 76 546 4483
spec 10925 51 10926
subst 10804 10806 6330 10922 10927
= 9971 52
refl 9914
law 10930
subst 10929 303 6330 9598 10931
subst 10801 10802 6330 10928 10932
refl 9916
law 10934
subst 10800 9914 6330 10933 10935
subst 10780 10784 10781 10798 10936
subst 10780 10781 6330 10783 10937
refl 10777
law 10939
subst 10779 9916 6330 10938 10940
+ 1 9973
= 9974 10942
= 9970 1
+ 8732 9912
+ 8741 9969
= 10946 9118
= 9969 1
+ 9132 9130
+ 9137 9135
= 10950 1
+ 496 8734
+ 502 10952
+ 571 657
+ 506 678
= 10954 10955
spec 4516 496 4517
spec 10956 8734 10957
+ 9131 9130
+ 502 10959
+ 9136 9135
+ 571 10961
= 10962 678
= 10961 1
+ 496 8733
+ 504 10965
+ 572 657
+ 506 692
= 10967 10968
spec 4535 496 4536
spec 10969 8733 10970
+ 307 9130
+ 504 10972
+ 358 9135
+ 572 10974
= 10975 692
= 10974 1
+ 307 9129
+ 496 10978
+ 358 9134
+ 506 10980
= 10981 657
= 10980 1
+ 505 309
+ 573 359
= 10985 699
refl 10984
law 10987
subst 10986 309 542 6319 10988
spec 1822 308 1823
subst 10983 10984 8733 10989 10990
refl 10979
law 10992
subst 10982 10978 8733 10991 10993
spec 1876 9129 1877
subst 10977 10979 10965 10994 10995
refl 10973
law 10997
subst 10976 10972 10965 10996 10998
+ 9136 1
= 11000 1830
spec 4686 307 4687
spec 11001 9130 11002
subst 10964 10973 10966 10999 11003
subst 10964 10966 10952 10971 11004
refl 10960
law 11006
subst 10963 10959 10952 11005 11007
+ 9137 1
+ 571 11000
= 11009 11010
spec 4700 9131 4701
spec 11011 9130 11012
subst 10951 10960 10953 11008 11013
subst 10951 10953 8736 10958 11014
+ 9132 396
+ 9137 445
= 11017 11009
refl 11016
law 11019
subst 11018 396 9130 9300 11020
+ 1 445
= 9969 11022
refl 9912
law 11024
subst 11023 397 9132 9252 11025
subst 10948 11016 10949 11021 11026
subst 10948 10949 8736 11015 11027
refl 10945
law 11029
subst 10947 9912 8736 11028 11030
+ 1 9969
= 9970 11032
= 9968 1
+ 9315 9313
+ 9320 9318
= 11036 1
+ 9314 9313
+ 508 11038
+ 9319 9318
+ 575 11040
= 11041 720
= 11040 1
+ 509 8729
+ 511 11044
spec 4801 8729 4802
+ 304 9313
+ 511 11047
+ 355 9318
+ 578 11049
= 11050 741
= 11049 1
+ 304 9312
+ 509 11053
+ 355 9317
+ 576 11055
= 11056 727
spec 783 305 784
refl 11054
law 11059
subst 11057 11053 8729 11058 11060
spec 828 9312 829
subst 11052 11054 11044 11061 11062
refl 11048
law 11064
subst 11051 11047 11044 11063 11065
+ 9319 1
= 11067 809
spec 4630 304 4631
spec 11068 9313 11069
subst 11043 11048 11045 11066 11070
subst 11043 11045 8731 11046 11071
refl 11039
law 11073
subst 11042 11038 8731 11072 11074
+ 9320 1
+ 575 11067
= 11076 11077
spec 4658 9314 4659
spec 11078 9313 11079
subst 11037 11039 8732 11075 11080
+ 9315 393
+ 9320 435
= 11083 11076
refl 11082
law 11085
subst 11084 393 9313 9515 11086
+ 1 435
= 9968 11088
refl 9911
law 11090
subst 11089 394 9315 9462 11091
subst 11034 11082 11035 11087 11092
subst 11034 11035 8732 11081 11093
refl 9913
law 11095
subst 11033 9911 8732 11094 11096
subst 10944 10945 8737 11031 11097
subst 10944 8737 7407 9124 11098
subst 10943 9913 7407 11099 9977
subst 10569 10777 10570 10941 11100
subst 10569 10570 9992 10776 11101
refl 10566
law 11103
subst 10568 9917 9992 11102 11104
+ 1 9974
= 9982 11106
refl 9965
law 11108
subst 11107 342 3464 4194 11109
subst 9984 10566 9993 11105 11110
subst 9984 9993 538 10565 11111
subst 9983 9965 538 11112 11109
+ 513 521
+ 512 11114
+ 510 11115
+ 507 11116
+ 506 11117
+ 503 11118
+ 500 11119
+ 498 11120
+ 1950 11121
+ 580 9994
+ 579 11123
+ 577 11124
+ 514 11125
+ 574 11126
+ 510 11127
+ 569 11128
+ 568 11129
+ 1967 11130
= 11131 1
+ 1949 11121
+ 1 11133
+ 1966 11130
+ 5 11135
= 11136 8
= 11135 1
+ 1948 11121
+ 496 11139
+ 1965 11130
+ 506 11141
= 11142 657
= 11141 1
+ 500 533
+ 498 11145
+ 502 11146
+ 569 10019
+ 568 11148
+ 571 11149
= 11150 1
+ 502 11145
+ 498 11152
+ 571 11148
+ 568 11154
= 11155 664
spec 7443 533 7444
refl 11153
law 11158
subst 11156 11152 535 11157 11159
spec 7451 11145 7452
subst 11151 11153 536 11160 11161
+ 1947 11121
+ 502 11163
+ 1964 11130
+ 571 11165
= 11166 678
= 11165 1
+ 503 531
+ 500 11169
+ 498 11170
+ 504 11171
+ 510 10017
+ 569 11173
+ 568 11174
+ 572 11175
= 11176 1
+ 504 11170
+ 498 11178
+ 572 11174
+ 568 11180
= 11181 664
= 11180 1
+ 504 11169
+ 500 11184
+ 572 11173
+ 569 11186
= 11187 671
spec 7483 531 7484
refl 11185
law 11190
subst 11188 11184 533 11189 11191
spec 7491 11169 7492
subst 11183 11185 11145 11192 11193
refl 11179
law 11195
subst 11182 11178 11145 11194 11196
spec 7500 11170 7501
subst 11177 11179 11146 11197 11198
+ 1946 11121
+ 504 11200
+ 1963 11130
+ 572 11202
= 11203 692
= 11202 1
+ 503 530
+ 500 11206
+ 498 11207
+ 505 11208
+ 510 10016
+ 569 11210
+ 568 11211
+ 573 11212
= 11213 1
+ 505 11207
+ 498 11215
+ 573 11211
+ 568 11217
= 11218 664
= 11217 1
+ 505 11206
+ 500 11221
+ 573 11210
+ 569 11223
= 11224 671
spec 7532 530 7533
refl 11222
law 11227
subst 11225 11221 11169 11226 11228
spec 7540 11206 7541
subst 11220 11222 11170 11229 11230
refl 11216
law 11232
subst 11219 11215 11170 11231 11233
spec 7549 11207 7550
subst 11214 11216 11171 11234 11235
+ 1945 11121
+ 505 11237
+ 1962 11130
+ 573 11239
= 11240 699
= 11239 1
+ 507 527
+ 506 11243
+ 503 11244
+ 500 11245
+ 498 11246
+ 508 11247
+ 514 10013
+ 574 11249
+ 510 11250
+ 569 11251
+ 568 11252
+ 575 11253
= 11254 1
+ 508 11246
+ 498 11256
+ 575 11252
+ 568 11258
= 11259 664
= 11258 1
+ 508 11245
+ 500 11262
+ 575 11251
+ 569 11264
= 11265 671
= 11264 1
+ 508 11244
+ 503 11268
+ 575 11250
+ 510 11270
= 11271 685
= 11270 1
+ 508 11243
+ 506 11274
+ 575 11249
+ 574 11276
= 11277 706
spec 7597 527 7598
refl 11275
law 11280
subst 11278 11274 529 11279 11281
spec 7605 11243 7606
subst 11273 11275 530 11282 11283
refl 11269
law 11285
subst 11272 11268 530 11284 11286
spec 7614 11244 7615
subst 11267 11269 11206 11287 11288
refl 11263
law 11290
subst 11266 11262 11206 11289 11291
spec 7623 11245 7624
subst 11261 11263 11207 11292 11293
refl 11257
law 11295
subst 11260 11256 11207 11294 11296
spec 7632 11246 7633
subst 11255 11257 11208 11297 11298
+ 1944 11121
+ 508 11300
+ 1961 11130
+ 575 11302
= 11303 720
= 11302 1
+ 507 526
+ 506 11306
+ 503 11307
+ 500 11308
+ 498 11309
+ 509 11310
+ 514 10012
+ 574 11312
+ 510 11313
+ 569 11314
+ 568 11315
+ 576 11316
= 11317 1
+ 509 11309
+ 498 11319
+ 576 11315
+ 568 11321
= 11322 664
= 11321 1
+ 509 11308
+ 500 11325
+ 576 11314
+ 569 11327
= 11328 671
= 11327 1
+ 509 11307
+ 503 11331
+ 576 11313
+ 510 11333
= 11334 685
= 11333 1
+ 509 11306
+ 506 11337
+ 576 11312
+ 574 11339
= 11340 706
spec 7680 526 7681
refl 11338
law 11343
subst 11341 11337 11243 11342 11344
spec 7688 11306 7689
subst 11336 11338 11244 11345 11346
refl 11332
law 11348
subst 11335 11331 11244 11347 11349
spec 7697 11307 7698
subst 11330 11332 11245 11350 11351
refl 11326
law 11353
subst 11329 11325 11245 11352 11354
spec 7706 11308 7707
subst 11324 11326 11246 11355 11356
refl 11320
law 11358
subst 11323 11319 11246 11357 11359
spec 7715 11309 7716
subst 11318 11320 11247 11360 11361
+ 1943 11121
+ 509 11363
+ 1960 11130
+ 576 11365
= 11366 727
= 11365 1
+ 510 524
+ 507 11369
+ 506 11370
+ 503 11371
+ 500 11372
+ 498 11373
+ 511 11374
+ 577 10010
+ 514 11376
+ 574 11377
+ 510 11378
+ 569 11379
+ 568 11380
+ 578 11381
= 11382 1
+ 511 11373
+ 498 11384
+ 578 11380
+ 568 11386
= 11387 664
= 11386 1
+ 511 11372
+ 500 11390
+ 578 11379
+ 569 11392
= 11393 671
= 11392 1
+ 511 11371
+ 503 11396
+ 578 11378
+ 510 11398
= 11399 685
= 11398 1
+ 511 11370
+ 506 11402
+ 578 11377
+ 574 11404
= 11405 706
= 11404 1
+ 511 11369
+ 507 11408
+ 578 11376
+ 514 11410
= 11411 713
spec 7771 524 7772
refl 11409
law 11414
subst 11412 11408 526 11413 11415
spec 7779 11369 7780
subst 11407 11409 11306 11416 11417
refl 11403
law 11419
subst 11406 11402 11306 11418 11420
spec 7788 11370 7789
subst 11401 11403 11307 11421 11422
refl 11397
law 11424
subst 11400 11396 11307 11423 11425
spec 7797 11371 7798
subst 11395 11397 11308 11426 11427
refl 11391
law 11429
subst 11394 11390 11308 11428 11430
spec 7806 11372 7807
subst 11389 11391 11309 11431 11432
refl 11385
law 11434
subst 11388 11384 11309 11433 11435
spec 7815 11373 7816
subst 11383 11385 11310 11436 11437
+ 514 11121
+ 511 11439
+ 581 11130
+ 578 11441
= 11442 741
= 11441 1
+ 514 11120
+ 498 11445
+ 581 11129
+ 568 11447
= 11448 664
= 11447 1
+ 514 11119
+ 500 11451
+ 581 11128
+ 569 11453
= 11454 671
= 11453 1
+ 514 11118
+ 503 11457
+ 581 11127
+ 510 11459
= 11460 685
= 11459 1
+ 514 11117
+ 506 11463
+ 581 11126
+ 574 11465
= 11466 706
= 11465 1
+ 514 11116
+ 507 11469
+ 581 11125
+ 514 11471
= 11472 713
= 11471 1
+ 514 11115
+ 510 11475
+ 581 11124
+ 577 11477
= 11478 734
= 11477 1
+ 514 11114
+ 512 11481
+ 581 11123
+ 579 11483
= 11484 748
spec 7887 521 7895
refl 11482
law 11487
subst 11485 11481 523 11486 11488
spec 7902 11114 7903
subst 11480 11482 524 11489 11490
refl 11476
law 11492
subst 11479 11475 524 11491 11493
spec 7911 11115 7912
subst 11474 11476 11369 11494 11495
refl 11470
law 11497
subst 11473 11469 11369 11496 11498
spec 7920 11116 7921
subst 11468 11470 11370 11499 11500
refl 11464
law 11502
subst 11467 11463 11370 11501 11503
spec 7929 11117 7930
subst 11462 11464 11371 11504 11505
refl 11458
law 11507
subst 11461 11457 11371 11506 11508
spec 7938 11118 7939
subst 11456 11458 11372 11509 11510
refl 11452
law 11512
subst 11455 11451 11372 11511 11513
spec 7947 11119 7948
subst 11450 11452 11373 11514 11515
refl 11446
law 11517
subst 11449 11445 11373 11516 11518
spec 7956 11120 7957
subst 11444 11446 11374 11519 11520
refl 11440
law 11522
subst 11443 11439 11374 11521 11523
spec 4627 11121 4632
subst 11368 11440 11375 11524 11525
subst 11368 11375 11310 11438 11526
refl 11364
law 11528
subst 11367 11363 11310 11527 11529
spec 4641 11121 4646
subst 11305 11364 11311 11530 11531
subst 11305 11311 11247 11362 11532
refl 11301
law 11534
subst 11304 11300 11247 11533 11535
spec 4655 11121 4660
subst 11242 11301 11248 11536 11537
subst 11242 11248 11208 11299 11538
refl 11238
law 11540
subst 11241 11237 11208 11539 11541
spec 4669 11121 4674
subst 11205 11238 11209 11542 11543
subst 11205 11209 11171 11236 11544
refl 11201
law 11546
subst 11204 11200 11171 11545 11547
spec 4683 11121 4688
subst 11168 11201 11172 11548 11549
subst 11168 11172 11146 11199 11550
refl 11164
law 11552
subst 11167 11163 11146 11551 11553
spec 4697 11121 4702
subst 11144 11164 11147 11554 11555
subst 11144 11147 536 11162 11556
refl 11140
law 11558
subst 11143 11139 536 11557 11559
spec 4711 11121 4716
subst 11138 11140 537 11560 11561
refl 11134
law 11563
subst 11137 11133 537 11562 11564
+ 5 4709
= 3455 11566
spec 22 1949 7393
spec 11567 11121 11568
subst 11132 11134 538 11565 11569
+ 1950 9924
+ 1967 9962
= 11572 3455
= 9962 1
+ 1942 544
+ 1959 567
= 11576 1
+ 1941 544
+ 498 11578
+ 1958 567
+ 568 11580
= 11581 664
= 11580 1
+ 1940 544
+ 500 11584
+ 1957 567
+ 569 11586
= 11587 671
= 11586 1
+ 1939 544
+ 503 11590
+ 1956 567
+ 510 11592
= 11593 685
= 11592 1
+ 1938 544
+ 506 11596
+ 1955 567
+ 574 11598
= 11599 706
= 11598 1
+ 1937 544
+ 507 11602
+ 1954 567
+ 514 11604
= 11605 713
= 11604 1
+ 1936 544
+ 510 11608
+ 1953 567
+ 577 11610
= 11611 734
= 11610 1
+ 1935 544
+ 512 11614
+ 1952 567
+ 579 11616
= 11617 748
= 11616 1
+ 546 544
+ 513 11620
+ 583 567
+ 580 11622
= 11623 755
= 11622 1
+ 545 544
+ 293 11626
+ 582 567
+ 290 11628
= 11629 764
= 11628 1
+ 301 544
+ 290 11632
+ 352 567
+ 348 11634
= 11635 1397
= 11634 1
+ 297 7222
+ 350 7224
= 11639 1696
refl 11638
law 11641
subst 11640 7222 6845 7261 11642
spec 3286 544 3292
subst 11637 11638 6974 11643 11644
subst 11637 6974 6597 7013 11645
refl 11633
law 11647
subst 11636 11632 6597 11646 11648
spec 3301 544 3307
subst 11631 11633 6725 11649 11650
subst 11631 6725 520 6749 11651
refl 11627
law 11653
subst 11630 11626 520 11652 11654
spec 3316 544 3322
subst 11625 11627 521 11655 11656
refl 11621
law 11658
subst 11624 11620 521 11657 11659
spec 3331 544 3337
subst 11619 11621 11114 11660 11661
refl 11615
law 11663
subst 11618 11614 11114 11662 11664
spec 3346 544 3352
subst 11613 11615 11115 11665 11666
refl 11609
law 11668
subst 11612 11608 11115 11667 11669
spec 3361 544 3367
subst 11607 11609 11116 11670 11671
refl 11603
law 11673
subst 11606 11602 11116 11672 11674
spec 3376 544 3382
subst 11601 11603 11117 11675 11676
refl 11597
law 11678
subst 11600 11596 11117 11677 11679
spec 3391 544 3397
subst 11595 11597 11118 11680 11681
refl 11591
law 11683
subst 11594 11590 11118 11682 11684
spec 3406 544 3412
subst 11589 11591 11119 11685 11686
refl 11585
law 11688
subst 11588 11584 11119 11687 11689
spec 3421 544 3427
subst 11583 11585 11120 11690 11691
refl 11579
law 11693
subst 11582 11578 11120 11692 11694
spec 3436 544 3442
subst 11577 11579 11121 11695 11696
+ 1942 9923
+ 1959 9961
= 11699 3434
= 9961 1
+ 544 0
add0 544
law 11703
+ 544 9922
+ 567 9960
= 11706 1919
= 9960 1
* 6330 0
mul0 6330
law 11710
= 9960 3468
refl 9922
law 11713
subst 11712 303 6330 9598 11714
subst 11708 11709 0 11711 11715
refl 11705
law 11717
subst 11707 9922 0 11716 11718
+ 1 9960
= 9961 11720
= 9959 1
* 544 51
* 567 51
= 11724 1
* 304 51
* 543 51
+ 11726 11727
* 355 51
* 566 51
+ 11729 11730
= 11731 1
+ 304 11727
+ 355 11730
= 11734 766
= 11730 1
* 305 51
* 542 51
+ 11737 11738
* 356 51
* 565 51
+ 11740 11741
= 11742 1
+ 305 11738
+ 356 11741
= 11745 1078
= 11741 1
* 308 51
* 307 51
+ 11748 11749
* 358 51
+ 11749 11751
= 11752 1
+ 308 11749
+ 307 11751
= 11755 1399
spec 53 307 324
refl 11754
law 11758
subst 11756 11749 307 11757 11759
+ 1 11751
= 11752 11761
spec 53 308 324
refl 11750
law 11764
subst 11762 11748 308 11763 11765
subst 11753 11754 542 11760 11766
* 565 1
* 307 1
* 358 1
+ 11769 11770
= 11768 11771
* 1892 1
+ 11770 56
= 11773 11774
all 11775
spec 77 308 324
spec 11776 307 11777
spec 11772 51 11778
subst 11747 11750 542 11767 11779
refl 11744
law 11781
subst 11746 11738 542 11780 11782
+ 1 11741
= 11742 11784
spec 53 305 324
refl 11739
law 11787
subst 11785 11737 305 11786 11788
subst 11743 11744 543 11783 11789
* 566 1
* 356 1
+ 11792 11768
= 11791 11793
* 1907 1
* 1081 1
+ 11796 56
= 11795 11797
all 11798
spec 77 305 324
spec 11799 542 11800
spec 11794 51 11801
subst 11736 11739 543 11790 11802
refl 11733
law 11804
subst 11735 11727 543 11803 11805
+ 1 11730
= 11731 11807
spec 53 304 324
refl 11728
law 11810
subst 11808 11726 304 11809 11811
subst 11732 11733 544 11806 11812
* 567 1
* 355 1
+ 11815 11791
= 11814 11816
* 1922 1
* 769 1
+ 11819 56
= 11818 11820
all 11821
spec 77 304 324
spec 11822 543 11823
spec 11817 51 11824
subst 11725 11728 544 11813 11825
= 9959 52
refl 9921
law 11828
subst 11827 310 544 6323 11829
subst 11722 11723 544 11826 11830
refl 9923
law 11832
subst 11721 9921 544 11831 11833
subst 11701 11705 11702 11719 11834
subst 11701 11702 544 11704 11835
refl 11698
law 11837
subst 11700 9923 544 11836 11838
+ 1 9961
= 9962 11840
= 9958 1
+ 5103 9919
+ 5113 9957
= 11844 5526
= 9957 1
+ 5540 5538
+ 5545 5543
= 11848 1
+ 5539 5538
+ 498 11850
+ 5544 5543
+ 568 11852
= 11853 664
= 11852 1
+ 503 301
+ 500 11856
+ 506 11857
+ 510 352
+ 569 11859
+ 574 11860
= 11861 1
+ 506 11856
+ 500 11863
+ 574 11859
+ 569 11865
= 11866 671
+ 574 685
+ 510 706
= 11868 11869
spec 2147 503 2148
spec 11870 301 11871
refl 11864
law 11873
subst 11867 11863 5105 11872 11874
+ 574 671
+ 569 706
= 11876 11877
spec 2147 500 2148
spec 11878 11856 11879
subst 11862 11864 5106 11875 11880
+ 297 5538
+ 506 11882
+ 350 5543
+ 574 11884
= 11885 706
= 11884 1
+ 297 5537
+ 500 11888
+ 350 5542
+ 569 11890
= 11891 671
spec 7094 300 7095
refl 11889
law 11894
subst 11892 11888 11856 11893 11895
spec 7108 5537 7109
subst 11887 11889 11857 11896 11897
refl 11883
law 11899
subst 11886 11882 11857 11898 11900
+ 5544 1
= 11902 7074
spec 3395 297 3396
spec 11903 5538 11904
subst 11855 11883 11858 11901 11905
subst 11855 11858 5106 11881 11906
refl 11851
law 11908
subst 11854 11850 5106 11907 11909
+ 5545 1
+ 568 11902
= 11911 11912
spec 3440 5539 3441
spec 11913 5538 11914
subst 11849 11851 5107 11910 11915
+ 5540 381
+ 5545 480
= 11918 11911
refl 11917
law 11920
subst 11919 381 5538 5920 11921
+ 1 480
= 9957 11923
refl 9919
law 11925
subst 11924 386 5540 5773 11926
subst 11846 11917 11847 11922 11927
subst 11846 11847 5107 11916 11928
refl 11843
law 11930
subst 11845 9919 5107 11929 11931
+ 1 9957
= 9958 11933
= 9956 1
+ 5935 5933
+ 5940 5938
= 11937 1
+ 5934 5933
+ 507 11939
+ 5939 5938
+ 514 11941
= 11942 713
= 11941 1
+ 510 5100
+ 512 11945
spec 3552 5100 3553
+ 293 5933
+ 512 11948
+ 290 5938
+ 579 11950
= 11951 748
= 11950 1
+ 293 5932
+ 510 11954
+ 290 5937
+ 577 11956
= 11957 734
spec 6504 290 6505
refl 11955
law 11960
subst 11958 11954 5100 11959 11961
spec 6527 5932 6528
subst 11953 11955 11945 11962 11963
refl 11949
law 11965
subst 11952 11948 11945 11964 11966
+ 5939 1
= 11968 6512
spec 3350 293 3351
spec 11969 5933 11970
subst 11944 11949 11946 11967 11971
subst 11944 11946 5102 11947 11972
refl 11940
law 11974
subst 11943 11939 5102 11973 11975
+ 5940 1
+ 514 11968
= 11977 11978
spec 3380 5934 3381
spec 11979 5933 11980
subst 11938 11940 5103 11976 11981
+ 5935 370
+ 5940 477
= 11984 11977
refl 11983
law 11986
subst 11985 370 5933 6292 11987
+ 1 477
= 9956 11989
refl 9918
law 11991
subst 11990 375 5935 6167 11992
subst 11935 11983 11936 11988 11993
subst 11935 11936 5103 11982 11994
refl 9920
law 11996
subst 11934 9918 5103 11995 11997
subst 11842 11843 5108 11932 11998
subst 11842 5108 1942 5532 11999
refl 9924
law 12001
subst 11841 9920 1942 12000 12002
subst 11574 11698 11575 11839 12003
subst 11574 11575 11121 11697 12004
refl 11571
law 12006
subst 11573 9924 11121 12005 12007
+ 1 9962
= 9963 12009
refl 9926
law 12011
subst 12010 339 1950 5083 12012
subst 9964 11571 11122 12008 12013
subst 9964 11122 538 11570 12014
subst 9964 538 9965 11113 12015
subst 9964 9965 9927 9981 12016
mp 9928 9955 12017
intro 12018
+ 52 9972
+ 9970 12020
+ 9959 3468
+ 9958 12022
= 12021 12023
= 1 408
subst 12025 303 310 324 9596
+ 3692 445
+ 9968 12027
+ 9959 9972
+ 12028 12029
+ 481 3661
+ 9956 12031
+ 12032 12029
= 12030 12033
+ 4101 435
+ 481 445
+ 12035 12036
+ 12037 12029
+ 478 3809
+ 12039 12036
+ 12040 12029
= 12038 12041
+ 375 393
+ 386 396
+ 12043 12044
+ 9921 9915
+ 12045 12046
refl 12047
law 12048
subst 12042 374 369 9634 12049
subst 12034 385 380 9624 12050
subst 12024 310 303 12026 12051
mp 9925 12019 12052
mp 343 9910 12053
intro 12054
mp 9909 324 12055
intro 12056
gen 12057
mp 313 324 12058
intro 12059
dne 12060
mp 346 9904 12061
intro 12062
mp 322 9869 12063
intro 12064
intro 12065
intro 12066
intro 12067
intro 12068
gen 12069
gen 12070
gen 12071
gen 12072
gen 12073
gen 12074
gen 12075
gen 12076
gen 12077
gen 12078
gen 12079
gen 12080
intro 12081
= 17 1
imp 12083 86
= 243 5
imp 12085 86
all 12086
imp 12087 86
imp 12084 12088
imp 118 12089
spec 195 5 324
spec 12090 1 12091
mp 105 12092 324
* 109 291
+ 12094 248
s 12095
+ 12096 1
= 12097 5
imp 12098 86
all 12099
imp 12100 86
= 249 1
imp 12102 86
imp 12101 12103
spec 174 231 324
spec 12104 234 12105
mp 275 12106 324
* 1 124
+ 12108 229
+ 251 232
= 12109 12110
= 1 17
refl 5
law 12113
subst 12112 5 1 324 12114
+ 232 230
refl 12116
law 12117
subst 12111 1 5 12115 12118
mp 235 12107 12119
intro 12120
mp 172 12093 12121
intro 12122
s 124
+ 12124 1
= 12125 291
imp 12126 86
all 12127
imp 12128 86
+ 12094 251
+ 12130 1
* 109 124
+ 5628 12132
= 12131 12133
imp 12134 86
all 12135
imp 12136 86
imp 12137 118
imp 12129 12138
s 291
+ 12140 1
= 12141 288
imp 12142 86
all 12143
imp 12144 86
+ 5741 1
= 12146 5860
imp 12147 86
all 12148
imp 12149 86
imp 12150 105
imp 12145 12151
all 12152
= 243 295
imp 12154 86
all 12155
imp 12156 86
+ 5785 229
+ 12158 1
+ 9672 252
= 12159 12160
imp 12161 86
all 12162
imp 12163 86
imp 12164 105
imp 12157 12165
all 12166
all 12167
spec 268 109 324
spec 12168 17 12169
spec 12153 5 12170
spec 12139 1 12171
mp 247 12172 324
= 250 270
imp 12174 86
all 12175
imp 12176 86
+ 12095 1
= 12178 12096
imp 12179 86
all 12180
imp 12181 86
= 12178 5
imp 12183 86
all 12184
imp 12185 86
imp 12101 12186
imp 12182 12187
* 124 288
+ 12189 12094
+ 12190 1
= 12191 17
imp 12192 86
all 12193
imp 12194 86
= 12191 5
imp 12196 86
all 12197
imp 12198 86
imp 105 12199
imp 12195 12200
all 12201
s 231
spec 122 231 324
spec 12202 12203 12204
spec 12188 234 12205
spec 99 231 324
mp 12177 12206 12207
mp 275 12208 324
mp 257 12173 12209
mp 105 12123 12210
intro 12211
intro 12212
gen 12213
gen 12214
gen 12215
gen 12216
mp 287 12082 12217
intro 12218
imp 235 86
imp 12103 12101
imp 12186 12221
spec 195 231 324
spec 12222 234 12223
mp 257 12224 324
imp 12088 12084
spec 174 5 324
spec 12226 1 12227
mp 171 12228 324
= 124 109
imp 12230 86
+ 248 232
+ 12108 252
= 12232 12233
imp 12234 12083
imp 12231 12235
= 291 124
imp 12237 86
+ 5628 12108
* 1 291
+ 12240 251
= 12239 12241
imp 12242 101
imp 12238 12243
all 12244
= 288 17
imp 12246 86
+ 5780 230
+ 4101 233
= 12248 12249
imp 12250 101
imp 12247 12251
all 12252
all 12253
spec 240 109 324
spec 12254 17 12255
spec 12245 5 12256
spec 12236 1 12257
mp 228 12258 324
mp 235 12259 324
mp 101 12229 12260
intro 12261
mp 12220 12225 12262
intro 12263
imp 118 12137
imp 12129 12265
imp 105 12150
imp 12145 12267
all 12268
imp 105 12164
imp 12157 12270
all 12271
all 12272
spec 262 109 324
spec 12273 17 12274
spec 12269 5 12275
spec 12266 1 12276
mp 247 12277 324
= 25 153
imp 12279 86
all 12280
imp 12281 86
= 110 242
imp 12283 86
all 12284
imp 12285 86
imp 12088 118
imp 12286 12287
= 125 17
imp 12289 86
all 12290
imp 12291 86
= 125 5
imp 12293 86
all 12294
imp 12295 86
imp 105 12296
imp 12292 12297
all 12298
spec 122 5 324
spec 12299 6 12300
spec 12288 1 12301
spec 99 5 324
mp 12282 12302 12303
mp 171 12304 324
mp 105 12278 12305
mp 257 12264 12306
intro 12307
= 17 109
= 12125 5
imp 12310 86
all 12311
imp 12312 86
= 109 1
imp 12314 86
imp 12313 12315
spec 174 17 324
spec 12316 109 12317
mp 247 12318 324
= 1 124
refl 109
law 12321
subst 12320 109 17 324 12322
mp 12309 12319 12323
intro 12324
mp 228 12308 12325
intro 12326
intro 12327
gen 12328
gen 12329
gen 12330
gen 12331
mp 281 12219 12332
intro 12333
+ 109 178
= 12335 124
+ 252 229
+ 205 12337
= 12338 249
+ 206 12337
= 12340 253
+ 12132 248
+ 216 12342
+ 12343 1
+ 218 12342
= 12344 12345
imp 12346 86
all 12347
imp 12348 86
* 124 6
+ 12350 1
= 12351 216
imp 12352 86
all 12353
imp 12354 86
imp 12355 129
* 291 6
+ 12357 1
= 12358 218
imp 12359 86
all 12360
imp 12361 86
= 3912 17
imp 12363 86
all 12364
imp 12365 86
imp 12362 12366
all 12367
spec 225 17 324
spec 12368 5 12369
spec 12356 1 12370
mp 222 12371 324
intro 12372
* 124 153
+ 12374 5
+ 12375 1
* 109 153
+ 12377 5
= 12376 12378
imp 12379 86
all 12380
imp 12381 86
+ 12374 1
= 12383 12377
imp 12384 86
all 12385
imp 12386 86
imp 12382 12387
* 291 242
+ 12389 5
+ 12390 1
= 12391 18
imp 12392 86
all 12393
imp 12394 86
+ 12389 1
= 12396 17
imp 12397 86
all 12398
imp 12399 86
imp 12395 12400
all 12401
spec 151 205 324
spec 12402 206 12403
spec 12388 12337 12404
mp 12349 12405 324
mp 222 12373 12406
intro 12407
* 124 291
+ 12409 12094
+ 12377 12410
= 8 12411
imp 12412 86
all 12413
imp 12414 86
= 1 12343
refl 12338
law 12417
subst 12416 12338 249 324 12418
= 1 12345
refl 12340
law 12421
subst 12420 12340 253 324 12422
subst 12199 253 12340 12423 324
subst 12415 249 12338 12419 12424
mp 12349 12408 12425
intro 12426
+ 67 12132
= 12345 12428
+ 124 6
= 1 12430
refl 12335
law 12432
subst 12431 12335 124 324 12433
subst 9749 124 12335 12434 9757
= 12345 1
+ 229 252
+ 5 12437
+ 61 12438
* 5 12335
+ 12440 252
* 17 12430
+ 12442 12132
= 1 12443
= 12443 1
+ 5 229
+ 61 12446
+ 12447 252
+ 17 248
+ 233 12449
+ 12450 12132
= 12451 1
+ 12446 252
+ 61 12453
+ 12449 12132
+ 233 12455
+ 233 1
= 12456 12457
+ 12449 1
+ 248 1
+ 17 12460
= 12459 12461
+ 109 8
= 144 12463
all 12464
spec 23 5 324
spec 12465 229 12466
spec 12462 252 12467
refl 12454
law 12469
subst 12458 12453 12438 12468 12470
+ 12450 1
+ 233 12459
= 12472 12473
+ 252 5
+ 12475 1
+ 252 8
= 12476 12477
all 12478
spec 23 61 324
spec 12479 12446 12480
spec 12474 252 12481
subst 12452 12454 12439 12471 12482
+ 1 12132
= 12443 12484
= 12442 1
+ 1 109
+ 51 12487
* 5 12488
+ 51 3898
* 17 12490
= 12491 1
+ 61 229
+ 5 12493
+ 17 12457
+ 233 25
= 12495 12496
+ 5 110
= 12463 12498
all 12499
spec 34 5 324
spec 12500 61 12501
spec 12497 229 12502
* 5 12487
+ 4210 12504
* 17 51
* 17 3898
+ 12506 12507
= 12508 1
+ 5 12504
+ 17 12507
= 12511 25
= 12507 1
+ 56 229
+ 66 248
+ 1 248
= 12515 12516
= 67 230
spec 63 5 324
spec 12518 1 12519
refl 12514
law 12521
subst 12517 56 61 12520 12522
* 109 8
+ 132 3735
= 12524 12525
all 12526
spec 71 5 324
spec 12527 1 12528
spec 69 109 12529
subst 12513 12514 12493 12523 12530
refl 12510
law 12532
subst 12512 12504 12493 12531 12533
+ 1 12507
= 12508 12535
spec 53 5 324
refl 12505
law 12538
subst 12536 4210 5 12537 12539
subst 12509 12510 12494 12534 12540
+ 51 1
* 17 12542
+ 12506 67
= 12543 12544
spec 12527 51 12528
spec 12545 12487 12546
subst 12492 12505 12494 12541 12547
subst 12492 12494 12447 12503 12548
= 12442 67
= 12430 1
+ 109 12542
+ 51 5
+ 124 12553
= 12554 1
+ 51 110
+ 51 315
= 12557 12542
spec 3885 1 3886
refl 12556
law 12560
subst 12558 110 12487 12559 12561
+ 124 12542
+ 51 125
= 12563 12564
+ 291 8
+ 5 3912
= 12566 12567
all 12568
spec 34 109 324
spec 12569 51 12570
spec 12565 1 12571
subst 12555 12556 12488 12562 12572
= 12430 125
= 6 1
+ 1 51
spec 15 1 324
spec 14 51 12577
+ 5 51
= 1 12579
= 12579 1
+ 1 0
s 12582
+ 5 0
s 12584
= 12585 178
add0 1
law 12587
refl 12583
law 12589
subst 12586 12582 1 12588 12590
addS 1 0
law 12592
subst 12581 12583 178 12591 12593
refl 12576
law 12595
subst 12580 12576 178 12594 12596
subst 12575 12576 12542 12578 12597
subst 12574 178 12542 12598 12433
subst 12551 12552 12488 12573 12599
refl 12440
law 12601
subst 12550 12335 12488 12600 12602
subst 12486 12489 12447 12549 12603
refl 12441
law 12605
subst 12485 12440 12447 12604 12606
subst 12445 12448 12439 12483 12607
subst 12444 12441 12439 12608 12606
+ 61 5
+ 12610 12437
+ 233 17
+ 12612 1
= 12613 12496
spec 12479 5 12480
spec 12614 12437 12615
+ 12610 12337
+ 12612 12342
= 12618 12613
+ 12132 1
= 12620 12484
spec 15 252 324
spec 12621 229 12622
refl 12617
law 12624
subst 12619 12337 12437 12623 12625
+ 1 12342
= 12345 12627
= 218 1
* 5 12542
* 17 12553
= 12631 1
+ 5 61
= 25 42
spec 15 5 324
spec 12634 61 12635
+ 4210 56
+ 12506 66
= 12638 1
+ 5 56
+ 17 66
= 12641 25
refl 12640
law 12643
subst 12642 56 61 12520 12644
+ 1 66
= 12638 12646
refl 12637
law 12648
subst 12647 4210 5 12537 12649
subst 12639 12640 12633 12645 12650
spec 12545 1 12546
subst 12632 12637 12633 12651 12652
subst 12632 12633 12610 12636 12653
= 218 67
refl 206
law 12656
subst 12655 178 12542 12598 12657
subst 12629 12630 12610 12654 12658
subst 12628 206 12610 12659 12422
subst 12436 12617 12611 12626 12660
subst 12436 12611 12439 12616 12661
subst 12436 12439 12441 12609 12662
subst 12429 12335 124 12435 12663
mp 12341 12427 12664
intro 12665
+ 3735 248
= 12343 12667
= 12343 1
+ 17 252
+ 229 12670
+ 230 12671
* 17 12335
+ 12673 229
* 109 12430
+ 12675 248
= 1 12676
= 12676 1
+ 230 12670
+ 12679 229
+ 109 12132
+ 229 12681
+ 12682 248
= 12683 1
+ 12670 229
+ 230 12685
+ 12681 248
+ 229 12687
+ 229 1
= 12688 12689
= 12687 1
+ 17 12437
+ 109 12460
+ 248 110
= 12693 12694
+ 124 8
+ 5 125
= 12696 12697
all 12698
spec 34 17 324
spec 12699 229 12700
spec 12695 252 12701
+ 17 12337
+ 109 12342
= 12704 110
refl 12703
law 12706
subst 12705 12337 12437 12623 12707
+ 12681 1
+ 109 12620
= 12709 12710
= 316 12696
all 12712
spec 23 17 324
spec 12713 252 12714
spec 12711 229 12715
subst 12691 12703 12692 12708 12716
subst 12691 12692 12671 12702 12717
refl 12686
law 12719
subst 12690 12685 12671 12718 12720
+ 12682 1
+ 229 12709
= 12722 12723
+ 248 5
+ 12725 1
+ 248 8
= 12726 12727
all 12728
spec 23 230 324
spec 12729 12670 12730
spec 12724 229 12731
subst 12684 12686 12672 12721 12732
= 12676 12516
= 12675 1
* 17 12488
* 109 12490
= 12737 1
+ 230 252
+ 17 12739
+ 109 12689
+ 229 110
= 12741 12742
spec 12699 230 12700
spec 12743 252 12744
* 17 12487
+ 12506 12746
* 109 51
* 109 3898
+ 12748 12749
= 12750 1
+ 17 12746
+ 109 12749
= 12753 110
= 12749 1
+ 67 252
+ 132 12132
= 12757 12484
= 3735 232
spec 63 17 324
spec 12759 1 12760
refl 12756
law 12762
subst 12758 67 230 12761 12763
* 124 8
+ 3743 3689
= 12765 12766
all 12767
spec 71 17 324
spec 12768 1 12769
spec 12526 109 12770
subst 12755 12756 12739 12764 12771
refl 12752
law 12773
subst 12754 12746 12739 12772 12774
+ 1 12749
= 12750 12776
spec 53 17 324
refl 12747
law 12779
subst 12777 12506 17 12778 12780
subst 12751 12752 12740 12775 12781
* 109 12542
+ 12748 3735
= 12783 12784
spec 12768 51 12769
spec 12785 12487 12786
subst 12738 12747 12740 12782 12787
subst 12738 12740 12679 12745 12788
= 12675 3735
refl 12673
law 12791
subst 12790 12335 12488 12600 12792
subst 12735 12736 12679 12789 12793
refl 12674
law 12795
subst 12734 12673 12679 12794 12796
subst 12678 12680 12672 12733 12797
subst 12677 12674 12672 12798 12796
+ 230 17
+ 12800 12437
+ 229 109
+ 248 12132
+ 12802 12803
= 12804 1
+ 230 12692
+ 109 12803
+ 229 12807
= 12808 12689
refl 12806
law 12810
subst 12809 12692 12671 12702 12811
+ 12802 1
= 12813 12742
spec 12729 17 12730
spec 12814 12437 12815
subst 12805 12806 12672 12812 12816
+ 12800 12337
+ 12802 12342
= 12819 12813
refl 12818
law 12821
subst 12820 12337 12437 12623 12822
= 12343 12627
= 216 1
* 109 12553
= 12826 1
+ 17 230
= 110 12487
spec 15 17 324
spec 12829 230 12830
+ 12748 132
= 12832 1
+ 17 67
+ 109 132
= 12835 110
refl 12834
law 12837
subst 12836 67 230 12761 12838
+ 1 132
= 12832 12840
refl 12544
law 12842
subst 12841 12506 17 12778 12843
subst 12833 12834 12828 12839 12844
spec 12785 1 12786
subst 12827 12544 12828 12845 12846
subst 12827 12828 12800 12831 12847
= 216 3735
refl 205
law 12850
subst 12849 178 12542 12598 12851
subst 12825 12543 12800 12848 12852
subst 12824 205 12800 12853 12418
subst 12669 12818 12801 12823 12854
subst 12669 12801 12672 12817 12855
subst 12669 12672 12674 12799 12856
subst 12668 12335 124 12435 12857
mp 12339 12666 12858
intro 12859
+ 12124 5
= 1 12861
= 12861 1
+ 51 109
+ 12864 1
+ 51 124
+ 12866 5
= 12867 1
+ 12866 1
= 12869 12564
+ 12553 1
+ 51 8
= 12871 12872
all 12873
spec 23 51 324
spec 12874 109 12875
spec 12870 1 12876
subst 12868 12556 12488 12562 12877
= 12861 13
= 12124 1
+ 109 51
spec 3885 51 3886
+ 124 51
= 1 12883
= 12883 1
+ 109 0
s 12886
s 9748
= 12888 178
add0 109
law 12890
refl 12887
law 12892
subst 12889 12886 109 12891 12893
addS 109 0
law 12895
subst 12885 12887 242 12894 12896
refl 12881
law 12898
subst 12884 12881 242 12897 12899
subst 12880 12881 12864 12882 12900
refl 243
law 12902
subst 12879 242 12864 12901 12903
subst 12863 12865 12488 12878 12904
subst 12862 243 12488 12905 12903
subst 12551 12488 243 12906 12600
subst 12551 243 124 324 12907
mp 12336 12860 12908
mp 114 324 12909
intro 12910
gen 12911
mp 246 324 12912
intro 12913
dne 12914
intro 12915
intro 12916
gen 12917
gen 12918
gen 12919
gen 12920
mp 269 12334 12921
intro 12922
+ 5781 12132
= 12178 12924
imp 12925 86
all 12926
imp 12927 86
+ 5786 12409
= 12191 12929
imp 12930 86
all 12931
imp 12932 86
* 1 6
+ 12095 12934
= 12935 12924
spec 12931 12934 324
+ 3689 12094
* 5 153
+ 12938 12939
+ 3735 12409
= 12940 12941
+ 291 153
= 1 12943
refl 12430
law 12945
subst 12944 12430 291 324 12946
subst 9730 291 12430 12947 9739
* 124 12943
+ 12949 12240
+ 12950 12939
* 1 12943
+ 12952 12409
= 12951 12953
= 1 109
= 1 315
refl 110
law 12957
subst 12956 110 17 324 12958
refl 17
law 12960
subst 12955 17 110 12959 12961
* 315 291
+ 12949 12963
+ 12964 12939
= 12965 1
+ 12132 12132
+ 109 12967
+ 229 12968
+ 12108 12969
+ 61 12970
+ 1 12971
* 110 12430
+ 12973 12132
* 315 12943
+ 12975 12409
= 1 12976
= 12976 1
+ 12108 12682
+ 61 12979
+ 1 12980
+ 12981 12132
+ 124 12409
+ 248 12983
+ 5628 12984
+ 233 12985
+ 5 12986
+ 12987 12409
= 12988 1
+ 12980 12132
+ 1 12990
+ 12986 12409
+ 5 12992
= 12993 8
= 12992 1
+ 12979 12132
+ 61 12996
+ 12985 12409
+ 233 12998
= 12999 12457
= 12998 1
+ 12682 12132
+ 12108 13002
+ 12984 12409
+ 5628 13004
+ 5628 1
= 13005 13006
= 13004 1
+ 12681 12132
+ 229 13009
+ 12983 12409
+ 248 13011
= 13012 12460
+ 12983 1
+ 12409 1
+ 124 13015
= 13014 13016
+ 291 5
+ 13018 1
= 13019 12566
all 13020
spec 23 109 324
spec 13021 12132 13022
spec 13017 12132 13023
refl 13010
law 13025
subst 13013 13009 12968 13024 13026
+ 12984 1
+ 248 13014
= 13028 13029
+ 12094 5
+ 13031 1
+ 12094 8
= 13032 13033
all 13034
spec 23 229 324
spec 13035 12681 13036
spec 13030 12132 13037
subst 13008 13010 12969 13027 13038
refl 13003
law 13040
subst 13007 13002 12969 13039 13041
+ 12985 1
+ 5628 13028
= 13043 13044
+ 5629 5
+ 13046 1
+ 5629 8
= 13047 13048
all 13049
spec 23 12108 324
spec 13050 12682 13051
spec 13045 12132 13052
subst 13001 13003 12970 13042 13053
refl 12997
law 13055
subst 13000 12996 12970 13054 13056
+ 12986 1
+ 233 13043
= 13058 13059
spec 12479 12979 12480
spec 13060 12132 13061
subst 12995 12997 12971 13057 13062
refl 12991
law 13064
subst 12994 12990 12971 13063 13065
+ 12987 1
+ 5 13058
= 13067 13068
spec 22 12980 7393
spec 13069 12132 13070
subst 12989 12991 12972 13066 13071
+ 1 12409
= 12976 13073
= 12975 1
* 12487 12490
+ 51 3900
* 3898 13077
= 13078 1
+ 61 12108
+ 1 13080
+ 13081 12682
+ 233 5628
+ 5 13083
+ 13084 12984
= 13085 1
+ 13080 12682
+ 1 13087
+ 13083 12984
+ 5 13089
= 13090 8
+ 13083 1
+ 233 13006
= 13092 13093
spec 12479 12108 12480
spec 13094 12682 13095
refl 13088
law 13097
subst 13091 13087 12980 13096 13098
+ 13084 1
+ 5 13092
= 13100 13101
spec 22 13080 7393
spec 13102 12682 13103
subst 13086 13088 12981 13099 13104
* 1 12490
+ 13106 12737
* 5 13077
* 124 13077
+ 13108 13109
= 13110 1
+ 13081 12737
+ 13084 13109
= 13113 13100
= 13109 1
+ 229 12132
+ 109 13116
+ 124 12460
+ 248 125
= 13118 13119
spec 12569 229 12570
spec 13120 12132 13121
* 124 51
* 124 3900
+ 13123 13124
= 13125 1
+ 124 13124
= 13127 125
= 13124 1
+ 130 12409
= 13130 13073
= 3689 12108
spec 63 109 324
spec 13132 5 13133
refl 12757
law 13135
subst 13131 132 229 13134 13136
* 124 25
+ 130 3689
= 13138 13139
* 291 8
+ 383 3658
= 13141 13142
all 13143
spec 71 109 324
spec 13144 5 13145
spec 13140 124 13146
subst 13129 12757 13116 13137 13147
refl 12753
law 13149
subst 13128 12749 13116 13148 13150
+ 1 13124
= 13125 13152
spec 53 109 324
refl 12750
law 13155
subst 13153 12748 109 13154 13156
subst 13126 12753 13117 13151 13157
* 124 12542
+ 13123 3689
= 13159 13160
spec 13144 51 13145
spec 13161 3898 13162
subst 13115 12750 13117 13158 13163
subst 13115 13117 12682 13122 13164
refl 13112
law 13166
subst 13114 12737 12682 13165 13167
+ 1 13109
= 13110 13169
= 13108 1
* 1 3898
+ 52 13172
* 5 3900
+ 4210 13174
= 13175 1
+ 1 13172
+ 5 13174
= 13178 8
* 5 25
+ 233 56
= 13180 13181
spec 71 1 324
spec 70 5 13183
spec 13182 124 13184
refl 13177
law 13186
subst 13179 13172 13080 13185 13187
+ 1 13174
= 13175 13189
refl 13173
law 13191
subst 13190 52 1 4475 13192
subst 13176 13177 13081 13188 13193
= 12630 12637
spec 70 51 13183
spec 13195 3898 13196
subst 13171 13173 13081 13194 13197
refl 13107
law 13199
subst 13170 13106 13081 13198 13200
subst 13111 13112 13082 13168 13201
* 3898 1
+ 56 3689
= 13203 13204
spec 76 109 4483
spec 13205 12490 13206
subst 13079 13107 13082 13202 13207
subst 13079 13082 12981 13105 13208
* 12487 12430
* 3898 12943
= 13211 13203
= 12943 1
+ 51 17
+ 291 13214
= 13215 1
+ 51 455
= 13217 12542
refl 12557
law 13219
subst 13218 315 3898 3916 13220
+ 291 12542
+ 51 3912
= 13222 13223
+ 288 8
+ 288 1
+ 5 13226
= 13225 13227
all 13228
spec 34 124 324
spec 13229 51 13230
spec 13224 5 13231
subst 13216 12557 12490 13221 13232
= 12943 3912
= 153 1
spec 12634 51 12635
+ 17 51
= 1 13237
= 13237 1
+ 17 0
s 13240
= 13241 178
add0 5
law 13243
refl 12585
law 13245
subst 13242 12584 5 13244 13246
addS 5 0
law 13248
subst 13239 12585 6 13247 13249
refl 12579
law 13251
subst 13238 12579 6 13250 13252
subst 13235 12579 12553 13236 13253
subst 13234 6 12553 13254 12946
subst 13213 12554 12490 13233 13255
refl 13210
law 13257
subst 13212 12430 12490 13256 13258
= 12975 12952
refl 12973
law 13261
subst 13260 110 12487 12559 13262
subst 13075 13210 13076 13259 13263
subst 13075 13076 12981 13209 13264
refl 12974
law 13266
subst 13074 12973 12981 13265 13267
subst 12978 12982 12972 13072 13268
subst 12977 12974 12972 13269 13267
+ 1 61
+ 12970 13271
+ 12409 12409
+ 124 13273
+ 248 13274
+ 5628 13275
+ 5 233
+ 13276 13277
= 13278 1
+ 61 12969
+ 1 13280
+ 12108 13281
+ 233 13275
+ 5 13283
+ 5628 13284
= 13285 1
+ 12108 13280
+ 1 13287
+ 5628 13283
+ 5 13289
= 13290 8
+ 5628 12457
= 13292 13093
+ 5 5717
= 13048 13294
all 13295
spec 34 12108 324
spec 13296 61 13297
spec 13293 12969 13298
refl 13288
law 13300
subst 13291 13287 12971 13299 13301
+ 5628 8
+ 5 13006
= 13303 13304
spec 13296 1 13297
spec 13305 13280 13306
subst 13286 13288 12972 13302 13307
+ 12969 13271
+ 12108 13309
+ 13275 13277
+ 5628 13311
= 13312 13006
= 13311 1
+ 61 12968
+ 1 13315
+ 229 13316
+ 233 13274
+ 5 13318
+ 248 13319
= 13320 1
+ 229 13315
+ 1 13322
+ 248 13318
+ 5 13324
= 13325 8
+ 248 12457
+ 233 12460
= 13327 13328
+ 12094 1
+ 5 13330
= 13033 13331
all 13332
spec 34 229 324
spec 13333 61 13334
spec 13329 12968 13335
refl 13323
law 13337
subst 13326 13322 13280 13336 13338
+ 5 12460
= 12727 13340
spec 13333 1 13334
spec 13341 13315 13342
subst 13321 13323 13281 13339 13343
+ 12968 13271
+ 229 13345
+ 13274 13277
+ 248 13347
= 13348 12460
= 13347 1
+ 61 12967
+ 1 13351
+ 109 13352
+ 233 13273
+ 5 13354
+ 124 13355
= 13356 1
+ 109 13351
+ 1 13358
+ 124 13354
+ 5 13360
= 13361 8
+ 124 12457
+ 233 125
= 13363 13364
spec 12569 61 12570
spec 13365 12967 13366
refl 13359
law 13368
subst 13362 13358 13315 13367 13369
spec 12569 1 12570
spec 12698 13351 13371
subst 13357 13359 13316 13370 13372
+ 12967 13271
+ 109 13374
+ 13273 13277
+ 124 13376
= 13377 125
= 13376 1
+ 61 12132
+ 1 13380
+ 12132 13381
+ 233 12409
+ 5 13383
+ 12409 13384
= 13385 1
+ 12132 13380
+ 1 13387
+ 12409 13383
+ 5 13389
= 13390 8
+ 12409 12457
+ 233 13015
= 13392 13393
* 291 288
+ 13395 8
+ 13395 1
+ 5 13397
= 13396 13398
all 13399
spec 34 12132 324
spec 13400 61 13401
spec 13394 12132 13402
refl 13388
law 13404
subst 13391 13387 13351 13403 13405
+ 12409 8
+ 5 13015
= 13407 13408
spec 13400 1 13401
spec 13409 13380 13410
subst 13386 13388 13352 13406 13411
+ 12132 13271
+ 12132 13413
+ 12409 13277
+ 12409 13415
= 13416 13015
= 13415 1
+ 12132 61
+ 1 13419
+ 12409 233
+ 5 13421
= 13422 8
= 13015 13073
spec 15 12132 324
spec 13424 61 13425
refl 13420
law 13427
subst 13423 13419 13380 13426 13428
spec 13409 61 13410
subst 13418 13420 13381 13429 13430
refl 13414
law 13432
subst 13417 13413 13381 13431 13433
+ 13273 1
+ 12409 13015
= 13435 13436
+ 13395 5
+ 13438 1
= 13439 13396
all 13440
spec 23 12132 324
spec 13441 12132 13442
spec 13437 13271 13443
subst 13379 13414 13382 13434 13444
subst 13379 13382 13352 13412 13445
refl 13375
law 13447
subst 13378 13374 13352 13446 13448
+ 13274 1
+ 124 13435
= 13450 13451
spec 13021 12967 13022
spec 13452 13271 13453
subst 13350 13375 13353 13449 13454
subst 13350 13353 13316 13373 13455
refl 13346
law 13457
subst 13349 13345 13316 13456 13458
+ 13275 1
+ 248 13450
= 13460 13461
spec 13035 12968 13036
spec 13462 13271 13463
subst 13314 13346 13317 13459 13464
subst 13314 13317 13281 13344 13465
refl 13310
law 13467
subst 13313 13309 13281 13466 13468
+ 13276 1
+ 5628 13460
= 13470 13471
spec 13050 12969 13051
spec 13472 13271 13473
subst 13279 13310 13282 13469 13474
subst 13279 13282 12972 13308 13475
+ 12970 12934
+ 13276 12939
= 13478 13470
= 12939 1
* 1 12553
* 5 13214
= 13482 1
+ 52 61
+ 4210 233
+ 1 233
= 13485 13486
refl 13484
law 13488
subst 13487 52 1 4475 13489
spec 13195 5 13196
subst 13483 13484 13271 13490 13491
= 12939 56
refl 12934
law 13494
subst 13493 6 12553 13254 13495
subst 13480 13481 13271 13492 13496
refl 13477
law 13498
subst 13479 12934 13271 13497 13499
+ 1 12939
= 12965 13501
* 110 124
+ 12675 13503
= 12964 1
+ 12108 12132
+ 12682 13506
+ 5628 12409
+ 12984 13508
= 13509 1
+ 12108 12968
+ 229 13511
+ 248 13006
+ 5628 12460
= 13513 13514
spec 13333 12108 13334
spec 13515 12968 13516
+ 12681 13506
+ 229 13518
+ 12983 13508
+ 248 13520
= 13521 12460
= 13520 1
+ 12108 12967
+ 109 13524
+ 124 13006
+ 5628 125
= 13526 13527
spec 12569 12108 12570
spec 13528 12967 13529
+ 12132 13506
+ 109 13531
+ 12409 13508
+ 124 13533
= 13534 125
+ 12409 13006
+ 5628 13015
= 13536 13537
spec 13400 12108 13401
spec 13538 12132 13539
refl 13532
law 13541
subst 13535 13531 13524 13540 13542
spec 13017 13506 13023
subst 13523 13532 13525 13543 13544
subst 13523 13525 13511 13530 13545
refl 13519
law 13547
subst 13522 13518 13511 13546 13548
spec 13030 13506 13037
subst 13510 13519 13512 13549 13550
subst 13510 13512 12970 13517 13551
+ 12682 13503
+ 12984 12963
= 13554 13028
= 12963 1
* 12487 124
spec 13205 124 13206
= 12963 12240
refl 13503
law 13560
subst 13559 110 12487 12559 13561
subst 13556 13557 13506 13558 13562
refl 13553
law 13564
subst 13555 13503 13506 13563 13565
+ 1 12963
= 12964 13567
= 12949 1
= 12949 3689
refl 12675
law 13571
subst 13570 12430 12490 13256 13572
subst 13569 12737 12682 13165 13573
refl 13504
law 13575
subst 13568 12675 12682 13574 13576
subst 13505 13553 13507 13566 13577
subst 13505 13507 12970 13552 13578
+ 13504 12934
refl 13580
law 13581
subst 13502 13504 12970 13579 13582
subst 12966 13477 13272 13500 13583
subst 12966 13272 12972 13476 13584
subst 12966 12972 12974 13270 13585
subst 12954 110 17 12962 13586
subst 12942 12430 291 12948 13587
mp 12936 12937 13588
intro 13589
mp 12933 324 13590
intro 13591
gen 13592
mp 113 324 13593
intro 13594
dne 13595
intro 13596
mp 12336 13597 12908
mp 12928 324 13598
intro 13599
gen 13600
mp 246 324 13601
intro 13602
dne 13603
intro 13604
intro 13605
gen 13606
gen 13607
gen 13608
gen 13609
mp 263 12923 13610
intro 13611
imp 129 86
= 110 124
imp 13614 86
all 13615
imp 13616 86
imp 12309 86
+ 230 229
+ 233 232
= 13619 13620
spec 183 1 324
mp 177 13622 324
+ 124 178
= 13624 291
* 109 178
+ 13626 12803
+ 205 12803
= 13627 13628
= 13626 205
* 124 178
= 13631 13626
imp 13632 12230
* 291 178
= 13634 206
= 291 5
imp 13635 13636
all 13637
spec 214 109 324
spec 13638 17 13639
spec 13633 1 13640
= 12351 217
= 12350 216
imp 13642 13643
* 291 153
+ 13645 1
= 13646 8
= 13645 5
imp 13647 13648
all 13649
spec 40 13626 324
spec 13650 205 13651
spec 13644 12803 13652
mp 13629 13653 324
mp 13630 13641 13654
intro 13655
+ 12094 12409
+ 12350 13657
= 13658 1
* 109 13624
+ 248 13660
+ 291 6
* 124 13662
+ 12094 13663
= 13664 1
* 17 13624
+ 12132 13666
* 109 13662
+ 12409 13668
= 13669 1
+ 17 12803
+ 230 13671
+ 216 13657
= 1 13673
= 13673 1
+ 12800 12803
spec 12814 12803 12815
+ 1 13657
= 13673 13678
refl 13628
law 13680
subst 13679 205 12800 12853 13681
subst 13675 13676 13672 13677 13682
subst 13674 13628 13672 13683 13681
+ 230 12449
+ 12132 13685
+ 109 12094
+ 229 13687
+ 12409 13688
= 13689 1
+ 12132 12449
+ 230 13691
+ 12409 13687
+ 229 13693
= 13694 12689
= 13693 1
+ 17 12342
+ 109 12410
= 13698 110
spec 13424 248 13425
refl 13697
law 13701
subst 13699 12342 12803 13700 13702
+ 12409 110
+ 109 13015
= 13704 13705
spec 13400 17 13401
spec 13706 248 13707
subst 13696 13697 13671 13703 13708
refl 13692
law 13710
subst 13695 13691 13671 13709 13711
+ 12409 12689
+ 229 13015
= 13713 13714
spec 13400 230 13401
spec 13715 12449 13716
subst 13690 13692 13672 13712 13717
= 13669 13015
= 13668 1
+ 51 3884
* 17 13721
+ 5 291
+ 51 13723
* 109 13724
= 13725 1
+ 230 248
+ 17 13727
spec 12743 248 12744
* 17 3884
+ 12506 13730
* 109 13723
+ 12748 13732
= 13733 1
+ 17 13730
+ 109 13732
= 13736 110
= 13732 1
+ 67 248
+ 132 12094
+ 1 12094
= 13740 13741
refl 13739
law 13743
subst 13742 67 230 12761 13744
spec 12526 124 12770
subst 13738 13739 13727 13745 13746
refl 13735
law 13748
subst 13737 13730 13727 13747 13749
+ 1 13732
= 13733 13751
refl 13731
law 13753
subst 13752 12506 17 12778 13754
subst 13734 13735 13728 13750 13755
spec 12785 3884 12786
subst 13726 13731 13728 13756 13757
subst 13726 13728 13685 13729 13758
= 13668 3735
= 13662 1
+ 291 12553
= 13762 1
+ 51 13018
= 13764 12542
spec 3914 1 3915
refl 12564
law 13767
subst 13765 125 3884 13766 13768
spec 13224 1 13231
subst 13763 12564 13721 13769 13770
= 13662 3912
refl 13624
law 13773
subst 13772 178 12542 12598 13774
subst 13761 12563 13721 13771 13775
refl 13666
law 13777
subst 13760 13624 13721 13776 13778
subst 13720 13722 13685 13759 13779
refl 13667
law 13781
subst 13719 13666 13685 13780 13782
subst 13670 13686 13672 13718 13783
subst 13670 13672 13628 13684 13784
+ 12094 3689
+ 12409 3735
= 13786 13787
= 1 13662
subst 13789 13624 291 324 13774
subst 13788 291 13624 13790 324
subst 13665 13667 13628 13785 13791
+ 248 12681
+ 232 13793
= 1 13664
+ 232 12681
+ 248 13796
+ 251 1
+ 12094 13798
+ 251 13330
= 13799 13800
+ 12189 8
+ 12189 1
+ 5 13803
= 13802 13804
all 13805
spec 34 248 324
spec 13806 232 13807
spec 13801 12681 13808
= 13664 13330
= 13663 1
* 109 13721
* 124 13724
= 13813 1
+ 232 12132
+ 109 13815
+ 124 13798
+ 251 125
= 13817 13818
spec 12569 232 12570
spec 13819 12132 13820
* 109 3884
+ 12748 13822
* 124 13723
+ 13123 13824
= 13825 1
+ 109 13822
+ 124 13824
= 13828 125
= 13824 1
+ 3735 12132
+ 3743 12409
= 13832 13073
spec 13132 1 13133
refl 13831
law 13835
subst 13833 3735 232 13834 13836
spec 13144 1 13145
spec 12767 124 13838
subst 13830 13831 13815 13837 13839
refl 13827
law 13841
subst 13829 13822 13815 13840 13842
+ 1 13824
= 13825 13844
refl 13823
law 13846
subst 13845 12748 109 13154 13847
subst 13826 13827 13816 13843 13848
spec 13161 3884 13162
subst 13814 13823 13816 13849 13850
subst 13814 13816 13796 13821 13851
= 13663 3689
refl 13660
law 13854
subst 13853 13624 13721 13776 13855
subst 13811 13812 13796 13852 13856
refl 13661
law 13858
subst 13810 13660 13796 13857 13859
subst 13665 13797 13794 13809 13860
subst 13795 13661 13794 13861 13859
+ 232 109
+ 13863 12803
+ 251 124
+ 13865 13657
= 13866 1
+ 232 12807
+ 124 13657
+ 251 13869
= 13870 13798
+ 124 13330
+ 12094 125
= 13872 13873
spec 12569 248 12570
spec 13874 12132 13875
refl 13868
law 13877
subst 13871 12807 13793 13876 13878
+ 13865 1
= 13880 13818
+ 5781 5
+ 13882 1
+ 5781 8
= 13883 13884
all 13885
spec 23 232 324
spec 13886 109 13887
spec 13881 12803 13888
subst 13867 13868 13794 13879 13889
= 13658 13678
= 12350 1
* 124 12553
= 13893 1
+ 109 232
spec 3885 232 3886
+ 13123 3743
= 13897 1
+ 109 3735
+ 124 3743
= 13900 125
refl 13899
law 13902
subst 13901 3735 232 13834 13903
+ 1 3743
= 13897 13905
refl 12784
law 13907
subst 13906 12748 109 13154 13908
subst 13898 13899 13895 13904 13909
spec 13161 1 13162
subst 13894 12784 13895 13910 13911
subst 13894 13895 13863 13896 13912
= 12350 3689
refl 13626
law 13915
subst 13914 178 12542 12598 13916
subst 13892 12783 13863 13913 13917
refl 13627
law 13919
subst 13891 13626 13863 13918 13920
subst 13659 13864 13794 13890 13921
subst 13659 13794 13661 13862 13922
subst 13659 13661 13628 13792 13923
mp 13629 13656 13924
intro 13925
= 3912 288
= 1 6
subst 12112 5 178 324 12114
refl 178
law 13930
subst 13928 178 5 13929 13931
subst 13927 5 178 13932 324
mp 13625 13926 13933
mp 227 324 13934
intro 13935
gen 13936
mp 181 13623 13937
intro 13938
dne 13939
intro 13940
= 109 124
= 124 1
= 124 125
= 1 5
refl 1
law 13946
subst 13945 1 0 324 13947
= 1 9748
refl 12886
law 13950
subst 13949 12886 109 12891 13951
subst 13944 0 1 13948 13952
subst 13943 110 124 324 13953
mp 13942 324 13954
intro 13955
mp 177 13941 13956
mp 37 324 13957
intro 13958
gen 13959
mp 13616 324 13960
intro 13961
dne 13962
intro 13963
+ 229 248
= 13965 1
+ 252 251
= 1 13967
+ 252 1
+ 1 252
= 13969 13970
spec 15 233 324
spec 13971 232 13972
refl 13620
law 13974
subst 13968 13620 234 13973 13975
subst 12102 234 13620 13976 324
= 1 249
= 12460 12516
spec 15 229 324
spec 13979 230 13980
refl 231
law 13982
subst 13978 231 13619 13981 13983
subst 13966 231 13620 13977 13984
mp 13621 13964 13985
intro 13986
subst 12955 17 109 324 12961
mp 227 324 13988
intro 13989
mp 13618 13987 13990
intro 13991
= 3912 5
imp 13993 86
all 13994
imp 13995 86
imp 13996 86
= 8 291
imp 13998 86
all 13999
imp 14000 86
imp 13997 14001
spec 191 109 324
spec 14002 17 14003
mp 13613 14004 324
mp 13617 13992 14005
mp 101 324 14006
intro 14007
+ 291 178
= 14009 124
+ 12094 5781
+ 205 14011
+ 13626 14011
= 14012 14013
= 205 13626
= 13626 13631
imp 14016 13942
= 13631 206
= 124 5
imp 14018 14019
all 14020
spec 214 17 324
spec 14021 109 14022
spec 14017 1 14023
= 217 12351
= 216 12350
imp 14025 14026
= 12383 8
= 12374 5
imp 14028 14029
all 14030
spec 40 205 324
spec 14031 13626 14032
spec 14027 14011 14033
mp 14014 14034 324
mp 14015 14024 14035
subst 12955 17 109 14036 12961
intro 14037
+ 12189 5786
+ 216 14039
= 14040 1
* 17 14009
+ 12094 14042
+ 288 6
* 109 14044
+ 12189 14045
= 14046 1
* 109 14009
+ 5781 14048
* 124 14044
+ 5786 14050
= 14051 1
+ 5781 13687
+ 232 14053
+ 12350 14039
= 1 14055
= 14055 1
+ 5781 12094
+ 13863 14058
+ 5786 12189
+ 13865 14060
= 14061 1
+ 109 14058
+ 232 14063
+ 124 14060
+ 251 14065
= 14066 13798
+ 124 5893
+ 5786 125
= 14068 14069
spec 12569 5781 12570
spec 14070 12094 14071
refl 14064
law 14073
subst 14067 14063 14053 14072 14074
spec 13881 14058 13888
subst 14062 14064 14054 14075 14076
+ 13863 14011
+ 13865 14039
= 14079 13880
+ 1 12189
= 13803 14081
spec 15 12094 324
spec 14082 5781 14083
refl 14078
law 14085
subst 14080 14011 14058 14084 14086
+ 1 14039
= 14055 14088
refl 14013
law 14090
subst 14089 13626 13863 13918 14091
subst 14057 14078 14059 14087 14092
subst 14057 14059 14054 14077 14093
subst 14056 14013 14054 14094 14091
+ 232 13687
+ 5781 14096
+ 5786 13798
+ 251 5893
= 14098 14099
+ 5819 8
+ 5819 1
+ 5 14102
= 14101 14103
all 14104
spec 34 5781 324
spec 14105 232 14106
spec 14100 13687 14107
= 14051 5893
= 14050 1
+ 51 3913
* 109 14111
+ 5 288
+ 51 14113
* 124 14114
= 14115 1
+ 232 12094
+ 109 14117
spec 13819 12094 13820
* 109 3913
+ 12748 14120
* 124 14113
+ 13123 14122
= 14123 1
+ 109 14120
+ 124 14122
= 14126 125
= 14122 1
+ 3735 12094
+ 3743 12189
= 14130 14081
refl 14129
law 14132
subst 14131 3735 232 13834 14133
spec 12767 291 13838
subst 14128 14129 14117 14134 14135
refl 14125
law 14137
subst 14127 14120 14117 14136 14138
+ 1 14122
= 14123 14140
refl 14121
law 14142
subst 14141 12748 109 13154 14143
subst 14124 14125 14118 14139 14144
spec 13161 3913 13162
subst 14116 14121 14118 14145 14146
subst 14116 14118 14096 14119 14147
= 14050 3689
= 14044 1
+ 288 12553
= 14151 1
+ 288 5
+ 51 14153
= 14154 12542
+ 1 288
= 13226 14156
spec 15 291 324
spec 14157 1 14158
refl 13223
law 14160
subst 14155 3912 3913 14159 14161
+ 288 12542
+ 51 13226
= 14163 14164
+ 295 8
+ 295 1
+ 5 14167
= 14166 14168
all 14169
spec 34 291 324
spec 14170 51 14171
spec 14165 1 14172
subst 14152 13223 14111 14162 14173
= 14044 13226
refl 14009
law 14176
subst 14175 178 12542 12598 14177
subst 14150 13222 14111 14174 14178
refl 14048
law 14180
subst 14149 14009 14111 14179 14181
subst 14110 14112 14096 14148 14182
refl 14049
law 14184
subst 14109 14048 14096 14183 14185
subst 14052 14097 14054 14108 14186
subst 14052 14054 14013 14095 14187
+ 12189 3735
+ 5786 3689
= 14189 14190
= 1 14044
subst 14192 14009 124 324 14177
subst 14191 124 14009 14193 324
subst 14047 14049 14013 14188 14194
+ 17 14058
+ 230 14196
= 1 14046
+ 17 5781
+ 230 14199
+ 12094 14200
+ 109 5786
+ 229 14202
+ 12189 14203
= 14204 1
+ 12094 14199
+ 230 14206
+ 12189 14202
+ 229 14208
= 14209 12689
= 14208 1
+ 17 14011
+ 109 14039
= 14213 110
refl 14212
law 14215
subst 14214 14011 14058 14084 14216
+ 12189 110
+ 109 13803
= 14218 14219
* 291 295
+ 14221 8
+ 14221 1
+ 5 14223
= 14222 14224
all 14225
spec 34 12094 324
spec 14226 17 14227
spec 14220 5781 14228
subst 14211 14212 14196 14217 14229
refl 14207
law 14231
subst 14210 14206 14196 14230 14232
+ 12189 12689
+ 229 13803
= 14234 14235
spec 14226 230 14227
spec 14236 14199 14237
subst 14205 14207 14197 14233 14238
= 14046 13803
= 14045 1
* 17 14111
* 109 14114
= 14243 1
+ 230 5781
+ 17 14245
spec 12743 5781 12744
* 17 3913
+ 12506 14248
* 109 14113
+ 12748 14250
= 14251 1
+ 17 14248
+ 109 14250
= 14254 110
= 14250 1
+ 67 5781
+ 132 5786
= 14258 5894
refl 14257
law 14260
subst 14259 67 230 12761 14261
spec 12526 291 12770
subst 14256 14257 14245 14262 14263
refl 14253
law 14265
subst 14255 14248 14245 14264 14266
+ 1 14250
= 14251 14268
refl 14249
law 14270
subst 14269 12506 17 12778 14271
subst 14252 14253 14246 14267 14272
spec 12785 3913 12786
subst 14244 14249 14246 14273 14274
subst 14244 14246 14200 14247 14275
= 14045 3735
refl 14042
law 14278
subst 14277 14009 14111 14179 14279
subst 14241 14242 14200 14276 14280
refl 14043
law 14282
subst 14240 14042 14200 14281 14283
subst 14047 14201 14197 14239 14284
subst 14198 14043 14197 14285 14283
+ 12800 14058
spec 12814 14058 12815
+ 12800 14011
+ 12802 14039
= 14290 12813
refl 14289
law 14292
subst 14291 14011 14058 14084 14293
= 14040 14088
refl 14012
law 14296
subst 14295 205 12800 12853 14297
subst 14041 14289 14287 14294 14298
subst 14041 14287 14197 14288 14299
subst 14041 14197 14043 14286 14300
subst 14041 14043 14013 14195 14301
mp 14014 14038 14302
intro 14303
= 13226 291
subst 14305 5 178 13932 324
mp 14010 14304 14306
mp 227 324 14307
intro 14308
gen 14309
mp 181 13623 14310
intro 14311
dne 14312
intro 14313
= 291 1
= 291 3912
subst 14316 0 1 13948 9755
subst 14315 125 109 324 14317
mp 12230 324 14318
intro 14319
mp 177 14314 14320
mp 37 324 14321
intro 14322
gen 14323
mp 128 324 14324
intro 14325
dne 14326
mp 101 324 14327
intro 14328
mp 13613 14008 14329
intro 14330
dne 14331
intro 14332
intro 14333
gen 14334
gen 14335
gen 14336
gen 14337
mp 241 13612 14338
intro 14339
imp 114 86
imp 12314 12296
spec 107 17 324
spec 14342 5 14343
imp 13630 227
spec 14021 5 14022
spec 14345 1 14346
+ 218 1
= 14348 216
imp 14349 86
all 14350
imp 14351 86
= 12383 5
imp 14353 86
all 14354
imp 14355 86
= 8 12374
imp 14357 86
all 14358
imp 14359 86
imp 14360 12825
imp 14356 14361
spec 199 205 324
spec 14362 206 14363
mp 222 14364 324
= 7 6
imp 14366 86
all 14367
imp 14368 86
= 25 109
imp 14370 86
all 14371
imp 14372 86
+ 12377 1
= 14374 3743
imp 14375 86
all 14376
imp 14377 86
imp 171 14378
imp 13617 14379
= 125 291
imp 14381 86
all 14382
imp 14383 86
= 131 383
imp 14385 86
all 14386
imp 14387 86
imp 105 14388
imp 14384 14389
all 14390
= 3912 109
imp 14392 86
all 14393
imp 14394 86
+ 377 1
= 14396 132
imp 14397 86
all 14398
imp 14399 86
imp 105 14400
imp 14395 14401
all 14402
all 14403
spec 141 5 324
spec 14404 17 14405
spec 14391 178 14406
spec 14380 178 14407
imp 12296 86
= 8 124
imp 14410 86
all 14411
imp 14412 86
imp 14409 14413
spec 191 17 324
spec 14414 5 14415
mp 14341 14416 324
mp 14373 14408 14417
spec 89 178 324
mp 14369 14418 14419
mp 14352 14365 14420
mp 207 14347 14421
mp 37 14344 14422
mp 114 324 14423
intro 14424
mp 114 324 324
intro 14426
mp 14341 14425 14427
intro 14428
dne 14429
intro 14430
gen 14431
gen 14432
gen 14433
mp 226 14340 14434
intro 14435
= 206 205
imp 14015 12309
imp 13617 14438
= 13626 206
= 109 5
imp 14440 14441
imp 12292 14442
all 14443
spec 211 5 324
spec 14444 17 14445
spec 14439 1 14446
mp 14373 14447 14417
= 1 216
subst 14449 205 206 324 12851
mp 14437 14448 14450
subst 12112 5 17 14451 12114
mp 37 324 14452
intro 14453
imp 129 14345
imp 12366 14020
all 14456
spec 211 17 324
spec 14457 5 14458
spec 14455 1 14459
mp 114 14460 324
mp 207 14461 324
mp 37 324 14462
intro 14463
mp 14341 14454 14464
intro 14465
dne 14466
intro 14467
gen 14468
gen 14469
gen 14470
mp 215 14436 14471
intro 14472
= 12934 0
subst 13943 110 17 324 13953
intro 14475
+ 61 1
= 14477 0
= 12457 0
imp 14479 176
spec 203 61 324
spec 14480 1 14481
+ 233 5
= 14483 1
= 1 12939
mulS 1 5
law 14486
subst 14485 12934 14477 14487 13495
subst 14484 12934 0 324 14488
mp 14478 14482 14489
mp 176 14476 14490
intro 14491
+ 216 12934
+ 216 0
= 14493 14494
= 13501 12582
= 12939 0
imp 14496 14497
* 17 242
+ 1 14499
= 14500 13
= 14499 5
imp 14501 14502
all 14503
spec 46 12934 324
spec 14504 0 14505
spec 14498 216 14506
+ 12374 12939
= 14508 1
* 110 6
* 315 153
= 14511 1
= 12377 1
+ 12374 0
= 1 14514
add0 216
law 14516
refl 14494
law 14518
subst 14515 14494 216 14517 14519
= 1 12374
refl 216
law 14522
subst 14521 216 218 324 14523
subst 14513 216 14494 14520 14524
* 1 153
= 14511 14526
refl 14510
law 14528
subst 14527 110 17 324 14529
subst 14512 218 14494 14525 14530
+ 61 12802
+ 1 14532
= 1 14511
* 12487 12553
* 3898 13214
= 14536 1
+ 13271 12802
+ 13277 1
+ 5 12457
= 14539 14540
spec 22 61 7393
spec 14541 12802 14542
+ 13481 12826
* 124 13214
+ 13482 14545
= 14546 1
+ 13271 12826
+ 13277 14545
= 14549 14539
= 14545 1
+ 109 229
spec 3885 229 3886
+ 13123 130
= 14554 1
+ 124 130
= 14556 125
refl 12835
law 14558
subst 14557 132 229 13134 14559
+ 1 130
= 14554 14561
refl 12832
law 14563
subst 14562 12748 109 13154 14564
subst 14555 12835 14552 14560 14565
spec 13161 5 13162
subst 14551 12832 14552 14566 14567
subst 14551 14552 12802 14553 14568
refl 14548
law 14570
subst 14550 12826 12802 14569 14571
+ 1 14545
= 14546 14573
refl 14544
law 14575
subst 14574 13481 13271 13492 14576
subst 14547 14548 14538 14572 14577
spec 13205 12553 13206
subst 14537 14544 14538 14578 14579
subst 14537 14538 14533 14543 14580
* 12487 6
* 3898 153
= 14583 13203
refl 14582
law 14585
subst 14584 6 12553 13254 14586
subst 14527 110 12487 12559 14529
subst 14512 14582 14535 14587 14588
subst 14512 14535 14533 14581 14589
subst 14534 14510 14533 14590 14529
+ 12802 13271
+ 248 124
+ 14593 13277
= 14594 1
+ 61 109
+ 1 14596
+ 229 14597
+ 233 124
+ 5 14599
+ 248 14600
= 14601 1
+ 229 14596
+ 1 14603
+ 248 14599
+ 5 14605
= 14606 8
spec 13329 109 13335
refl 14604
law 14609
subst 14607 14603 14532 14608 14610
spec 13341 14596 13342
subst 14602 14604 14533 14611 14612
+ 109 13271
+ 229 14614
+ 124 13277
+ 248 14616
= 14617 12460
= 14616 1
+ 109 61
+ 1 14620
+ 124 233
+ 5 14622
= 14623 8
spec 3885 61 3886
refl 14621
law 14626
subst 14624 14620 14596 14625 14627
spec 12698 61 13371
subst 14619 14621 14597 14628 14629
refl 14615
law 14631
subst 14618 14614 14597 14630 14632
+ 14593 1
= 14634 13119
spec 13035 109 13036
spec 14635 13271 14636
subst 14595 14615 14598 14633 14637
subst 14595 14598 14533 14613 14638
+ 12802 12934
+ 14593 12939
= 14641 14634
refl 14640
law 14643
subst 14642 12934 13271 13497 14644
= 14508 13501
= 12374 1
= 12374 3689
subst 14648 6 12553 13254 14523
subst 14647 12826 12802 14569 14649
refl 14493
law 14651
subst 14646 216 12802 14650 14652
subst 14509 14640 14592 14645 14653
subst 14509 14592 14533 14639 14654
subst 14509 14533 14510 14591 14655
subst 14509 14510 14494 14531 14656
mp 14495 14507 14657
mp 14474 14492 14658
mp 227 324 14659
intro 14660
gen 14661
mp 113 324 14662
intro 14663
dne 14664
intro 14665
intro 14666
gen 14667
gen 14668
gen 14669
mp 212 14473 14670
intro 14671
+ 5 178
= 14673 0
= 178 0
imp 14674 14675
imp 202 14676
all 14677
= 12582 0
= 0 0
imp 14679 14680
ind 202
refl 0
law 14683
intro 14684
mp 14681 14682 14685
= 9 0
nz 8
law 14688
s 18
= 14690 1
+ 17 6
= 1 14692
addS 5 1
law 14694
refl 14673
law 14696
subst 14693 14673 9 14695 14697
subst 14691 14673 0 324 14698
mp 14687 14689 14699
intro 14700
dne 14701
intro 14702
intro 14703
gen 14704
mp 14678 14686 14705
gen 14706
mp 204 14672 14707
intro 14708
= 154 17
imp 14710 86
all 14711
imp 14712 86
spec 166 5 324
= 243 17
imp 14715 86
all 14716
imp 14717 86
imp 105 12088
imp 14718 14719
= 12125 17
imp 14721 86
all 14722
imp 14723 86
imp 105 12313
imp 14724 14725
all 14726
spec 122 6 324
spec 14727 1 14728
spec 14720 5 14729
mp 172 12093 324
mp 171 14730 14731
mp 189 14732 324
mp 14713 14714 14733
intro 14734
dne 14735
intro 14736
intro 14737
gen 14738
gen 14739
mp 200 14709 14740
intro 14741
= 12125 109
imp 14743 86
all 14744
imp 14745 86
spec 14744 1 324
+ 124 17
= 1 14748
refl 143
law 14750
subst 14749 143 17 324 14751
subst 12955 17 143 14752 12961
= 12861 125
subst 12431 12335 12488 12600 12433
subst 12863 12488 12335 14755 12905
subst 14754 178 5 13929 14756
subst 12863 143 17 14753 14757
mp 14715 14747 14758
intro 14759
mp 14746 324 14760
intro 14761
gen 14762
mp 181 13623 14763
intro 14764
dne 14765
mp 14718 324 14766
intro 14767
= 109 110
= 1 12886
add0 17
law 14771
refl 13240
law 14773
subst 14770 13240 17 14772 14774
subst 14769 0 1 13948 14775
subst 12314 25 5 324 14776
mp 37 324 14777
intro 14778
dne 14779
mp 14718 324 14780
intro 14781
mp 177 14768 14782
intro 14783
dne 14784
mp 14718 324 14785
intro 14786
gen 14787
mp 104 324 14788
intro 14789
dne 14790
intro 14791
intro 14792
gen 14793
gen 14794
mp 196 14742 14795
intro 14796
imp 171 86
= 8 153
imp 14799 86
all 14800
imp 14801 86
imp 14798 14802
all 14803
imp 191 14804
all 14805
imp 94 86
imp 201 86
all 14808
imp 14809 86
imp 14807 14810
all 14811
ind 191
spec 94 1 324
mp 94 324 14814
intro 14815
dne 14816
intro 14817
gen 14818
mp 14812 14813 14819
= 25 242
imp 14821 86
all 14822
imp 14823 86
= 8 12124
imp 14825 86
all 14826
imp 14827 86
= 8 109
imp 14829 86
all 14830
imp 14831 86
spec 160 1 324
spec 159 17 14833
imp 118 86
spec 14414 1 324
= 12125 6
imp 14837 86
all 14838
imp 14839 86
imp 12296 14840
spec 160 17 324
spec 14841 1 14842
mp 118 14843 324
subst 12313 178 5 13929 14844
mp 14718 324 14845
intro 14846
mp 14835 14836 14847
mp 14832 14834 14848
subst 14828 178 5 13929 14849
mp 14824 324 14850
intro 14851
gen 14852
mp 181 13623 14853
intro 14854
dne 14855
mp 14802 324 14856
intro 14857
= 8 242
imp 14859 86
all 14860
imp 14861 86
spec 94 6 324
subst 14862 0 1 13948 14863
mp 14802 324 14864
intro 14865
mp 177 14858 14866
intro 14867
dne 14868
intro 14869
gen 14870
intro 14871
gen 14872
mp 14806 14820 14873
mp 192 14797 14874
intro 14875
imp 14675 86
= 6 178
imp 14878 86
all 14879
imp 14880 86
imp 14877 14881
imp 183 14882
all 14883
imp 14680 86
= 0 178
imp 14886 86
all 14887
imp 14888 86
imp 14885 14889
ind 183
mp 14680 324 14684
intro 14892
dne 14893
intro 14894
mp 14890 14891 14895
= 178 178
spec 14879 1 324
mp 14897 14898 13931
intro 14899
intro 14900
intro 14901
gen 14902
mp 14884 14896 14903
mp 184 14876 14904
intro 14905
mp 171 14730 324
spec 107 1 324
spec 106 5 14908
mp 13945 14909 12115
mp 189 14907 14910
mp 14713 14714 14911
intro 14912
intro 14913
gen 14914
gen 14915
mp 175 14906 14916
intro 14917
nz 1
law 14919
= 14673 12584
+ 1 6
= 14922 12582
= 6 0
imp 14923 14924
+ 1 153
= 14926 13
= 153 5
imp 14927 14928
all 14929
spec 46 178 324
spec 14930 0 14931
spec 14925 5 14932
= 14692 1
+ 153 5
= 14935 1
= 1 13240
refl 12584
law 14938
subst 14937 12584 5 13244 14939
subst 14936 5 12584 14940 324
+ 51 13
= 1 14935
+ 13214 5
= 14944 1
+ 51 18
= 14946 12542
spec 12634 1 12635
refl 12872
law 14949
subst 14947 8 13 14948 14950
+ 13214 1
+ 51 25
= 14952 14953
spec 12874 5 12875
spec 14954 1 14955
subst 14945 12872 14942 14951 14956
= 14935 13
refl 7
law 14959
subst 14958 6 12553 13254 14960
subst 14936 12871 14942 14957 14961
subst 14943 7 14942 14962 14960
+ 5 12542
+ 17 12553
= 14965 1
+ 17 12542
= 14967 14953
spec 12500 51 12501
spec 14968 1 14969
subst 14966 12872 14942 14951 14970
= 14692 25
subst 14972 178 12542 12598 14697
subst 14934 14964 14942 14971 14973
subst 14934 14942 7 14963 14974
subst 14934 7 12584 14941 14975
mp 14921 14933 14976
mp 14675 14920 14977
mp 86 324 14978
intro 14979
gen 14980
mp 164 324 14981
intro 14982
dne 14983
intro 14984
gen 14985
mp 167 14918 14986
intro 14987
= 243 153
imp 14989 86
all 14990
imp 14991 86
spec 14990 1 324
+ 242 5
= 14994 178
= 1 143
refl 25
law 14997
subst 14996 25 5 324 14998
subst 12112 5 25 14999 12114
= 14994 1
+ 51 42
s 25
s 143
= 1 15004
= 15004 1
+ 42 51
+ 5 109
+ 15008 51
= 15009 1
+ 1 13214
= 14964 12872
spec 34 1 324
spec 33 51 15013
spec 15012 17 15014
+ 1 13237
+ 5 12881
= 15017 8
spec 12829 51 12830
refl 15016
law 15020
subst 15018 13237 13214 15019 15021
+ 15008 1
= 15023 12498
spec 22 17 7393
spec 15024 51 15025
subst 15010 15016 15011 15022 15026
subst 15010 15011 15002 15015 15027
s 42
= 1 15009
+ 42 0
s 15031
+ 15008 0
s 15033
= 15034 178
add0 42
law 15036
refl 15032
law 15038
subst 15035 15031 42 15037 15039
addS 42 0
law 15041
subst 15010 15032 15029 15040 15042
refl 15007
law 15044
subst 15030 15007 15029 15043 15045
= 15004 178
spec 12829 1 12830
refl 15003
law 15049
subst 15047 25 42 15048 15050
subst 15006 15029 15007 15046 15051
subst 15006 15007 15002 15028 15052
subst 15005 15003 15002 15053 15050
+ 12864 5
= 15055 1
+ 51 143
= 15057 12542
refl 14953
law 15059
subst 15058 25 42 15048 15060
= 12865 12556
spec 12874 17 12875
spec 15062 1 15063
subst 15056 14953 15002 15061 15064
= 14994 13
= 242 1
= 1 12881
= 12881 1
= 12887 178
refl 13241
law 15071
subst 15070 13240 17 14772 15072
addS 17 0
law 15074
subst 15069 13241 153 15073 15075
refl 13237
law 15077
subst 15068 13237 153 15076 15078
subst 15067 13237 13214 15019 15079
refl 154
law 15081
subst 15066 153 13214 15080 15082
subst 15001 14952 15002 15065 15083
subst 15001 15002 15003 15054 15084
subst 14995 25 5 15000 15085
mp 155 14993 15086
intro 15087
mp 14992 324 15088
intro 15089
gen 15090
mp 104 324 15091
intro 15092
dne 15093
intro 15094
gen 15095
gen 15096
mp 161 14988 15097
intro 15098
spec 127 1 324
+ 110 5
= 15101 18
= 316 110
= 315 109
imp 15103 15104
= 9777 8
= 455 5
imp 15106 15107
all 15108
spec 40 110 324
spec 15109 17 15110
spec 15105 5 15111
+ 315 17
= 15113 1
+ 1 15008
+ 14748 5
= 1 15116
= 15116 1
+ 17 124
+ 15119 5
= 15120 1
+ 5 12487
spec 12500 1 12501
spec 32 109 15123
+ 17 315
= 15125 25
refl 12498
law 15127
subst 15126 110 12487 12559 15128
+ 15119 1
+ 17 125
= 15130 15131
spec 12465 109 12466
spec 15132 1 15133
subst 15121 12498 15122 15129 15134
subst 15121 15122 15115 15124 15135
= 15116 13
spec 3885 5 3886
refl 144
law 15139
subst 15137 143 15008 15138 15140
subst 15118 15023 15115 15136 15141
subst 15117 144 15115 15142 15140
+ 12487 5
+ 3898 17
= 15145 1
+ 1 143
+ 5 14748
= 15148 8
refl 15147
law 15150
subst 15149 143 15008 15138 15151
+ 3898 1
= 15153 12697
spec 22 109 7393
spec 15154 5 15155
subst 15146 15147 15115 15152 15156
= 15113 42
refl 15101
law 15159
subst 15158 110 12487 12559 15160
subst 15114 15144 15115 15157 15161
subst 15114 15115 144 15143 15162
subst 15114 144 18 324 15163
mp 15102 15112 15164
mp 111 15100 15165
intro 15166
mp 129 324 15167
intro 15168
gen 15169
mp 147 324 15170
intro 15171
dne 15172
intro 15173
gen 15174
gen 15175
gen 15176
mp 152 15099 15177
intro 15178
* 291 109
+ 15180 1
= 15181 130
imp 15182 86
all 15183
imp 15184 86
* 288 124
+ 15186 1
= 15187 15180
imp 15188 86
all 15189
imp 15190 86
+ 229 3689
+ 15180 15192
= 15193 130
spec 15189 15192 324
+ 248 61
+ 15186 15196
= 15197 232
+ 288 17
= 1 15199
refl 13018
law 15201
subst 15200 13018 124 324 15202
subst 9749 124 13018 15203 9757
* 15199 5
+ 248 15205
+ 15186 15206
* 15199 1
= 15207 15208
= 15207 1
+ 229 12094
+ 12240 15211
+ 61 15212
* 13018 110
* 15199 315
= 1 15215
= 15215 1
* 13723 12487
+ 17 288
* 15219 3898
= 15220 1
+ 12240 12094
+ 12493 15222
+ 233 248
+ 5780 12189
+ 15224 15225
= 15226 1
+ 229 15222
+ 61 15228
+ 248 15225
+ 233 15230
= 15231 12457
+ 5780 1
+ 248 15233
+ 5780 12460
= 15234 15235
spec 13333 12240 13334
spec 15236 12094 15237
refl 15229
law 15239
subst 15232 15228 15212 15238 15240
+ 15224 1
= 15242 13328
spec 12479 229 12480
spec 15243 15222 15244
subst 15227 15229 15213 15241 15245
* 291 12487
+ 12504 15247
* 288 3898
+ 12507 15249
= 15250 1
+ 12493 15247
+ 15224 15249
= 15253 15242
= 15249 1
+ 3658 15180
+ 378 15186
= 15257 1
+ 12240 15180
+ 5780 15186
= 15260 15233
spec 5750 109 5751
refl 15259
law 15263
subst 15261 15180 12094 15262 15264
+ 1 15186
= 15257 15266
spec 5750 1 5751
refl 15256
law 15269
subst 15267 3658 12240 15268 15270
subst 15258 15259 15222 15265 15271
* 288 8
+ 378 5685
= 15273 15274
* 295 8
* 295 5
+ 15277 5656
= 15276 15278
all 15279
spec 71 291 324
spec 15280 1 15281
spec 15275 109 15282
subst 15255 15256 15222 15272 15283
refl 15252
law 15285
subst 15254 15247 15222 15284 15286
+ 1 15249
= 15250 15288
refl 15248
law 15290
subst 15289 12504 12493 12531 15291
subst 15251 15252 15223 15287 15292
* 15219 1
+ 67 5685
= 15294 15295
spec 3907 291 3908
spec 15296 12487 15297
subst 15221 15248 15223 15293 15298
subst 15221 15223 15213 15246 15299
* 13723 110
* 15219 315
= 15302 15294
refl 15301
law 15304
subst 15303 110 12487 12559 15305
* 1 315
= 15215 15307
spec 14157 5 14158
refl 15214
law 15310
subst 15308 13018 13723 15309 15311
subst 15217 15301 15218 15306 15312
subst 15217 15218 15213 15300 15313
subst 15216 15214 15213 15314 15311
+ 12240 229
+ 61 15316
+ 12094 15317
+ 5780 248
+ 233 15319
+ 12189 15320
= 15321 1
+ 12094 15316
+ 61 15323
+ 12189 15319
+ 233 15325
= 15326 12457
= 15325 1
+ 12094 229
+ 12240 15329
+ 12189 248
+ 5780 15331
= 15332 15233
spec 14082 229 14083
refl 15330
law 15335
subst 15333 15329 15211 15334 15336
+ 12189 15233
+ 5780 13803
= 15338 15339
spec 14226 12240 14227
spec 15340 229 15341
subst 15328 15330 15212 15337 15342
refl 15324
law 15344
subst 15327 15323 15212 15343 15345
+ 12189 12457
+ 233 13803
= 15347 15348
spec 14226 61 14227
spec 15349 15316 15350
subst 15322 15324 15213 15346 15351
* 13018 1
+ 229 15353
+ 12094 15354
+ 12189 15206
= 15356 13803
= 15206 1
+ 61 12240
+ 229 15359
+ 233 5780
+ 248 15361
= 15362 1
+ 229 12240
+ 61 15364
+ 248 5780
+ 233 15366
= 15367 12457
spec 13979 12240 13980
refl 15365
law 15370
subst 15368 15364 15316 15369 15371
spec 13329 12240 13335
subst 15363 15365 15317 15372 15373
= 15206 12460
= 15205 1
* 13723 1
* 15219 5
= 15378 1
+ 56 3658
+ 66 378
= 15381 1
+ 61 3658
+ 233 378
= 15384 12457
refl 15383
law 15386
subst 15385 3658 12240 15268 15387
+ 1 378
= 15381 15389
refl 15380
law 15391
subst 15390 56 61 12520 15392
subst 15382 15383 15359 15388 15393
spec 15296 1 15297
subst 15379 15380 15359 15394 15395
= 15205 61
refl 15353
law 15398
subst 15397 13018 13723 15309 15399
subst 15376 15377 15359 15396 15400
refl 15354
law 15402
subst 15375 15353 15359 15401 15403
subst 15358 15360 15317 15374 15404
refl 15355
law 15406
subst 15357 15354 15317 15405 15407
+ 1 15206
= 15207 15409
+ 15180 15354
refl 15411
law 15412
subst 15410 15180 12094 15262 15413
subst 15210 15355 15318 15408 15414
subst 15210 15318 15213 15352 15415
subst 15210 15213 15214 15315 15416
subst 15209 110 17 12962 15417
subst 15198 13018 124 15204 15418
mp 15194 15195 15419
intro 15420
mp 15191 324 15421
intro 15422
gen 15423
mp 113 324 15424
intro 15425
dne 15426
mp 15185 324 15427
intro 15428
gen 15429
mp 128 324 15430
intro 15431
dne 15432
intro 15433
intro 15434
gen 15435
gen 15436
gen 15437
gen 15438
mp 142 15179 15439
intro 15440
= 12696 17
spec 14393 8 324
+ 291 18
= 15444 1
= 15444 13
= 1 455
refl 315
law 15448
subst 15447 315 109 324 15449
subst 12320 109 315 15450 12322
+ 1 3898
+ 455 5
= 1 15453
= 15453 1
+ 3900 5
= 15456 1
+ 5 3884
spec 32 124 15123
+ 17 13018
= 15460 25
refl 12697
law 15462
subst 15461 125 3884 13766 15463
+ 3900 1
+ 17 3912
= 15465 15466
spec 12465 124 12466
spec 15467 1 15468
subst 15457 12697 15458 15464 15469
subst 15457 15458 15452 15459 15470
= 15453 13
refl 316
law 15473
subst 15472 315 3898 3916 15474
subst 15455 15153 15452 15471 15475
subst 15454 316 15452 15476 15474
+ 124 13
+ 5 17
+ 291 15479
= 15480 1
+ 1 315
+ 5 455
= 15483 8
refl 15482
law 15485
subst 15484 315 3898 3916 15486
spec 13229 1 13230
spec 12568 5 15488
subst 15481 15482 15452 15487 15489
= 15444 3912
refl 12696
law 15492
subst 15491 8 13 14948 15493
subst 15445 15478 15452 15490 15494
subst 15445 15452 316 15477 15495
subst 15446 315 109 15451 15496
subst 15445 110 17 12962 15497
mp 15442 15443 15498
intro 15499
mp 14395 324 15500
intro 15501
gen 15502
mp 113 324 15503
intro 15504
dne 15505
mp 12292 324 15506
intro 15507
gen 15508
mp 113 324 15509
intro 15510
dne 15511
intro 15512
intro 15513
gen 15514
gen 15515
gen 15516
mp 123 15441 15517
intro 15518
= 12584 1
spec 103 0 324
= 13240 1
subst 15522 5 1 324 13244
mp 15520 15521 15523
intro 15524
intro 15525
gen 15526
gen 15527
mp 108 15519 15528
intro 15529
= 12576 178
spec 97 51 324
subst 13928 178 12542 12598 13931
subst 12581 12542 178 15533 12578
mp 15531 15532 15534
intro 15535
gen 15536
mp 100 15530 15537
intro 15538
spec 92 1 324
spec 3 1 324
mp 3 15540 15541
intro 15542
gen 15543
mp 95 15539 15544
intro 15545
= 12582 1
spec 87 0 324
mp 15547 15548 12588
intro 15549
gen 15550
mp 90 15546 15551
intro 15552
* 66 178
* 17 206
= 15554 15555
imp 81 15556
all 15557
* 56 0
* 5 3468
= 15559 15560
ind 81
* 66 0
= 15563 1
= 0 1
* 5 0
* 17 0
= 15567 67
= 1 15566
mul0 1
law 15570
refl 3468
law 15572
subst 15569 3468 0 15571 15573
refl 15566
law 15575
subst 15568 0 3468 15574 15576
= 1 15567
mul0 5
law 15579
subst 15578 15566 0 15580 15576
subst 15565 15566 15560 15577 15581
mul0 56
law 15583
subst 15564 0 15560 15582 15584
mp 15561 15562 15585
* 109 17
* 15587 6
= 15588 1
+ 79 66
* 15587 5
+ 15591 15587
= 15592 1
+ 80 66
* 109 66
+ 15595 15587
= 15596 1
+ 56 5
* 17 15598
+ 66 17
* 109 15600
= 15601 3735
= 1 218
mulS 5 1
law 15604
subst 15603 206 15598 15605 12657
refl 15599
law 15607
subst 15602 15598 206 15606 15608
= 1 15601
+ 66 1
* 109 15611
+ 15595 3735
= 15612 15613
spec 12768 56 12769
spec 15614 5 15615
subst 15610 15599 15594 15616 15608
subst 15597 15599 15555 15609 15617
+ 1 15587
= 15592 15619
refl 15590
law 15621
subst 15620 79 80 324 15622
subst 15593 15594 15555 15618 15623
mulS 66 1
law 15625
subst 15589 15590 15555 15624 15626
intro 15627
gen 15628
mp 15558 15586 15629
gen 15630
gen 15631
mp 84 15553 15632
intro 15633
* 317 5
= 15635 1
* 1 18
* 5 317
= 15638 1
+ 230 61
+ 229 233
= 15641 1
+ 67 61
+ 132 233
+ 132 1
= 15644 15645
spec 63 1 324
spec 62 5 15647
refl 15643
law 15649
subst 15646 61 56 15648 15650
= 15641 13486
spec 62 17 15647
refl 15640
law 15654
subst 15652 230 67 15653 15655
subst 15642 15643 74 15651 15656
* 5 110
+ 229 56
= 15658 15659
spec 70 17 13183
spec 15660 5 15661
subst 15639 15640 74 15657 15662
* 317 1
* 1 317
= 15664 15665
spec 63 18 324
spec 15666 1 15667
subst 15636 15637 74 15663 15668
gen 15669
gen 15670
gen 15671
mp 78 15634 15672
intro 15673
* 17 14673
+ 66 205
= 15675 15676
imp 69 15677
all 15678
* 5 12582
+ 56 15566
= 15680 15681
ind 69
* 17 12584
= 15684 1
= 66 1
+ 56 0
+ 66 0
= 15688 15611
refl 15687
law 15690
subst 15689 0 15566 15581 15691
= 1 15688
add0 56
law 15694
subst 15693 15687 56 15695 15691
subst 15686 15687 15681 15692 15696
= 15684 67
refl 15680
law 15699
subst 15698 12582 1 12588 15700
subst 15685 56 15681 15697 15701
mp 15682 15683 15702
* 109 14692
= 15704 1
* 17 9
* 109 14690
= 15707 1
+ 65 17
* 109 18
+ 15710 109
= 15711 1
+ 68 17
+ 15587 132
+ 15714 109
= 15715 1
+ 67 17
+ 66 15717
+ 132 109
+ 15587 15719
+ 15587 1
= 15720 15721
mulS 17 1
law 15723
subst 14449 205 15717 15724 12851
refl 15718
law 15726
subst 15722 15717 205 15725 15727
+ 15714 1
+ 15587 15645
= 15729 15730
* 124 109
+ 15732 5
+ 15733 1
+ 15732 8
= 15734 15735
all 15736
spec 23 66 324
spec 15737 67 15738
spec 15731 17 15739
subst 15716 15718 15676 15728 15740
= 15711 12487
refl 15709
law 15743
subst 15742 65 68 324 15744
subst 15712 15713 15676 15741 15745
mulS 17 8
law 15747
subst 15708 15709 15676 15746 15748
= 15704 3735
refl 15675
law 15751
subst 15750 14673 9 14695 15752
subst 15705 15706 15676 15749 15753
intro 15754
gen 15755
mp 15679 15703 15756
gen 15757
gen 15758
mp 72 15674 15759
intro 15760
* 178 5
= 206 15762
imp 62 15763
all 15764
= 3468 48
ind 62
= 15566 1
* 0 5
= 1 15769
spec 49 1 324
refl 48
law 15772
subst 15770 48 0 15771 15773
subst 15768 0 48 15774 15571
mp 15766 15767 15775
= 15600 1
* 6 17
= 1 15778
spec 59 1 324
spec 58 5 15780
refl 15762
law 15782
subst 15779 15762 12610 15781 15783
= 15600 42
refl 15598
law 15786
subst 15785 56 61 324 15787
subst 15777 12610 15762 15784 15788
subst 12629 15598 15762 15789 15605
intro 15790
gen 15791
mp 15765 15776 15792
gen 15793
mp 64 15761 15794
intro 15795
* 6 178
+ 206 178
= 15797 15798
imp 58 15799
all 15800
* 178 0
+ 3468 0
= 15802 15803
ind 58
* 6 0
= 15806 1
+ 15566 0
= 1 15808
add0 3468
law 15810
refl 15803
law 15812
subst 15809 15803 3468 15811 15813
subst 15565 3468 15803 15814 15574
mul0 178
law 15816
subst 15807 0 15803 15815 15817
mp 15804 15805 15818
* 153 6
= 15820 1
+ 55 6
* 153 5
+ 15823 153
= 15824 1
+ 57 6
+ 66 5
+ 15827 153
= 15828 1
+ 57 5
s 15830
+ 15827 17
s 15832
= 15833 1
+ 15598 1
s 15835
+ 15600 5
s 15837
= 15838 1
+ 15598 178
+ 15600 6
= 15841 14922
refl 15840
law 15843
subst 15842 15598 206 15606 15844
= 1 15841
addS 15598 1
law 15847
subst 15846 15840 15836 15848 15844
subst 15839 15840 15798 15845 15849
= 15833 178
+ 15827 1
+ 15611 5
= 15852 15853
+ 15587 5
+ 15855 1
+ 15721 5
= 15856 15857
all 15858
spec 29 56 324
spec 15859 1 15860
spec 15854 5 15861
refl 15831
law 15863
subst 15851 15830 15835 15862 15864
subst 15834 15836 15798 15850 15865
addS 57 5
law 15867
subst 15829 15831 15798 15866 15868
= 15824 14926
refl 15822
law 15871
subst 15870 55 57 324 15872
subst 15825 15826 15798 15869 15873
mulS 6 1
law 15875
subst 15821 15822 15798 15874 15876
intro 15877
gen 15878
mp 15801 15819 15879
gen 15880
mp 60 15796 15881
intro 15882
= 4210 1
+ 3468 1
+ 15566 5
= 15886 1
= 15886 13
refl 15885
law 15889
subst 15888 3468 0 15571 15890
subst 15887 2 1 15541 15891
mulS 1 0
law 15893
subst 15884 15885 1 15892 15894
gen 15895
mp 54 15883 15896
intro 15897
* 0 178
= 15899 0
imp 49 15900
all 15901
* 0 0
= 15903 0
ind 49
mul0 0
law 15906
mp 15904 15905 15907
* 0 6
= 15909 1
+ 48 0
+ 15769 0
= 15912 1
add0 48
law 15914
subst 15913 48 0 324 15915
mulS 0 1
law 15917
subst 15910 15911 0 15916 15918
intro 15919
gen 15920
mp 15902 15908 15921
mp 50 15898 15922
intro 15923
= 110 25
imp 15925 227
= 125 8
imp 15927 14019
all 15928
spec 40 17 324
spec 15929 5 15930
spec 15926 1 15931
= 143 1
= 15008 1
spec 14 5 12577
subst 15934 13 8 15935 324
subst 15933 42 8 15936 15048
mp 36 15932 15937
intro 15938
gen 15939
gen 15940
gen 15941
mp 47 15924 15942
intro 15943
+ 17 178
= 15945 14673
imp 15946 37
imp 38 15947
all 15948
= 12584 12582
imp 15950 101
ind 38
subst 15522 12582 1 12588 324
subst 12083 12584 1 15953 14940
intro 15954
mp 15951 15952 15955
= 15003 9
inj 25 8
law 15958
+ 109 6
= 15960 1
subst 15961 14673 9 14695 324
= 1 15960
addS 17 1
law 15964
refl 15945
law 15966
subst 15963 15945 15003 15965 15967
subst 15006 15945 9 15962 15968
mp 15957 15959 15969
mp 36 324 15970
intro 15971
intro 15972
gen 15973
mp 15949 15956 15974
gen 15975
gen 15976
mp 41 15944 15977
intro 15978
+ 109 18
= 15980 1
+ 317 5
= 15982 1
+ 15479 1
+ 3870 1
+ 17 110
= 15985 15986
spec 12465 17 12466
spec 15987 1 15988
= 15982 13
spec 12829 5 12830
refl 19
law 15992
subst 15990 18 15479 15991 15993
subst 15983 15984 31 15989 15994
= 1 15982
+ 317 1
+ 109 25
= 15997 15998
spec 12713 5 12714
spec 15999 1 16000
subst 15996 19 20 16001 15993
subst 15981 19 31 15995 16002
gen 16003
gen 16004
gen 16005
mp 35 15979 16006
intro 16007
+ 17 13
+ 143 17
= 1 16010
spec 12713 1 12714
spec 12464 5 16012
refl 26
law 16014
subst 16011 26 16009 16013 16015
= 15980 110
refl 20
law 16018
subst 16017 8 13 14948 16019
subst 15981 16009 26 16016 16020
subst 15983 20 26 16021 16001
gen 16022
gen 16023
gen 16024
mp 30 16008 16025
intro 16026
+ 18 178
+ 17 14673
= 16028 16029
imp 21 16030
all 16031
+ 8 0
+ 5 12582
= 16033 16034
ind 21
+ 18 0
= 16037 1
= 18 25
= 1 12584
refl 12582
law 16041
subst 16040 12582 1 12588 16042
refl 8
law 16044
subst 16039 1 12582 16043 16045
add0 8
law 16047
subst 16038 8 16034 16046 16048
mp 16035 16036 16049
+ 317 6
= 16051 1
s 19
s 15982
= 16054 1
s 20
s 15980
= 16057 1
+ 17 9
+ 109 14690
= 16060 110
refl 16059
law 16062
subst 16061 9 14673 14698 16063
= 1 16060
addS 17 8
law 16066
subst 16065 16059 16056 16067 16063
subst 16058 16059 16029 16064 16068
= 16054 178
refl 16053
law 16071
subst 16070 19 20 324 16072
subst 16055 16056 16029 16069 16073
addS 18 1
law 16075
subst 16052 16053 16029 16074 16076
intro 16077
gen 16078
mp 16032 16050 16079
gen 16080
gen 16081
mp 24 16027 16082
intro 16083
+ 178 5
= 14673 16085
imp 14 16086
all 16087
= 12582 2
ind 14
+ 0 5
= 1 16091
refl 2
law 16093
subst 16092 2 1 15541 16094
subst 15520 1 2 16095 12588
mp 16089 16090 16096
s 13
+ 6 17
= 1 16099
spec 11 1 324
spec 10 5 16101
refl 16085
law 16103
subst 16100 16085 16098 16102 16104
= 14690 178
refl 9
law 16107
subst 16106 8 13 324 16108
subst 14691 16098 16085 16105 16109
subst 14934 9 16085 16110 14695
intro 16111
gen 16112
mp 16088 16097 16113
gen 16114
mp 16 16084 16115
intro 16116
+ 6 178
s 14673
= 16118 16119
imp 10 16120
all 16121
+ 178 0
= 16123 12583
ind 10
+ 6 0
= 16126 1
subst 14878 1 12582 16043 13931
add0 178
law 16129
subst 16127 178 12583 16128 16130
mp 16124 16125 16131
+ 153 6
= 16133 1
s 7
s 14935
= 16136 1
s 9
s 14690
= 16139 178
refl 16138
law 16141
subst 16140 9 14673 14698 16142
= 16136 178
refl 16135
law 16145
subst 16144 7 9 324 16146
subst 16137 16138 16119 16143 16147
addS 6 1
law 16149
subst 16134 16135 16119 16148 16150
intro 16151
gen 16152
mp 16122 16132 16153
gen 16154
mp 12 16117 16155
intro 16156
+ 0 178
= 16158 178
imp 3 16159
all 16160
+ 0 0
= 16162 0
ind 3
add0 0
law 16165
mp 16163 16164 16166
+ 0 6
= 16168 1
s 2
s 16091
= 16171 178
refl 16170
law 16173
subst 16172 2 1 324 16174
addS 0 1
law 16176
subst 16169 16170 178 16175 16177
intro 16178
gen 16179
mp 16161 16167 16180
mp 4 16157 16181"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (n2 + 0)) + n12) = (n3 + 0)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ (n6 + 0)) + n12) = (n7 + 0)) → False)) → False) → (((n0 + ((n3 * n8) + (n2 * n9))) = (n1 + ((n2 * n8) + (n3 * n9)))) → (((n4 + ((n7 * n10) + (n6 * n11))) = (n5 + ((n6 * n10) + (n7 * n11)))) → (((((∀ n12 : Nat, ((((n8 + n11) + n12) = (n9 + n10)) → False)) → False) → ((∀ n12 : Nat, ((((((n6 * n0) + (n7 * n1)) + ((n5 * n2) + (n4 * n3))) + n12) = (((n7 * n0) + (n6 * n1)) + ((n4 * n2) + (n5 * n3)))) → False)) → False)) → ((((∀ n12 : Nat, ((((((n6 * n0) + (n7 * n1)) + ((n5 * n2) + (n4 * n3))) + n12) = (((n7 * n0) + (n6 * n1)) + ((n4 * n2) + (n5 * n3)))) → False)) → False) → ((∀ n12 : Nat, ((((n8 + n11) + n12) = (n9 + n10)) → False)) → False)) → False)) → False))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (n2 + 0)) + n12) = (n3 + 0))) → ((∃ n12 : Nat, (((Nat.succ (n6 + 0)) + n12) = (n7 + 0))) → (((n0 + ((n3 * n8) + (n2 * n9))) = (n1 + ((n2 * n8) + (n3 * n9)))) → (((n4 + ((n7 * n10) + (n6 * n11))) = (n5 + ((n6 * n10) + (n7 * n11)))) → (((∃ n12 : Nat, (((n8 + n11) + n12) = (n9 + n10))) → (∃ n12 : Nat, (((((n6 * n0) + (n7 * n1)) + ((n5 * n2) + (n4 * n3))) + n12) = (((n7 * n0) + (n6 * n1)) + ((n4 * n2) + (n5 * n3)))))) ∧ ((∃ n12 : Nat, (((((n6 * n0) + (n7 * n1)) + ((n5 * n2) + (n4 * n3))) + n12) = (((n7 * n0) + (n6 * n1)) + ((n4 * n2) + (n5 * n3))))) → (∃ n12 : Nat, (((n8 + n11) + n12) = (n9 + n10))))))))))))))))))))) :=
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
