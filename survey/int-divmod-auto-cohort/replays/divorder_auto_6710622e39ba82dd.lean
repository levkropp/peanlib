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
  peanis_table% "v n6
z
+ 0 1
s 2
v n0
+ 3 4
v n5
+ 6 1
= 5 7
bot
imp 8 9
all 10
imp 11 9
v n7
v n4
v n1
* 14 15
* 6 4
+ 16 17
+ 13 18
* 6 15
* 14 4
+ 20 21
+ 0 22
= 19 23
v n2
v n3
+ 25 26
+ 27 4
+ 15 14
= 28 29
imp 30 9
all 31
imp 32 9
* 0 14
* 6 26
+ 34 35
+ 36 13
+ 37 4
* 6 14
* 0 26
+ 39 40
v n8
+ 41 42
= 38 43
imp 44 9
all 45
imp 46 9
imp 33 47
imp 47 33
imp 49 9
imp 48 50
imp 51 9
imp 24 52
imp 12 53
all 54
all 55
all 56
all 57
all 58
all 59
all 60
all 61"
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
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
* 118 17
+ 124 1
* 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
+ 103 5
+ 137 1
= 138 18
imp 139 80
all 140
imp 141 80
imp 142 108
all 143
all 144
all 145
s 17
+ 147 1
= 148 6
imp 149 80
all 150
imp 151 80
imp 99 152
all 153
all 154
= 7 5
imp 156 80
all 157
imp 158 80
imp 159 80
all 160
= 148 5
imp 162 80
all 163
imp 164 80
imp 95 80
imp 165 166
all 167
all 168
= 1 0
imp 170 80
s 1
= 5 172
imp 173 80
all 174
imp 175 80
imp 171 176
all 177
imp 99 80
= 8 17
imp 180 80
all 181
imp 182 80
imp 179 183
all 184
all 185
imp 166 165
imp 99 187
all 188
all 189
imp 183 95
imp 99 191
all 192
all 193
= 8 0
imp 195 170
all 196
all 197
* 17 172
* 5 172
= 199 200
imp 201 37
imp 108 202
all 203
all 204
all 205
all 202
all 207
all 208
* 103 6
+ 210 1
* 17 6
= 211 212
imp 213 80
all 214
imp 215 80
imp 216 108
all 217
all 218
all 219
= 103 17
imp 221 80
* 5 103
* 1 17
+ 223 224
* 1 103
* 5 17
+ 226 227
= 225 228
imp 229 95
imp 222 230
all 231
all 232
all 233
all 234
s 103
+ 236 1
= 237 118
imp 238 80
all 239
imp 240 80
* 17 118
+ 242 223
+ 243 1
* 5 118
* 17 103
+ 245 246
= 244 247
imp 248 80
all 249
imp 250 80
imp 99 251
imp 241 252
all 253
all 254
all 255
all 256
imp 251 99
imp 241 258
all 259
all 260
all 261
all 262
s 243
+ 264 1
= 265 247
imp 266 80
all 267
imp 268 80
imp 165 269
imp 241 270
all 271
all 272
all 273
all 274
imp 269 165
imp 241 276
all 277
all 278
all 279
all 280
v n6
* 282 118
v n5
* 284 103
+ 283 285
v n7
+ 286 287
+ 288 1
* 284 118
* 282 103
+ 290 291
v n8
+ 292 293
= 289 294
imp 295 80
all 296
imp 297 80
+ 17 103
+ 299 1
+ 5 118
= 300 301
imp 302 80
all 303
imp 304 80
imp 298 305
imp 305 298
hyp
* 299 284
* 301 282
+ 309 310
+ 311 1
* 301 284
* 299 282
+ 313 314
= 312 315
imp 316 80
all 317
imp 318 80
* 287 284
+ 320 283
+ 321 293
+ 322 1
* 282 284
* 287 118
+ 324 325
v n9
+ 326 327
= 323 328
imp 329 80
all 330
imp 331 80
spec 330 1 308
* 284 17
* 282 5
+ 334 335
+ 293 336
* 337 0
* 282 17
* 284 5
+ 339 340
+ 287 341
* 342 51
+ 338 343
* 312 51
* 315 0
+ 345 346
+ 344 347
* 342 0
* 337 51
+ 349 350
* 315 51
* 312 0
+ 352 353
+ 351 354
= 348 355
+ 289 355
+ 294 355
= 357 358
+ 322 5
+ 360 1
+ 328 1
= 361 362
= 360 328
imp 363 364
* 293 282
+ 366 320
+ 367 327
+ 368 17
+ 369 1
= 370 8
= 369 5
imp 371 372
all 373
spec 40 289 308
spec 374 294 375
spec 365 355 376
mp 359 377 308
intro 378
* 287 103
+ 380 339
+ 293 381
* 382 0
* 287 17
+ 291 384
+ 327 385
* 386 51
+ 383 387
+ 17 284
* 389 282
+ 103 118
* 391 287
+ 390 392
* 393 51
* 391 282
* 389 287
+ 395 396
+ 397 5
* 398 0
+ 394 399
+ 388 400
+ 360 401
= 402 1
+ 294 348
+ 328 401
= 362 405
* 386 0
* 382 51
+ 407 408
* 398 51
* 393 0
+ 410 411
+ 409 412
= 1 413
refl 348
law 415
subst 414 348 355 308 416
refl 358
law 418
subst 406 355 348 417 419
* 5 284
* 5 282
* 17 284
* 17 282
* 103 284
* 103 282
* 118 284
* 118 282
+ 287 293
+ 428 429
+ 427 430
+ 426 431
+ 425 432
+ 424 433
+ 423 434
+ 422 435
+ 421 436
+ 1 437
+ 328 413
= 1 439
= 439 1
+ 427 293
+ 426 442
+ 428 287
+ 425 444
+ 424 445
+ 423 446
+ 422 447
+ 421 448
+ 1 449
+ 443 450
* 118 287
* 284 282
+ 453 327
+ 452 454
* 17 287
* 103 287
* 284 287
+ 458 293
+ 428 459
+ 457 460
+ 426 461
+ 456 462
+ 424 463
+ 5 464
+ 455 465
= 466 1
+ 425 431
+ 424 468
+ 423 469
+ 422 470
+ 421 471
+ 1 472
+ 426 473
+ 293 327
+ 458 475
+ 453 476
+ 428 477
+ 457 478
+ 426 479
+ 456 480
+ 424 481
+ 5 482
+ 452 483
= 484 1
+ 426 472
+ 1 486
+ 452 482
+ 5 488
= 489 8
= 488 1
+ 426 471
+ 421 492
+ 452 481
+ 424 494
+ 424 1
= 495 496
= 494 1
+ 426 470
+ 422 499
+ 452 480
+ 456 501
+ 456 1
= 502 503
= 501 1
+ 426 469
+ 423 506
+ 452 479
+ 426 508
+ 426 1
= 509 510
= 508 1
+ 426 468
+ 424 513
+ 452 478
+ 457 515
+ 457 1
= 516 517
+ 428 1
+ 452 519
+ 452 1
+ 428 521
= 520 522
* 284 293
+ 524 8
+ 524 1
+ 5 526
= 525 527
all 528
spec 34 426 308
spec 529 425 530
spec 523 431 531
refl 514
law 533
subst 518 513 433 532 534
+ 452 517
+ 457 521
= 536 537
spec 529 424 530
spec 538 468 539
subst 512 514 434 535 540
refl 507
law 542
subst 511 506 434 541 543
+ 452 510
+ 426 521
= 545 546
spec 529 423 530
spec 547 469 548
subst 505 507 435 544 549
refl 500
law 551
subst 504 499 435 550 552
+ 452 503
+ 456 521
= 554 555
spec 529 422 530
spec 556 470 557
subst 498 500 436 553 558
refl 493
law 560
subst 497 492 436 559 561
+ 452 496
+ 424 521
= 563 564
spec 529 421 530
spec 565 471 566
subst 491 493 437 562 567
refl 487
law 569
subst 490 486 437 568 570
+ 452 8
+ 5 521
= 572 573
spec 529 1 530
spec 574 472 575
subst 485 487 438 571 576
+ 442 450
+ 426 578
+ 454 465
+ 452 580
= 581 521
= 580 1
+ 425 430
+ 424 584
+ 423 585
+ 422 586
+ 421 587
+ 1 588
+ 427 589
+ 428 476
+ 457 591
+ 426 592
+ 456 593
+ 424 594
+ 5 595
+ 453 596
= 597 1
+ 427 588
+ 1 599
+ 453 595
+ 5 601
= 602 8
= 601 1
+ 427 587
+ 421 605
+ 453 594
+ 424 607
= 608 496
= 607 1
+ 427 586
+ 422 611
+ 453 593
+ 456 613
= 614 503
= 613 1
+ 427 585
+ 423 617
+ 453 592
+ 426 619
= 620 510
= 619 1
+ 427 584
+ 424 623
+ 453 591
+ 457 625
= 626 517
+ 453 519
+ 453 1
+ 428 629
= 628 630
* 282 287
+ 632 8
+ 632 1
+ 5 634
= 633 635
all 636
spec 34 427 308
spec 637 425 638
spec 631 430 639
refl 624
law 641
subst 627 623 468 640 642
+ 453 517
+ 457 629
= 644 645
spec 637 424 638
spec 646 584 647
subst 622 624 469 643 648
refl 618
law 650
subst 621 617 469 649 651
+ 453 510
+ 426 629
= 653 654
spec 637 423 638
spec 655 585 656
subst 616 618 470 652 657
refl 612
law 659
subst 615 611 470 658 660
+ 453 503
+ 456 629
= 662 663
spec 637 422 638
spec 664 586 665
subst 610 612 471 661 666
refl 606
law 668
subst 609 605 471 667 669
+ 453 496
+ 424 629
= 671 672
spec 637 421 638
spec 673 587 674
subst 604 606 472 670 675
refl 600
law 677
subst 603 599 472 676 678
+ 453 8
+ 5 629
= 680 681
spec 637 1 638
spec 682 588 683
subst 598 600 473 679 684
+ 293 450
+ 427 686
+ 327 465
+ 453 688
= 689 629
= 688 1
+ 293 449
+ 1 692
+ 327 464
+ 5 694
= 695 8
= 694 1
+ 293 448
+ 421 698
+ 327 463
+ 424 700
= 701 496
= 700 1
+ 293 447
+ 422 704
+ 327 462
+ 456 706
= 707 503
= 706 1
+ 293 446
+ 423 710
+ 327 461
+ 426 712
= 713 510
= 712 1
+ 293 445
+ 424 716
+ 327 460
+ 457 718
= 719 517
= 718 1
+ 293 444
+ 425 722
+ 327 459
+ 428 724
= 725 519
= 724 1
+ 293 287
+ 428 728
+ 327 293
+ 458 730
+ 458 1
= 731 732
+ 327 1
+ 1 327
= 734 735
spec 15 293 308
spec 736 287 737
refl 729
law 739
subst 733 728 429 738 740
+ 327 732
+ 458 734
= 742 743
v n10
+ 745 8
+ 745 1
+ 5 747
= 746 748
all 749
spec 34 293 308
spec 750 428 751
spec 744 287 752
subst 727 729 430 741 753
refl 723
law 755
subst 726 722 430 754 756
+ 327 519
+ 428 734
= 758 759
spec 750 425 751
spec 760 444 761
subst 721 723 584 757 762
refl 717
law 764
subst 720 716 584 763 765
+ 327 517
+ 457 734
= 767 768
spec 750 424 751
spec 769 445 770
subst 715 717 585 766 771
refl 711
law 773
subst 714 710 585 772 774
+ 327 510
+ 426 734
= 776 777
spec 750 423 751
spec 778 446 779
subst 709 711 586 775 780
refl 705
law 782
subst 708 704 586 781 783
+ 327 503
+ 456 734
= 785 786
spec 750 422 751
spec 787 447 788
subst 703 705 587 784 789
refl 699
law 791
subst 702 698 587 790 792
+ 327 496
+ 424 734
= 794 795
spec 750 421 751
spec 796 448 797
subst 697 699 588 793 798
refl 693
law 800
subst 696 692 588 799 801
+ 327 8
+ 5 734
= 803 804
spec 750 1 751
spec 805 449 806
subst 691 693 589 802 807
refl 687
law 809
subst 690 686 589 808 810
+ 454 1
+ 453 734
= 812 813
+ 632 5
+ 815 1
= 816 633
all 817
spec 23 427 308
spec 818 293 819
spec 814 450 820
subst 583 687 590 811 821
subst 583 590 473 685 822
refl 579
law 824
subst 582 578 473 823 825
+ 455 1
+ 452 812
= 827 828
+ 524 5
+ 830 1
= 831 525
all 832
spec 23 426 308
spec 833 442 834
spec 829 450 835
subst 467 579 474 826 836
subst 467 474 438 577 837
+ 443 348
+ 455 413
= 840 827
= 413 1
+ 424 287
+ 421 843
+ 425 428
+ 423 845
+ 422 846
+ 1 847
+ 844 848
+ 457 293
+ 424 850
+ 428 458
+ 426 852
+ 456 853
+ 5 854
+ 851 855
= 856 1
+ 1 448
+ 421 858
+ 424 8
+ 5 496
= 860 861
+ 457 8
+ 5 517
= 863 864
all 865
spec 34 421 308
spec 866 1 867
spec 862 448 868
+ 843 848
+ 421 870
+ 850 855
+ 424 872
= 873 496
= 872 1
+ 423 445
+ 422 876
+ 1 877
+ 424 878
+ 426 460
+ 456 880
+ 5 881
+ 457 882
= 883 1
+ 424 877
+ 1 885
+ 457 881
+ 5 887
= 888 8
= 887 1
+ 424 876
+ 422 891
+ 457 880
+ 456 893
= 894 503
+ 457 510
+ 426 517
= 896 897
* 118 293
+ 899 8
+ 899 1
+ 5 901
= 900 902
all 903
spec 34 424 308
spec 904 423 905
spec 898 445 906
refl 892
law 908
subst 895 891 447 907 909
+ 457 503
+ 456 517
= 911 912
spec 904 422 905
spec 913 876 914
subst 890 892 448 910 915
refl 886
law 917
subst 889 885 448 916 918
spec 904 1 905
spec 865 877 920
subst 884 886 858 919 921
+ 287 848
+ 424 923
+ 293 855
+ 457 925
= 926 517
= 925 1
+ 287 847
+ 1 929
+ 293 854
+ 5 931
= 932 8
= 931 1
+ 287 846
+ 422 935
+ 293 853
+ 456 937
= 938 503
= 937 1
+ 287 845
+ 423 941
+ 293 852
+ 426 943
= 944 510
= 943 1
+ 287 428
+ 425 947
+ 293 458
+ 428 949
= 950 519
+ 293 1
+ 1 293
= 952 953
spec 15 287 308
spec 954 428 955
refl 948
law 957
subst 951 947 444 956 958
+ 293 519
+ 428 952
= 960 961
all 805
spec 34 287 308
spec 963 425 964
spec 962 428 965
subst 946 948 445 959 966
refl 942
law 968
subst 945 941 445 967 969
+ 293 510
+ 426 952
= 971 972
spec 963 423 964
spec 973 845 974
subst 940 942 876 970 975
refl 936
law 977
subst 939 935 876 976 978
+ 293 503
+ 456 952
= 980 981
spec 963 422 964
spec 982 846 983
subst 934 936 877 979 984
refl 930
law 986
subst 933 929 877 985 987
+ 293 8
+ 5 952
= 989 990
spec 963 1 964
spec 991 847 992
subst 928 930 878 988 993
refl 924
law 995
subst 927 923 878 994 996
+ 850 1
+ 457 952
= 998 999
+ 899 5
+ 1001 1
= 1002 900
all 1003
spec 23 424 308
spec 1004 287 1005
spec 1000 848 1006
subst 875 924 879 997 1007
subst 875 879 858 922 1008
refl 871
law 1010
subst 874 870 858 1009 1011
+ 851 1
+ 424 998
= 1013 1014
+ 457 5
+ 1016 1
= 1017 863
all 1018
spec 23 421 308
spec 1019 843 1020
spec 1015 848 1021
subst 857 871 859 1012 1022
subst 857 859 450 869 1023
+ 844 347
+ 851 412
= 1026 1013
= 412 1
+ 848 0
add0 848
law 1030
+ 848 346
+ 855 411
+ 855 1
= 1033 1034
= 411 1
+ 426 427
+ 424 1037
+ 421 1038
* 1039 0
mul0 1039
law 1041
* 1 0
= 411 1043
= 393 1
+ 421 427
+ 424 426
+ 1046 1047
+ 424 453
+ 457 452
+ 1049 1050
= 1051 1
+ 427 1047
+ 421 1053
+ 453 1050
+ 424 1055
= 1056 496
= 1055 1
+ 427 426
+ 424 1059
+ 453 452
+ 457 1061
= 1062 517
+ 1 453
= 629 1064
spec 15 427 308
spec 1065 426 1066
refl 1060
law 1068
subst 1063 1059 1037 1067 1069
spec 646 426 647
subst 1058 1060 1038 1070 1071
refl 1054
law 1073
subst 1057 1053 1038 1072 1074
+ 1049 1
= 1076 672
spec 1019 427 1020
spec 1077 1047 1078
subst 1052 1054 1039 1075 1079
+ 1046 314
+ 1049 392
= 1082 1076
* 391 1
* 103 1
* 118 1
+ 1085 1086
= 1084 1087
+ 118 5
* 1089 1
+ 1086 56
= 1090 1091
all 1092
spec 77 17 308
spec 1093 103 1094
spec 1088 282 1095
refl 1081
law 1097
subst 1083 314 1047 1096 1098
+ 1 392
= 393 1100
* 389 1
* 284 1
+ 67 1103
= 1102 1104
* 137 1
+ 1085 56
= 1106 1107
all 1108
spec 77 5 308
spec 1109 118 1110
spec 1105 284 1111
refl 315
law 1113
subst 1101 313 1046 1112 1114
subst 1045 1081 1048 1099 1115
subst 1045 1048 1039 1080 1116
refl 346
law 1118
subst 1044 315 1039 1117 1119
subst 1036 1040 0 1042 1120
refl 1032
law 1122
subst 1035 346 0 1121 1123
+ 1 411
= 412 1125
= 410 1
* 848 51
* 855 51
= 1129 1
* 847 51
+ 52 1131
* 5 51
* 854 51
+ 1133 1134
= 1135 1
+ 1 1131
+ 5 1134
= 1138 8
= 1134 1
* 422 51
* 846 51
+ 1141 1142
* 456 51
* 853 51
+ 1144 1145
= 1146 1
+ 422 1142
+ 456 1145
= 1149 503
= 1145 1
* 423 51
* 845 51
+ 1152 1153
* 426 51
* 852 51
+ 1155 1156
= 1157 1
+ 423 1153
+ 426 1156
= 1160 510
= 1156 1
* 425 51
* 428 51
+ 1163 1164
* 458 51
+ 1164 1166
= 1167 1
+ 425 1164
+ 428 1166
= 1170 519
spec 53 428 308
refl 1169
law 1173
subst 1171 1164 428 1172 1174
+ 1 1166
= 1167 1176
spec 53 425 308
refl 1165
law 1179
subst 1177 1163 425 1178 1180
subst 1168 1169 845 1175 1181
* 852 1
* 428 1
* 458 1
+ 1184 1185
= 1183 1186
+ 458 5
* 1188 1
+ 1185 56
= 1189 1190
all 1191
spec 77 425 308
spec 1192 428 1193
spec 1187 51 1194
subst 1162 1165 845 1182 1195
refl 1159
law 1197
subst 1161 1153 845 1196 1198
+ 1 1156
= 1157 1200
spec 53 423 308
refl 1154
law 1203
subst 1201 1152 423 1202 1204
subst 1158 1159 846 1199 1205
* 853 1
* 426 1
+ 1208 1183
= 1207 1209
+ 452 5
* 1211 1
* 452 1
+ 1213 56
= 1212 1214
all 1215
spec 77 423 308
spec 1216 845 1217
spec 1210 51 1218
subst 1151 1154 846 1206 1219
refl 1148
law 1221
subst 1150 1142 846 1220 1222
+ 1 1145
= 1146 1224
spec 53 422 308
refl 1143
law 1227
subst 1225 1141 422 1226 1228
subst 1147 1148 847 1223 1229
* 854 1
* 456 1
+ 1232 1207
= 1231 1233
* 103 293
+ 1235 5
* 1236 1
* 1235 1
+ 1238 56
= 1237 1239
all 1240
spec 77 422 308
spec 1241 846 1242
spec 1234 51 1243
subst 1140 1143 847 1230 1244
refl 1137
law 1246
subst 1139 1131 847 1245 1247
+ 1 1134
= 1135 1249
spec 53 1 308
refl 1132
law 1252
subst 1250 52 1 1251 1253
subst 1136 1137 848 1248 1254
* 855 1
+ 56 1231
= 1256 1257
spec 77 1 308
spec 76 847 1259
spec 1258 51 1260
subst 1130 1132 848 1255 1261
= 410 52
= 398 1
+ 847 1
+ 854 5
= 1266 1
+ 1 846
+ 422 1268
+ 456 8
+ 5 503
= 1270 1271
+ 1235 8
+ 1235 1
+ 5 1274
= 1273 1275
all 1276
spec 34 422 308
spec 1277 1 1278
spec 1272 846 1279
+ 846 1
+ 422 1281
+ 853 5
+ 456 1283
= 1284 503
= 1283 1
+ 1 845
+ 423 1287
+ 426 8
+ 5 510
= 1289 1290
all 574
spec 34 423 308
spec 1292 1 1293
spec 1291 845 1294
+ 845 1
+ 423 1296
+ 852 5
+ 426 1298
= 1299 510
= 1298 1
+ 1 428
+ 425 1302
+ 428 8
+ 5 519
= 1304 1305
+ 458 8
+ 5 732
= 1307 1308
all 1309
spec 34 425 308
spec 1310 1 1311
spec 1306 428 1312
+ 425 519
+ 428 1188
= 1315 519
+ 1 458
= 732 1317
spec 15 428 308
spec 1318 1 1319
refl 1314
law 1321
subst 1316 519 1302 1320 1322
+ 852 1
+ 428 732
= 1324 1325
+ 1188 1
= 1327 1307
all 1328
spec 23 425 308
spec 1329 428 1330
spec 1326 1 1331
subst 1301 1314 1303 1323 1332
subst 1301 1303 1287 1313 1333
refl 1297
law 1335
subst 1300 1296 1287 1334 1336
+ 853 1
+ 426 1324
= 1338 1339
+ 1211 1
= 1341 572
all 1342
spec 23 423 308
spec 1343 845 1344
spec 1340 1 1345
subst 1286 1297 1288 1337 1346
subst 1286 1288 1268 1295 1347
refl 1282
law 1349
subst 1285 1281 1268 1348 1350
+ 854 1
+ 456 1338
= 1352 1353
+ 1236 1
= 1355 1273
all 1356
spec 23 422 308
spec 1357 846 1358
spec 1354 1 1359
subst 1267 1282 1269 1351 1360
subst 1267 1269 848 1280 1361
= 398 13
= 397 1
+ 423 425
+ 422 428
+ 1365 1366
+ 426 428
+ 456 458
+ 1368 1369
= 1370 1
+ 422 845
+ 423 1372
+ 426 503
+ 456 510
= 1374 1375
spec 1292 422 1293
spec 1376 845 1377
+ 425 1366
+ 423 1379
+ 428 1369
+ 426 1381
= 1382 510
+ 428 503
+ 456 519
= 1384 1385
spec 1310 422 1311
spec 1386 428 1387
refl 1380
law 1389
subst 1383 1379 1372 1388 1390
+ 1368 1
+ 426 519
= 1392 1393
spec 1343 425 1344
spec 1394 1366 1395
subst 1371 1380 1373 1391 1396
subst 1371 1373 847 1378 1397
+ 1365 310
+ 1368 396
= 1400 1392
spec 1105 282 1111
refl 1399
law 1403
subst 1401 310 1366 1402 1404
+ 1 396
= 397 1406
spec 1088 284 1095
refl 311
law 1409
subst 1407 309 1365 1408 1410
subst 1364 1399 1367 1405 1411
subst 1364 1367 847 1398 1412
refl 312
law 1414
subst 1363 311 847 1413 1415
subst 1264 1265 848 1362 1416
refl 345
law 1418
subst 1263 312 848 1417 1419
subst 1127 1128 848 1262 1420
refl 347
law 1422
subst 1126 345 848 1421 1423
subst 1028 1032 1029 1124 1424
subst 1028 1029 848 1031 1425
refl 1025
law 1427
subst 1027 347 848 1426 1428
+ 1 412
= 413 1430
= 409 1
+ 0 844
spec 3 844 308
+ 0 343
+ 0 408
= 1436 2
= 408 1
* 844 51
* 851 51
= 1440 1
* 421 51
* 843 51
+ 1442 1443
* 424 51
* 850 51
+ 1445 1446
= 1447 1
+ 421 1443
+ 424 1446
= 1450 496
= 1446 1
* 287 51
+ 1445 1453
* 457 51
* 293 51
+ 1455 1456
= 1457 1
+ 424 1453
+ 457 1456
= 1460 517
spec 53 287 308
refl 1459
law 1463
subst 1461 1453 287 1462 1464
+ 1 1456
= 1457 1466
spec 53 424 308
refl 1454
law 1469
subst 1467 1445 424 1468 1470
subst 1458 1459 843 1465 1471
* 850 1
* 457 1
* 293 1
+ 1474 1475
= 1473 1476
* 1001 1
* 899 1
+ 1479 56
= 1478 1480
all 1481
spec 77 424 308
spec 1482 287 1483
spec 1477 51 1484
subst 1452 1454 843 1472 1485
refl 1449
law 1487
subst 1451 1443 843 1486 1488
+ 1 1446
= 1447 1490
spec 53 421 308
refl 1444
law 1493
subst 1491 1442 421 1492 1494
subst 1448 1449 844 1489 1495
* 851 1
* 424 1
+ 1498 1473
= 1497 1499
* 1016 1
+ 1474 56
= 1501 1502
all 1503
spec 77 421 308
spec 1504 843 1505
spec 1500 51 1506
subst 1441 1444 844 1496 1507
= 408 52
= 382 1
+ 421 424
+ 287 1511
+ 424 457
+ 293 1513
= 1514 1
+ 287 424
+ 421 1516
+ 293 457
+ 424 1518
= 1519 496
spec 954 424 955
refl 1517
law 1522
subst 1520 1516 843 1521 1523
+ 293 496
+ 424 952
= 1525 1526
spec 963 421 964
spec 1527 424 1528
subst 1515 1517 844 1524 1529
= 382 952
= 381 1
+ 424 421
+ 1 457
= 517 1534
spec 15 424 308
spec 1535 421 1536
+ 424 340
+ 457 339
= 1539 517
* 282 1
* 1 282
= 1541 1542
spec 63 284 308
spec 1543 5 1544
refl 1538
law 1546
subst 1540 340 421 1545 1547
+ 1 339
= 381 1549
* 287 1
* 1 287
= 1551 1552
spec 63 282 308
spec 1553 17 1554
refl 341
law 1556
subst 1550 339 424 1555 1557
subst 1532 1538 1533 1548 1558
subst 1532 1533 1511 1537 1559
refl 342
law 1561
subst 1531 341 1511 1560 1562
subst 1510 1512 844 1530 1563
refl 343
law 1565
subst 1509 342 844 1564 1566
subst 1438 1439 844 1508 1567
refl 1435
law 1569
subst 1437 343 844 1568 1570
+ 1 408
= 409 1572
= 407 1
+ 423 293
+ 422 1575
* 1576 0
mul0 1576
law 1578
= 407 1043
= 386 1
+ 422 423
+ 293 1582
+ 456 426
+ 327 1584
= 1585 1
+ 293 423
+ 422 1587
+ 327 426
+ 456 1589
= 1590 503
spec 736 423 737
refl 1588
law 1593
subst 1591 1587 1575 1592 1594
spec 787 423 788
subst 1586 1588 1576 1595 1596
= 386 734
= 385 1
+ 423 422
+ 1 426
= 510 1601
spec 15 423 308
spec 1602 422 1603
+ 423 335
+ 426 384
= 1606 510
spec 1553 5 1554
refl 1605
law 1609
subst 1607 335 422 1608 1610
+ 1 384
= 385 1612
spec 1543 17 1544
refl 336
law 1615
subst 1613 334 423 1614 1616
subst 1599 1605 1600 1611 1617
subst 1599 1600 1582 1604 1618
refl 337
law 1620
subst 1598 336 1582 1619 1621
subst 1581 1583 1576 1597 1622
refl 338
law 1624
subst 1580 337 1576 1623 1625
subst 1574 1577 0 1579 1626
refl 344
law 1628
subst 1573 338 0 1627 1629
subst 1432 1435 1433 1571 1630
subst 1432 1433 844 1434 1631
subst 1431 344 844 1632 416
subst 842 1025 849 1429 1633
subst 842 849 450 1024 1634
refl 839
law 1636
subst 841 348 450 1635 1637
+ 1 413
= 439 1639
= 328 1
+ 1037 293
+ 452 453
+ 1643 1
+ 452 629
= 1644 1645
spec 833 427 834
spec 1646 293 1647
= 328 735
= 326 1
+ 427 291
+ 453 325
= 1652 629
spec 1553 103 1554
refl 1651
law 1655
subst 1653 291 426 1654 1656
+ 1 325
= 326 1658
spec 1543 118 1544
refl 292
law 1661
subst 1659 290 427 1660 1662
subst 1650 1651 1059 1657 1663
subst 1650 1059 1037 1067 1664
refl 294
law 1666
subst 1649 292 1037 1665 1667
subst 1641 1642 443 1648 1668
refl 404
law 1670
subst 1640 294 443 1669 1671
subst 441 839 451 1638 1672
subst 441 451 438 838 1673
subst 440 404 438 1674 1671
+ 1 445
+ 424 443
+ 423 1677
+ 422 1678
+ 421 1679
+ 1676 1680
+ 5 460
+ 457 455
+ 426 1683
+ 456 1684
+ 424 1685
+ 1682 1686
= 1687 1
+ 445 1680
+ 1 1689
+ 460 1686
+ 5 1691
= 1692 8
= 1691 1
+ 424 432
+ 423 1695
+ 422 1696
+ 421 1697
+ 425 1698
+ 452 477
+ 457 1700
+ 426 1701
+ 456 1702
+ 424 1703
+ 428 1704
= 1705 1
+ 425 1697
+ 421 1707
+ 428 1703
+ 424 1709
= 1710 496
= 1709 1
+ 425 1696
+ 422 1713
+ 428 1702
+ 456 1715
= 1716 503
= 1715 1
+ 425 1695
+ 423 1719
+ 428 1701
+ 426 1721
= 1722 510
+ 428 517
+ 457 519
= 1724 1725
spec 1310 424 1311
spec 1726 432 1727
refl 1720
law 1729
subst 1723 1719 434 1728 1730
+ 428 510
= 1732 1393
spec 1310 423 1311
spec 1733 1695 1734
subst 1718 1720 435 1731 1735
refl 1714
law 1737
subst 1717 1713 435 1736 1738
spec 1386 1696 1387
subst 1712 1714 436 1739 1740
refl 1708
law 1742
subst 1711 1707 436 1741 1743
+ 428 496
+ 424 519
= 1745 1746
spec 1310 421 1311
spec 1747 1697 1748
subst 1706 1708 437 1744 1749
+ 444 1680
+ 425 1751
+ 459 1686
+ 428 1753
= 1754 519
= 1753 1
+ 427 429
+ 426 1757
+ 424 1758
+ 423 1759
+ 422 1760
+ 421 1761
+ 428 1762
+ 453 475
+ 452 1764
+ 457 1765
+ 426 1766
+ 456 1767
+ 424 1768
+ 458 1769
= 1770 1
+ 428 1761
+ 421 1772
+ 458 1768
+ 424 1774
= 1775 496
= 1774 1
+ 428 1760
+ 422 1778
+ 458 1767
+ 456 1780
= 1781 503
= 1780 1
+ 428 1759
+ 423 1784
+ 458 1766
+ 426 1786
= 1787 510
= 1786 1
+ 428 1758
+ 424 1790
+ 458 1765
+ 457 1792
= 1793 517
= 1792 1
+ 428 1757
+ 426 1796
+ 458 1764
+ 452 1798
= 1799 521
+ 458 629
+ 453 732
= 1801 1802
* 282 293
+ 1804 8
+ 1804 1
+ 5 1806
= 1805 1807
all 1808
spec 34 428 308
spec 1809 427 1810
spec 1803 429 1811
refl 1797
law 1813
subst 1800 1796 431 1812 1814
+ 458 521
+ 452 732
= 1816 1817
spec 1809 426 1810
spec 1818 1757 1819
subst 1795 1797 432 1815 1820
refl 1791
law 1822
subst 1794 1790 432 1821 1823
+ 458 517
+ 457 732
= 1825 1826
spec 1809 424 1810
spec 1827 1758 1828
subst 1789 1791 1695 1824 1829
refl 1785
law 1831
subst 1788 1784 1695 1830 1832
+ 458 510
+ 426 732
= 1834 1835
spec 1809 423 1810
spec 1836 1759 1837
subst 1783 1785 1696 1833 1838
refl 1779
law 1840
subst 1782 1778 1696 1839 1841
+ 458 503
+ 456 732
= 1843 1844
spec 1809 422 1810
spec 1845 1760 1846
subst 1777 1779 1697 1842 1847
refl 1773
law 1849
subst 1776 1772 1697 1848 1850
+ 458 496
+ 424 732
= 1852 1853
spec 1809 421 1810
spec 1854 1761 1855
subst 1771 1773 1698 1851 1856
+ 287 1680
+ 428 1858
+ 293 1686
+ 458 1860
= 1861 732
= 1860 1
+ 287 1679
+ 421 1864
+ 293 1685
+ 424 1866
= 1867 496
= 1866 1
+ 287 1678
+ 422 1870
+ 293 1684
+ 456 1872
= 1873 503
= 1872 1
+ 287 1677
+ 423 1876
+ 293 1683
+ 426 1878
= 1879 510
= 1878 1
+ 287 443
+ 424 1882
+ 293 455
+ 457 1884
= 1885 517
= 1884 1
+ 287 442
+ 426 1888
+ 293 454
+ 452 1890
= 1891 521
+ 293 629
+ 453 952
= 1893 1894
spec 963 427 964
spec 1895 293 1896
refl 1889
law 1898
subst 1892 1888 1757 1897 1899
+ 293 521
+ 452 952
= 1901 1902
spec 963 426 964
spec 1903 442 1904
subst 1887 1889 1758 1900 1905
refl 1883
law 1907
subst 1886 1882 1758 1906 1908
+ 293 517
= 1910 999
spec 963 424 964
spec 1911 443 1912
subst 1881 1883 1759 1909 1913
refl 1877
law 1915
subst 1880 1876 1759 1914 1916
spec 973 1677 974
subst 1875 1877 1760 1917 1918
refl 1871
law 1920
subst 1874 1870 1760 1919 1921
spec 982 1678 983
subst 1869 1871 1761 1922 1923
refl 1865
law 1925
subst 1868 1864 1761 1924 1926
spec 1527 1679 1528
subst 1863 1865 1762 1927 1928
refl 1859
law 1930
subst 1862 1858 1762 1929 1931
+ 459 1
+ 458 952
= 1933 1934
+ 1804 5
+ 1936 1
= 1937 1805
all 1938
spec 23 428 308
spec 1939 287 1940
spec 1935 1680 1941
subst 1756 1859 1763 1932 1942
subst 1756 1763 1698 1857 1943
refl 1752
law 1945
subst 1755 1751 1698 1944 1946
+ 460 1
+ 428 1933
= 1948 1949
spec 1329 444 1330
spec 1950 1680 1951
subst 1694 1752 1699 1947 1952
subst 1694 1699 437 1750 1953
refl 1690
law 1955
subst 1693 1689 437 1954 1956
+ 1682 1
+ 5 1948
= 1958 1959
spec 23 1 308
spec 22 445 1961
spec 1960 1680 1962
subst 1688 1690 438 1957 1963
+ 1676 355
+ 1682 401
= 1966 1958
= 401 1
+ 1576 1039
+ 426 327
+ 456 1970
+ 457 1643
+ 424 1972
+ 1971 1973
= 1974 1
+ 421 1678
+ 422 1976
+ 456 496
+ 424 503
= 1978 1979
spec 1277 421 1278
spec 1980 1678 1981
+ 1575 1039
+ 422 1983
+ 1970 1973
+ 456 1985
= 1986 503
= 1985 1
+ 421 1677
+ 423 1989
+ 426 496
+ 424 510
= 1991 1992
spec 1292 421 1293
spec 1993 1677 1994
+ 293 1039
+ 423 1996
+ 327 1973
+ 426 1998
= 1999 510
= 1998 1
+ 293 1038
+ 421 2002
+ 327 1972
+ 424 2004
= 2005 496
= 2004 1
+ 293 1037
+ 424 2008
+ 327 1643
+ 457 2010
= 2011 517
= 2010 1
+ 293 427
+ 426 2014
+ 327 453
+ 452 2016
= 2017 521
spec 736 427 737
refl 2015
law 2020
subst 2018 2014 442 2019 2021
+ 327 521
+ 452 734
= 2023 2024
spec 750 426 751
spec 2025 427 2026
subst 2013 2015 443 2022 2027
refl 2009
law 2029
subst 2012 2008 443 2028 2030
spec 769 1037 770
subst 2007 2009 1677 2031 2032
refl 2003
law 2034
subst 2006 2002 1677 2033 2035
spec 796 1038 797
subst 2001 2003 1989 2036 2037
refl 1997
law 2039
subst 2000 1996 1989 2038 2040
+ 1970 1
= 2042 777
spec 1343 293 1344
spec 2043 1039 2044
subst 1988 1997 1990 2041 2045
subst 1988 1990 1976 1995 2046
refl 1984
law 2048
subst 1987 1983 1976 2047 2049
+ 1971 1
+ 456 2042
= 2051 2052
spec 1357 1575 1358
spec 2053 1039 2054
subst 1975 1984 1977 2050 2055
subst 1975 1977 1680 1982 2056
+ 1576 354
+ 1971 400
= 2059 2051
= 400 1
+ 1039 0
add0 1039
law 2063
+ 1039 353
+ 1973 399
+ 1973 1
= 2066 2067
= 399 1
* 848 0
mul0 848
law 2071
= 399 1043
refl 353
law 2074
subst 2073 312 848 1417 2075
subst 2069 2070 0 2072 2076
refl 2065
law 2078
subst 2068 353 0 2077 2079
+ 1 399
= 400 2081
= 394 1
* 1039 51
* 1973 51
= 2085 1
* 1038 51
+ 1442 2087
* 1972 51
+ 1445 2089
= 2090 1
+ 421 2087
+ 424 2089
= 2093 496
= 2089 1
* 1037 51
+ 1445 2096
* 1643 51
+ 1455 2098
= 2099 1
+ 424 2096
+ 457 2098
= 2102 517
= 2098 1
* 427 51
+ 1155 2105
* 452 51
* 453 51
+ 2107 2108
= 2109 1
+ 426 2105
+ 452 2108
= 2112 521
spec 53 427 308
refl 2111
law 2115
subst 2113 2105 427 2114 2116
+ 1 2108
= 2109 2118
spec 53 426 308
refl 2106
law 2121
subst 2119 1155 426 2120 2122
subst 2110 2111 1037 2117 2123
* 1643 1
* 453 1
+ 1213 2126
= 2125 2127
* 830 1
* 524 1
+ 2130 56
= 2129 2131
all 2132
spec 77 426 308
spec 2133 427 2134
spec 2128 51 2135
subst 2104 2106 1037 2124 2136
refl 2101
law 2138
subst 2103 2096 1037 2137 2139
+ 1 2098
= 2099 2141
refl 2097
law 2143
subst 2142 1445 424 1468 2144
subst 2100 2101 1038 2140 2145
* 1972 1
+ 1474 2125
= 2147 2148
spec 1482 1037 1483
spec 2149 51 2150
subst 2095 2097 1038 2146 2151
refl 2092
law 2153
subst 2094 2087 1038 2152 2154
+ 1 2089
= 2090 2156
refl 2088
law 2158
subst 2157 1442 421 1492 2159
subst 2091 2092 1039 2155 2160
* 1973 1
+ 1498 2147
= 2162 2163
spec 1504 1038 1505
spec 2164 51 2165
subst 2086 2088 1039 2161 2166
= 394 52
refl 352
law 2169
subst 2168 315 1039 1117 2170
subst 2083 2084 1039 2167 2171
refl 354
law 2173
subst 2082 352 1039 2172 2174
subst 2061 2065 2062 2080 2175
subst 2061 2062 1039 2064 2176
refl 2058
law 2178
subst 2060 354 1039 2177 2179
+ 1 400
= 401 2181
= 388 1
+ 0 1576
spec 3 1576 308
+ 0 350
+ 0 387
= 2187 2
= 387 1
* 1576 51
* 1971 51
= 2191 1
* 1575 51
+ 1141 2193
* 1970 51
+ 1144 2195
= 2196 1
+ 422 2193
+ 456 2195
= 2199 503
= 2195 1
+ 1152 1456
* 327 51
+ 1155 2203
= 2204 1
+ 423 1456
+ 426 2203
= 2207 510
spec 53 293 308
refl 2206
law 2210
subst 2208 1456 293 2209 2211
+ 1 2203
= 2204 2213
refl 2202
law 2215
subst 2214 1152 423 1202 2216
subst 2205 2206 1575 2212 2217
* 1970 1
* 327 1
+ 1208 2220
= 2219 2221
spec 1216 293 1217
spec 2222 51 2223
subst 2201 2202 1575 2218 2224
refl 2198
law 2226
subst 2200 2193 1575 2225 2227
+ 1 2195
= 2196 2229
refl 2194
law 2231
subst 2230 1141 422 1226 2232
subst 2197 2198 1576 2228 2233
* 1971 1
+ 1232 2219
= 2235 2236
spec 1241 1575 1242
spec 2237 51 2238
subst 2192 2194 1576 2234 2239
= 387 52
refl 350
law 2242
subst 2241 337 1576 1623 2243
subst 2189 2190 1576 2240 2244
refl 2186
law 2246
subst 2188 350 1576 2245 2247
+ 1 387
= 388 2249
= 383 1
* 844 0
mul0 844
law 2253
= 383 1043
refl 349
law 2256
subst 2255 342 844 1564 2257
subst 2251 2252 0 2254 2258
refl 351
law 2260
subst 2250 349 0 2259 2261
subst 2183 2186 2184 2248 2262
subst 2183 2184 1576 2185 2263
refl 355
law 2265
subst 2182 351 1576 2264 2266
subst 1968 2058 1969 2180 2267
subst 1968 1969 1680 2057 2268
refl 1965
law 2270
subst 1967 355 1680 2269 2271
+ 1 401
= 402 2273
= 360 1
+ 445 1
+ 460 5
= 2277 1
+ 1 444
+ 425 2279
spec 1306 444 1312
+ 444 1
+ 425 2282
+ 459 5
+ 428 2284
= 2285 519
= 2284 1
+ 1 287
+ 428 2288
spec 1809 1 1810
spec 1309 287 2290
+ 287 1
+ 428 2292
+ 293 5
+ 458 2294
= 2295 732
spec 954 1 955
refl 2293
law 2298
subst 2296 2292 2288 2297 2299
spec 1935 1 1941
subst 2287 2293 2289 2300 2301
subst 2287 2289 2279 2291 2302
refl 2283
law 2304
subst 2286 2282 2279 2303 2305
spec 1950 1 1951
subst 2278 2283 2280 2306 2307
subst 2278 2280 1676 2281 2308
= 360 13
= 322 1
+ 845 287
spec 1326 287 1331
= 322 953
= 321 1
+ 428 425
spec 1318 425 1319
+ 428 285
+ 458 283
= 2319 732
spec 1543 103 1544
refl 2318
law 2322
subst 2320 285 425 2321 2323
+ 1 283
= 321 2325
spec 1553 118 1554
refl 286
law 2328
subst 2326 283 428 2327 2329
subst 2315 2318 2316 2324 2330
subst 2315 2316 845 2317 2331
refl 288
law 2333
subst 2314 286 845 2332 2334
subst 2311 2312 445 2313 2335
refl 289
law 2337
subst 2310 288 445 2336 2338
subst 2275 2276 1676 2309 2339
refl 357
law 2341
subst 2274 289 1676 2340 2342
subst 403 1965 1681 2272 2343
subst 403 1681 438 1964 2344
subst 403 438 404 1675 2345
subst 403 404 358 420 2346
mp 359 379 2347
intro 2348
+ 52 411
+ 409 2350
+ 394 1043
+ 388 2352
= 2351 2353
= 1 398
subst 2355 312 315 308 1415
+ 1043 408
+ 394 411
+ 2357 2358
+ 383 52
+ 2360 2358
= 2359 2361
= 1 386
subst 2363 337 342 308 1621
+ 349 343
+ 352 346
+ 2365 2366
refl 2367
law 2368
subst 2362 342 337 2364 2369
subst 2354 315 312 2356 2370
mp 356 2349 2371
mp 295 333 2372
intro 2373
mp 332 308 2374
intro 2375
gen 2376
mp 318 308 2377
intro 2378
dne 2379
intro 2380
s 282
+ 2382 1
= 2383 284
imp 2384 80
all 2385
imp 2386 80
s 287
+ 2388 1
= 2389 282
imp 2390 80
all 2391
imp 2392 80
+ 391 1
= 2394 5
imp 2395 80
all 2396
imp 2397 80
* 5 287
+ 395 2399
+ 2400 1
+ 422 392
= 2401 2402
imp 2403 80
all 2404
imp 2405 80
imp 2398 2406
imp 2393 2407
+ 1 103
s 293
+ 2410 1
= 2411 287
imp 2412 80
all 2413
imp 2414 80
* 5 293
+ 456 2416
+ 2417 1
* 17 293
+ 2399 2419
= 2418 2420
imp 2421 80
all 2422
imp 2423 80
imp 99 2424
imp 2415 2425
all 2426
+ 5 17
= 237 293
imp 2429 80
all 2430
imp 2431 80
+ 2419 223
+ 2433 1
+ 2416 246
= 2434 2435
imp 2436 80
all 2437
imp 2438 80
imp 99 2439
imp 2432 2440
all 2441
all 2442
spec 256 118 308
spec 2443 284 2444
spec 2427 2428 2445
spec 2408 2409 2446
= 7 282
imp 2448 80
all 2449
imp 2450 80
+ 284 0
= 1 282
+ 282 0
= 1 2454
add0 284
law 2456
refl 2452
law 2458
subst 2455 2452 284 2457 2459
refl 284
law 2461
subst 2453 284 2452 2460 2462
+ 287 0
s 2464
+ 2465 1
= 2466 5
imp 2467 80
all 2468
imp 2469 80
+ 118 0
= 1 284
= 1 2452
add0 118
law 2474
refl 2471
law 2476
subst 2473 2471 118 2475 2477
refl 118
law 2479
subst 2472 118 2471 2478 2480
subst 2470 2471 118 2481 308
subst 2451 2452 284 2463 2482
mp 2387 2447 2483
mp 305 2484 308
mp 319 2381 2485
intro 2486
mp 307 308 2487
intro 308
imp 2406 2398
imp 2393 2490
imp 2424 99
imp 2415 2492
all 2493
imp 2439 99
imp 2432 2495
all 2496
all 2497
spec 262 118 308
spec 2498 284 2499
spec 2494 2428 2500
spec 2491 2409 2501
mp 2387 2502 2483
mp 319 2503 308
mp 305 2489 2504
intro 2505
+ 397 1
= 2507 393
imp 2508 80
all 2509
imp 2510 80
spec 2509 1 308
+ 350 349
* 289 51
* 294 0
+ 2514 2515
+ 2513 2516
+ 343 338
* 294 51
* 289 0
+ 2519 2520
+ 2518 2521
= 2517 2522
+ 312 2522
+ 315 2522
= 2524 2525
+ 398 1
+ 393 1
= 2527 2528
= 398 393
imp 2529 2530
+ 118 284
* 2532 287
+ 103 282
* 2534 293
+ 2533 2535
+ 2536 17
+ 2537 1
= 2538 8
= 2537 5
imp 2539 2540
all 2541
spec 40 312 308
spec 2542 315 2543
spec 2531 2522 2544
mp 2526 2545 308
intro 2546
+ 408 407
* 328 51
* 360 0
+ 2549 2550
+ 2548 2551
+ 398 2552
= 2553 1
+ 315 2517
+ 393 2552
= 2528 2556
+ 387 383
* 360 51
* 328 0
+ 2559 2560
+ 2558 2561
= 1 2562
refl 2517
law 2564
subst 2563 2517 2522 308 2565
refl 2525
law 2567
subst 2557 2522 2517 2566 2568
+ 393 2562
= 1 2570
= 2570 1
+ 423 584
+ 422 2573
+ 1 2574
+ 1039 2575
+ 426 591
+ 456 2577
+ 5 2578
+ 1973 2579
= 2580 1
+ 1 436
+ 421 2582
spec 862 436 868
+ 1038 2575
+ 421 2585
+ 1972 2579
+ 424 2587
= 2588 496
= 2587 1
+ 423 433
+ 422 2591
+ 1 2592
+ 424 2593
+ 428 1700
+ 426 2595
+ 456 2596
+ 5 2597
+ 457 2598
= 2599 1
+ 424 2592
+ 1 2601
+ 457 2597
+ 5 2603
= 2604 8
= 2603 1
+ 424 2591
+ 422 2607
+ 457 2596
+ 456 2609
= 2610 503
spec 898 433 906
refl 2608
law 2613
subst 2611 2607 435 2612 2614
spec 913 2591 914
subst 2606 2608 436 2615 2616
refl 2602
law 2618
subst 2605 2601 436 2617 2619
spec 865 2592 920
subst 2600 2602 2582 2620 2621
+ 1037 2575
+ 424 2623
+ 1643 2579
+ 457 2625
= 2626 517
= 2625 1
+ 423 468
+ 422 2629
+ 1 2630
+ 426 2631
+ 426 478
+ 456 2633
+ 5 2634
+ 452 2635
= 2636 1
+ 426 2630
+ 1 2638
+ 452 2634
+ 5 2640
= 2641 8
= 2640 1
+ 426 2629
+ 422 2644
+ 452 2633
+ 456 2646
= 2647 503
= 2646 1
+ 423 513
+ 426 515
= 2651 510
refl 2650
law 2653
subst 2652 513 433 532 2654
spec 547 468 548
subst 2649 2650 2591 2655 2656
refl 2645
law 2658
subst 2648 2644 2591 2657 2659
spec 556 2629 557
subst 2643 2645 2592 2660 2661
refl 2639
law 2663
subst 2642 2638 2592 2662 2664
spec 574 2630 575
subst 2637 2639 2593 2665 2666
+ 427 2575
+ 426 2668
+ 453 2579
+ 452 2670
= 2671 521
= 2670 1
+ 427 2574
+ 1 2674
+ 453 2578
+ 5 2676
= 2677 8
= 2676 1
+ 427 2573
+ 422 2680
+ 453 2577
+ 456 2682
= 2683 503
= 2682 1
+ 423 623
+ 426 625
= 2687 510
refl 2686
law 2689
subst 2688 623 468 640 2690
spec 655 584 656
subst 2685 2686 2629 2691 2692
refl 2681
law 2694
subst 2684 2680 2629 2693 2695
spec 664 2573 665
subst 2679 2681 2630 2696 2697
refl 2675
law 2699
subst 2678 2674 2630 2698 2700
spec 682 2574 683
subst 2673 2675 2631 2701 2702
refl 2669
law 2704
subst 2672 2668 2631 2703 2705
spec 1646 2575 1647
subst 2628 2669 2632 2706 2707
subst 2628 2632 2593 2667 2708
refl 2624
law 2710
subst 2627 2623 2593 2709 2711
+ 1972 1
+ 457 1644
= 2713 2714
spec 1004 1037 1005
spec 2715 2575 2716
subst 2590 2624 2594 2712 2717
subst 2590 2594 2582 2622 2718
refl 2586
law 2720
subst 2589 2585 2582 2719 2721
+ 424 2713
= 2067 2723
spec 1019 1038 1020
spec 2724 2575 2725
subst 2581 2586 2583 2722 2726
subst 2581 2583 438 2584 2727
+ 1039 2517
+ 1973 2562
= 2730 2067
= 2562 1
+ 1576 1676
+ 1971 1682
= 2734 1
+ 1 2573
+ 422 2736
spec 1272 2573 1279
+ 1575 1676
+ 422 2739
+ 1970 1682
+ 456 2741
= 2742 503
= 2741 1
+ 1 584
+ 423 2745
spec 1291 584 1294
+ 293 1676
+ 423 2748
+ 327 1682
+ 426 2750
= 2751 510
= 2750 1
+ 1 716
+ 5 718
= 2755 8
refl 2754
law 2757
subst 2756 716 584 763 2758
spec 805 445 806
subst 2753 2754 2745 2759 2760
refl 2749
law 2762
subst 2752 2748 2745 2761 2763
spec 2043 1676 2044
subst 2744 2749 2746 2764 2765
subst 2744 2746 2736 2747 2766
refl 2740
law 2768
subst 2743 2739 2736 2767 2769
spec 2053 1676 2054
subst 2735 2740 2737 2770 2771
subst 2735 2737 2575 2738 2772
+ 1576 2516
+ 1971 2561
= 2775 2051
= 2561 1
+ 1676 0
add0 1676
law 2779
+ 1676 2515
+ 1682 2560
= 2782 1958
= 2560 1
* 443 0
mul0 443
law 2786
= 2560 1043
refl 2515
law 2789
subst 2788 294 443 1669 2790
subst 2784 2785 0 2787 2791
refl 2781
law 2793
subst 2783 2515 0 2792 2794
+ 1 2560
= 2561 2796
= 2559 1
* 1676 51
* 1682 51
= 2800 1
* 445 51
+ 52 2802
* 460 51
+ 1133 2804
= 2805 1
+ 1 2802
+ 5 2804
= 2808 8
= 2804 1
* 444 51
+ 1163 2811
* 459 51
+ 1164 2813
= 2814 1
+ 425 2811
+ 428 2813
= 2817 519
= 2813 1
+ 1164 1453
+ 1166 1456
= 2821 1
+ 428 1453
+ 458 1456
= 2824 732
refl 2823
law 2826
subst 2825 1453 287 1462 2827
= 2821 1466
refl 2820
law 2830
subst 2829 1164 428 1172 2831
subst 2822 2823 444 2828 2832
* 459 1
+ 1185 1475
= 2834 2835
* 1936 1
* 1804 1
+ 2838 56
= 2837 2839
all 2840
spec 77 428 308
spec 2841 287 2842
spec 2836 51 2843
subst 2819 2820 444 2833 2844
refl 2816
law 2846
subst 2818 2811 444 2845 2847
+ 1 2813
= 2814 2849
refl 2812
law 2851
subst 2850 1163 425 1178 2852
subst 2815 2816 445 2848 2853
* 460 1
+ 1184 2834
= 2855 2856
spec 1192 444 1193
spec 2857 51 2858
subst 2810 2812 445 2854 2859
refl 2807
law 2861
subst 2809 2802 445 2860 2862
+ 1 2804
= 2805 2864
refl 2803
law 2866
subst 2865 52 1 1251 2867
subst 2806 2807 1676 2863 2868
* 1682 1
+ 56 2855
= 2870 2871
spec 76 445 1259
spec 2872 51 2873
subst 2801 2803 1676 2869 2874
= 2559 52
refl 2514
law 2877
subst 2876 289 1676 2340 2878
subst 2798 2799 1676 2875 2879
refl 2516
law 2881
subst 2797 2514 1676 2880 2882
subst 2777 2781 2778 2795 2883
subst 2777 2778 1676 2780 2884
refl 2774
law 2886
subst 2776 2516 1676 2885 2887
+ 1 2561
= 2562 2889
= 2558 1
+ 1576 0
add0 1576
law 2893
+ 1576 349
+ 1971 383
= 2896 2051
refl 2895
law 2898
subst 2897 349 0 2259 2899
+ 1 383
= 2558 2901
refl 2513
law 2903
subst 2902 350 1576 2245 2904
subst 2891 2895 2892 2900 2905
subst 2891 2892 1576 2894 2906
subst 2890 2513 1576 2907 2565
subst 2732 2774 2733 2888 2908
subst 2732 2733 2575 2773 2909
refl 2729
law 2911
subst 2731 2517 2575 2910 2912
+ 1 2562
= 2570 2914
refl 2555
law 2916
subst 2915 315 1039 1117 2917
subst 2572 2729 2576 2913 2918
subst 2572 2576 438 2728 2919
subst 2571 2555 438 2920 2917
+ 421 1759
+ 848 2922
+ 424 1766
+ 855 2924
= 2925 1
+ 847 2922
+ 1 2927
+ 854 2924
+ 5 2929
= 2930 8
= 2929 1
+ 421 435
+ 422 2933
spec 1980 435 1981
+ 846 2922
+ 422 2936
+ 853 2924
+ 456 2938
= 2939 503
= 2938 1
+ 421 434
+ 423 2942
spec 1993 434 1994
+ 845 2922
+ 423 2945
+ 852 2924
+ 426 2947
= 2948 510
= 2947 1
+ 421 1695
+ 425 2951
+ 424 1701
+ 428 2953
= 2954 1
+ 421 1719
+ 424 1721
= 2957 496
refl 2956
law 2959
subst 2958 1719 434 1728 2960
spec 1747 1695 1748
subst 2955 2956 2942 2961 2962
+ 428 2922
+ 425 2964
+ 458 2924
+ 428 2966
= 2967 519
= 2966 1
+ 421 1784
+ 424 1786
= 2971 496
refl 2970
law 2973
subst 2972 1784 1695 1830 2974
spec 1854 1759 1855
subst 2969 2970 2951 2975 2976
refl 2965
law 2978
subst 2968 2964 2951 2977 2979
spec 1326 2922 1331
subst 2950 2965 2952 2980 2981
subst 2950 2952 2942 2963 2982
refl 2946
law 2984
subst 2949 2945 2942 2983 2985
spec 1340 2922 1345
subst 2941 2946 2943 2986 2987
subst 2941 2943 2933 2944 2988
refl 2937
law 2990
subst 2940 2936 2933 2989 2991
spec 1354 2922 1359
subst 2932 2937 2934 2992 2993
subst 2932 2934 437 2935 2994
refl 2928
law 2996
subst 2931 2927 437 2995 2997
+ 5 1352
= 1034 2999
spec 22 847 1961
spec 3000 2922 3001
subst 2926 2928 438 2998 3002
+ 848 2522
+ 855 2552
= 3005 1034
= 2552 1
+ 844 443
+ 851 455
= 3009 1
+ 843 443
+ 421 3011
+ 850 455
+ 424 3013
= 3014 496
= 3013 1
spec 1000 443 1006
subst 3016 1883 1759 1909 3017
refl 3012
law 3019
subst 3015 3011 1759 3018 3020
spec 1015 443 1021
subst 3010 3012 2922 3021 3022
+ 844 2521
+ 851 2551
= 3025 1013
= 2551 1
+ 443 0
add0 443
law 3029
+ 443 2520
+ 455 2550
= 3032 827
= 2550 1
* 1676 0
mul0 1676
law 3036
= 2550 1043
refl 2520
law 3039
subst 3038 289 1676 2340 3040
subst 3034 3035 0 3037 3041
refl 3031
law 3043
subst 3033 2520 0 3042 3044
+ 1 2550
= 2551 3046
= 2549 1
* 443 51
* 455 51
= 3050 1
* 442 51
+ 1155 3052
* 454 51
+ 2107 3054
= 3055 1
+ 426 3052
+ 452 3054
= 3058 521
= 3054 1
+ 2105 1456
+ 2108 2203
= 3062 1
+ 427 1456
+ 453 2203
= 3065 629
refl 3064
law 3067
subst 3066 1456 293 2209 3068
= 3062 2213
refl 3061
law 3071
subst 3070 2105 427 2114 3072
subst 3063 3064 442 3069 3073
* 454 1
+ 2126 2220
= 3075 3076
* 815 1
* 632 1
+ 3079 56
= 3078 3080
all 3081
spec 77 427 308
spec 3082 293 3083
spec 3077 51 3084
subst 3060 3061 442 3074 3085
refl 3057
law 3087
subst 3059 3052 442 3086 3088
+ 1 3054
= 3055 3090
refl 3053
law 3092
subst 3091 1155 426 2120 3093
subst 3056 3057 443 3089 3094
* 455 1
+ 1213 3075
= 3096 3097
spec 2133 442 2134
spec 3098 51 3099
subst 3051 3053 443 3095 3100
= 2549 52
refl 2519
law 3103
subst 3102 294 443 1669 3104
subst 3048 3049 443 3101 3105
refl 2521
law 3107
subst 3047 2519 443 3106 3108
subst 3027 3031 3028 3045 3109
subst 3027 3028 443 3030 3110
refl 3024
law 3112
subst 3026 2521 443 3111 3113
+ 1 2551
= 2552 3115
= 2548 1
+ 844 0
add0 844
law 3119
+ 844 338
+ 851 407
= 3122 1013
refl 3121
law 3124
subst 3123 338 0 1627 3125
+ 1 407
= 2548 3127
refl 2518
law 3129
subst 3128 343 844 1568 3130
subst 3117 3121 3118 3126 3131
subst 3117 3118 844 3120 3132
refl 2522
law 3134
subst 3116 2518 844 3133 3135
subst 3007 3024 3008 3114 3136
subst 3007 3008 2922 3023 3137
refl 3004
law 3139
subst 3006 2522 2922 3138 3140
+ 1 2552
= 2553 3142
refl 2524
law 3144
subst 3143 312 848 1417 3145
subst 2554 3004 2923 3141 3146
subst 2554 2923 438 3003 3147
subst 2554 438 2555 2921 3148
subst 2554 2555 2525 2569 3149
mp 2526 2547 3150
intro 3151
+ 52 2560
+ 2558 3153
+ 2549 1043
+ 2548 3155
= 3154 3156
= 1 360
subst 3158 289 294 308 2338
+ 52 383
+ 2549 2560
+ 3160 3161
+ 408 1043
+ 3163 3161
= 3162 3164
+ 343 349
+ 2519 2515
+ 3166 3167
refl 3168
law 3169
subst 3165 342 337 2364 3170
subst 3157 294 289 3159 3171
mp 2523 3152 3172
mp 316 2512 3173
intro 3174
mp 2511 308 3175
intro 3176
gen 3177
mp 297 308 3178
intro 3179
dne 3180
mp 319 2506 3181
intro 3182
mp 306 2488 3183
intro 3184
intro 3185
intro 3186
gen 3187
gen 3188
gen 3189
gen 3190
gen 3191
gen 3192
gen 3193
gen 3194
intro 3195
= 17 1
imp 3197 80
= 237 5
imp 3199 80
all 3200
imp 3201 80
imp 3198 3202
imp 112 3203
spec 189 5 308
spec 3204 1 3205
mp 99 3206 308
+ 425 242
s 3208
+ 3209 1
= 3210 5
imp 3211 80
all 3212
imp 3213 80
= 243 1
imp 3215 80
imp 3214 3216
spec 168 225 308
spec 3217 228 3218
mp 269 3219 308
* 1 118
+ 3221 223
+ 245 226
= 3222 3223
= 1 17
refl 5
law 3226
subst 3225 5 1 308 3227
+ 226 224
refl 3229
law 3230
subst 3224 1 5 3228 3231
mp 229 3220 3232
intro 3233
mp 166 3207 3234
intro 3235
s 118
+ 3237 1
= 3238 284
imp 3239 80
all 3240
imp 3241 80
+ 425 245
+ 3243 1
* 103 118
+ 421 3245
= 3244 3246
imp 3247 80
all 3248
imp 3249 80
imp 3250 112
imp 3242 3251
s 284
+ 3253 1
= 3254 282
imp 3255 80
all 3256
imp 3257 80
+ 1533 1
= 3259 1582
imp 3260 80
all 3261
imp 3262 80
imp 3263 99
imp 3258 3264
all 3265
= 237 287
imp 3267 80
all 3268
imp 3269 80
+ 456 223
+ 3271 1
+ 2399 246
= 3272 3273
imp 3274 80
all 3275
imp 3276 80
imp 3277 99
imp 3270 3278
all 3279
all 3280
spec 262 103 308
spec 3281 17 3282
spec 3266 5 3283
spec 3252 1 3284
mp 241 3285 308
= 244 264
imp 3287 80
all 3288
imp 3289 80
+ 3208 1
= 3291 3209
imp 3292 80
all 3293
imp 3294 80
= 3291 5
imp 3296 80
all 3297
imp 3298 80
imp 3214 3299
imp 3295 3300
+ 2316 1
= 3302 17
imp 3303 80
all 3304
imp 3305 80
= 3302 5
imp 3307 80
all 3308
imp 3309 80
imp 99 3310
imp 3306 3311
all 3312
s 225
spec 116 225 308
spec 3313 3314 3315
spec 3301 228 3316
spec 93 225 308
mp 3290 3317 3318
mp 269 3319 308
mp 251 3286 3320
mp 99 3236 3321
intro 3322
intro 3323
gen 3324
gen 3325
gen 3326
gen 3327
mp 281 3196 3328
intro 3329
imp 229 80
imp 3216 3214
imp 3299 3332
spec 189 225 308
spec 3333 228 3334
mp 251 3335 308
imp 3202 3198
spec 168 5 308
spec 3337 1 3338
mp 165 3339 308
= 118 103
imp 3341 80
+ 242 226
+ 3221 246
= 3343 3344
imp 3345 3197
imp 3342 3346
= 284 118
imp 3348 80
+ 421 3221
* 1 284
+ 3351 245
= 3350 3352
imp 3353 95
imp 3349 3354
all 3355
= 282 17
imp 3357 80
+ 422 224
+ 1542 227
= 3359 3360
imp 3361 95
imp 3358 3362
all 3363
all 3364
spec 234 103 308
spec 3365 17 3366
spec 3356 5 3367
spec 3347 1 3368
mp 222 3369 308
mp 229 3370 308
mp 95 3340 3371
intro 3372
mp 3331 3336 3373
intro 3374
imp 112 3250
imp 3242 3376
imp 99 3263
imp 3258 3378
all 3379
imp 99 3277
imp 3270 3381
all 3382
all 3383
spec 256 103 308
spec 3384 17 3385
spec 3380 5 3386
spec 3377 1 3387
mp 241 3388 308
= 25 147
imp 3390 80
all 3391
imp 3392 80
= 104 236
imp 3394 80
all 3395
imp 3396 80
imp 3202 112
imp 3397 3398
= 119 17
imp 3400 80
all 3401
imp 3402 80
= 119 5
imp 3404 80
all 3405
imp 3406 80
imp 99 3407
imp 3403 3408
all 3409
spec 116 5 308
spec 3410 6 3411
spec 3399 1 3412
spec 93 5 308
mp 3393 3413 3414
mp 165 3415 308
mp 99 3389 3416
mp 251 3375 3417
intro 3418
= 17 103
= 3238 5
imp 3421 80
all 3422
imp 3423 80
= 103 1
imp 3425 80
imp 3424 3426
spec 168 17 308
spec 3427 103 3428
mp 241 3429 308
= 1 118
refl 103
law 3432
subst 3431 103 17 308 3433
mp 3420 3430 3434
intro 3435
mp 222 3419 3436
intro 3437
intro 3438
gen 3439
gen 3440
gen 3441
gen 3442
mp 275 3330 3443
intro 3444
+ 103 172
= 3446 118
+ 246 223
+ 199 3448
= 3449 243
+ 200 3448
= 3451 247
+ 3245 242
+ 210 3453
+ 3454 1
+ 212 3453
= 3455 3456
imp 3457 80
all 3458
imp 3459 80
* 118 6
+ 3461 1
= 3462 210
imp 3463 80
all 3464
imp 3465 80
imp 3466 123
* 284 6
+ 3468 1
= 3469 212
imp 3470 80
all 3471
imp 3472 80
+ 284 1
= 3474 17
imp 3475 80
all 3476
imp 3477 80
imp 3473 3478
all 3479
spec 219 17 308
spec 3480 5 3481
spec 3467 1 3482
mp 216 3483 308
intro 3484
* 118 147
+ 3486 5
+ 3487 1
* 103 147
+ 3489 5
= 3488 3490
imp 3491 80
all 3492
imp 3493 80
+ 3486 1
= 3495 3489
imp 3496 80
all 3497
imp 3498 80
imp 3494 3499
* 284 236
+ 3501 5
+ 3502 1
= 3503 18
imp 3504 80
all 3505
imp 3506 80
+ 3501 1
= 3508 17
imp 3509 80
all 3510
imp 3511 80
imp 3507 3512
all 3513
spec 145 199 308
spec 3514 200 3515
spec 3500 3448 3516
mp 3460 3517 308
mp 216 3485 3518
intro 3519
+ 427 425
+ 3489 3521
= 8 3522
imp 3523 80
all 3524
imp 3525 80
= 1 3454
refl 3449
law 3528
subst 3527 3449 243 308 3529
= 1 3456
refl 3451
law 3532
subst 3531 3451 247 308 3533
subst 3310 247 3451 3534 308
subst 3526 243 3449 3530 3535
mp 3460 3520 3536
intro 3537
+ 67 3245
= 3456 3539
+ 118 6
= 1 3541
refl 3446
law 3543
subst 3542 3446 118 308 3544
subst 2472 118 3446 3545 2480
= 3456 1
+ 223 246
+ 5 3548
+ 61 3549
* 5 3446
+ 3551 246
* 17 3541
+ 3553 3245
= 1 3554
= 3554 1
+ 5 223
+ 61 3557
+ 3558 246
+ 17 242
+ 227 3560
+ 3561 3245
= 3562 1
+ 3557 246
+ 61 3564
+ 3560 3245
+ 227 3566
+ 227 1
= 3567 3568
+ 3560 1
+ 242 1
+ 17 3571
= 3570 3572
+ 103 8
= 138 3574
all 3575
spec 23 5 308
spec 3576 223 3577
spec 3573 246 3578
refl 3565
law 3580
subst 3569 3564 3549 3579 3581
+ 3561 1
+ 227 3570
= 3583 3584
+ 246 5
+ 3586 1
+ 246 8
= 3587 3588
all 3589
spec 23 61 308
spec 3590 3557 3591
spec 3585 246 3592
subst 3563 3565 3550 3582 3593
+ 1 3245
= 3554 3595
= 3553 1
+ 51 2409
* 5 3598
+ 51 301
* 17 3600
= 3601 1
+ 61 223
+ 5 3603
+ 17 3568
+ 227 25
= 3605 3606
+ 5 104
= 3574 3608
all 3609
spec 34 5 308
spec 3610 61 3611
spec 3607 223 3612
* 5 2409
+ 1133 3614
* 17 51
* 17 301
+ 3616 3617
= 3618 1
+ 5 3614
+ 17 3617
= 3621 25
= 3617 1
+ 56 223
+ 66 242
+ 1 242
= 3625 3626
= 67 224
spec 63 5 308
spec 3628 1 3629
refl 3624
law 3631
subst 3627 56 61 3630 3632
* 103 8
+ 126 1085
= 3634 3635
all 3636
spec 71 5 308
spec 3637 1 3638
spec 69 103 3639
subst 3623 3624 3603 3633 3640
refl 3620
law 3642
subst 3622 3614 3603 3641 3643
+ 1 3617
= 3618 3645
spec 53 5 308
refl 3615
law 3648
subst 3646 1133 5 3647 3649
subst 3619 3620 3604 3644 3650
+ 51 1
* 17 3652
+ 3616 67
= 3653 3654
spec 3637 51 3638
spec 3655 2409 3656
subst 3602 3615 3604 3651 3657
subst 3602 3604 3558 3613 3658
= 3553 67
= 3541 1
+ 103 3652
+ 51 5
+ 118 3663
= 3664 1
+ 51 104
+ 51 1089
= 3667 3652
+ 1 118
= 119 3669
spec 15 103 308
spec 3670 1 3671
refl 3666
law 3673
subst 3668 104 2409 3672 3674
+ 118 3652
+ 51 119
= 3676 3677
+ 284 8
+ 5 3474
= 3679 3680
all 3681
spec 34 103 308
spec 3682 51 3683
spec 3678 1 3684
subst 3665 3666 3598 3675 3685
= 3541 119
= 6 1
+ 1 51
spec 15 1 308
spec 14 51 3690
+ 5 51
= 1 3692
= 3692 1
+ 1 0
s 3695
+ 5 0
s 3697
= 3698 172
add0 1
law 3700
refl 3696
law 3702
subst 3699 3695 1 3701 3703
addS 1 0
law 3705
subst 3694 3696 172 3704 3706
refl 3689
law 3708
subst 3693 3689 172 3707 3709
subst 3688 3689 3652 3691 3710
subst 3687 172 3652 3711 3544
subst 3661 3662 3598 3686 3712
refl 3551
law 3714
subst 3660 3446 3598 3713 3715
subst 3597 3599 3558 3659 3716
refl 3552
law 3718
subst 3596 3551 3558 3717 3719
subst 3556 3559 3550 3594 3720
subst 3555 3552 3550 3721 3719
+ 61 5
+ 3723 3548
+ 227 17
+ 3725 1
= 3726 3606
spec 3590 5 3591
spec 3727 3548 3728
+ 3723 3448
+ 3725 3453
= 3731 3726
+ 3245 1
= 3733 3595
spec 15 246 308
spec 3734 223 3735
refl 3730
law 3737
subst 3732 3448 3548 3736 3738
+ 1 3453
= 3456 3740
= 212 1
* 5 3652
* 17 3663
= 3744 1
+ 5 61
= 25 42
spec 15 5 308
spec 3747 61 3748
+ 1133 56
+ 3616 66
= 3751 1
+ 5 56
+ 17 66
= 3754 25
refl 3753
law 3756
subst 3755 56 61 3630 3757
+ 1 66
= 3751 3759
refl 3750
law 3761
subst 3760 1133 5 3647 3762
subst 3752 3753 3746 3758 3763
spec 3655 1 3656
subst 3745 3750 3746 3764 3765
subst 3745 3746 3723 3749 3766
= 212 67
refl 200
law 3769
subst 3768 172 3652 3711 3770
subst 3742 3743 3723 3767 3771
subst 3741 200 3723 3772 3533
subst 3547 3730 3724 3739 3773
subst 3547 3724 3550 3729 3774
subst 3547 3550 3552 3722 3775
subst 3540 3446 118 3546 3776
mp 3452 3538 3777
intro 3778
+ 1085 242
= 3454 3780
= 3454 1
+ 17 246
+ 223 3783
+ 224 3784
* 17 3446
+ 3786 223
* 103 3541
+ 3788 242
= 1 3789
= 3789 1
+ 224 3783
+ 3792 223
+ 103 3245
+ 223 3794
+ 3795 242
= 3796 1
+ 3783 223
+ 224 3798
+ 3794 242
+ 223 3800
+ 223 1
= 3801 3802
= 3800 1
+ 17 3548
+ 103 3571
+ 242 104
= 3806 3807
+ 118 8
+ 5 119
= 3809 3810
all 3811
spec 34 17 308
spec 3812 223 3813
spec 3808 246 3814
+ 17 3448
+ 103 3453
= 3817 104
refl 3816
law 3819
subst 3818 3448 3548 3736 3820
+ 3794 1
+ 103 3733
= 3822 3823
+ 1089 1
= 3825 3809
all 3826
spec 23 17 308
spec 3827 246 3828
spec 3824 223 3829
subst 3804 3816 3805 3821 3830
subst 3804 3805 3784 3815 3831
refl 3799
law 3833
subst 3803 3798 3784 3832 3834
+ 3795 1
+ 223 3822
= 3836 3837
+ 242 5
+ 3839 1
+ 242 8
= 3840 3841
all 3842
spec 23 224 308
spec 3843 3783 3844
spec 3838 223 3845
subst 3797 3799 3785 3835 3846
= 3789 3626
= 3788 1
* 17 3598
* 103 3600
= 3851 1
+ 224 246
+ 17 3853
+ 103 3802
+ 223 104
= 3855 3856
spec 3812 224 3813
spec 3857 246 3858
* 17 2409
+ 3616 3860
* 103 51
* 103 301
+ 3862 3863
= 3864 1
+ 17 3860
+ 103 3863
= 3867 104
= 3863 1
+ 67 246
+ 126 3245
= 3871 3595
= 1085 226
spec 63 17 308
spec 3873 1 3874
refl 3870
law 3876
subst 3872 67 224 3875 3877
* 118 8
* 118 5
+ 3880 1086
= 3879 3881
all 3882
spec 71 17 308
spec 3883 1 3884
spec 3636 103 3885
subst 3869 3870 3853 3878 3886
refl 3866
law 3888
subst 3868 3860 3853 3887 3889
+ 1 3863
= 3864 3891
spec 53 17 308
refl 3861
law 3894
subst 3892 3616 17 3893 3895
subst 3865 3866 3854 3890 3896
* 103 3652
+ 3862 1085
= 3898 3899
spec 3883 51 3884
spec 3900 2409 3901
subst 3852 3861 3854 3897 3902
subst 3852 3854 3792 3859 3903
= 3788 1085
refl 3786
law 3906
subst 3905 3446 3598 3713 3907
subst 3849 3850 3792 3904 3908
refl 3787
law 3910
subst 3848 3786 3792 3909 3911
subst 3791 3793 3785 3847 3912
subst 3790 3787 3785 3913 3911
+ 224 17
+ 3915 3548
+ 223 103
+ 242 3245
+ 3917 3918
= 3919 1
+ 224 3805
+ 103 3918
+ 223 3922
= 3923 3802
refl 3921
law 3925
subst 3924 3805 3784 3815 3926
+ 3917 1
= 3928 3856
spec 3843 17 3844
spec 3929 3548 3930
subst 3920 3921 3785 3927 3931
+ 3915 3448
+ 3917 3453
= 3934 3928
refl 3933
law 3936
subst 3935 3448 3548 3736 3937
= 3454 3740
= 210 1
* 103 3663
= 3941 1
+ 17 224
= 104 2409
spec 15 17 308
spec 3944 224 3945
+ 3862 126
= 3947 1
+ 17 67
+ 103 126
= 3950 104
refl 3949
law 3952
subst 3951 67 224 3875 3953
+ 1 126
= 3947 3955
refl 3654
law 3957
subst 3956 3616 17 3893 3958
subst 3948 3949 3943 3954 3959
spec 3900 1 3901
subst 3942 3654 3943 3960 3961
subst 3942 3943 3915 3946 3962
= 210 1085
refl 199
law 3965
subst 3964 172 3652 3711 3966
subst 3940 3653 3915 3963 3967
subst 3939 199 3915 3968 3529
subst 3782 3933 3916 3938 3969
subst 3782 3916 3785 3932 3970
subst 3782 3785 3787 3914 3971
subst 3781 3446 118 3546 3972
mp 3450 3779 3973
intro 3974
+ 3237 5
= 1 3976
= 3976 1
+ 51 103
+ 3979 1
+ 51 118
+ 3981 5
= 3982 1
+ 3981 1
= 3984 3677
+ 3663 1
+ 51 8
= 3986 3987
all 3988
spec 23 51 308
spec 3989 103 3990
spec 3985 1 3991
subst 3983 3666 3598 3675 3992
= 3976 13
= 3237 1
+ 103 51
spec 3670 51 3671
+ 118 51
= 1 3998
= 3998 1
+ 103 0
s 4001
s 2471
= 4003 172
add0 103
law 4005
refl 4002
law 4007
subst 4004 4001 103 4006 4008
addS 103 0
law 4010
subst 4000 4002 236 4009 4011
refl 3996
law 4013
subst 3999 3996 236 4012 4014
subst 3995 3996 3979 3997 4015
refl 237
law 4017
subst 3994 236 3979 4016 4018
subst 3978 3980 3598 3993 4019
subst 3977 237 3598 4020 4018
subst 3661 3598 237 4021 3713
subst 3661 237 118 308 4022
mp 3447 3975 4023
mp 108 308 4024
intro 4025
gen 4026
mp 240 308 4027
intro 4028
dne 4029
intro 4030
intro 4031
gen 4032
gen 4033
gen 4034
gen 4035
mp 263 3445 4036
intro 4037
+ 423 3245
= 3291 4039
imp 4040 80
all 4041
imp 4042 80
= 3302 1037
imp 4044 80
all 4045
imp 4046 80
* 1 6
+ 3208 4048
= 4049 4039
spec 4045 4048 308
+ 1086 425
* 5 147
+ 4052 4053
+ 1085 427
= 4054 4055
+ 284 147
= 1 4057
refl 3541
law 4059
subst 4058 3541 284 308 4060
subst 2453 284 3541 4061 2462
* 118 4057
+ 4063 3351
+ 4064 4053
* 1 4057
+ 4066 427
= 4065 4067
= 1 103
= 1 1089
refl 104
law 4071
subst 4070 104 17 308 4072
refl 17
law 4074
subst 4069 17 104 4073 4075
* 1089 284
+ 4063 4077
+ 4078 4053
= 4079 1
+ 3245 3245
+ 103 4081
+ 223 4082
+ 3221 4083
+ 61 4084
+ 1 4085
* 104 3541
+ 4087 3245
* 1089 4057
+ 4089 427
= 1 4090
= 4090 1
+ 3221 3795
+ 61 4093
+ 1 4094
+ 4095 3245
+ 118 427
+ 242 4097
+ 421 4098
+ 227 4099
+ 5 4100
+ 4101 427
= 4102 1
+ 4094 3245
+ 1 4104
+ 4100 427
+ 5 4106
= 4107 8
= 4106 1
+ 4093 3245
+ 61 4110
+ 4099 427
+ 227 4112
= 4113 3568
= 4112 1
+ 3795 3245
+ 3221 4116
+ 4098 427
+ 421 4118
+ 421 1
= 4119 4120
= 4118 1
+ 3794 3245
+ 223 4123
+ 4097 427
+ 242 4125
= 4126 3571
+ 4097 1
+ 427 1
+ 118 4129
= 4128 4130
+ 284 5
+ 4132 1
= 4133 3679
all 4134
spec 23 103 308
spec 4135 3245 4136
spec 4131 3245 4137
refl 4124
law 4139
subst 4127 4123 4082 4138 4140
+ 4098 1
+ 242 4128
= 4142 4143
+ 425 5
+ 4145 1
+ 425 8
= 4146 4147
all 4148
spec 23 223 308
spec 4149 3794 4150
spec 4144 3245 4151
subst 4122 4124 4083 4141 4152
refl 4117
law 4154
subst 4121 4116 4083 4153 4155
+ 4099 1
+ 421 4142
= 4157 4158
+ 424 5
+ 4160 1
= 4161 860
all 4162
spec 23 3221 308
spec 4163 3795 4164
spec 4159 3245 4165
subst 4115 4117 4084 4156 4166
refl 4111
law 4168
subst 4114 4110 4084 4167 4169
+ 4100 1
+ 227 4157
= 4171 4172
spec 3590 4093 3591
spec 4173 3245 4174
subst 4109 4111 4085 4170 4175
refl 4105
law 4177
subst 4108 4104 4085 4176 4178
+ 4101 1
+ 5 4171
= 4180 4181
spec 22 4094 1961
spec 4182 3245 4183
subst 4103 4105 4086 4179 4184
+ 1 427
= 4090 4186
= 4089 1
* 2409 3600
+ 51 389
* 301 4190
= 4191 1
+ 61 3221
+ 1 4193
+ 4194 3795
+ 227 421
+ 5 4196
+ 4197 4098
= 4198 1
+ 4193 3795
+ 1 4200
+ 4196 4098
+ 5 4202
= 4203 8
+ 4196 1
+ 227 4120
= 4205 4206
spec 3590 3221 3591
spec 4207 3795 4208
refl 4201
law 4210
subst 4204 4200 4094 4209 4211
+ 4197 1
+ 5 4205
= 4213 4214
spec 22 4193 1961
spec 4215 3795 4216
subst 4199 4201 4095 4212 4217
* 1 3600
+ 4219 3851
* 5 4190
* 118 4190
+ 4221 4222
= 4223 1
+ 4194 3851
+ 4197 4222
= 4226 4213
= 4222 1
+ 223 3245
+ 103 4229
+ 118 3571
+ 242 119
= 4231 4232
spec 3682 223 3683
spec 4233 3245 4234
* 118 51
* 118 389
+ 4236 4237
= 4238 1
+ 118 4237
= 4240 119
= 4237 1
+ 124 427
= 4243 4186
= 1086 3221
spec 63 103 308
spec 4245 5 4246
refl 3871
law 4248
subst 4244 126 223 4247 4249
* 118 25
+ 124 1086
= 4251 4252
* 284 8
+ 340 1103
= 4254 4255
all 4256
spec 71 103 308
spec 4257 5 4258
spec 4253 118 4259
subst 4242 3871 4229 4250 4260
refl 3867
law 4262
subst 4241 3863 4229 4261 4263
+ 1 4237
= 4238 4265
spec 53 103 308
refl 3864
law 4268
subst 4266 3862 103 4267 4269
subst 4239 3867 4230 4264 4270
* 118 3652
+ 4236 1086
= 4272 4273
spec 4257 51 4258
spec 4274 301 4275
subst 4228 3864 4230 4271 4276
subst 4228 4230 3795 4235 4277
refl 4225
law 4279
subst 4227 3851 3795 4278 4280
+ 1 4222
= 4223 4282
= 4221 1
* 1 301
+ 52 4285
* 5 389
+ 1133 4287
= 4288 1
+ 1 4285
+ 5 4287
= 4291 8
* 5 25
+ 227 56
= 4293 4294
spec 71 1 308
spec 70 5 4296
spec 4295 118 4297
refl 4290
law 4299
subst 4292 4285 4193 4298 4300
+ 1 4287
= 4288 4302
refl 4286
law 4304
subst 4303 52 1 1251 4305
subst 4289 4290 4194 4301 4306
= 3743 3750
spec 70 51 4296
spec 4308 301 4309
subst 4284 4286 4194 4307 4310
refl 4220
law 4312
subst 4283 4219 4194 4311 4313
subst 4224 4225 4195 4281 4314
* 301 1
+ 56 1086
= 4316 4317
spec 76 103 1259
spec 4318 3600 4319
subst 4192 4220 4195 4315 4320
subst 4192 4195 4095 4218 4321
* 2409 3541
* 301 4057
= 4324 4316
= 4057 1
+ 51 17
+ 284 4327
= 4328 1
+ 284 17
+ 51 4330
= 4331 3652
+ 1 284
= 3474 4333
spec 15 118 308
spec 4334 5 4335
refl 3667
law 4337
subst 4332 1089 301 4336 4338
+ 284 3652
+ 51 3474
= 4340 4341
+ 282 8
+ 282 1
+ 5 4344
= 4343 4345
all 4346
spec 34 118 308
spec 4347 51 4348
spec 4342 5 4349
subst 4329 3667 3600 4339 4350
= 4057 3474
= 147 1
spec 3747 51 3748
+ 17 51
= 1 4355
= 4355 1
+ 17 0
s 4358
= 4359 172
add0 5
law 4361
refl 3698
law 4363
subst 4360 3697 5 4362 4364
addS 5 0
law 4366
subst 4357 3698 6 4365 4367
refl 3692
law 4369
subst 4356 3692 6 4368 4370
subst 4353 3692 3663 4354 4371
subst 4352 6 3663 4372 4060
subst 4326 3664 3600 4351 4373
refl 4323
law 4375
subst 4325 3541 3600 4374 4376
= 4089 4066
refl 4087
law 4379
subst 4378 104 2409 3672 4380
subst 4188 4323 4189 4377 4381
subst 4188 4189 4095 4322 4382
refl 4088
law 4384
subst 4187 4087 4095 4383 4385
subst 4092 4096 4086 4185 4386
subst 4091 4088 4086 4387 4385
+ 1 61
+ 4084 4389
+ 427 427
+ 118 4391
+ 242 4392
+ 421 4393
+ 5 227
+ 4394 4395
= 4396 1
+ 61 4083
+ 1 4398
+ 3221 4399
+ 227 4393
+ 5 4401
+ 421 4402
= 4403 1
+ 3221 4398
+ 1 4405
+ 421 4401
+ 5 4407
= 4408 8
+ 421 3568
= 4410 4206
all 862
spec 34 3221 308
spec 4412 61 4413
spec 4411 4083 4414
refl 4406
law 4416
subst 4409 4405 4085 4415 4417
+ 421 8
+ 5 4120
= 4419 4420
spec 4412 1 4413
spec 4421 4398 4422
subst 4404 4406 4086 4418 4423
+ 4083 4389
+ 3221 4425
+ 4393 4395
+ 421 4427
= 4428 4120
= 4427 1
+ 61 4082
+ 1 4431
+ 223 4432
+ 227 4392
+ 5 4434
+ 242 4435
= 4436 1
+ 223 4431
+ 1 4438
+ 242 4434
+ 5 4440
= 4441 8
+ 242 3568
+ 227 3571
= 4443 4444
+ 425 1
+ 5 4446
= 4147 4447
all 4448
spec 34 223 308
spec 4449 61 4450
spec 4445 4082 4451
refl 4439
law 4453
subst 4442 4438 4398 4452 4454
+ 5 3571
= 3841 4456
spec 4449 1 4450
spec 4457 4431 4458
subst 4437 4439 4399 4455 4459
+ 4082 4389
+ 223 4461
+ 4392 4395
+ 242 4463
= 4464 3571
= 4463 1
+ 61 4081
+ 1 4467
+ 103 4468
+ 227 4391
+ 5 4470
+ 118 4471
= 4472 1
+ 103 4467
+ 1 4474
+ 118 4470
+ 5 4476
= 4477 8
+ 118 3568
+ 227 119
= 4479 4480
spec 3682 61 3683
spec 4481 4081 4482
refl 4475
law 4484
subst 4478 4474 4431 4483 4485
spec 3682 1 3683
spec 3811 4467 4487
subst 4473 4475 4432 4486 4488
+ 4081 4389
+ 103 4490
+ 4391 4395
+ 118 4492
= 4493 119
= 4492 1
+ 61 3245
+ 1 4496
+ 3245 4497
+ 227 427
+ 5 4499
+ 427 4500
= 4501 1
+ 3245 4496
+ 1 4503
+ 427 4499
+ 5 4505
= 4506 8
+ 427 3568
+ 227 4129
= 4508 4509
all 682
spec 34 3245 308
spec 4511 61 4512
spec 4510 3245 4513
refl 4504
law 4515
subst 4507 4503 4467 4514 4516
+ 427 8
+ 5 4129
= 4518 4519
spec 4511 1 4512
spec 4520 4496 4521
subst 4502 4504 4468 4517 4522
+ 3245 4389
+ 3245 4524
+ 427 4395
+ 427 4526
= 4527 4129
= 4526 1
+ 3245 61
+ 1 4530
+ 427 227
+ 5 4532
= 4533 8
= 4129 4186
spec 15 3245 308
spec 4535 61 4536
refl 4531
law 4538
subst 4534 4530 4496 4537 4539
spec 4520 61 4521
subst 4529 4531 4497 4540 4541
refl 4525
law 4543
subst 4528 4524 4497 4542 4544
+ 4391 1
+ 427 4129
= 4546 4547
+ 453 5
+ 4549 1
= 4550 680
all 4551
spec 23 3245 308
spec 4552 3245 4553
spec 4548 4389 4554
subst 4495 4525 4498 4545 4555
subst 4495 4498 4468 4523 4556
refl 4491
law 4558
subst 4494 4490 4468 4557 4559
+ 4392 1
+ 118 4546
= 4561 4562
spec 4135 4081 4136
spec 4563 4389 4564
subst 4466 4491 4469 4560 4565
subst 4466 4469 4432 4489 4566
refl 4462
law 4568
subst 4465 4461 4432 4567 4569
+ 4393 1
+ 242 4561
= 4571 4572
spec 4149 4082 4150
spec 4573 4389 4574
subst 4430 4462 4433 4570 4575
subst 4430 4433 4399 4460 4576
refl 4426
law 4578
subst 4429 4425 4399 4577 4579
+ 4394 1
+ 421 4571
= 4581 4582
spec 4163 4083 4164
spec 4583 4389 4584
subst 4397 4426 4400 4580 4585
subst 4397 4400 4086 4424 4586
+ 4084 4048
+ 4394 4053
= 4589 4581
= 4053 1
* 1 3663
* 5 4327
= 4593 1
+ 52 61
+ 1133 227
+ 1 227
= 4596 4597
refl 4595
law 4599
subst 4598 52 1 1251 4600
spec 4308 5 4309
subst 4594 4595 4389 4601 4602
= 4053 56
refl 4048
law 4605
subst 4604 6 3663 4372 4606
subst 4591 4592 4389 4603 4607
refl 4588
law 4609
subst 4590 4048 4389 4608 4610
+ 1 4053
= 4079 4612
* 104 118
+ 3788 4614
= 4078 1
+ 3221 3245
+ 3795 4617
+ 4098 1046
= 4619 1
+ 3221 4082
+ 223 4621
+ 242 4120
+ 421 3571
= 4623 4624
spec 4449 3221 4450
spec 4625 4082 4626
+ 3794 4617
+ 223 4628
+ 4097 1046
+ 242 4630
= 4631 3571
= 4630 1
+ 3221 4081
+ 103 4634
+ 118 4120
+ 421 119
= 4636 4637
spec 3682 3221 3683
spec 4638 4081 4639
+ 3245 4617
+ 103 4641
+ 427 1046
+ 118 4643
= 4644 119
+ 427 4120
+ 421 4129
= 4646 4647
spec 4511 3221 4512
spec 4648 3245 4649
refl 4642
law 4651
subst 4645 4641 4634 4650 4652
spec 4131 4617 4137
subst 4633 4642 4635 4653 4654
subst 4633 4635 4621 4640 4655
refl 4629
law 4657
subst 4632 4628 4621 4656 4658
spec 4144 4617 4151
subst 4620 4629 4622 4659 4660
subst 4620 4622 4084 4627 4661
+ 3795 4614
+ 4098 4077
= 4664 4142
= 4077 1
* 2409 118
spec 4318 118 4319
= 4077 3351
refl 4614
law 4670
subst 4669 104 2409 3672 4671
subst 4666 4667 4617 4668 4672
refl 4663
law 4674
subst 4665 4614 4617 4673 4675
+ 1 4077
= 4078 4677
= 4063 1
= 4063 1086
refl 3788
law 4681
subst 4680 3541 3600 4374 4682
subst 4679 3851 3795 4278 4683
refl 4615
law 4685
subst 4678 3788 3795 4684 4686
subst 4616 4663 4618 4676 4687
subst 4616 4618 4084 4662 4688
+ 4615 4048
refl 4690
law 4691
subst 4613 4615 4084 4689 4692
subst 4080 4588 4390 4611 4693
subst 4080 4390 4086 4587 4694
subst 4080 4086 4088 4388 4695
subst 4068 104 17 4076 4696
subst 4056 3541 284 4062 4697
mp 4050 4051 4698
intro 4699
mp 4047 308 4700
intro 4701
gen 4702
mp 107 308 4703
intro 4704
dne 4705
intro 4706
mp 3447 4707 4023
mp 4043 308 4708
intro 4709
gen 4710
mp 240 308 4711
intro 4712
dne 4713
intro 4714
intro 4715
gen 4716
gen 4717
gen 4718
gen 4719
mp 257 4038 4720
intro 4721
imp 123 80
= 104 118
imp 4724 80
all 4725
imp 4726 80
imp 3420 80
+ 224 223
+ 227 226
= 4729 4730
spec 177 1 308
mp 171 4732 308
+ 118 172
= 4734 284
* 103 172
+ 4736 3918
+ 199 3918
= 4737 4738
= 4736 199
* 118 172
= 4741 4736
imp 4742 3341
* 284 172
= 4744 200
= 284 5
imp 4745 4746
all 4747
spec 208 103 308
spec 4748 17 4749
spec 4743 1 4750
= 3462 211
= 3461 210
imp 4752 4753
* 284 147
+ 4755 1
= 4756 8
= 4755 5
imp 4757 4758
all 4759
spec 40 4736 308
spec 4760 199 4761
spec 4754 3918 4762
mp 4739 4763 308
mp 4740 4751 4764
intro 4765
+ 425 427
+ 3461 4767
= 4768 1
* 103 4734
+ 242 4770
+ 284 6
* 118 4772
+ 425 4773
= 4774 1
* 17 4734
+ 3245 4776
* 103 4772
+ 427 4778
= 4779 1
+ 17 3918
+ 224 4781
+ 210 4767
= 1 4783
= 4783 1
+ 3915 3918
spec 3929 3918 3930
+ 1 4767
= 4783 4788
refl 4738
law 4790
subst 4789 199 3915 3968 4791
subst 4785 4786 4782 4787 4792
subst 4784 4738 4782 4793 4791
+ 224 3560
+ 3245 4795
+ 103 425
+ 223 4797
+ 427 4798
= 4799 1
+ 3245 3560
+ 224 4801
+ 427 4797
+ 223 4803
= 4804 3802
= 4803 1
+ 17 3453
+ 103 3521
= 4808 104
spec 4535 242 4536
refl 4807
law 4811
subst 4809 3453 3918 4810 4812
+ 427 104
+ 103 4129
= 4814 4815
spec 4511 17 4512
spec 4816 242 4817
subst 4806 4807 4781 4813 4818
refl 4802
law 4820
subst 4805 4801 4781 4819 4821
+ 427 3802
+ 223 4129
= 4823 4824
spec 4511 224 4512
spec 4825 3560 4826
subst 4800 4802 4782 4822 4827
= 4779 4129
= 4778 1
+ 51 3669
* 17 4831
+ 5 284
+ 51 4833
* 103 4834
= 4835 1
+ 224 242
+ 17 4837
spec 3857 242 3858
* 17 3669
+ 3616 4840
* 103 4833
+ 3862 4842
= 4843 1
+ 17 4840
+ 103 4842
= 4846 104
= 4842 1
+ 67 242
+ 126 425
+ 1 425
= 4850 4851
refl 4849
law 4853
subst 4852 67 224 3875 4854
spec 3636 118 3885
subst 4848 4849 4837 4855 4856
refl 4845
law 4858
subst 4847 4840 4837 4857 4859
+ 1 4842
= 4843 4861
refl 4841
law 4863
subst 4862 3616 17 3893 4864
subst 4844 4845 4838 4860 4865
spec 3900 3669 3901
subst 4836 4841 4838 4866 4867
subst 4836 4838 4795 4839 4868
= 4778 1085
= 4772 1
+ 284 3663
= 4872 1
+ 51 4132
= 4874 3652
spec 4334 1 4335
refl 3677
law 4877
subst 4875 119 3669 4876 4878
spec 4342 1 4349
subst 4873 3677 4831 4879 4880
= 4772 3474
refl 4734
law 4883
subst 4882 172 3652 3711 4884
subst 4871 3676 4831 4881 4885
refl 4776
law 4887
subst 4870 4734 4831 4886 4888
subst 4830 4832 4795 4869 4889
refl 4777
law 4891
subst 4829 4776 4795 4890 4892
subst 4780 4796 4782 4828 4893
subst 4780 4782 4738 4794 4894
+ 425 1086
+ 427 1085
= 4896 4897
= 1 4772
subst 4899 4734 284 308 4884
subst 4898 284 4734 4900 308
subst 4775 4777 4738 4895 4901
+ 242 3794
+ 226 4903
= 1 4774
+ 226 3794
+ 242 4906
+ 245 1
+ 425 4908
+ 245 4446
= 4909 4910
all 1306
spec 34 242 308
spec 4912 226 4913
spec 4911 3794 4914
= 4774 4446
= 4773 1
* 103 4831
* 118 4834
= 4919 1
+ 226 3245
+ 103 4921
+ 118 4908
+ 245 119
= 4923 4924
spec 3682 226 3683
spec 4925 3245 4926
* 103 3669
+ 3862 4928
* 118 4833
+ 4236 4930
= 4931 1
+ 103 4928
+ 118 4930
= 4934 119
= 4930 1
+ 1085 3245
+ 3880 427
= 4938 4186
spec 4245 1 4246
refl 4937
law 4941
subst 4939 1085 226 4940 4942
spec 4257 1 4258
spec 3882 118 4944
subst 4936 4937 4921 4943 4945
refl 4933
law 4947
subst 4935 4928 4921 4946 4948
+ 1 4930
= 4931 4950
refl 4929
law 4952
subst 4951 3862 103 4267 4953
subst 4932 4933 4922 4949 4954
spec 4274 3669 4275
subst 4920 4929 4922 4955 4956
subst 4920 4922 4906 4927 4957
= 4773 1086
refl 4770
law 4960
subst 4959 4734 4831 4886 4961
subst 4917 4918 4906 4958 4962
refl 4771
law 4964
subst 4916 4770 4906 4963 4965
subst 4775 4907 4904 4915 4966
subst 4905 4771 4904 4967 4965
+ 226 103
+ 4969 3918
+ 245 118
+ 4971 4767
= 4972 1
+ 226 3922
+ 118 4767
+ 245 4975
= 4976 4908
+ 118 4446
+ 425 119
= 4978 4979
spec 3682 242 3683
spec 4980 3245 4981
refl 4974
law 4983
subst 4977 3922 4903 4982 4984
+ 4971 1
= 4986 4924
+ 423 5
+ 4988 1
+ 423 8
= 4989 4990
all 4991
spec 23 226 308
spec 4992 103 4993
spec 4987 3918 4994
subst 4973 4974 4904 4985 4995
= 4768 4788
= 3461 1
* 118 3663
= 4999 1
+ 103 226
spec 3670 226 3671
+ 4236 3880
= 5003 1
+ 103 1085
+ 118 3880
= 5006 119
refl 5005
law 5008
subst 5007 1085 226 4940 5009
+ 1 3880
= 5003 5011
refl 3899
law 5013
subst 5012 3862 103 4267 5014
subst 5004 5005 5001 5010 5015
spec 4274 1 4275
subst 5000 3899 5001 5016 5017
subst 5000 5001 4969 5002 5018
= 3461 1086
refl 4736
law 5021
subst 5020 172 3652 3711 5022
subst 4998 3898 4969 5019 5023
refl 4737
law 5025
subst 4997 4736 4969 5024 5026
subst 4769 4970 4904 4996 5027
subst 4769 4904 4771 4968 5028
subst 4769 4771 4738 4902 5029
mp 4739 4766 5030
intro 5031
= 3474 282
= 1 6
subst 3225 5 172 308 3227
refl 172
law 5036
subst 5034 172 5 5035 5037
subst 5033 5 172 5038 308
mp 4735 5032 5039
mp 221 308 5040
intro 5041
gen 5042
mp 175 4733 5043
intro 5044
dne 5045
intro 5046
= 103 118
= 118 1
= 118 119
= 1 5
refl 1
law 5052
subst 5051 1 0 308 5053
= 1 2471
refl 4001
law 5056
subst 5055 4001 103 4006 5057
subst 5050 0 1 5054 5058
subst 5049 104 118 308 5059
mp 5048 308 5060
intro 5061
mp 171 5047 5062
mp 37 308 5063
intro 5064
gen 5065
mp 4726 308 5066
intro 5067
dne 5068
intro 5069
+ 223 242
= 5071 1
+ 246 245
= 1 5073
+ 246 1
+ 1 246
= 5075 5076
spec 15 227 308
spec 5077 226 5078
refl 4730
law 5080
subst 5074 4730 228 5079 5081
subst 3215 228 4730 5082 308
= 1 243
= 3571 3626
spec 15 223 308
spec 5085 224 5086
refl 225
law 5088
subst 5084 225 4729 5087 5089
subst 5072 225 4730 5083 5090
mp 4731 5070 5091
intro 5092
subst 4069 17 103 308 4075
mp 221 308 5094
intro 5095
mp 4728 5093 5096
intro 5097
= 3474 5
imp 5099 80
all 5100
imp 5101 80
imp 5102 80
= 8 284
imp 5104 80
all 5105
imp 5106 80
imp 5103 5107
spec 185 103 308
spec 5108 17 5109
mp 4723 5110 308
mp 4727 5098 5111
mp 95 308 5112
intro 5113
+ 284 172
= 5115 118
+ 425 423
+ 199 5117
+ 4736 5117
= 5118 5119
= 199 4736
= 4736 4741
imp 5122 5048
= 4741 200
= 118 5
imp 5124 5125
all 5126
spec 208 17 308
spec 5127 103 5128
spec 5123 1 5129
= 211 3462
= 210 3461
imp 5131 5132
= 3495 8
= 3486 5
imp 5134 5135
all 5136
spec 40 199 308
spec 5137 4736 5138
spec 5133 5117 5139
mp 5120 5140 308
mp 5121 5130 5141
subst 4069 17 103 5142 4075
intro 5143
+ 428 426
+ 210 5145
= 5146 1
* 17 5115
+ 425 5148
+ 282 6
* 103 5150
+ 428 5151
= 5152 1
* 103 5115
+ 423 5154
* 118 5150
+ 426 5156
= 5157 1
+ 423 4797
+ 226 5159
+ 3461 5145
= 1 5161
= 5161 1
+ 4969 1365
+ 4971 1368
= 5165 1
+ 103 1365
+ 226 5167
+ 118 1368
+ 245 5169
= 5170 4908
+ 118 510
+ 426 119
= 5172 5173
spec 3682 423 3683
spec 5174 425 5175
refl 5168
law 5177
subst 5171 5167 5159 5176 5178
spec 4987 1365 4994
subst 5166 5168 5160 5179 5180
+ 4969 5117
+ 4971 5145
= 5183 4986
= 519 1302
spec 15 425 308
spec 5185 423 5186
refl 5182
law 5188
subst 5184 5117 1365 5187 5189
+ 1 5145
= 5161 5191
refl 5119
law 5193
subst 5192 4736 4969 5024 5194
subst 5163 5182 5164 5190 5195
subst 5163 5164 5160 5181 5196
subst 5162 5119 5160 5197 5194
+ 226 4797
+ 423 5199
+ 426 4908
+ 245 510
= 5201 5202
spec 1292 226 1293
spec 5203 4797 5204
= 5157 510
= 5156 1
+ 51 4333
* 103 5208
+ 5 282
+ 51 5210
* 118 5211
= 5212 1
+ 226 425
+ 103 5214
spec 4925 425 4926
* 103 4333
+ 3862 5217
* 118 5210
+ 4236 5219
= 5220 1
+ 103 5217
+ 118 5219
= 5223 119
= 5219 1
+ 1085 425
+ 3880 428
= 5227 1302
refl 5226
law 5229
subst 5228 1085 226 4940 5230
spec 3882 284 4944
subst 5225 5226 5214 5231 5232
refl 5222
law 5234
subst 5224 5217 5214 5233 5235
+ 1 5219
= 5220 5237
refl 5218
law 5239
subst 5238 3862 103 4267 5240
subst 5221 5222 5215 5236 5241
spec 4274 4333 4275
subst 5213 5218 5215 5242 5243
subst 5213 5215 5199 5216 5244
= 5156 1086
= 5150 1
+ 282 3663
= 5248 1
+ 282 5
+ 51 5250
= 5251 3652
+ 1 282
= 4344 5253
spec 15 284 308
spec 5254 1 5255
refl 4341
law 5257
subst 5252 3474 4333 5256 5258
+ 282 3652
+ 51 4344
= 5260 5261
+ 287 8
+ 5 2292
= 5263 5264
all 5265
spec 34 284 308
spec 5266 51 5267
spec 5262 1 5268
subst 5249 4341 5208 5259 5269
= 5150 4344
refl 5115
law 5272
subst 5271 172 3652 3711 5273
subst 5247 4340 5208 5270 5274
refl 5154
law 5276
subst 5246 5115 5208 5275 5277
subst 5207 5209 5199 5245 5278
refl 5155
law 5280
subst 5206 5154 5199 5279 5281
subst 5158 5200 5160 5205 5282
subst 5158 5160 5119 5198 5283
+ 428 1085
+ 426 1086
= 5285 5286
= 1 5150
subst 5288 5115 118 308 5273
subst 5287 118 5115 5289 308
subst 5153 5155 5119 5284 5290
+ 17 1365
+ 224 5292
= 1 5152
+ 17 423
+ 224 5295
+ 425 5296
+ 103 426
+ 223 5298
+ 428 5299
= 5300 1
+ 425 5295
+ 224 5302
+ 428 5298
+ 223 5304
= 5305 3802
= 5304 1
+ 17 5117
+ 103 5145
= 5309 104
refl 5308
law 5311
subst 5310 5117 1365 5187 5312
+ 428 104
+ 103 519
= 5314 5315
spec 1310 17 1311
spec 5316 423 5317
subst 5307 5308 5292 5313 5318
refl 5303
law 5320
subst 5306 5302 5292 5319 5321
+ 428 3802
+ 223 519
= 5323 5324
spec 1310 224 1311
spec 5325 5295 5326
subst 5301 5303 5293 5322 5327
= 5152 519
= 5151 1
* 17 5208
* 103 5211
= 5332 1
+ 224 423
+ 17 5334
spec 3857 423 3858
* 17 4333
+ 3616 5337
* 103 5210
+ 3862 5339
= 5340 1
+ 17 5337
+ 103 5339
= 5343 104
= 5339 1
+ 67 423
+ 126 426
= 5347 1601
refl 5346
law 5349
subst 5348 67 224 3875 5350
spec 3636 284 3885
subst 5345 5346 5334 5351 5352
refl 5342
law 5354
subst 5344 5337 5334 5353 5355
+ 1 5339
= 5340 5357
refl 5338
law 5359
subst 5358 3616 17 3893 5360
subst 5341 5342 5335 5356 5361
spec 3900 4333 3901
subst 5333 5338 5335 5362 5363
subst 5333 5335 5296 5336 5364
= 5151 1085
refl 5148
law 5367
subst 5366 5115 5208 5275 5368
subst 5330 5331 5296 5365 5369
refl 5149
law 5371
subst 5329 5148 5296 5370 5372
subst 5153 5297 5293 5328 5373
subst 5294 5149 5293 5374 5372
+ 3915 1365
spec 3929 1365 3930
+ 3915 5117
+ 3917 5145
= 5379 3928
refl 5378
law 5381
subst 5380 5117 1365 5187 5382
= 5146 5191
refl 5118
law 5385
subst 5384 199 3915 3968 5386
subst 5147 5378 5376 5383 5387
subst 5147 5376 5293 5377 5388
subst 5147 5293 5149 5375 5389
subst 5147 5149 5119 5291 5390
mp 5120 5144 5391
intro 5392
= 4344 284
subst 5394 5 172 5038 308
mp 5116 5393 5395
mp 221 308 5396
intro 5397
gen 5398
mp 175 4733 5399
intro 5400
dne 5401
intro 5402
= 284 1
= 284 3474
subst 5405 0 1 5054 2478
subst 5404 119 103 308 5406
mp 3341 308 5407
intro 5408
mp 171 5403 5409
mp 37 308 5410
intro 5411
gen 5412
mp 122 308 5413
intro 5414
dne 5415
mp 95 308 5416
intro 5417
mp 4723 5114 5418
intro 5419
dne 5420
intro 5421
intro 5422
gen 5423
gen 5424
gen 5425
gen 5426
mp 235 4722 5427
intro 5428
imp 108 80
imp 3425 3407
spec 101 17 308
spec 5431 5 5432
imp 4740 221
spec 5127 5 5128
spec 5434 1 5435
+ 212 1
= 5437 210
imp 5438 80
all 5439
imp 5440 80
= 3495 5
imp 5442 80
all 5443
imp 5444 80
= 8 3486
imp 5446 80
all 5447
imp 5448 80
imp 5449 3940
imp 5445 5450
spec 193 199 308
spec 5451 200 5452
mp 216 5453 308
= 7 6
imp 5455 80
all 5456
imp 5457 80
= 25 103
imp 5459 80
all 5460
imp 5461 80
+ 3489 1
= 5463 3880
imp 5464 80
all 5465
imp 5466 80
imp 165 5467
imp 4727 5468
= 119 284
imp 5470 80
all 5471
imp 5472 80
= 125 340
imp 5474 80
all 5475
imp 5476 80
imp 99 5477
imp 5473 5478
all 5479
= 3474 103
imp 5481 80
all 5482
imp 5483 80
+ 334 1
= 5485 126
imp 5486 80
all 5487
imp 5488 80
imp 99 5489
imp 5484 5490
all 5491
all 5492
spec 135 5 308
spec 5493 17 5494
spec 5480 172 5495
spec 5469 172 5496
imp 3407 80
= 8 118
imp 5499 80
all 5500
imp 5501 80
imp 5498 5502
spec 185 17 308
spec 5503 5 5504
mp 5430 5505 308
mp 5462 5497 5506
spec 83 172 308
mp 5458 5507 5508
mp 5441 5454 5509
mp 201 5436 5510
mp 37 5433 5511
mp 108 308 5512
intro 5513
mp 108 308 308
intro 5515
mp 5430 5514 5516
intro 5517
dne 5518
intro 5519
gen 5520
gen 5521
gen 5522
mp 220 5429 5523
intro 5524
= 200 199
imp 5121 3420
imp 4727 5527
= 4736 200
= 103 5
imp 5529 5530
imp 3403 5531
all 5532
spec 205 5 308
spec 5533 17 5534
spec 5528 1 5535
mp 5462 5536 5506
= 1 210
subst 5538 199 200 308 3966
mp 5526 5537 5539
subst 3225 5 17 5540 3227
mp 37 308 5541
intro 5542
imp 123 5434
imp 3478 5126
all 5545
spec 205 17 308
spec 5546 5 5547
spec 5544 1 5548
mp 108 5549 308
mp 201 5550 308
mp 37 308 5551
intro 5552
mp 5430 5543 5553
intro 5554
dne 5555
intro 5556
gen 5557
gen 5558
gen 5559
mp 209 5525 5560
intro 5561
= 4048 0
subst 5049 104 17 308 5059
intro 5564
+ 61 1
= 5566 0
= 3568 0
imp 5568 170
spec 197 61 308
spec 5569 1 5570
+ 227 5
= 5572 1
= 1 4053
mulS 1 5
law 5575
subst 5574 4048 5566 5576 4606
subst 5573 4048 0 308 5577
mp 5567 5571 5578
mp 170 5565 5579
intro 5580
+ 210 4048
+ 210 0
= 5582 5583
= 4612 3695
= 4053 0
imp 5585 5586
* 17 236
+ 1 5588
= 5589 13
= 5588 5
imp 5590 5591
all 5592
spec 46 4048 308
spec 5593 0 5594
spec 5587 210 5595
+ 3486 4053
= 5597 1
* 104 6
* 1089 147
= 5600 1
= 3489 1
+ 3486 0
= 1 5603
add0 210
law 5605
refl 5583
law 5607
subst 5604 5583 210 5606 5608
= 1 3486
refl 210
law 5611
subst 5610 210 212 308 5612
subst 5602 210 5583 5609 5613
* 1 147
= 5600 5615
refl 5599
law 5617
subst 5616 104 17 308 5618
subst 5601 212 5583 5614 5619
+ 61 3917
+ 1 5621
= 1 5600
* 2409 3663
* 301 4327
= 5625 1
+ 4389 3917
+ 4395 1
+ 5 3568
= 5628 5629
spec 22 61 1961
spec 5630 3917 5631
+ 4592 3941
* 118 4327
+ 4593 5634
= 5635 1
+ 4389 3941
+ 4395 5634
= 5638 5628
= 5634 1
+ 103 223
spec 3670 223 3671
+ 4236 124
= 5643 1
+ 118 124
= 5645 119
refl 3950
law 5647
subst 5646 126 223 4247 5648
+ 1 124
= 5643 5650
refl 3947
law 5652
subst 5651 3862 103 4267 5653
subst 5644 3950 5641 5649 5654
spec 4274 5 4275
subst 5640 3947 5641 5655 5656
subst 5640 5641 3917 5642 5657
refl 5637
law 5659
subst 5639 3941 3917 5658 5660
+ 1 5634
= 5635 5662
refl 5633
law 5664
subst 5663 4592 4389 4603 5665
subst 5636 5637 5627 5661 5666
spec 4318 3663 4319
subst 5626 5633 5627 5667 5668
subst 5626 5627 5622 5632 5669
* 2409 6
* 301 147
= 5672 4316
refl 5671
law 5674
subst 5673 6 3663 4372 5675
subst 5616 104 2409 3672 5618
subst 5601 5671 5624 5676 5677
subst 5601 5624 5622 5670 5678
subst 5623 5599 5622 5679 5618
+ 3917 4389
+ 242 118
+ 5682 4395
= 5683 1
+ 61 103
+ 1 5685
+ 223 5686
+ 227 118
+ 5 5688
+ 242 5689
= 5690 1
+ 223 5685
+ 1 5692
+ 242 5688
+ 5 5694
= 5695 8
spec 4445 103 4451
refl 5693
law 5698
subst 5696 5692 5621 5697 5699
spec 4457 5685 4458
subst 5691 5693 5622 5700 5701
+ 103 4389
+ 223 5703
+ 118 4395
+ 242 5705
= 5706 3571
= 5705 1
+ 103 61
+ 1 5709
+ 118 227
+ 5 5711
= 5712 8
spec 3670 61 3671
refl 5710
law 5715
subst 5713 5709 5685 5714 5716
spec 3811 61 4487
subst 5708 5710 5686 5717 5718
refl 5704
law 5720
subst 5707 5703 5686 5719 5721
+ 5682 1
= 5723 4232
spec 4149 103 4150
spec 5724 4389 5725
subst 5684 5704 5687 5722 5726
subst 5684 5687 5622 5702 5727
+ 3917 4048
+ 5682 4053
= 5730 5723
refl 5729
law 5732
subst 5731 4048 4389 4608 5733
= 5597 4612
= 3486 1
= 3486 1086
subst 5737 6 3663 4372 5612
subst 5736 3941 3917 5658 5738
refl 5582
law 5740
subst 5735 210 3917 5739 5741
subst 5598 5729 5681 5734 5742
subst 5598 5681 5622 5728 5743
subst 5598 5622 5599 5680 5744
subst 5598 5599 5583 5620 5745
mp 5584 5596 5746
mp 5563 5581 5747
mp 221 308 5748
intro 5749
gen 5750
mp 107 308 5751
intro 5752
dne 5753
intro 5754
intro 5755
gen 5756
gen 5757
gen 5758
mp 206 5562 5759
intro 5760
+ 5 172
= 5762 0
= 172 0
imp 5763 5764
imp 196 5765
all 5766
= 3695 0
= 0 0
imp 5768 5769
ind 196
refl 0
law 5772
intro 5773
mp 5770 5771 5774
= 9 0
nz 8
law 5777
s 18
= 5779 1
+ 17 6
= 1 5781
addS 5 1
law 5783
refl 5762
law 5785
subst 5782 5762 9 5784 5786
subst 5780 5762 0 308 5787
mp 5776 5778 5788
intro 5789
dne 5790
intro 5791
intro 5792
gen 5793
mp 5767 5775 5794
gen 5795
mp 198 5761 5796
intro 5797
= 148 17
imp 5799 80
all 5800
imp 5801 80
spec 160 5 308
= 237 17
imp 5804 80
all 5805
imp 5806 80
imp 99 3202
imp 5807 5808
= 3238 17
imp 5810 80
all 5811
imp 5812 80
imp 99 3424
imp 5813 5814
all 5815
spec 116 6 308
spec 5816 1 5817
spec 5809 5 5818
mp 166 3207 308
mp 165 5819 5820
mp 183 5821 308
mp 5802 5803 5822
intro 5823
dne 5824
intro 5825
intro 5826
gen 5827
gen 5828
mp 194 5798 5829
intro 5830
= 3238 103
imp 5832 80
all 5833
imp 5834 80
spec 5833 1 308
+ 118 17
= 1 5837
refl 137
law 5839
subst 5838 137 17 308 5840
subst 4069 17 137 5841 4075
= 3976 119
subst 3542 3446 3598 3713 3544
subst 3978 3598 3446 5844 4020
subst 5843 172 5 5035 5845
subst 3978 137 17 5842 5846
mp 5804 5836 5847
intro 5848
mp 5835 308 5849
intro 5850
gen 5851
mp 175 4733 5852
intro 5853
dne 5854
mp 5807 308 5855
intro 5856
= 103 104
= 1 4001
add0 17
law 5860
refl 4358
law 5862
subst 5859 4358 17 5861 5863
subst 5858 0 1 5054 5864
subst 3425 25 5 308 5865
mp 37 308 5866
intro 5867
dne 5868
mp 5807 308 5869
intro 5870
mp 171 5857 5871
intro 5872
dne 5873
mp 5807 308 5874
intro 5875
gen 5876
mp 98 308 5877
intro 5878
dne 5879
intro 5880
intro 5881
gen 5882
gen 5883
mp 190 5831 5884
intro 5885
imp 165 80
= 8 147
imp 5888 80
all 5889
imp 5890 80
imp 5887 5891
all 5892
imp 185 5893
all 5894
imp 88 80
imp 195 80
all 5897
imp 5898 80
imp 5896 5899
all 5900
ind 185
spec 88 1 308
mp 88 308 5903
intro 5904
dne 5905
intro 5906
gen 5907
mp 5901 5902 5908
= 25 236
imp 5910 80
all 5911
imp 5912 80
= 8 3237
imp 5914 80
all 5915
imp 5916 80
= 8 103
imp 5918 80
all 5919
imp 5920 80
spec 154 1 308
spec 153 17 5922
imp 112 80
spec 5503 1 308
= 3238 6
imp 5926 80
all 5927
imp 5928 80
imp 3407 5929
spec 154 17 308
spec 5930 1 5931
mp 112 5932 308
subst 3424 172 5 5035 5933
mp 5807 308 5934
intro 5935
mp 5924 5925 5936
mp 5921 5923 5937
subst 5917 172 5 5035 5938
mp 5913 308 5939
intro 5940
gen 5941
mp 175 4733 5942
intro 5943
dne 5944
mp 5891 308 5945
intro 5946
= 8 236
imp 5948 80
all 5949
imp 5950 80
spec 88 6 308
subst 5951 0 1 5054 5952
mp 5891 308 5953
intro 5954
mp 171 5947 5955
intro 5956
dne 5957
intro 5958
gen 5959
intro 5960
gen 5961
mp 5895 5909 5962
mp 186 5886 5963
intro 5964
imp 5764 80
= 6 172
imp 5967 80
all 5968
imp 5969 80
imp 5966 5970
imp 177 5971
all 5972
imp 5769 80
= 0 172
imp 5975 80
all 5976
imp 5977 80
imp 5974 5978
ind 177
mp 5769 308 5773
intro 5981
dne 5982
intro 5983
mp 5979 5980 5984
= 172 172
spec 5968 1 308
mp 5986 5987 5037
intro 5988
intro 5989
intro 5990
gen 5991
mp 5973 5985 5992
mp 178 5965 5993
intro 5994
mp 165 5819 308
spec 101 1 308
spec 100 5 5997
mp 5051 5998 3228
mp 183 5996 5999
mp 5802 5803 6000
intro 6001
intro 6002
gen 6003
gen 6004
mp 169 5995 6005
intro 6006
nz 1
law 6008
= 5762 3697
+ 1 6
= 6011 3695
= 6 0
imp 6012 6013
+ 1 147
= 6015 13
= 147 5
imp 6016 6017
all 6018
spec 46 172 308
spec 6019 0 6020
spec 6014 5 6021
= 5781 1
+ 147 5
= 6024 1
= 1 4358
refl 3697
law 6027
subst 6026 3697 5 4362 6028
subst 6025 5 3697 6029 308
+ 51 13
= 1 6024
+ 4327 5
= 6033 1
+ 51 18
= 6035 3652
spec 3747 1 3748
refl 3987
law 6038
subst 6036 8 13 6037 6039
+ 4327 1
+ 51 25
= 6041 6042
spec 3989 5 3990
spec 6043 1 6044
subst 6034 3987 6031 6040 6045
= 6024 13
refl 7
law 6048
subst 6047 6 3663 4372 6049
subst 6025 3986 6031 6046 6050
subst 6032 7 6031 6051 6049
+ 5 3652
+ 17 3663
= 6054 1
+ 17 3652
= 6056 6042
spec 3610 51 3611
spec 6057 1 6058
subst 6055 3987 6031 6040 6059
= 5781 25
subst 6061 172 3652 3711 5786
subst 6023 6053 6031 6060 6062
subst 6023 6031 7 6052 6063
subst 6023 7 3697 6030 6064
mp 6010 6022 6065
mp 5764 6009 6066
mp 80 308 6067
intro 6068
gen 6069
mp 158 308 6070
intro 6071
dne 6072
intro 6073
gen 6074
mp 161 6007 6075
intro 6076
= 237 147
imp 6078 80
all 6079
imp 6080 80
spec 6079 1 308
+ 236 5
= 6083 172
= 1 137
refl 25
law 6086
subst 6085 25 5 308 6087
subst 3225 5 25 6088 3227
= 6083 1
+ 51 42
s 25
s 137
= 1 6093
= 6093 1
+ 42 51
+ 5 103
+ 6097 51
= 6098 1
+ 1 4327
= 6053 3987
spec 34 1 308
spec 33 51 6102
spec 6101 17 6103
+ 1 4355
+ 5 3996
= 6106 8
spec 3944 51 3945
refl 6105
law 6109
subst 6107 4355 4327 6108 6110
+ 6097 1
= 6112 3608
spec 22 17 1961
spec 6113 51 6114
subst 6099 6105 6100 6111 6115
subst 6099 6100 6091 6104 6116
s 42
= 1 6098
+ 42 0
s 6120
+ 6097 0
s 6122
= 6123 172
add0 42
law 6125
refl 6121
law 6127
subst 6124 6120 42 6126 6128
addS 42 0
law 6130
subst 6099 6121 6118 6129 6131
refl 6096
law 6133
subst 6119 6096 6118 6132 6134
= 6093 172
spec 3944 1 3945
refl 6092
law 6138
subst 6136 25 42 6137 6139
subst 6095 6118 6096 6135 6140
subst 6095 6096 6091 6117 6141
subst 6094 6092 6091 6142 6139
+ 3979 5
= 6144 1
+ 51 137
= 6146 3652
refl 6042
law 6148
subst 6147 25 42 6137 6149
= 3980 3666
spec 3989 17 3990
spec 6151 1 6152
subst 6145 6042 6091 6150 6153
= 6083 13
= 236 1
= 1 3996
= 3996 1
= 4002 172
refl 4359
law 6160
subst 6159 4358 17 5861 6161
addS 17 0
law 6163
subst 6158 4359 147 6162 6164
refl 4355
law 6166
subst 6157 4355 147 6165 6167
subst 6156 4355 4327 6108 6168
refl 148
law 6170
subst 6155 147 4327 6169 6171
subst 6090 6041 6091 6154 6172
subst 6090 6091 6092 6143 6173
subst 6084 25 5 6089 6174
mp 149 6082 6175
intro 6176
mp 6081 308 6177
intro 6178
gen 6179
mp 98 308 6180
intro 6181
dne 6182
intro 6183
gen 6184
gen 6185
mp 155 6077 6186
intro 6187
spec 121 1 308
+ 104 5
= 6190 18
= 3825 104
= 1089 103
imp 6192 6193
+ 4330 1
= 6195 8
= 4330 5
imp 6196 6197
all 6198
spec 40 104 308
spec 6199 17 6200
spec 6194 5 6201
+ 1089 17
= 6203 1
+ 1 6097
+ 5837 5
= 1 6206
= 6206 1
+ 17 118
+ 6209 5
= 6210 1
+ 5 2409
spec 3610 1 3611
spec 32 103 6213
+ 17 1089
= 6215 25
refl 3608
law 6217
subst 6216 104 2409 3672 6218
+ 6209 1
+ 17 119
= 6220 6221
spec 3576 103 3577
spec 6222 1 6223
subst 6211 3608 6212 6219 6224
subst 6211 6212 6205 6214 6225
= 6206 13
spec 3670 5 3671
refl 138
law 6229
subst 6227 137 6097 6228 6230
subst 6208 6112 6205 6226 6231
subst 6207 138 6205 6232 6230
+ 2409 5
+ 301 17
= 6235 1
+ 1 137
+ 5 5837
= 6238 8
refl 6237
law 6240
subst 6239 137 6097 6228 6241
+ 301 1
= 6243 3810
spec 22 103 1961
spec 6244 5 6245
subst 6236 6237 6205 6242 6246
= 6203 42
refl 6190
law 6249
subst 6248 104 2409 3672 6250
subst 6204 6234 6205 6247 6251
subst 6204 6205 138 6233 6252
subst 6204 138 18 308 6253
mp 6191 6202 6254
mp 105 6189 6255
intro 6256
mp 123 308 6257
intro 6258
gen 6259
mp 141 308 6260
intro 6261
dne 6262
intro 6263
gen 6264
gen 6265
gen 6266
mp 146 6188 6267
intro 6268
+ 285 1
= 6270 124
imp 6271 80
all 6272
imp 6273 80
+ 283 1
= 6275 285
imp 6276 80
all 6277
imp 6278 80
+ 223 1086
+ 285 6280
= 6281 124
spec 6277 6280 308
+ 242 61
+ 283 6284
= 6285 226
+ 282 17
= 1 6287
refl 4132
law 6289
subst 6288 4132 118 308 6290
subst 2472 118 4132 6291 2480
* 6287 5
+ 242 6293
+ 283 6294
* 6287 1
= 6295 6296
= 6295 1
+ 223 425
+ 3351 6299
+ 61 6300
* 4132 104
* 6287 1089
= 1 6303
= 6303 1
* 4833 2409
+ 17 282
* 6307 301
= 6308 1
+ 3351 425
+ 3603 6310
+ 227 242
+ 6312 1366
= 6313 1
+ 223 6310
+ 61 6315
+ 242 1366
+ 227 6317
= 6318 3568
+ 422 1
+ 242 6320
+ 422 3571
= 6321 6322
spec 4449 3351 4450
spec 6323 425 6324
refl 6316
law 6326
subst 6319 6315 6300 6325 6327
+ 6312 1
= 6329 4444
spec 3590 223 3591
spec 6330 6310 6331
subst 6314 6316 6301 6328 6332
* 284 2409
+ 3614 6334
* 282 301
+ 3617 6336
= 6337 1
+ 3603 6334
+ 6312 6336
= 6340 6329
= 6336 1
+ 1103 285
+ 335 283
= 6344 1
+ 3351 285
+ 422 283
= 6347 6320
refl 6346
law 6349
subst 6348 285 425 2321 6350
= 6344 2325
spec 1543 1 1544
refl 6343
law 6354
subst 6352 1103 3351 6353 6355
subst 6345 6346 6310 6351 6356
* 282 8
+ 335 1541
= 6358 6359
* 287 8
* 287 5
+ 6362 1551
= 6361 6363
all 6364
spec 71 284 308
spec 6365 1 6366
spec 6360 103 6367
subst 6342 6343 6310 6357 6368
refl 6339
law 6370
subst 6341 6334 6310 6369 6371
+ 1 6336
= 6337 6373
refl 6335
law 6375
subst 6374 3614 3603 3641 6376
subst 6338 6339 6311 6372 6377
* 6307 1
+ 67 1541
= 6379 6380
spec 1109 284 1110
spec 6381 2409 6382
subst 6309 6335 6311 6378 6383
subst 6309 6311 6301 6333 6384
* 4833 104
* 6307 1089
= 6387 6379
refl 6386
law 6389
subst 6388 104 2409 3672 6390
* 1 1089
= 6303 6392
spec 5254 5 5255
refl 6302
law 6395
subst 6393 4132 4833 6394 6396
subst 6305 6386 6306 6391 6397
subst 6305 6306 6301 6385 6398
subst 6304 6302 6301 6399 6396
+ 3351 223
+ 61 6401
+ 425 6402
+ 422 242
+ 227 6404
+ 428 6405
= 6406 1
+ 425 6401
+ 61 6408
+ 428 6404
+ 227 6410
= 6411 3568
= 6410 1
+ 425 223
+ 3351 6414
+ 428 242
+ 422 6416
= 6417 6320
spec 5185 223 5186
refl 6415
law 6420
subst 6418 6414 6299 6419 6421
+ 428 6320
+ 422 519
= 6423 6424
spec 1310 3351 1311
spec 6425 223 6426
subst 6413 6415 6300 6422 6427
refl 6409
law 6429
subst 6412 6408 6300 6428 6430
+ 428 3568
+ 227 519
= 6432 6433
spec 1310 61 1311
spec 6434 6401 6435
subst 6407 6409 6301 6431 6436
* 4132 1
+ 223 6438
+ 425 6439
+ 428 6294
= 6441 519
= 6294 1
+ 61 3351
+ 223 6444
+ 227 422
+ 242 6446
= 6447 1
+ 223 3351
+ 61 6449
+ 242 422
+ 227 6451
= 6452 3568
spec 5085 3351 5086
refl 6450
law 6455
subst 6453 6449 6401 6454 6456
spec 4445 3351 4451
subst 6448 6450 6402 6457 6458
= 6294 3571
= 6293 1
* 4833 1
* 6307 5
= 6463 1
+ 56 1103
+ 66 335
= 6466 1
+ 61 1103
+ 227 335
= 6469 3568
refl 6468
law 6471
subst 6470 1103 3351 6353 6472
+ 1 335
= 6466 6474
refl 6465
law 6476
subst 6475 56 61 3630 6477
subst 6467 6468 6444 6473 6478
spec 6381 1 6382
subst 6464 6465 6444 6479 6480
= 6293 61
refl 6438
law 6483
subst 6482 4132 4833 6394 6484
subst 6461 6462 6444 6481 6485
refl 6439
law 6487
subst 6460 6438 6444 6486 6488
subst 6443 6445 6402 6459 6489
refl 6440
law 6491
subst 6442 6439 6402 6490 6492
+ 1 6294
= 6295 6494
+ 285 6439
refl 6496
law 6497
subst 6495 285 425 2321 6498
subst 6298 6440 6403 6493 6499
subst 6298 6403 6301 6437 6500
subst 6298 6301 6302 6400 6501
subst 6297 104 17 4076 6502
subst 6286 4132 118 6292 6503
mp 6282 6283 6504
intro 6505
mp 6279 308 6506
intro 6507
gen 6508
mp 107 308 6509
intro 6510
dne 6511
mp 6274 308 6512
intro 6513
gen 6514
mp 122 308 6515
intro 6516
dne 6517
intro 6518
intro 6519
gen 6520
gen 6521
gen 6522
gen 6523
mp 136 6269 6524
intro 6525
= 3809 17
spec 5482 8 308
+ 284 18
= 6529 1
= 6529 13
= 1 4330
refl 1089
law 6533
subst 6532 1089 103 308 6534
subst 3431 103 1089 6535 3433
+ 1 301
+ 4330 5
= 1 6538
= 6538 1
+ 389 5
= 6541 1
+ 5 3669
spec 32 118 6213
+ 17 4132
= 6545 25
refl 3810
law 6547
subst 6546 119 3669 4876 6548
+ 389 1
+ 17 3474
= 6550 6551
spec 3576 118 3577
spec 6552 1 6553
subst 6542 3810 6543 6549 6554
subst 6542 6543 6537 6544 6555
= 6538 13
refl 3825
law 6558
subst 6557 1089 301 4336 6559
subst 6540 6243 6537 6556 6560
subst 6539 3825 6537 6561 6559
+ 118 13
+ 284 2428
= 6564 1
+ 1 1089
+ 5 4330
= 6567 8
refl 6566
law 6569
subst 6568 1089 301 4336 6570
spec 4347 1 4348
spec 3681 5 6572
subst 6565 6566 6537 6571 6573
= 6529 3474
refl 3809
law 6576
subst 6575 8 13 6037 6577
subst 6530 6563 6537 6574 6578
subst 6530 6537 3825 6562 6579
subst 6531 1089 103 6536 6580
subst 6530 104 17 4076 6581
mp 6527 6528 6582
intro 6583
mp 5484 308 6584
intro 6585
gen 6586
mp 107 308 6587
intro 6588
dne 6589
mp 3403 308 6590
intro 6591
gen 6592
mp 107 308 6593
intro 6594
dne 6595
intro 6596
intro 6597
gen 6598
gen 6599
gen 6600
mp 117 6526 6601
intro 6602
= 3697 1
spec 97 0 308
= 4358 1
subst 6606 5 1 308 4362
mp 6604 6605 6607
intro 6608
intro 6609
gen 6610
gen 6611
mp 102 6603 6612
intro 6613
= 3689 172
spec 91 51 308
subst 5034 172 3652 3711 5037
subst 3694 3652 172 6617 3691
mp 6615 6616 6618
intro 6619
gen 6620
mp 94 6614 6621
intro 6622
spec 86 1 308
spec 3 1 308
mp 3 6624 6625
intro 6626
gen 6627
mp 89 6623 6628
intro 6629
= 3695 1
spec 81 0 308
mp 6631 6632 3701
intro 6633
gen 6634
mp 84 6630 6635
intro 6636
+ 103 17
* 6638 5
= 6639 1
* 1 18
* 5 6638
= 6642 1
+ 224 61
+ 223 227
= 6645 1
+ 67 61
+ 126 227
+ 126 1
= 6648 6649
spec 63 1 308
spec 62 5 6651
refl 6647
law 6653
subst 6650 61 56 6652 6654
= 6645 4597
spec 62 17 6651
refl 6644
law 6658
subst 6656 224 67 6657 6659
subst 6646 6647 74 6655 6660
* 5 104
+ 223 56
= 6662 6663
spec 70 17 4296
spec 6664 5 6665
subst 6643 6644 74 6661 6666
* 6638 1
* 1 6638
= 6668 6669
spec 63 18 308
spec 6670 1 6671
subst 6640 6641 74 6667 6672
gen 6673
gen 6674
gen 6675
mp 78 6637 6676
intro 6677
* 17 5762
+ 66 199
= 6679 6680
imp 69 6681
all 6682
* 5 3695
* 5 0
+ 56 6685
= 6684 6686
ind 69
* 17 3697
= 6689 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 6693 6694
* 17 0
= 1 6696
mul0 5
law 6698
refl 6685
law 6700
subst 6697 6685 0 6699 6701
refl 6692
law 6703
subst 6695 0 6685 6702 6704
= 1 6693
add0 56
law 6707
subst 6706 6692 56 6708 6704
subst 6691 6692 6686 6705 6709
= 6689 67
refl 6684
law 6712
subst 6711 3695 1 3701 6713
subst 6690 56 6686 6710 6714
mp 6687 6688 6715
* 103 5781
= 6717 1
* 17 9
* 103 5779
= 6720 1
+ 65 17
* 103 18
+ 6723 103
= 6724 1
+ 68 17
* 103 17
+ 6727 126
+ 6728 103
= 6729 1
+ 67 17
+ 66 6731
+ 126 103
+ 6727 6733
+ 6727 1
= 6734 6735
mulS 17 1
law 6737
subst 5538 199 6731 6738 3966
refl 6732
law 6740
subst 6736 6731 199 6739 6741
+ 6728 1
+ 6727 6649
= 6743 6744
* 118 103
+ 6746 5
+ 6747 1
+ 6746 8
= 6748 6749
all 6750
spec 23 66 308
spec 6751 67 6752
spec 6745 17 6753
subst 6730 6732 6680 6742 6754
= 6724 2409
refl 6722
law 6757
subst 6756 65 68 308 6758
subst 6725 6726 6680 6755 6759
mulS 17 8
law 6761
subst 6721 6722 6680 6760 6762
= 6717 1085
refl 6679
law 6765
subst 6764 5762 9 5784 6766
subst 6718 6719 6680 6763 6767
intro 6768
gen 6769
mp 6683 6716 6770
gen 6771
gen 6772
mp 72 6678 6773
intro 6774
* 172 5
= 200 6776
imp 62 6777
all 6778
= 1043 48
ind 62
= 6685 1
* 0 5
= 1 6783
spec 49 1 308
refl 48
law 6786
subst 6784 48 0 6785 6787
mul0 1
law 6789
subst 6782 0 48 6788 6790
mp 6780 6781 6791
+ 56 5
+ 66 17
= 6794 1
* 6 17
= 1 6796
spec 59 1 308
spec 58 5 6798
refl 6776
law 6800
subst 6797 6776 3723 6799 6801
= 6794 42
refl 6793
law 6804
subst 6803 56 61 308 6805
subst 6795 3723 6776 6802 6806
mulS 5 1
law 6808
subst 3742 6793 6776 6807 6809
intro 6810
gen 6811
mp 6779 6792 6812
gen 6813
mp 64 6775 6814
intro 6815
* 6 172
+ 200 172
= 6817 6818
imp 58 6819
all 6820
* 172 0
+ 1043 0
= 6822 6823
ind 58
* 6 0
= 6826 1
= 0 1
+ 6685 0
= 1 6829
add0 1043
law 6831
refl 6823
law 6833
subst 6830 6823 1043 6832 6834
= 1 6685
refl 1043
law 6837
subst 6836 1043 0 6790 6838
subst 6828 1043 6823 6835 6839
mul0 172
law 6841
subst 6827 0 6823 6840 6842
mp 6824 6825 6843
* 147 6
= 6845 1
+ 55 6
* 147 5
+ 6848 147
= 6849 1
+ 57 6
+ 66 5
+ 6852 147
= 6853 1
+ 57 5
s 6855
+ 6852 17
s 6857
= 6858 1
+ 6793 1
s 6860
+ 6794 5
s 6862
= 6863 1
+ 6793 172
+ 6794 6
= 6866 6011
= 1 212
subst 6868 200 6793 6809 3770
refl 6865
law 6870
subst 6867 6793 200 6869 6871
= 1 6866
addS 6793 1
law 6874
subst 6873 6865 6861 6875 6871
subst 6864 6865 6818 6872 6876
= 6858 172
+ 6852 1
+ 6694 5
= 6879 6880
+ 6727 5
+ 6882 1
+ 6735 5
= 6883 6884
all 6885
spec 29 56 308
spec 6886 1 6887
spec 6881 5 6888
refl 6856
law 6890
subst 6878 6855 6860 6889 6891
subst 6859 6861 6818 6877 6892
addS 57 5
law 6894
subst 6854 6856 6818 6893 6895
= 6849 6015
refl 6847
law 6898
subst 6897 55 57 308 6899
subst 6850 6851 6818 6896 6900
mulS 6 1
law 6902
subst 6846 6847 6818 6901 6903
intro 6904
gen 6905
mp 6821 6844 6906
gen 6907
mp 60 6816 6908
intro 6909
= 1133 1
+ 1043 1
+ 6685 5
= 6913 1
= 6913 13
refl 6912
law 6916
subst 6915 1043 0 6790 6917
subst 6914 2 1 6625 6918
mulS 1 0
law 6920
subst 6911 6912 1 6919 6921
gen 6922
mp 54 6910 6923
intro 6924
* 0 172
= 6926 0
imp 49 6927
all 6928
* 0 0
= 6930 0
ind 49
mul0 0
law 6933
mp 6931 6932 6934
* 0 6
= 6936 1
+ 48 0
+ 6783 0
= 6939 1
add0 48
law 6941
subst 6940 48 0 308 6942
mulS 0 1
law 6944
subst 6937 6938 0 6943 6945
intro 6946
gen 6947
mp 6929 6935 6948
mp 50 6925 6949
intro 6950
= 104 25
imp 6952 221
= 119 8
imp 6954 5125
all 6955
spec 40 17 308
spec 6956 5 6957
spec 6953 1 6958
= 137 1
= 6097 1
spec 14 5 3690
subst 6961 13 8 6962 308
subst 6960 42 8 6963 6137
mp 36 6959 6964
intro 6965
gen 6966
gen 6967
gen 6968
mp 47 6951 6969
intro 6970
+ 17 172
= 6972 5762
imp 6973 37
imp 38 6974
all 6975
= 3697 3695
imp 6977 95
ind 38
subst 6606 3695 1 3701 308
subst 3197 3697 1 6980 6029
intro 6981
mp 6978 6979 6982
= 6092 9
inj 25 8
law 6985
+ 103 6
= 6987 1
subst 6988 5762 9 5784 308
= 1 6987
addS 17 1
law 6991
refl 6972
law 6993
subst 6990 6972 6092 6992 6994
subst 6095 6972 9 6989 6995
mp 6984 6986 6996
mp 36 308 6997
intro 6998
intro 6999
gen 7000
mp 6976 6983 7001
gen 7002
gen 7003
mp 41 6971 7004
intro 7005
+ 103 18
= 7007 1
+ 6638 5
= 7009 1
+ 2428 1
+ 17 104
= 300 7012
spec 3576 17 3577
spec 7013 1 7014
= 7009 13
spec 3944 5 3945
refl 19
law 7018
subst 7016 18 2428 7017 7019
subst 7010 7011 31 7015 7020
= 1 7009
+ 6638 1
+ 103 25
= 7023 7024
spec 3827 5 3828
spec 7025 1 7026
subst 7022 19 20 7027 7019
subst 7008 19 31 7021 7028
gen 7029
gen 7030
gen 7031
mp 35 7006 7032
intro 7033
+ 17 13
+ 137 17
= 1 7036
spec 3827 1 3828
spec 3575 5 7038
refl 26
law 7040
subst 7037 26 7035 7039 7041
= 7007 104
refl 20
law 7044
subst 7043 8 13 6037 7045
subst 7008 7035 26 7042 7046
subst 7010 20 26 7047 7027
gen 7048
gen 7049
gen 7050
mp 30 7034 7051
intro 7052
+ 18 172
+ 17 5762
= 7054 7055
imp 21 7056
all 7057
+ 8 0
+ 5 3695
= 7059 7060
ind 21
+ 18 0
= 7063 1
= 18 25
= 1 3697
refl 3695
law 7067
subst 7066 3695 1 3701 7068
refl 8
law 7070
subst 7065 1 3695 7069 7071
add0 8
law 7073
subst 7064 8 7060 7072 7074
mp 7061 7062 7075
+ 6638 6
= 7077 1
s 19
s 7009
= 7080 1
s 20
s 7007
= 7083 1
+ 17 9
+ 103 5779
= 7086 104
refl 7085
law 7088
subst 7087 9 5762 5787 7089
= 1 7086
addS 17 8
law 7092
subst 7091 7085 7082 7093 7089
subst 7084 7085 7055 7090 7094
= 7080 172
refl 7079
law 7097
subst 7096 19 20 308 7098
subst 7081 7082 7055 7095 7099
addS 18 1
law 7101
subst 7078 7079 7055 7100 7102
intro 7103
gen 7104
mp 7058 7076 7105
gen 7106
gen 7107
mp 24 7053 7108
intro 7109
+ 172 5
= 5762 7111
imp 14 7112
all 7113
= 3695 2
ind 14
+ 0 5
= 1 7117
refl 2
law 7119
subst 7118 2 1 6625 7120
subst 6604 1 2 7121 3701
mp 7115 7116 7122
s 13
+ 6 17
= 1 7125
spec 11 1 308
spec 10 5 7127
refl 7111
law 7129
subst 7126 7111 7124 7128 7130
= 5779 172
refl 9
law 7133
subst 7132 8 13 308 7134
subst 5780 7124 7111 7131 7135
subst 6023 9 7111 7136 5784
intro 7137
gen 7138
mp 7114 7123 7139
gen 7140
mp 16 7110 7141
intro 7142
+ 6 172
s 5762
= 7144 7145
imp 10 7146
all 7147
+ 172 0
= 7149 3696
ind 10
+ 6 0
= 7152 1
subst 5967 1 3695 7069 5037
add0 172
law 7155
subst 7153 172 3696 7154 7156
mp 7150 7151 7157
+ 147 6
= 7159 1
s 7
s 6024
= 7162 1
s 9
s 5779
= 7165 172
refl 7164
law 7167
subst 7166 9 5762 5787 7168
= 7162 172
refl 7161
law 7171
subst 7170 7 9 308 7172
subst 7163 7164 7145 7169 7173
addS 6 1
law 7175
subst 7160 7161 7145 7174 7176
intro 7177
gen 7178
mp 7148 7158 7179
gen 7180
mp 12 7143 7181
intro 7182
+ 0 172
= 7184 172
imp 3 7185
all 7186
+ 0 0
= 7188 0
ind 3
add0 0
law 7191
mp 7189 7190 7192
+ 0 6
= 7194 1
s 2
s 7117
= 7197 172
refl 7196
law 7199
subst 7198 2 1 308 7200
addS 0 1
law 7202
subst 7195 7196 172 7201 7203
intro 7204
gen 7205
mp 7187 7193 7206
mp 4 7183 7207"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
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
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 1 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 3 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (n2 + 0)) + n8) = (n3 + 0)) → False)) → False) → (((n0 + ((n3 * n6) + (n2 * n7))) = (n1 + ((n2 * n6) + (n3 * n7)))) → (((((∀ n8 : Nat, ((((n6 + n5) + n8) = (n7 + n4)) → False)) → False) → ((∀ n8 : Nat, ((((((n2 * n4) + (n3 * n5)) + n1) + n8) = (((n3 * n4) + (n2 * n5)) + n0)) → False)) → False)) → ((((∀ n8 : Nat, ((((((n2 * n4) + (n3 * n5)) + n1) + n8) = (((n3 * n4) + (n2 * n5)) + n0)) → False)) → False) → ((∀ n8 : Nat, ((((n6 + n5) + n8) = (n7 + n4)) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (n2 + 0)) + n8) = (n3 + 0))) → (((n0 + ((n3 * n6) + (n2 * n7))) = (n1 + ((n2 * n6) + (n3 * n7)))) → (((∃ n8 : Nat, (((n6 + n5) + n8) = (n7 + n4))) → (∃ n8 : Nat, (((((n2 * n4) + (n3 * n5)) + n1) + n8) = (((n3 * n4) + (n2 * n5)) + n0)))) ∧ ((∃ n8 : Nat, (((((n2 * n4) + (n3 * n5)) + n1) + n8) = (((n3 * n4) + (n2 * n5)) + n0))) → (∃ n8 : Nat, (((n6 + n5) + n8) = (n7 + n4))))))))))))))) :=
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
