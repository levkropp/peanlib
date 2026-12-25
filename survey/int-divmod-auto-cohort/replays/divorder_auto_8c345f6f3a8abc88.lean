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
v n3
+ 0 1
s 2
v n0
+ 3 4
v n4
+ 0 6
= 5 7
bot
imp 8 9
all 10
imp 11 9
v n5
v n2
v n1
* 14 15
* 1 4
+ 16 17
+ 13 18
* 1 15
* 14 4
+ 20 21
+ 6 22
= 19 23
v n8
+ 25 15
+ 26 4
v n7
+ 28 14
= 27 29
imp 30 9
all 31
imp 32 9
* 6 25
* 1 28
+ 34 35
+ 36 13
+ 37 4
* 1 25
* 6 28
+ 39 40
v n6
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
v n8
* 118 282
v n7
* 103 284
+ 283 285
v n5
+ 286 287
+ 288 1
* 103 282
* 118 284
+ 290 291
v n6
+ 292 293
= 289 294
imp 295 80
all 296
imp 297 80
+ 282 5
+ 299 1
+ 284 17
= 300 301
imp 302 80
all 303
imp 304 80
imp 298 305
imp 305 298
hyp
* 299 118
* 301 103
+ 309 310
+ 311 1
* 301 118
* 299 103
+ 313 314
= 312 315
imp 316 80
all 317
imp 318 80
v n9
* 287 320
+ 321 283
+ 322 293
+ 323 1
* 118 320
* 287 282
+ 325 326
+ 327 284
= 324 328
imp 329 80
all 330
imp 331 80
spec 330 1 308
* 103 17
* 118 5
+ 334 335
+ 293 336
* 337 0
+ 124 126
+ 287 339
* 340 51
+ 338 341
* 312 51
* 315 0
+ 343 344
+ 342 345
* 340 0
* 337 51
+ 347 348
* 315 51
* 312 0
+ 350 351
+ 349 352
= 346 353
+ 289 353
+ 294 353
= 355 356
+ 323 5
+ 358 1
+ 328 1
= 359 360
= 358 328
imp 361 362
v n10
* 293 364
+ 365 321
+ 366 284
+ 367 17
+ 368 1
= 369 8
= 368 5
imp 370 371
all 372
spec 40 289 308
spec 373 294 374
spec 363 353 375
mp 357 376 308
intro 377
* 287 103
+ 379 124
+ 293 380
* 381 0
* 118 103
* 287 17
+ 383 384
+ 284 385
* 386 51
+ 382 387
+ 282 103
* 389 287
+ 320 17
* 391 118
+ 390 392
* 393 51
* 391 287
* 389 118
+ 395 396
+ 397 5
* 398 0
+ 394 399
+ 388 400
+ 358 401
= 402 1
+ 294 346
+ 328 401
= 360 405
* 386 0
* 381 51
+ 407 408
* 398 51
* 393 0
+ 410 411
+ 409 412
= 1 413
refl 346
law 415
subst 414 346 353 308 416
refl 356
law 418
subst 406 353 346 417 419
+ 287 293
+ 283 421
+ 291 422
+ 290 423
+ 285 424
+ 242 425
+ 246 426
+ 245 427
+ 223 428
+ 1 429
+ 328 413
= 1 431
= 431 1
+ 291 293
+ 290 434
+ 283 287
+ 285 436
+ 242 437
+ 246 438
+ 245 439
+ 223 440
+ 1 441
+ 435 442
+ 326 284
+ 325 444
* 17 287
* 103 118
* 103 287
+ 321 293
+ 283 449
+ 448 450
+ 447 451
+ 446 452
+ 242 453
+ 5 454
+ 445 455
= 456 1
+ 285 423
+ 242 458
+ 246 459
+ 245 460
+ 223 461
+ 1 462
+ 290 463
+ 293 284
+ 321 465
+ 326 466
+ 283 467
+ 448 468
+ 447 469
+ 446 470
+ 242 471
+ 5 472
+ 325 473
= 474 1
+ 290 462
+ 1 476
+ 325 472
+ 5 478
= 479 8
= 478 1
+ 290 461
+ 223 482
+ 325 471
+ 242 484
+ 242 1
= 485 486
= 484 1
+ 290 460
+ 245 489
+ 325 470
+ 446 491
+ 446 1
= 492 493
= 491 1
+ 290 459
+ 246 496
+ 325 469
+ 447 498
+ 447 1
= 499 500
= 498 1
+ 290 458
+ 242 503
+ 325 468
+ 448 505
+ 448 1
= 506 507
+ 283 1
+ 325 509
+ 325 1
+ 283 511
= 510 512
* 287 364
+ 514 8
+ 514 1
+ 5 516
= 515 517
all 518
spec 34 290 308
spec 519 285 520
spec 513 423 521
refl 504
law 523
subst 508 503 425 522 524
+ 325 507
+ 448 511
= 526 527
spec 519 242 520
spec 528 458 529
subst 502 504 426 525 530
refl 497
law 532
subst 501 496 426 531 533
+ 325 500
+ 447 511
= 535 536
spec 519 246 520
spec 537 459 538
subst 495 497 427 534 539
refl 490
law 541
subst 494 489 427 540 542
+ 325 493
+ 446 511
= 544 545
spec 519 245 520
spec 546 460 547
subst 488 490 428 543 548
refl 483
law 550
subst 487 482 428 549 551
+ 325 486
+ 242 511
= 553 554
spec 519 223 520
spec 555 461 556
subst 481 483 429 552 557
refl 477
law 559
subst 480 476 429 558 560
+ 325 8
+ 5 511
= 562 563
spec 519 1 520
spec 564 462 565
subst 475 477 430 561 566
+ 434 442
+ 290 568
+ 444 455
+ 325 570
= 571 511
= 570 1
+ 285 422
+ 242 574
+ 246 575
+ 245 576
+ 223 577
+ 1 578
+ 291 579
+ 283 466
+ 448 581
+ 447 582
+ 446 583
+ 242 584
+ 5 585
+ 326 586
= 587 1
+ 291 578
+ 1 589
+ 326 585
+ 5 591
= 592 8
= 591 1
+ 291 577
+ 223 595
+ 326 584
+ 242 597
= 598 486
= 597 1
+ 291 576
+ 245 601
+ 326 583
+ 446 603
= 604 493
= 603 1
+ 291 575
+ 246 607
+ 326 582
+ 447 609
= 610 500
= 609 1
+ 291 574
+ 242 613
+ 326 581
+ 448 615
= 616 507
+ 326 509
+ 326 1
+ 283 619
= 618 620
* 293 320
+ 622 8
+ 622 1
+ 5 624
= 623 625
all 626
spec 34 291 308
spec 627 285 628
spec 621 422 629
refl 614
law 631
subst 617 613 458 630 632
+ 326 507
+ 448 619
= 634 635
spec 627 242 628
spec 636 574 637
subst 612 614 459 633 638
refl 608
law 640
subst 611 607 459 639 641
+ 326 500
+ 447 619
= 643 644
spec 627 246 628
spec 645 575 646
subst 606 608 460 642 647
refl 602
law 649
subst 605 601 460 648 650
+ 326 493
+ 446 619
= 652 653
spec 627 245 628
spec 654 576 655
subst 600 602 461 651 656
refl 596
law 658
subst 599 595 461 657 659
+ 326 486
+ 242 619
= 661 662
spec 627 223 628
spec 663 577 664
subst 594 596 462 660 665
refl 590
law 667
subst 593 589 462 666 668
+ 326 8
+ 5 619
= 670 671
spec 627 1 628
spec 672 578 673
subst 588 590 463 669 674
+ 293 442
+ 291 676
+ 284 455
+ 326 678
= 679 619
= 678 1
+ 293 441
+ 1 682
+ 284 454
+ 5 684
= 685 8
= 684 1
+ 293 440
+ 223 688
+ 284 453
+ 242 690
= 691 486
= 690 1
+ 293 439
+ 245 694
+ 284 452
+ 446 696
= 697 493
= 696 1
+ 293 438
+ 246 700
+ 284 451
+ 447 702
= 703 500
= 702 1
+ 293 437
+ 242 706
+ 284 450
+ 448 708
= 709 507
= 708 1
+ 293 436
+ 285 712
+ 284 449
+ 283 714
= 715 509
= 714 1
+ 293 287
+ 283 718
+ 284 293
+ 321 720
+ 321 1
= 721 722
+ 284 1
+ 1 284
= 724 725
spec 15 293 308
spec 726 287 727
refl 719
law 729
subst 723 718 421 728 730
+ 284 722
+ 321 724
= 732 733
+ 282 8
+ 282 1
+ 5 736
= 735 737
all 738
spec 34 293 308
spec 739 283 740
spec 734 287 741
subst 717 719 422 731 742
refl 713
law 744
subst 716 712 422 743 745
+ 284 509
+ 283 724
= 747 748
spec 739 285 740
spec 749 436 750
subst 711 713 574 746 751
refl 707
law 753
subst 710 706 574 752 754
+ 284 507
+ 448 724
= 756 757
spec 739 242 740
spec 758 437 759
subst 705 707 575 755 760
refl 701
law 762
subst 704 700 575 761 763
+ 284 500
+ 447 724
= 765 766
spec 739 246 740
spec 767 438 768
subst 699 701 576 764 769
refl 695
law 771
subst 698 694 576 770 772
+ 284 493
+ 446 724
= 774 775
spec 739 245 740
spec 776 439 777
subst 693 695 577 773 778
refl 689
law 780
subst 692 688 577 779 781
+ 284 486
+ 242 724
= 783 784
spec 739 223 740
spec 785 440 786
subst 687 689 578 782 787
refl 683
law 789
subst 686 682 578 788 790
+ 284 8
+ 5 724
= 792 793
spec 739 1 740
spec 794 441 795
subst 681 683 579 791 796
refl 677
law 798
subst 680 676 579 797 799
+ 444 1
+ 326 724
= 801 802
+ 622 5
+ 804 1
= 805 623
all 806
spec 23 291 308
spec 807 293 808
spec 803 442 809
subst 573 677 580 800 810
subst 573 580 463 675 811
refl 569
law 813
subst 572 568 463 812 814
+ 445 1
+ 325 801
= 816 817
+ 514 5
+ 819 1
= 820 515
all 821
spec 23 290 308
spec 822 434 823
spec 818 442 824
subst 457 569 464 815 825
subst 457 464 430 567 826
+ 435 346
+ 445 413
= 829 816
= 413 1
+ 242 287
+ 223 832
+ 285 283
+ 246 834
+ 245 835
+ 1 836
+ 833 837
+ 448 293
+ 242 839
+ 283 321
+ 447 841
+ 446 842
+ 5 843
+ 840 844
= 845 1
+ 1 440
+ 223 847
+ 242 8
+ 5 486
= 849 850
+ 448 8
+ 5 507
= 852 853
all 854
spec 34 223 308
spec 855 1 856
spec 851 440 857
+ 832 837
+ 223 859
+ 839 844
+ 242 861
= 862 486
= 861 1
+ 246 437
+ 245 865
+ 1 866
+ 242 867
+ 447 450
+ 446 869
+ 5 870
+ 448 871
= 872 1
+ 242 866
+ 1 874
+ 448 870
+ 5 876
= 877 8
= 876 1
+ 242 865
+ 245 880
+ 448 869
+ 446 882
= 883 493
+ 448 500
+ 447 507
= 885 886
* 118 293
+ 888 8
+ 888 1
+ 5 890
= 889 891
all 892
spec 34 242 308
spec 893 246 894
spec 887 437 895
refl 881
law 897
subst 884 880 439 896 898
+ 448 493
+ 446 507
= 900 901
spec 893 245 894
spec 902 865 903
subst 879 881 440 899 904
refl 875
law 906
subst 878 874 440 905 907
spec 893 1 894
spec 854 866 909
subst 873 875 847 908 910
+ 287 837
+ 242 912
+ 293 844
+ 448 914
= 915 507
= 914 1
+ 287 836
+ 1 918
+ 293 843
+ 5 920
= 921 8
= 920 1
+ 287 835
+ 245 924
+ 293 842
+ 446 926
= 927 493
= 926 1
+ 287 834
+ 246 930
+ 293 841
+ 447 932
= 933 500
= 932 1
+ 287 283
+ 285 936
+ 293 321
+ 283 938
= 939 509
+ 293 1
+ 1 293
= 941 942
spec 15 287 308
spec 943 283 944
refl 937
law 946
subst 940 936 436 945 947
+ 293 509
+ 283 941
= 949 950
all 794
spec 34 287 308
spec 952 285 953
spec 951 283 954
subst 935 937 437 948 955
refl 931
law 957
subst 934 930 437 956 958
+ 293 500
+ 447 941
= 960 961
spec 952 246 953
spec 962 834 963
subst 929 931 865 959 964
refl 925
law 966
subst 928 924 865 965 967
+ 293 493
+ 446 941
= 969 970
spec 952 245 953
spec 971 835 972
subst 923 925 866 968 973
refl 919
law 975
subst 922 918 866 974 976
+ 293 8
+ 5 941
= 978 979
spec 952 1 953
spec 980 836 981
subst 917 919 867 977 982
refl 913
law 984
subst 916 912 867 983 985
+ 839 1
+ 448 941
= 987 988
+ 888 5
+ 990 1
= 991 889
all 992
spec 23 242 308
spec 993 287 994
spec 989 837 995
subst 864 913 868 986 996
subst 864 868 847 911 997
refl 860
law 999
subst 863 859 847 998 1000
+ 840 1
+ 242 987
= 1002 1003
+ 448 5
+ 1005 1
= 1006 852
all 1007
spec 23 223 308
spec 1008 832 1009
spec 1004 837 1010
subst 846 860 848 1001 1011
subst 846 848 442 858 1012
+ 833 345
+ 840 412
= 1015 1002
= 412 1
+ 837 0
add0 837
law 1019
+ 837 344
+ 844 411
+ 844 1
= 1022 1023
= 411 1
+ 242 292
+ 223 1026
* 1027 0
mul0 1027
law 1029
* 1 0
= 411 1031
= 393 1
+ 242 291
+ 223 290
+ 1034 1035
+ 448 326
+ 242 325
+ 1037 1038
= 1039 1
+ 223 292
+ 242 1041
+ 448 486
+ 242 507
= 1043 1044
spec 893 223 894
spec 1045 292 1046
+ 291 1035
+ 242 1048
+ 326 1038
+ 448 1050
= 1051 507
= 1050 1
+ 291 290
+ 223 1054
+ 326 325
+ 242 1056
= 1057 486
+ 1 326
= 619 1059
spec 15 291 308
spec 1060 290 1061
refl 1055
law 1063
subst 1058 1054 292 1062 1064
spec 663 290 664
subst 1053 1055 1041 1065 1066
refl 1049
law 1068
subst 1052 1048 1041 1067 1069
+ 1037 1
= 1071 635
spec 993 291 994
spec 1072 1035 1073
subst 1040 1049 1042 1070 1074
subst 1040 1042 1027 1047 1075
+ 1034 314
+ 1037 392
= 1078 1071
= 392 1
+ 5 282
* 1081 103
+ 17 320
* 1083 118
= 1084 1
* 282 103
+ 223 1086
* 320 118
+ 242 1088
= 1089 486
* 320 1
* 1 320
= 1091 1092
spec 63 282 308
spec 1093 103 1094
refl 1087
law 1096
subst 1090 1086 290 1095 1097
* 1083 1
+ 67 1091
= 1099 1100
* 137 1
* 103 1
+ 1103 56
= 1102 1104
all 1105
spec 77 5 308
spec 1106 282 1107
spec 1101 103 1108
subst 1085 1087 1035 1098 1109
* 1 118
= 392 1111
+ 320 1
+ 1 320
= 1113 1114
spec 15 282 308
spec 1115 5 1116
refl 314
law 1118
subst 1112 299 1081 1117 1119
subst 1080 1082 1035 1110 1120
refl 1077
law 1122
subst 1079 314 1035 1121 1123
+ 1 392
= 393 1125
= 390 1
+ 17 284
* 1128 118
+ 103 282
* 1130 287
= 1131 1
* 284 118
+ 242 1133
* 282 287
+ 448 1135
= 1136 507
* 282 1
* 1 282
= 1138 1139
spec 63 284 308
spec 1140 118 1141
refl 1134
law 1143
subst 1137 1133 291 1142 1144
* 1130 1
+ 1103 1138
= 1146 1147
+ 118 5
* 1149 1
* 118 1
+ 1151 56
= 1150 1152
all 1153
spec 77 17 308
spec 1154 284 1155
spec 1148 118 1156
subst 1132 1134 1034 1145 1157
* 1 287
= 390 1159
+ 1 282
= 736 1161
spec 15 284 308
spec 1162 17 1163
refl 313
law 1165
subst 1160 301 1128 1164 1166
subst 1127 1129 1034 1158 1167
refl 315
law 1169
subst 1126 313 1034 1168 1170
subst 1033 1077 1036 1124 1171
subst 1033 1036 1027 1076 1172
refl 344
law 1174
subst 1032 315 1027 1173 1175
subst 1025 1028 0 1030 1176
refl 1021
law 1178
subst 1024 344 0 1177 1179
+ 1 411
= 412 1181
= 410 1
* 837 51
* 844 51
= 1185 1
* 836 51
+ 52 1187
* 5 51
* 843 51
+ 1189 1190
= 1191 1
+ 1 1187
+ 5 1190
= 1194 8
= 1190 1
* 245 51
* 835 51
+ 1197 1198
* 446 51
* 842 51
+ 1200 1201
= 1202 1
+ 245 1198
+ 446 1201
= 1205 493
= 1201 1
* 246 51
* 834 51
+ 1208 1209
* 447 51
* 841 51
+ 1211 1212
= 1213 1
+ 246 1209
+ 447 1212
= 1216 500
= 1212 1
* 285 51
* 283 51
+ 1219 1220
* 321 51
+ 1220 1222
= 1223 1
+ 285 1220
+ 283 1222
= 1226 509
spec 53 283 308
refl 1225
law 1229
subst 1227 1220 283 1228 1230
+ 1 1222
= 1223 1232
spec 53 285 308
refl 1221
law 1235
subst 1233 1219 285 1234 1236
subst 1224 1225 834 1231 1237
* 841 1
* 283 1
* 321 1
+ 1240 1241
= 1239 1242
+ 321 5
* 1244 1
+ 1241 56
= 1245 1246
all 1247
spec 77 285 308
spec 1248 283 1249
spec 1243 51 1250
subst 1218 1221 834 1238 1251
refl 1215
law 1253
subst 1217 1209 834 1252 1254
+ 1 1212
= 1213 1256
spec 53 246 308
refl 1210
law 1259
subst 1257 1208 246 1258 1260
subst 1214 1215 835 1255 1261
* 842 1
* 447 1
+ 1264 1239
= 1263 1265
* 118 287
+ 1267 5
* 1268 1
* 1267 1
+ 1270 56
= 1269 1271
all 1272
spec 77 246 308
spec 1273 834 1274
spec 1266 51 1275
subst 1207 1210 835 1262 1276
refl 1204
law 1278
subst 1206 1198 835 1277 1279
+ 1 1201
= 1202 1281
spec 53 245 308
refl 1199
law 1284
subst 1282 1197 245 1283 1285
subst 1203 1204 836 1280 1286
* 843 1
* 446 1
+ 1289 1263
= 1288 1290
* 103 293
+ 1292 5
* 1293 1
* 1292 1
+ 1295 56
= 1294 1296
all 1297
spec 77 245 308
spec 1298 835 1299
spec 1291 51 1300
subst 1196 1199 836 1287 1301
refl 1193
law 1303
subst 1195 1187 836 1302 1304
+ 1 1190
= 1191 1306
spec 53 1 308
refl 1188
law 1309
subst 1307 52 1 1308 1310
subst 1192 1193 837 1305 1311
* 844 1
+ 56 1288
= 1313 1314
spec 77 1 308
spec 76 836 1316
spec 1315 51 1317
subst 1186 1188 837 1312 1318
= 410 52
= 398 1
+ 836 1
+ 843 5
= 1323 1
+ 1 835
+ 245 1325
+ 446 8
+ 5 493
= 1327 1328
+ 1292 8
+ 1292 1
+ 5 1331
= 1330 1332
all 1333
spec 34 245 308
spec 1334 1 1335
spec 1329 835 1336
+ 835 1
+ 245 1338
+ 842 5
+ 446 1340
= 1341 493
= 1340 1
+ 1 834
+ 246 1344
+ 447 8
+ 5 500
= 1346 1347
+ 1267 8
+ 1267 1
+ 5 1350
= 1349 1351
all 1352
spec 34 246 308
spec 1353 1 1354
spec 1348 834 1355
+ 834 1
+ 246 1357
+ 841 5
+ 447 1359
= 1360 500
= 1359 1
+ 1 283
+ 285 1363
+ 283 8
+ 5 509
= 1365 1366
+ 321 8
+ 5 722
= 1368 1369
all 1370
spec 34 285 308
spec 1371 1 1372
spec 1367 283 1373
+ 285 509
+ 283 1244
= 1376 509
+ 1 321
= 722 1378
spec 15 283 308
spec 1379 1 1380
refl 1375
law 1382
subst 1377 509 1363 1381 1383
+ 841 1
+ 283 722
= 1385 1386
+ 1244 1
= 1388 1368
all 1389
spec 23 285 308
spec 1390 283 1391
spec 1387 1 1392
subst 1362 1375 1364 1384 1393
subst 1362 1364 1344 1374 1394
refl 1358
law 1396
subst 1361 1357 1344 1395 1397
+ 842 1
+ 447 1385
= 1399 1400
+ 1268 1
= 1402 1349
all 1403
spec 23 246 308
spec 1404 834 1405
spec 1401 1 1406
subst 1343 1358 1345 1398 1407
subst 1343 1345 1325 1356 1408
refl 1339
law 1410
subst 1342 1338 1325 1409 1411
+ 843 1
+ 446 1399
= 1413 1414
+ 1293 1
= 1416 1330
all 1417
spec 23 245 308
spec 1418 835 1419
spec 1415 1 1420
subst 1324 1339 1326 1412 1421
subst 1324 1326 837 1337 1422
= 398 13
= 397 1
+ 245 283
+ 246 285
+ 1426 1427
+ 446 321
+ 447 283
+ 1429 1430
= 1431 1
+ 283 1427
+ 245 1433
+ 321 1430
+ 446 1435
= 1436 493
= 1435 1
+ 246 286
+ 447 322
= 1440 500
spec 1379 285 1380
refl 1439
law 1443
subst 1441 286 834 1442 1444
+ 321 500
+ 447 722
= 1446 1447
+ 365 8
+ 365 1
+ 5 1450
= 1449 1451
all 1452
spec 34 283 308
spec 1453 246 1454
spec 1448 285 1455
subst 1438 1439 835 1445 1456
refl 1434
law 1458
subst 1437 1433 835 1457 1459
+ 1429 1
+ 446 722
= 1461 1462
spec 1418 283 1419
spec 1463 1427 1464
subst 1432 1434 836 1460 1465
+ 1426 310
+ 1429 396
= 1468 1461
= 396 1
* 1128 103
* 1130 118
= 1472 1
* 284 103
+ 246 1474
* 282 118
+ 447 1476
= 1477 500
spec 1140 103 1141
refl 1475
law 1480
subst 1478 1474 285 1479 1481
spec 1148 103 1156
subst 1473 1475 1427 1482 1483
= 396 1111
refl 310
law 1486
subst 1485 301 1128 1164 1487
subst 1470 1471 1427 1484 1488
refl 1467
law 1490
subst 1469 310 1427 1489 1491
+ 1 396
= 397 1493
= 395 1
* 1081 118
* 1083 287
= 1497 1
+ 245 1476
* 320 287
+ 446 1500
= 1501 493
spec 1093 118 1094
refl 1499
law 1504
subst 1502 1476 283 1503 1505
spec 1101 118 1108
subst 1498 1499 1426 1506 1507
= 395 1159
refl 309
law 1510
subst 1509 299 1081 1117 1511
subst 1495 1496 1426 1508 1512
refl 311
law 1514
subst 1494 309 1426 1513 1515
subst 1425 1467 1428 1492 1516
subst 1425 1428 836 1466 1517
refl 312
law 1519
subst 1424 311 836 1518 1520
subst 1321 1322 837 1423 1521
refl 343
law 1523
subst 1320 312 837 1522 1524
subst 1183 1184 837 1319 1525
refl 345
law 1527
subst 1182 343 837 1526 1528
subst 1017 1021 1018 1180 1529
subst 1017 1018 837 1020 1530
refl 1014
law 1532
subst 1016 345 837 1531 1533
+ 1 412
= 413 1535
= 409 1
+ 0 833
spec 3 833 308
+ 0 341
+ 0 408
= 1541 2
= 408 1
* 833 51
* 840 51
= 1545 1
* 223 51
* 832 51
+ 1547 1548
* 242 51
* 839 51
+ 1550 1551
= 1552 1
+ 223 1548
+ 242 1551
= 1555 486
= 1551 1
* 287 51
+ 1550 1558
* 448 51
* 293 51
+ 1560 1561
= 1562 1
+ 242 1558
+ 448 1561
= 1565 507
spec 53 287 308
refl 1564
law 1568
subst 1566 1558 287 1567 1569
+ 1 1561
= 1562 1571
spec 53 242 308
refl 1559
law 1574
subst 1572 1550 242 1573 1575
subst 1563 1564 832 1570 1576
* 839 1
* 448 1
* 293 1
+ 1579 1580
= 1578 1581
* 990 1
* 888 1
+ 1584 56
= 1583 1585
all 1586
spec 77 242 308
spec 1587 287 1588
spec 1582 51 1589
subst 1557 1559 832 1577 1590
refl 1554
law 1592
subst 1556 1548 832 1591 1593
+ 1 1551
= 1552 1595
spec 53 223 308
refl 1549
law 1598
subst 1596 1547 223 1597 1599
subst 1553 1554 833 1594 1600
* 840 1
* 242 1
+ 1603 1578
= 1602 1604
* 1005 1
+ 1579 56
= 1606 1607
all 1608
spec 77 223 308
spec 1609 832 1610
spec 1605 51 1611
subst 1546 1549 833 1601 1612
= 408 52
= 381 1
+ 223 242
+ 287 1616
+ 242 448
+ 293 1618
= 1619 1
+ 287 242
+ 223 1621
+ 293 448
+ 242 1623
= 1624 486
spec 943 242 944
refl 1622
law 1627
subst 1625 1621 832 1626 1628
+ 293 486
+ 242 941
= 1630 1631
spec 952 223 953
spec 1632 242 1633
subst 1620 1622 833 1629 1634
= 381 941
= 380 1
+ 1 448
= 507 1638
spec 15 242 308
spec 1639 223 1640
+ 242 126
+ 448 124
= 1643 507
= 1151 1111
spec 63 103 308
spec 1645 5 1646
refl 1642
law 1648
subst 1644 126 223 1647 1649
+ 1 124
= 380 1651
* 287 1
= 1653 1159
spec 63 118 308
spec 1654 17 1655
refl 339
law 1657
subst 1652 124 242 1656 1658
subst 1637 1642 243 1650 1659
subst 1637 243 1616 1641 1660
refl 340
law 1662
subst 1636 339 1616 1661 1663
subst 1615 1617 833 1635 1664
refl 341
law 1666
subst 1614 340 833 1665 1667
subst 1543 1544 833 1613 1668
refl 1540
law 1670
subst 1542 341 833 1669 1671
+ 1 408
= 409 1673
= 407 1
+ 246 293
+ 245 1676
* 1677 0
mul0 1677
law 1679
= 407 1031
= 386 1
+ 293 247
+ 446 447
+ 284 1684
= 1685 1
+ 293 246
+ 245 1687
+ 284 447
+ 446 1689
= 1690 493
spec 726 246 727
refl 1688
law 1693
subst 1691 1687 1676 1692 1694
spec 776 246 777
subst 1686 1688 1677 1695 1696
= 386 724
= 385 1
+ 246 245
+ 1 447
= 500 1701
spec 15 246 308
spec 1702 245 1703
+ 246 335
+ 447 384
= 1706 500
spec 1654 5 1655
refl 1705
law 1709
subst 1707 335 245 1708 1710
+ 1 384
= 385 1712
spec 1645 17 1646
refl 336
law 1715
subst 1713 334 246 1714 1716
subst 1699 1705 1700 1711 1717
subst 1699 1700 247 1704 1718
refl 337
law 1720
subst 1698 336 247 1719 1721
subst 1682 1683 1677 1697 1722
refl 338
law 1724
subst 1681 337 1677 1723 1725
subst 1675 1678 0 1680 1726
refl 342
law 1728
subst 1674 338 0 1727 1729
subst 1537 1540 1538 1672 1730
subst 1537 1538 833 1539 1731
subst 1536 342 833 1732 416
subst 831 1014 838 1534 1733
subst 831 838 442 1013 1734
refl 828
law 1736
subst 830 346 442 1735 1737
+ 1 413
= 431 1739
+ 327 1
+ 325 619
= 1741 1742
spec 822 291 823
spec 1743 293 1744
refl 404
law 1746
subst 1740 294 435 1745 1747
subst 433 828 443 1738 1748
subst 433 443 430 827 1749
subst 432 404 430 1750 1747
+ 1 437
+ 242 435
+ 246 1753
+ 245 1754
+ 223 1755
+ 1752 1756
+ 5 450
+ 448 445
+ 447 1759
+ 446 1760
+ 242 1761
+ 1758 1762
= 1763 1
+ 437 1756
+ 1 1765
+ 450 1762
+ 5 1767
= 1768 8
= 1767 1
+ 242 424
+ 246 1771
+ 245 1772
+ 223 1773
+ 285 1774
+ 325 467
+ 448 1776
+ 447 1777
+ 446 1778
+ 242 1779
+ 283 1780
= 1781 1
+ 285 1773
+ 223 1783
+ 283 1779
+ 242 1785
= 1786 486
= 1785 1
+ 285 1772
+ 245 1789
+ 283 1778
+ 446 1791
= 1792 493
= 1791 1
+ 285 1771
+ 246 1795
+ 283 1777
+ 447 1797
= 1798 500
+ 283 507
+ 448 509
= 1800 1801
spec 1371 242 1372
spec 1802 424 1803
refl 1796
law 1805
subst 1799 1795 426 1804 1806
+ 283 500
+ 447 509
= 1808 1809
spec 1371 246 1372
spec 1810 1771 1811
subst 1794 1796 427 1807 1812
refl 1790
law 1814
subst 1793 1789 427 1813 1815
+ 283 493
+ 446 509
= 1817 1818
spec 1371 245 1372
spec 1819 1772 1820
subst 1788 1790 428 1816 1821
refl 1784
law 1823
subst 1787 1783 428 1822 1824
+ 283 486
+ 242 509
= 1826 1827
spec 1371 223 1372
spec 1828 1773 1829
subst 1782 1784 429 1825 1830
+ 436 1756
+ 285 1832
+ 449 1762
+ 283 1834
= 1835 509
= 1834 1
+ 291 421
+ 290 1838
+ 242 1839
+ 246 1840
+ 245 1841
+ 223 1842
+ 283 1843
+ 326 465
+ 325 1845
+ 448 1846
+ 447 1847
+ 446 1848
+ 242 1849
+ 321 1850
= 1851 1
+ 283 1842
+ 223 1853
+ 321 1849
+ 242 1855
= 1856 486
= 1855 1
+ 283 1841
+ 245 1859
+ 321 1848
+ 446 1861
= 1862 493
= 1861 1
+ 283 1840
+ 246 1865
+ 321 1847
+ 447 1867
= 1868 500
= 1867 1
+ 283 1839
+ 242 1871
+ 321 1846
+ 448 1873
= 1874 507
= 1873 1
+ 283 1838
+ 290 1877
+ 321 1845
+ 325 1879
= 1880 511
+ 321 619
+ 326 722
= 1882 1883
spec 1453 291 1454
spec 1884 421 1885
refl 1878
law 1887
subst 1881 1877 423 1886 1888
+ 321 511
+ 325 722
= 1890 1891
spec 1453 290 1454
spec 1892 1838 1893
subst 1876 1878 424 1889 1894
refl 1872
law 1896
subst 1875 1871 424 1895 1897
+ 321 507
+ 448 722
= 1899 1900
spec 1453 242 1454
spec 1901 1839 1902
subst 1870 1872 1771 1898 1903
refl 1866
law 1905
subst 1869 1865 1771 1904 1906
spec 1448 1840 1455
subst 1864 1866 1772 1907 1908
refl 1860
law 1910
subst 1863 1859 1772 1909 1911
+ 321 493
= 1913 1462
spec 1453 245 1454
spec 1914 1841 1915
subst 1858 1860 1773 1912 1916
refl 1854
law 1918
subst 1857 1853 1773 1917 1919
+ 321 486
+ 242 722
= 1921 1922
spec 1453 223 1454
spec 1923 1842 1924
subst 1852 1854 1774 1920 1925
+ 287 1756
+ 283 1927
+ 293 1762
+ 321 1929
= 1930 722
= 1929 1
+ 287 1755
+ 223 1933
+ 293 1761
+ 242 1935
= 1936 486
= 1935 1
+ 287 1754
+ 245 1939
+ 293 1760
+ 446 1941
= 1942 493
= 1941 1
+ 287 1753
+ 246 1945
+ 293 1759
+ 447 1947
= 1948 500
= 1947 1
+ 287 435
+ 242 1951
+ 293 445
+ 448 1953
= 1954 507
= 1953 1
+ 287 434
+ 290 1957
+ 293 444
+ 325 1959
= 1960 511
+ 293 619
+ 326 941
= 1962 1963
spec 952 291 953
spec 1964 293 1965
refl 1958
law 1967
subst 1961 1957 1838 1966 1968
+ 293 511
+ 325 941
= 1970 1971
spec 952 290 953
spec 1972 434 1973
subst 1956 1958 1839 1969 1974
refl 1952
law 1976
subst 1955 1951 1839 1975 1977
+ 293 507
= 1979 988
spec 952 242 953
spec 1980 435 1981
subst 1950 1952 1840 1978 1982
refl 1946
law 1984
subst 1949 1945 1840 1983 1985
spec 962 1753 963
subst 1944 1946 1841 1986 1987
refl 1940
law 1989
subst 1943 1939 1841 1988 1990
spec 971 1754 972
subst 1938 1940 1842 1991 1992
refl 1934
law 1994
subst 1937 1933 1842 1993 1995
spec 1632 1755 1633
subst 1932 1934 1843 1996 1997
refl 1928
law 1999
subst 1931 1927 1843 1998 2000
+ 449 1
+ 321 941
= 2002 2003
+ 365 5
+ 2005 1
= 2006 1449
all 2007
spec 23 283 308
spec 2008 287 2009
spec 2004 1756 2010
subst 1837 1928 1844 2001 2011
subst 1837 1844 1774 1926 2012
refl 1833
law 2014
subst 1836 1832 1774 2013 2015
+ 450 1
+ 283 2002
= 2017 2018
spec 1390 436 1391
spec 2019 1756 2020
subst 1770 1833 1775 2016 2021
subst 1770 1775 429 1831 2022
refl 1766
law 2024
subst 1769 1765 429 2023 2025
+ 1758 1
+ 5 2017
= 2027 2028
spec 23 1 308
spec 22 437 2030
spec 2029 1756 2031
subst 1764 1766 430 2026 2032
+ 1752 353
+ 1758 401
= 2035 2027
= 401 1
+ 1677 1027
+ 447 284
+ 446 2039
+ 448 327
+ 242 2041
+ 2040 2042
= 2043 1
+ 223 1754
+ 245 2045
+ 446 486
+ 242 493
= 2047 2048
spec 1334 223 1335
spec 2049 1754 2050
+ 1676 1027
+ 245 2052
+ 2039 2042
+ 446 2054
= 2055 493
= 2054 1
+ 223 1753
+ 246 2058
+ 447 486
+ 242 500
= 2060 2061
spec 1353 223 1354
spec 2062 1753 2063
+ 293 1027
+ 246 2065
+ 284 2042
+ 447 2067
= 2068 500
= 2067 1
+ 293 1026
+ 223 2071
+ 284 2041
+ 242 2073
= 2074 486
= 2073 1
+ 293 292
+ 242 2077
+ 284 327
+ 448 2079
= 2080 507
= 2079 1
+ 293 291
+ 290 2083
+ 284 326
+ 325 2085
= 2086 511
spec 726 291 727
refl 2084
law 2089
subst 2087 2083 434 2088 2090
+ 284 511
+ 325 724
= 2092 2093
spec 739 290 740
spec 2094 291 2095
subst 2082 2084 435 2091 2096
refl 2078
law 2098
subst 2081 2077 435 2097 2099
spec 758 292 759
subst 2076 2078 1753 2100 2101
refl 2072
law 2103
subst 2075 2071 1753 2102 2104
spec 785 1026 786
subst 2070 2072 2058 2105 2106
refl 2066
law 2108
subst 2069 2065 2058 2107 2109
+ 2039 1
= 2111 766
spec 1404 293 1405
spec 2112 1027 2113
subst 2057 2066 2059 2110 2114
subst 2057 2059 2045 2064 2115
refl 2053
law 2117
subst 2056 2052 2045 2116 2118
+ 2040 1
+ 446 2111
= 2120 2121
spec 1418 1676 1419
spec 2122 1027 2123
subst 2044 2053 2046 2119 2124
subst 2044 2046 1756 2051 2125
+ 1677 352
+ 2040 400
= 2128 2120
= 400 1
+ 1027 0
add0 1027
law 2132
+ 1027 351
+ 2042 399
+ 2042 1
= 2135 2136
= 399 1
* 837 0
mul0 837
law 2140
= 399 1031
refl 351
law 2143
subst 2142 312 837 1522 2144
subst 2138 2139 0 2141 2145
refl 2134
law 2147
subst 2137 351 0 2146 2148
+ 1 399
= 400 2150
= 394 1
* 1027 51
* 2042 51
= 2154 1
* 1026 51
+ 1547 2156
* 2041 51
+ 1550 2158
= 2159 1
+ 223 2156
+ 242 2158
= 2162 486
= 2158 1
* 292 51
+ 1550 2165
* 327 51
+ 1560 2167
= 2168 1
+ 242 2165
+ 448 2167
= 2171 507
= 2167 1
* 290 51
* 291 51
+ 2174 2175
* 325 51
* 326 51
+ 2177 2178
= 2179 1
+ 290 2175
+ 325 2178
= 2182 511
spec 53 291 308
refl 2181
law 2185
subst 2183 2175 291 2184 2186
+ 1 2178
= 2179 2188
spec 53 290 308
refl 2176
law 2191
subst 2189 2174 290 2190 2192
subst 2180 2181 292 2187 2193
* 327 1
* 325 1
* 326 1
+ 2196 2197
= 2195 2198
* 819 1
* 514 1
+ 2201 56
= 2200 2202
all 2203
spec 77 290 308
spec 2204 291 2205
spec 2199 51 2206
subst 2173 2176 292 2194 2207
refl 2170
law 2209
subst 2172 2165 292 2208 2210
+ 1 2167
= 2168 2212
refl 2166
law 2214
subst 2213 1550 242 1573 2215
subst 2169 2170 1026 2211 2216
* 2041 1
+ 1579 2195
= 2218 2219
spec 1587 292 1588
spec 2220 51 2221
subst 2164 2166 1026 2217 2222
refl 2161
law 2224
subst 2163 2156 1026 2223 2225
+ 1 2158
= 2159 2227
refl 2157
law 2229
subst 2228 1547 223 1597 2230
subst 2160 2161 1027 2226 2231
* 2042 1
+ 1603 2218
= 2233 2234
spec 1609 1026 1610
spec 2235 51 2236
subst 2155 2157 1027 2232 2237
= 394 52
refl 350
law 2240
subst 2239 315 1027 1173 2241
subst 2152 2153 1027 2238 2242
refl 352
law 2244
subst 2151 350 1027 2243 2245
subst 2130 2134 2131 2149 2246
subst 2130 2131 1027 2133 2247
refl 2127
law 2249
subst 2129 352 1027 2248 2250
+ 1 400
= 401 2252
= 388 1
+ 0 1677
spec 3 1677 308
+ 0 348
+ 0 387
= 2258 2
= 387 1
* 1677 51
* 2040 51
= 2262 1
* 1676 51
+ 1197 2264
* 2039 51
+ 1200 2266
= 2267 1
+ 245 2264
+ 446 2266
= 2270 493
= 2266 1
+ 1208 1561
* 284 51
+ 1211 2274
= 2275 1
+ 246 1561
+ 447 2274
= 2278 500
spec 53 293 308
refl 2277
law 2281
subst 2279 1561 293 2280 2282
+ 1 2274
= 2275 2284
refl 2273
law 2286
subst 2285 1208 246 1258 2287
subst 2276 2277 1676 2283 2288
* 2039 1
* 284 1
+ 1264 2291
= 2290 2292
spec 1273 293 1274
spec 2293 51 2294
subst 2272 2273 1676 2289 2295
refl 2269
law 2297
subst 2271 2264 1676 2296 2298
+ 1 2266
= 2267 2300
refl 2265
law 2302
subst 2301 1197 245 1283 2303
subst 2268 2269 1677 2299 2304
* 2040 1
+ 1289 2290
= 2306 2307
spec 1298 1676 1299
spec 2308 51 2309
subst 2263 2265 1677 2305 2310
= 387 52
refl 348
law 2313
subst 2312 337 1677 1723 2314
subst 2260 2261 1677 2311 2315
refl 2257
law 2317
subst 2259 348 1677 2316 2318
+ 1 387
= 388 2320
= 382 1
* 833 0
mul0 833
law 2324
= 382 1031
refl 347
law 2327
subst 2326 340 833 1665 2328
subst 2322 2323 0 2325 2329
refl 349
law 2331
subst 2321 347 0 2330 2332
subst 2254 2257 2255 2319 2333
subst 2254 2255 1677 2256 2334
refl 353
law 2336
subst 2253 349 1677 2335 2337
subst 2037 2127 2038 2251 2338
subst 2037 2038 1756 2126 2339
refl 2034
law 2341
subst 2036 353 1756 2340 2342
+ 1 401
= 402 2344
= 358 1
+ 437 1
+ 450 5
= 2348 1
+ 1 436
+ 285 2350
spec 1367 436 1373
+ 436 1
+ 285 2353
+ 449 5
+ 283 2355
= 2356 509
= 2355 1
+ 1 287
+ 283 2359
spec 1453 1 1454
spec 1370 287 2361
+ 287 1
+ 283 2363
+ 293 5
+ 321 2365
= 2366 722
spec 943 1 944
refl 2364
law 2369
subst 2367 2363 2359 2368 2370
spec 2004 1 2010
subst 2358 2364 2360 2371 2372
subst 2358 2360 2350 2362 2373
refl 2354
law 2375
subst 2357 2353 2350 2374 2376
spec 2019 1 2020
subst 2349 2354 2351 2377 2378
subst 2349 2351 1752 2352 2379
= 358 13
= 323 1
+ 834 287
spec 1387 287 1392
= 323 942
refl 288
law 2386
subst 2385 286 834 1442 2387
subst 2382 2383 437 2384 2388
refl 289
law 2390
subst 2381 288 437 2389 2391
subst 2346 2347 1752 2380 2392
refl 355
law 2394
subst 2345 289 1752 2393 2395
subst 403 2034 1757 2343 2396
subst 403 1757 430 2033 2397
subst 403 430 404 1751 2398
subst 403 404 356 420 2399
mp 357 378 2400
intro 2401
+ 52 411
+ 409 2403
+ 394 1031
+ 388 2405
= 2404 2406
= 1 398
subst 2408 312 315 308 1520
+ 1031 408
+ 394 411
+ 2410 2411
+ 382 52
+ 2413 2411
= 2412 2414
= 1 386
subst 2416 337 340 308 1721
+ 347 341
+ 350 344
+ 2418 2419
refl 2420
law 2421
subst 2415 340 337 2417 2422
subst 2407 315 312 2409 2423
mp 354 2402 2424
mp 295 333 2425
intro 2426
mp 332 308 2427
intro 2428
gen 2429
mp 318 308 2430
intro 2431
dne 2432
intro 2433
s 118
+ 2435 1
= 2436 287
imp 2437 80
all 2438
imp 2439 80
+ 391 1
= 2441 5
imp 2442 80
all 2443
imp 2444 80
+ 395 245
+ 2446 1
* 5 287
+ 2448 392
= 2447 2449
imp 2450 80
all 2451
imp 2452 80
imp 2445 2453
imp 2440 2454
s 287
+ 2456 1
= 2457 293
imp 2458 80
all 2459
imp 2460 80
* 17 293
+ 2462 2448
+ 2463 1
* 5 293
+ 2465 446
= 2464 2466
imp 2467 80
all 2468
imp 2469 80
imp 99 2470
imp 2461 2471
all 2472
= 237 284
imp 2474 80
all 2475
imp 2476 80
* 17 284
+ 2478 223
+ 2479 1
* 5 284
+ 2481 246
= 2480 2482
imp 2483 80
all 2484
imp 2485 80
imp 99 2486
imp 2477 2487
all 2488
all 2489
spec 256 103 308
spec 2490 17 2491
spec 2473 724 2492
spec 2455 2365 2493
= 7 287
imp 2495 80
all 2496
imp 2497 80
+ 0 17
= 1 103
+ 0 103
= 1 2501
spec 3 17 308
refl 2499
law 2504
subst 2502 2499 17 2503 2505
refl 17
law 2507
subst 2500 17 2499 2506 2508
+ 0 118
s 2510
+ 2511 1
= 2512 5
imp 2513 80
all 2514
imp 2515 80
= 1 118
= 1 2510
spec 3 103 308
refl 2501
law 2520
subst 2518 2501 103 2519 2521
refl 103
law 2523
subst 2517 103 2501 2522 2524
subst 2516 2501 103 2525 308
subst 2498 2499 17 2509 2526
mp 241 2494 2527
mp 305 2528 308
mp 319 2434 2529
intro 2530
mp 307 308 2531
intro 308
imp 2453 2445
imp 2440 2534
imp 2470 99
imp 2461 2536
all 2537
imp 2486 99
imp 2477 2539
all 2540
all 2541
spec 262 103 308
spec 2542 17 2543
spec 2538 724 2544
spec 2535 2365 2545
mp 241 2546 2527
mp 319 2547 308
mp 305 2533 2548
intro 2549
+ 397 1
= 2551 393
imp 2552 80
all 2553
imp 2554 80
spec 2553 1 308
+ 348 347
* 289 51
* 294 0
+ 2558 2559
+ 2557 2560
+ 341 338
* 294 51
* 289 0
+ 2563 2564
+ 2562 2565
= 2561 2566
+ 312 2566
+ 315 2566
= 2568 2569
+ 398 1
+ 393 1
= 2571 2572
= 398 393
imp 2573 2574
+ 364 103
* 2576 293
+ 320 118
* 2578 287
+ 2577 2579
+ 2580 17
+ 2581 1
= 2582 8
= 2581 5
imp 2583 2584
all 2585
spec 40 312 308
spec 2586 315 2587
spec 2575 2566 2588
mp 2570 2589 308
intro 2590
+ 408 407
* 328 51
* 358 0
+ 2593 2594
+ 2592 2595
+ 398 2596
= 2597 1
+ 315 2561
+ 393 2596
= 2572 2600
+ 387 382
* 358 51
* 328 0
+ 2603 2604
+ 2602 2605
= 1 2606
refl 2561
law 2608
subst 2607 2561 2566 308 2609
refl 2569
law 2611
subst 2601 2566 2561 2610 2612
+ 393 2606
= 1 2614
= 2614 1
+ 246 574
+ 245 2617
+ 1 2618
+ 1027 2619
+ 447 581
+ 446 2621
+ 5 2622
+ 2042 2623
= 2624 1
+ 1 428
+ 223 2626
spec 851 428 857
+ 1026 2619
+ 223 2629
+ 2041 2623
+ 242 2631
= 2632 486
= 2631 1
+ 246 425
+ 245 2635
+ 1 2636
+ 242 2637
+ 283 1776
+ 447 2639
+ 446 2640
+ 5 2641
+ 448 2642
= 2643 1
+ 242 2636
+ 1 2645
+ 448 2641
+ 5 2647
= 2648 8
= 2647 1
+ 242 2635
+ 245 2651
+ 448 2640
+ 446 2653
= 2654 493
spec 887 425 895
refl 2652
law 2657
subst 2655 2651 427 2656 2658
spec 902 2635 903
subst 2650 2652 428 2659 2660
refl 2646
law 2662
subst 2649 2645 428 2661 2663
spec 854 2636 909
subst 2644 2646 2626 2664 2665
+ 292 2619
+ 242 2667
+ 327 2623
+ 448 2669
= 2670 507
= 2669 1
+ 246 458
+ 245 2673
+ 1 2674
+ 290 2675
+ 447 468
+ 446 2677
+ 5 2678
+ 325 2679
= 2680 1
+ 290 2674
+ 1 2682
+ 325 2678
+ 5 2684
= 2685 8
= 2684 1
+ 290 2673
+ 245 2688
+ 325 2677
+ 446 2690
= 2691 493
= 2690 1
+ 246 503
+ 447 505
= 2695 500
refl 2694
law 2697
subst 2696 503 425 522 2698
spec 537 458 538
subst 2693 2694 2635 2699 2700
refl 2689
law 2702
subst 2692 2688 2635 2701 2703
spec 546 2673 547
subst 2687 2689 2636 2704 2705
refl 2683
law 2707
subst 2686 2682 2636 2706 2708
spec 564 2674 565
subst 2681 2683 2637 2709 2710
+ 291 2619
+ 290 2712
+ 326 2623
+ 325 2714
= 2715 511
= 2714 1
+ 291 2618
+ 1 2718
+ 326 2622
+ 5 2720
= 2721 8
= 2720 1
+ 291 2617
+ 245 2724
+ 326 2621
+ 446 2726
= 2727 493
= 2726 1
+ 246 613
+ 447 615
= 2731 500
refl 2730
law 2733
subst 2732 613 458 630 2734
spec 645 574 646
subst 2729 2730 2673 2735 2736
refl 2725
law 2738
subst 2728 2724 2673 2737 2739
spec 654 2617 655
subst 2723 2725 2674 2740 2741
refl 2719
law 2743
subst 2722 2718 2674 2742 2744
spec 672 2618 673
subst 2717 2719 2675 2745 2746
refl 2713
law 2748
subst 2716 2712 2675 2747 2749
spec 1743 2619 1744
subst 2672 2713 2676 2750 2751
subst 2672 2676 2637 2711 2752
refl 2668
law 2754
subst 2671 2667 2637 2753 2755
+ 2041 1
+ 448 1741
= 2757 2758
spec 993 292 994
spec 2759 2619 2760
subst 2634 2668 2638 2756 2761
subst 2634 2638 2626 2666 2762
refl 2630
law 2764
subst 2633 2629 2626 2763 2765
+ 242 2757
= 2136 2767
spec 1008 1026 1009
spec 2768 2619 2769
subst 2625 2630 2627 2766 2770
subst 2625 2627 430 2628 2771
+ 1027 2561
+ 2042 2606
= 2774 2136
= 2606 1
+ 1677 1752
+ 2040 1758
= 2778 1
+ 1 2617
+ 245 2780
spec 1329 2617 1336
+ 1676 1752
+ 245 2783
+ 2039 1758
+ 446 2785
= 2786 493
= 2785 1
+ 1 574
+ 246 2789
spec 1348 574 1355
+ 293 1752
+ 246 2792
+ 284 1758
+ 447 2794
= 2795 500
= 2794 1
+ 1 706
+ 5 708
= 2799 8
refl 2798
law 2801
subst 2800 706 574 752 2802
spec 794 437 795
subst 2797 2798 2789 2803 2804
refl 2793
law 2806
subst 2796 2792 2789 2805 2807
spec 2112 1752 2113
subst 2788 2793 2790 2808 2809
subst 2788 2790 2780 2791 2810
refl 2784
law 2812
subst 2787 2783 2780 2811 2813
spec 2122 1752 2123
subst 2779 2784 2781 2814 2815
subst 2779 2781 2619 2782 2816
+ 1677 2560
+ 2040 2605
= 2819 2120
= 2605 1
+ 1752 0
add0 1752
law 2823
+ 1752 2559
+ 1758 2604
= 2826 2027
= 2604 1
* 435 0
mul0 435
law 2830
= 2604 1031
refl 2559
law 2833
subst 2832 294 435 1745 2834
subst 2828 2829 0 2831 2835
refl 2825
law 2837
subst 2827 2559 0 2836 2838
+ 1 2604
= 2605 2840
= 2603 1
* 1752 51
* 1758 51
= 2844 1
* 437 51
+ 52 2846
* 450 51
+ 1189 2848
= 2849 1
+ 1 2846
+ 5 2848
= 2852 8
= 2848 1
* 436 51
+ 1219 2855
* 449 51
+ 1220 2857
= 2858 1
+ 285 2855
+ 283 2857
= 2861 509
= 2857 1
+ 1220 1558
+ 1222 1561
= 2865 1
+ 283 1558
+ 321 1561
= 2868 722
refl 2867
law 2870
subst 2869 1558 287 1567 2871
= 2865 1571
refl 2864
law 2874
subst 2873 1220 283 1228 2875
subst 2866 2867 436 2872 2876
* 449 1
+ 1241 1580
= 2878 2879
* 2005 1
* 365 1
+ 2882 56
= 2881 2883
all 2884
spec 77 283 308
spec 2885 287 2886
spec 2880 51 2887
subst 2863 2864 436 2877 2888
refl 2860
law 2890
subst 2862 2855 436 2889 2891
+ 1 2857
= 2858 2893
refl 2856
law 2895
subst 2894 1219 285 1234 2896
subst 2859 2860 437 2892 2897
* 450 1
+ 1240 2878
= 2899 2900
spec 1248 436 1249
spec 2901 51 2902
subst 2854 2856 437 2898 2903
refl 2851
law 2905
subst 2853 2846 437 2904 2906
+ 1 2848
= 2849 2908
refl 2847
law 2910
subst 2909 52 1 1308 2911
subst 2850 2851 1752 2907 2912
* 1758 1
+ 56 2899
= 2914 2915
spec 76 437 1316
spec 2916 51 2917
subst 2845 2847 1752 2913 2918
= 2603 52
refl 2558
law 2921
subst 2920 289 1752 2393 2922
subst 2842 2843 1752 2919 2923
refl 2560
law 2925
subst 2841 2558 1752 2924 2926
subst 2821 2825 2822 2839 2927
subst 2821 2822 1752 2824 2928
refl 2818
law 2930
subst 2820 2560 1752 2929 2931
+ 1 2605
= 2606 2933
= 2602 1
+ 1677 0
add0 1677
law 2937
+ 1677 347
+ 2040 382
= 2940 2120
refl 2939
law 2942
subst 2941 347 0 2330 2943
+ 1 382
= 2602 2945
refl 2557
law 2947
subst 2946 348 1677 2316 2948
subst 2935 2939 2936 2944 2949
subst 2935 2936 1677 2938 2950
subst 2934 2557 1677 2951 2609
subst 2776 2818 2777 2932 2952
subst 2776 2777 2619 2817 2953
refl 2773
law 2955
subst 2775 2561 2619 2954 2956
+ 1 2606
= 2614 2958
refl 2599
law 2960
subst 2959 315 1027 1173 2961
subst 2616 2773 2620 2957 2962
subst 2616 2620 430 2772 2963
subst 2615 2599 430 2964 2961
+ 223 1840
+ 837 2966
+ 242 1847
+ 844 2968
= 2969 1
+ 836 2966
+ 1 2971
+ 843 2968
+ 5 2973
= 2974 8
= 2973 1
+ 223 427
+ 245 2977
spec 2049 427 2050
+ 835 2966
+ 245 2980
+ 842 2968
+ 446 2982
= 2983 493
= 2982 1
+ 223 426
+ 246 2986
spec 2062 426 2063
+ 834 2966
+ 246 2989
+ 841 2968
+ 447 2991
= 2992 500
= 2991 1
+ 223 1771
+ 285 2995
+ 242 1777
+ 283 2997
= 2998 1
+ 223 1795
+ 242 1797
= 3001 486
refl 3000
law 3003
subst 3002 1795 426 1804 3004
spec 1828 1771 1829
subst 2999 3000 2986 3005 3006
+ 283 2966
+ 285 3008
+ 321 2968
+ 283 3010
= 3011 509
= 3010 1
+ 223 1865
+ 242 1867
= 3015 486
refl 3014
law 3017
subst 3016 1865 1771 1904 3018
spec 1923 1840 1924
subst 3013 3014 2995 3019 3020
refl 3009
law 3022
subst 3012 3008 2995 3021 3023
spec 1387 2966 1392
subst 2994 3009 2996 3024 3025
subst 2994 2996 2986 3007 3026
refl 2990
law 3028
subst 2993 2989 2986 3027 3029
spec 1401 2966 1406
subst 2985 2990 2987 3030 3031
subst 2985 2987 2977 2988 3032
refl 2981
law 3034
subst 2984 2980 2977 3033 3035
spec 1415 2966 1420
subst 2976 2981 2978 3036 3037
subst 2976 2978 429 2979 3038
refl 2972
law 3040
subst 2975 2971 429 3039 3041
+ 5 1413
= 1023 3043
spec 22 836 2030
spec 3044 2966 3045
subst 2970 2972 430 3042 3046
+ 837 2566
+ 844 2596
= 3049 1023
= 2596 1
+ 833 435
+ 840 445
= 3053 1
+ 832 435
+ 223 3055
+ 839 445
+ 242 3057
= 3058 486
= 3057 1
spec 989 435 995
subst 3060 1952 1840 1978 3061
refl 3056
law 3063
subst 3059 3055 1840 3062 3064
spec 1004 435 1010
subst 3054 3056 2966 3065 3066
+ 833 2565
+ 840 2595
= 3069 1002
= 2595 1
+ 435 0
add0 435
law 3073
+ 435 2564
+ 445 2594
= 3076 816
= 2594 1
* 1752 0
mul0 1752
law 3080
= 2594 1031
refl 2564
law 3083
subst 3082 289 1752 2393 3084
subst 3078 3079 0 3081 3085
refl 3075
law 3087
subst 3077 2564 0 3086 3088
+ 1 2594
= 2595 3090
= 2593 1
* 435 51
* 445 51
= 3094 1
* 434 51
+ 2174 3096
* 444 51
+ 2177 3098
= 3099 1
+ 290 3096
+ 325 3098
= 3102 511
= 3098 1
+ 2175 1561
+ 2178 2274
= 3106 1
+ 291 1561
+ 326 2274
= 3109 619
refl 3108
law 3111
subst 3110 1561 293 2280 3112
= 3106 2284
refl 3105
law 3115
subst 3114 2175 291 2184 3116
subst 3107 3108 434 3113 3117
* 444 1
+ 2197 2291
= 3119 3120
* 804 1
* 622 1
+ 3123 56
= 3122 3124
all 3125
spec 77 291 308
spec 3126 293 3127
spec 3121 51 3128
subst 3104 3105 434 3118 3129
refl 3101
law 3131
subst 3103 3096 434 3130 3132
+ 1 3098
= 3099 3134
refl 3097
law 3136
subst 3135 2174 290 2190 3137
subst 3100 3101 435 3133 3138
* 445 1
+ 2196 3119
= 3140 3141
spec 2204 434 2205
spec 3142 51 3143
subst 3095 3097 435 3139 3144
= 2593 52
refl 2563
law 3147
subst 3146 294 435 1745 3148
subst 3092 3093 435 3145 3149
refl 2565
law 3151
subst 3091 2563 435 3150 3152
subst 3071 3075 3072 3089 3153
subst 3071 3072 435 3074 3154
refl 3068
law 3156
subst 3070 2565 435 3155 3157
+ 1 2595
= 2596 3159
= 2592 1
+ 833 0
add0 833
law 3163
+ 833 338
+ 840 407
= 3166 1002
refl 3165
law 3168
subst 3167 338 0 1727 3169
+ 1 407
= 2592 3171
refl 2562
law 3173
subst 3172 341 833 1669 3174
subst 3161 3165 3162 3170 3175
subst 3161 3162 833 3164 3176
refl 2566
law 3178
subst 3160 2562 833 3177 3179
subst 3051 3068 3052 3158 3180
subst 3051 3052 2966 3067 3181
refl 3048
law 3183
subst 3050 2566 2966 3182 3184
+ 1 2596
= 2597 3186
refl 2568
law 3188
subst 3187 312 837 1522 3189
subst 2598 3048 2967 3185 3190
subst 2598 2967 430 3047 3191
subst 2598 430 2599 2965 3192
subst 2598 2599 2569 2613 3193
mp 2570 2591 3194
intro 3195
+ 52 2604
+ 2602 3197
+ 2593 1031
+ 2592 3199
= 3198 3200
= 1 358
subst 3202 289 294 308 2391
+ 52 382
+ 2593 2604
+ 3204 3205
+ 408 1031
+ 3207 3205
= 3206 3208
+ 341 347
+ 2563 2559
+ 3210 3211
refl 3212
law 3213
subst 3209 340 337 2417 3214
subst 3201 294 289 3203 3215
mp 2567 3196 3216
mp 316 2556 3217
intro 3218
mp 2555 308 3219
intro 3220
gen 3221
mp 297 308 3222
intro 3223
dne 3224
mp 319 2550 3225
intro 3226
mp 306 2532 3227
intro 3228
intro 3229
intro 3230
gen 3231
gen 3232
gen 3233
gen 3234
gen 3235
gen 3236
gen 3237
gen 3238
intro 3239
= 17 1
imp 3241 80
= 237 5
imp 3243 80
all 3244
imp 3245 80
imp 3242 3246
imp 112 3247
spec 189 5 308
spec 3248 1 3249
mp 99 3250 308
+ 448 242
s 3252
+ 3253 1
= 3254 5
imp 3255 80
all 3256
imp 3257 80
= 243 1
imp 3259 80
imp 3258 3260
spec 168 225 308
spec 3261 228 3262
mp 269 3263 308
+ 1111 223
+ 245 226
= 3265 3266
= 1 17
refl 5
law 3269
subst 3268 5 1 308 3270
+ 226 224
refl 3272
law 3273
subst 3267 1 5 3271 3274
mp 229 3264 3275
intro 3276
mp 166 3251 3277
intro 3278
+ 448 245
+ 3280 1
+ 2448 447
= 3281 3282
imp 3283 80
all 3284
imp 3285 80
imp 3286 112
imp 2440 3287
spec 2538 5 2544
spec 3288 1 3289
mp 241 3290 308
= 244 264
imp 3292 80
all 3293
imp 3294 80
+ 3252 1
= 3296 3253
imp 3297 80
all 3298
imp 3299 80
= 3296 5
imp 3301 80
all 3302
imp 3303 80
imp 3258 3304
imp 3300 3305
+ 888 448
+ 3307 1
= 3308 17
imp 3309 80
all 3310
imp 3311 80
= 3308 5
imp 3313 80
all 3314
imp 3315 80
imp 99 3316
imp 3312 3317
all 3318
s 225
spec 116 225 308
spec 3319 3320 3321
spec 3306 228 3322
spec 93 225 308
mp 3295 3323 3324
mp 269 3325 308
mp 251 3291 3326
mp 99 3279 3327
intro 3328
intro 3329
gen 3330
gen 3331
gen 3332
gen 3333
mp 281 3240 3334
intro 3335
imp 229 80
imp 3260 3258
imp 3304 3338
spec 189 225 308
spec 3339 228 3340
mp 251 3341 308
imp 3246 3242
spec 168 5 308
spec 3343 1 3344
mp 165 3345 308
= 118 103
imp 3347 80
+ 242 226
+ 1111 246
= 3349 3350
imp 3351 3241
imp 3348 3352
= 287 118
imp 3354 80
+ 2448 1111
+ 1159 245
= 3356 3357
imp 3358 95
imp 3355 3359
all 3360
= 293 17
imp 3362 80
+ 2465 224
* 1 293
+ 3365 227
= 3364 3366
imp 3367 95
imp 3363 3368
all 3369
all 3370
spec 234 103 308
spec 3371 17 3372
spec 3361 5 3373
spec 3353 1 3374
mp 222 3375 308
mp 229 3376 308
mp 95 3346 3377
intro 3378
mp 3337 3342 3379
intro 3380
imp 112 3286
imp 2440 3382
spec 2473 5 2492
spec 3383 1 3384
mp 241 3385 308
= 25 147
imp 3387 80
all 3388
imp 3389 80
= 104 236
imp 3391 80
all 3392
imp 3393 80
imp 3246 112
imp 3394 3395
= 119 17
imp 3397 80
all 3398
imp 3399 80
= 119 5
imp 3401 80
all 3402
imp 3403 80
imp 99 3404
imp 3400 3405
all 3406
spec 116 5 308
spec 3407 6 3408
spec 3396 1 3409
spec 93 5 308
mp 3390 3410 3411
mp 165 3412 308
mp 99 3386 3413
mp 251 3381 3414
intro 3415
= 17 103
= 2436 5
imp 3418 80
all 3419
imp 3420 80
= 103 1
imp 3422 80
imp 3421 3423
spec 168 17 308
spec 3424 103 3425
mp 241 3426 308
subst 2517 103 17 308 2524
mp 3417 3427 3428
intro 3429
mp 222 3416 3430
intro 3431
intro 3432
gen 3433
gen 3434
gen 3435
gen 3436
mp 275 3336 3437
intro 3438
+ 103 172
= 3440 118
+ 246 223
+ 199 3442
= 3443 243
+ 200 3442
= 3445 247
+ 447 242
+ 210 3447
+ 3448 1
+ 212 3447
= 3449 3450
imp 3451 80
all 3452
imp 3453 80
* 118 6
+ 3455 1
= 3456 210
imp 3457 80
all 3458
imp 3459 80
imp 3460 123
* 287 6
+ 3462 1
= 3463 212
imp 3464 80
all 3465
imp 3466 80
= 2363 17
imp 3468 80
all 3469
imp 3470 80
imp 3467 3471
all 3472
spec 219 17 308
spec 3473 5 3474
spec 3461 1 3475
mp 216 3476 308
intro 3477
* 118 147
+ 3479 5
+ 3480 1
* 103 147
+ 3482 5
= 3481 3483
imp 3484 80
all 3485
imp 3486 80
+ 3479 1
= 3488 3482
imp 3489 80
all 3490
imp 3491 80
imp 3487 3492
* 287 236
+ 3494 5
+ 3495 1
= 3496 18
imp 3497 80
all 3498
imp 3499 80
+ 3494 1
= 3501 17
imp 3502 80
all 3503
imp 3504 80
imp 3500 3505
all 3506
spec 145 199 308
spec 3507 200 3508
spec 3493 3442 3509
mp 3454 3510 308
mp 216 3478 3511
intro 3512
+ 1267 448
+ 3482 3514
= 8 3515
imp 3516 80
all 3517
imp 3518 80
= 1 3448
refl 3443
law 3521
subst 3520 3443 243 308 3522
= 1 3450
refl 3445
law 3525
subst 3524 3445 247 308 3526
subst 3316 247 3445 3527 308
subst 3519 243 3443 3523 3528
mp 3454 3513 3529
intro 3530
+ 67 447
= 3450 3532
= 1 287
+ 118 6
= 1 3535
refl 3440
law 3537
subst 3536 3440 118 308 3538
refl 118
law 3540
subst 3534 118 3440 3539 3541
= 3450 1
+ 223 246
+ 5 3544
+ 61 3545
* 5 3440
+ 3547 246
* 17 3535
+ 3549 447
= 1 3550
= 3550 1
+ 5 223
+ 61 3553
+ 3554 246
+ 17 242
+ 227 3556
+ 3557 447
= 3558 1
+ 3553 246
+ 61 3560
+ 3556 447
+ 227 3562
+ 227 1
= 3563 3564
+ 3556 1
+ 17 486
= 3566 3567
+ 103 8
= 138 3569
all 3570
spec 23 5 308
spec 3571 223 3572
spec 3568 246 3573
refl 3561
law 3575
subst 3565 3560 3545 3574 3576
+ 3557 1
+ 227 3566
= 3578 3579
+ 246 5
+ 3581 1
+ 246 8
= 3582 3583
all 3584
spec 23 61 308
spec 3585 3553 3586
spec 3580 246 3587
subst 3559 3561 3546 3577 3588
= 3550 1701
= 3549 1
+ 1 103
+ 51 3592
* 5 3593
+ 5 118
+ 51 3595
* 17 3596
= 3597 1
+ 61 223
+ 5 3599
+ 17 3564
+ 227 25
= 3601 3602
+ 5 104
= 3569 3604
all 3605
spec 34 5 308
spec 3606 61 3607
spec 3603 223 3608
* 5 3592
+ 1189 3610
* 17 51
* 17 3595
+ 3612 3613
= 3614 1
+ 5 3610
+ 17 3613
= 3617 25
= 3613 1
+ 56 223
+ 66 242
+ 1 242
= 3621 3622
= 67 224
spec 63 5 308
spec 3624 1 3625
refl 3620
law 3627
subst 3623 56 61 3626 3628
* 103 8
+ 126 1103
= 3630 3631
all 3632
spec 71 5 308
spec 3633 1 3634
spec 69 103 3635
subst 3619 3620 3599 3629 3636
refl 3616
law 3638
subst 3618 3610 3599 3637 3639
+ 1 3613
= 3614 3641
spec 53 5 308
refl 3611
law 3644
subst 3642 1189 5 3643 3645
subst 3615 3616 3600 3640 3646
+ 51 1
* 17 3648
+ 3612 67
= 3649 3650
spec 3633 51 3634
spec 3651 3592 3652
subst 3598 3611 3600 3647 3653
subst 3598 3600 3554 3609 3654
= 3549 67
= 3535 1
+ 103 3648
+ 51 5
+ 118 3659
= 3660 1
+ 51 104
+ 51 1149
= 3663 3648
+ 1 118
= 119 3665
spec 15 103 308
spec 3666 1 3667
refl 3662
law 3669
subst 3664 104 3592 3668 3670
+ 118 3648
+ 51 119
= 3672 3673
+ 287 8
+ 5 2363
= 3675 3676
all 3677
spec 34 103 308
spec 3678 51 3679
spec 3674 1 3680
subst 3661 3662 3593 3671 3681
= 3535 119
= 6 1
+ 1 51
spec 15 1 308
spec 14 51 3686
+ 5 51
= 1 3688
= 3688 1
+ 1 0
s 3691
+ 5 0
s 3693
= 3694 172
add0 1
law 3696
refl 3692
law 3698
subst 3695 3691 1 3697 3699
addS 1 0
law 3701
subst 3690 3692 172 3700 3702
refl 3685
law 3704
subst 3689 3685 172 3703 3705
subst 3684 3685 3648 3687 3706
subst 3683 172 3648 3707 3538
subst 3657 3658 3593 3682 3708
refl 3547
law 3710
subst 3656 3440 3593 3709 3711
subst 3591 3594 3554 3655 3712
refl 3548
law 3714
subst 3590 3547 3554 3713 3715
subst 3552 3555 3546 3589 3716
subst 3551 3548 3546 3717 3715
+ 61 5
+ 3719 3544
+ 227 17
+ 3721 1
= 3722 3602
spec 3585 5 3586
spec 3723 3544 3724
+ 3719 3442
+ 3721 3447
= 3727 3722
spec 1702 223 1703
refl 3726
law 3730
subst 3728 3442 3544 3729 3731
+ 1 3447
= 3450 3733
= 212 1
* 5 3648
* 17 3659
= 3737 1
+ 5 61
= 25 42
spec 15 5 308
spec 3740 61 3741
+ 1189 56
+ 3612 66
= 3744 1
+ 5 56
+ 17 66
= 3747 25
refl 3746
law 3749
subst 3748 56 61 3626 3750
+ 1 66
= 3744 3752
refl 3743
law 3754
subst 3753 1189 5 3643 3755
subst 3745 3746 3739 3751 3756
spec 3651 1 3652
subst 3738 3743 3739 3757 3758
subst 3738 3739 3719 3742 3759
= 212 67
refl 200
law 3762
subst 3761 172 3648 3707 3763
subst 3735 3736 3719 3760 3764
subst 3734 200 3719 3765 3526
subst 3543 3726 3720 3732 3766
subst 3543 3720 3546 3725 3767
subst 3543 3546 3548 3718 3768
subst 3533 3440 118 3542 3769
mp 3446 3531 3770
intro 3771
+ 1103 242
= 3448 3773
= 3448 1
+ 17 246
+ 223 3776
+ 224 3777
* 17 3440
+ 3779 223
* 103 3535
+ 3781 242
= 1 3782
= 3782 1
+ 224 3776
+ 3785 223
+ 103 447
+ 223 3787
+ 3788 242
= 3789 1
+ 3776 223
+ 224 3791
+ 3787 242
+ 223 3793
+ 223 1
= 3794 3795
= 3793 1
+ 17 3544
+ 103 486
+ 242 104
= 3799 3800
+ 118 8
+ 5 119
= 3802 3803
all 3804
spec 34 17 308
spec 3805 223 3806
spec 3801 246 3807
+ 17 3442
+ 103 3447
= 3810 104
refl 3809
law 3812
subst 3811 3442 3544 3729 3813
+ 3787 1
+ 103 500
= 3815 3816
+ 1149 1
= 3818 3802
all 3819
spec 23 17 308
spec 3820 246 3821
spec 3817 223 3822
subst 3797 3809 3798 3814 3823
subst 3797 3798 3777 3808 3824
refl 3792
law 3826
subst 3796 3791 3777 3825 3827
+ 3788 1
+ 223 3815
= 3829 3830
+ 242 5
+ 3832 1
= 3833 849
all 3834
spec 23 224 308
spec 3835 3776 3836
spec 3831 223 3837
subst 3790 3792 3778 3828 3838
= 3782 3622
= 3781 1
* 17 3593
* 103 3596
= 3843 1
+ 224 246
+ 17 3845
+ 103 3795
+ 223 104
= 3847 3848
spec 3805 224 3806
spec 3849 246 3850
* 17 3592
+ 3612 3852
* 103 51
* 103 3595
+ 3854 3855
= 3856 1
+ 17 3852
+ 103 3855
= 3859 104
= 3855 1
+ 67 246
+ 126 447
= 3863 1701
= 1103 226
spec 63 17 308
spec 3865 1 3866
refl 3862
law 3868
subst 3864 67 224 3867 3869
* 118 8
+ 335 1151
= 3871 3872
all 3873
spec 71 17 308
spec 3874 1 3875
spec 3632 103 3876
subst 3861 3862 3845 3870 3877
refl 3858
law 3879
subst 3860 3852 3845 3878 3880
+ 1 3855
= 3856 3882
spec 53 17 308
refl 3853
law 3885
subst 3883 3612 17 3884 3886
subst 3857 3858 3846 3881 3887
* 103 3648
+ 3854 1103
= 3889 3890
spec 3874 51 3875
spec 3891 3592 3892
subst 3844 3853 3846 3888 3893
subst 3844 3846 3785 3851 3894
= 3781 1103
refl 3779
law 3897
subst 3896 3440 3593 3709 3898
subst 3841 3842 3785 3895 3899
refl 3780
law 3901
subst 3840 3779 3785 3900 3902
subst 3784 3786 3778 3839 3903
subst 3783 3780 3778 3904 3902
+ 224 17
+ 3906 3544
+ 223 103
+ 242 447
+ 3908 3909
= 3910 1
+ 224 3798
+ 103 3909
+ 223 3913
= 3914 3795
refl 3912
law 3916
subst 3915 3798 3777 3808 3917
+ 3908 1
= 3919 3848
spec 3835 17 3836
spec 3920 3544 3921
subst 3911 3912 3778 3918 3922
+ 3906 3442
+ 3908 3447
= 3925 3919
refl 3924
law 3927
subst 3926 3442 3544 3729 3928
= 3448 3733
= 210 1
* 103 3659
= 3932 1
+ 17 224
= 104 3592
spec 15 17 308
spec 3935 224 3936
+ 3854 126
= 3938 1
+ 17 67
+ 103 126
= 3941 104
refl 3940
law 3943
subst 3942 67 224 3867 3944
+ 1 126
= 3938 3946
refl 3650
law 3948
subst 3947 3612 17 3884 3949
subst 3939 3940 3934 3945 3950
spec 3891 1 3892
subst 3933 3650 3934 3951 3952
subst 3933 3934 3906 3937 3953
= 210 1103
refl 199
law 3956
subst 3955 172 3648 3707 3957
subst 3931 3649 3906 3954 3958
subst 3930 199 3906 3959 3522
subst 3775 3924 3907 3929 3960
subst 3775 3907 3778 3923 3961
subst 3775 3778 3780 3905 3962
subst 3774 3440 118 3542 3963
mp 3444 3772 3964
intro 3965
+ 2435 5
= 1 3967
= 3967 1
+ 51 103
+ 3970 1
+ 51 118
+ 3972 5
= 3973 1
+ 3972 1
= 3975 3673
+ 3659 1
+ 51 8
= 3977 3978
all 3979
spec 23 51 308
spec 3980 103 3981
spec 3976 1 3982
subst 3974 3662 3593 3671 3983
= 3967 13
= 2435 1
+ 103 51
spec 3666 51 3667
+ 118 51
= 1 3989
= 3989 1
+ 103 0
s 3992
+ 118 0
s 3994
= 3995 172
add0 103
law 3997
refl 3993
law 3999
subst 3996 3992 103 3998 4000
addS 103 0
law 4002
subst 3991 3993 236 4001 4003
refl 3987
law 4005
subst 3990 3987 236 4004 4006
subst 3986 3987 3970 3988 4007
refl 237
law 4009
subst 3985 236 3970 4008 4010
subst 3969 3971 3593 3984 4011
subst 3968 237 3593 4012 4010
subst 3657 3593 237 4013 3709
subst 3657 237 118 308 4014
mp 3441 3966 4015
mp 108 308 4016
intro 4017
gen 4018
mp 240 308 4019
intro 4020
dne 4021
intro 4022
intro 4023
gen 4024
gen 4025
gen 4026
gen 4027
mp 263 3439 4028
intro 4029
= 3296 1684
imp 4031 80
all 4032
imp 4033 80
+ 1292 1267
= 3308 4035
imp 4036 80
all 4037
imp 4038 80
* 1 6
+ 3252 4040
= 4041 1684
spec 4037 4040 308
+ 1151 448
* 5 147
+ 4044 4045
+ 1103 1267
= 4046 4047
= 1 293
+ 287 147
= 1 4050
refl 3535
law 4052
subst 4051 3535 287 308 4053
refl 287
law 4055
subst 4049 287 3535 4054 4056
* 118 4050
+ 4058 1159
+ 4059 4045
* 1 4050
+ 4061 1267
= 4060 4062
= 1 1149
refl 104
law 4065
subst 4064 104 17 308 4066
subst 2500 17 104 4067 2508
* 1149 287
+ 4058 4069
+ 4070 4045
= 4071 1
+ 447 447
+ 103 4073
+ 223 4074
+ 1111 4075
+ 61 4076
+ 1 4077
* 104 3535
+ 4079 447
* 1149 4050
+ 4081 1267
= 1 4082
= 4082 1
+ 1111 3788
+ 61 4085
+ 1 4086
+ 4087 447
+ 118 1267
+ 242 4089
+ 2448 4090
+ 227 4091
+ 5 4092
+ 4093 1267
= 4094 1
+ 4086 447
+ 1 4096
+ 4092 1267
+ 5 4098
= 4099 8
= 4098 1
+ 4085 447
+ 61 4102
+ 4091 1267
+ 227 4104
= 4105 3564
= 4104 1
+ 3788 447
+ 1111 4108
+ 4090 1267
+ 2448 4110
+ 2448 1
= 4111 4112
= 4110 1
+ 3787 447
+ 223 4115
+ 4089 1267
+ 242 4117
= 4118 486
+ 4089 1
+ 118 1350
= 4120 4121
+ 287 5
+ 4123 1
= 4124 3675
all 4125
spec 23 103 308
spec 4126 447 4127
spec 4122 447 4128
refl 4116
law 4130
subst 4119 4115 4074 4129 4131
+ 4090 1
+ 242 4120
= 4133 4134
spec 1008 3787 1009
spec 4135 447 4136
subst 4114 4116 4075 4132 4137
refl 4109
law 4139
subst 4113 4108 4075 4138 4140
+ 4091 1
+ 2448 4133
= 4142 4143
+ 2462 5
+ 4145 1
+ 2462 8
= 4146 4147
all 4148
spec 23 1111 308
spec 4149 3788 4150
spec 4144 447 4151
subst 4107 4109 4076 4141 4152
refl 4103
law 4154
subst 4106 4102 4076 4153 4155
+ 4092 1
+ 227 4142
= 4157 4158
spec 3585 4085 3586
spec 4159 447 4160
subst 4101 4103 4077 4156 4161
refl 4097
law 4163
subst 4100 4096 4077 4162 4164
+ 4093 1
+ 5 4157
= 4166 4167
spec 22 4086 2030
spec 4168 447 4169
subst 4095 4097 4078 4165 4170
+ 1 1267
= 4082 4172
= 4081 1
* 3592 3596
+ 17 287
+ 51 4176
* 3595 4177
= 4178 1
+ 61 1111
+ 1 4180
+ 4181 3788
+ 227 2448
+ 5 4183
+ 4184 4090
= 4185 1
+ 4180 3788
+ 1 4187
+ 4183 4090
+ 5 4189
= 4190 8
+ 4183 1
+ 227 4112
= 4192 4193
spec 3585 1111 3586
spec 4194 3788 4195
refl 4188
law 4197
subst 4191 4187 4086 4196 4198
+ 4184 1
+ 5 4192
= 4200 4201
spec 22 4180 2030
spec 4202 3788 4203
subst 4186 4188 4087 4199 4204
* 1 3596
+ 4206 3843
* 5 4177
* 118 4177
+ 4208 4209
= 4210 1
+ 4181 3843
+ 4184 4209
= 4213 4200
= 4209 1
+ 223 447
+ 103 4216
+ 118 486
+ 242 119
= 4218 4219
spec 3678 223 3679
spec 4220 447 4221
* 118 51
* 118 4176
+ 4223 4224
= 4225 1
+ 118 4224
= 4227 119
= 4224 1
+ 124 1267
= 4230 4172
refl 3863
law 4232
subst 4231 126 223 1647 4233
* 118 25
+ 124 1151
= 4235 4236
* 287 8
* 287 5
+ 4239 1653
= 4238 4240
all 4241
spec 71 103 308
spec 4242 5 4243
spec 4237 118 4244
subst 4229 3863 4216 4234 4245
refl 3859
law 4247
subst 4228 3855 4216 4246 4248
+ 1 4224
= 4225 4250
spec 53 103 308
refl 3856
law 4253
subst 4251 3854 103 4252 4254
subst 4226 3859 4217 4249 4255
* 118 3648
+ 4223 1151
= 4257 4258
spec 4242 51 4243
spec 4259 3595 4260
subst 4215 3856 4217 4256 4261
subst 4215 4217 3788 4222 4262
refl 4212
law 4264
subst 4214 3843 3788 4263 4265
+ 1 4209
= 4210 4267
= 4208 1
* 1 3595
+ 52 4270
* 5 4176
+ 1189 4272
= 4273 1
+ 1 4270
+ 5 4272
= 4276 8
* 5 25
+ 227 56
= 4278 4279
spec 71 1 308
spec 70 5 4281
spec 4280 118 4282
refl 4275
law 4284
subst 4277 4270 4180 4283 4285
+ 1 4272
= 4273 4287
refl 4271
law 4289
subst 4288 52 1 1308 4290
subst 4274 4275 4181 4286 4291
= 3736 3743
spec 70 51 4281
spec 4293 3595 4294
subst 4269 4271 4181 4292 4295
refl 4207
law 4297
subst 4268 4206 4181 4296 4298
subst 4211 4212 4182 4266 4299
* 3595 1
+ 56 1151
= 4301 4302
spec 76 103 1316
spec 4303 3596 4304
subst 4179 4207 4182 4300 4305
subst 4179 4182 4087 4205 4306
* 3592 3535
* 3595 4050
= 4309 4301
= 4050 1
+ 51 17
+ 287 4312
= 4313 1
+ 287 17
+ 51 4315
= 4316 3648
= 2363 2359
spec 15 118 308
spec 4318 5 4319
refl 3663
law 4321
subst 4317 1149 3595 4320 4322
+ 287 3648
+ 51 2363
= 4324 4325
all 980
spec 34 118 308
spec 4327 51 4328
spec 4326 5 4329
subst 4314 3663 3596 4323 4330
= 4050 2363
= 147 1
spec 3740 51 3741
+ 17 51
= 1 4335
= 4335 1
+ 17 0
s 4338
= 4339 172
add0 5
law 4341
refl 3694
law 4343
subst 4340 3693 5 4342 4344
addS 5 0
law 4346
subst 4337 3694 6 4345 4347
refl 3688
law 4349
subst 4336 3688 6 4348 4350
subst 4333 3688 3659 4334 4351
subst 4332 6 3659 4352 4053
subst 4311 3660 3596 4331 4353
refl 4308
law 4355
subst 4310 3535 3596 4354 4356
= 4081 4061
refl 4079
law 4359
subst 4358 104 3592 3668 4360
subst 4174 4308 4175 4357 4361
subst 4174 4175 4087 4307 4362
refl 4080
law 4364
subst 4173 4079 4087 4363 4365
subst 4084 4088 4078 4171 4366
subst 4083 4080 4078 4367 4365
+ 1 61
+ 4076 4369
+ 1267 1267
+ 118 4371
+ 242 4372
+ 2448 4373
+ 5 227
+ 4374 4375
= 4376 1
+ 61 4075
+ 1 4378
+ 1111 4379
+ 227 4373
+ 5 4381
+ 2448 4382
= 4383 1
+ 1111 4378
+ 1 4385
+ 2448 4381
+ 5 4387
= 4388 8
+ 2448 3564
= 4390 4193
+ 2462 1
+ 5 4392
= 4147 4393
all 4394
spec 34 1111 308
spec 4395 61 4396
spec 4391 4075 4397
refl 4386
law 4399
subst 4389 4385 4077 4398 4400
+ 2448 8
+ 5 4112
= 4402 4403
spec 4395 1 4396
spec 4404 4378 4405
subst 4384 4386 4078 4401 4406
+ 4075 4369
+ 1111 4408
+ 4373 4375
+ 2448 4410
= 4411 4112
= 4410 1
+ 61 4074
+ 1 4414
+ 223 4415
+ 227 4372
+ 5 4417
+ 242 4418
= 4419 1
+ 223 4414
+ 1 4421
+ 242 4417
+ 5 4423
= 4424 8
+ 242 3564
+ 227 486
= 4426 4427
spec 855 61 856
spec 4428 4074 4429
refl 4422
law 4431
subst 4425 4421 4378 4430 4432
spec 851 4414 857
subst 4420 4422 4379 4433 4434
+ 4074 4369
+ 223 4436
+ 4372 4375
+ 242 4438
= 4439 486
= 4438 1
+ 61 4073
+ 1 4442
+ 103 4443
+ 227 4371
+ 5 4445
+ 118 4446
= 4447 1
+ 103 4442
+ 1 4449
+ 118 4445
+ 5 4451
= 4452 8
+ 118 3564
+ 227 119
= 4454 4455
spec 3678 61 3679
spec 4456 4073 4457
refl 4450
law 4459
subst 4453 4449 4414 4458 4460
spec 3678 1 3679
spec 3804 4442 4462
subst 4448 4450 4415 4461 4463
+ 4073 4369
+ 103 4465
+ 4371 4375
+ 118 4467
= 4468 119
= 4467 1
+ 61 447
+ 1 4471
+ 447 4472
+ 227 1267
+ 5 4474
+ 1267 4475
= 4476 1
+ 447 4471
+ 1 4478
+ 1267 4474
+ 5 4480
= 4481 8
+ 1267 3564
+ 227 1350
= 4483 4484
* 287 293
+ 4486 8
+ 4486 1
+ 5 4488
= 4487 4489
all 4490
spec 34 447 308
spec 4491 61 4492
spec 4485 447 4493
refl 4479
law 4495
subst 4482 4478 4442 4494 4496
spec 4491 1 4492
spec 1352 4471 4498
subst 4477 4479 4443 4497 4499
+ 447 4369
+ 447 4501
+ 1267 4375
+ 1267 4503
= 4504 1350
= 4503 1
+ 447 61
+ 1 4507
+ 1267 227
+ 5 4509
= 4510 8
= 1350 4172
spec 15 447 308
spec 4512 61 4513
refl 4508
law 4515
subst 4511 4507 4471 4514 4516
spec 1352 61 4498
subst 4506 4508 4472 4517 4518
refl 4502
law 4520
subst 4505 4501 4472 4519 4521
+ 4371 1
+ 1267 1350
= 4523 4524
+ 4486 5
+ 4526 1
= 4527 4487
all 4528
spec 23 447 308
spec 4529 447 4530
spec 4525 4369 4531
subst 4470 4502 4473 4522 4532
subst 4470 4473 4443 4500 4533
refl 4466
law 4535
subst 4469 4465 4443 4534 4536
+ 4372 1
+ 118 4523
= 4538 4539
spec 4126 4073 4127
spec 4540 4369 4541
subst 4441 4466 4444 4537 4542
subst 4441 4444 4415 4464 4543
refl 4437
law 4545
subst 4440 4436 4415 4544 4546
+ 4373 1
+ 242 4538
= 4548 4549
spec 1008 4074 1009
spec 4550 4369 4551
subst 4413 4437 4416 4547 4552
subst 4413 4416 4379 4435 4553
refl 4409
law 4555
subst 4412 4408 4379 4554 4556
+ 4374 1
+ 2448 4548
= 4558 4559
spec 4149 4075 4150
spec 4560 4369 4561
subst 4377 4409 4380 4557 4562
subst 4377 4380 4078 4407 4563
+ 4076 4040
+ 4374 4045
= 4566 4558
= 4045 1
* 1 3659
* 5 4312
= 4570 1
+ 52 61
+ 1189 227
+ 1 227
= 4573 4574
refl 4572
law 4576
subst 4575 52 1 1308 4577
spec 4293 5 4294
subst 4571 4572 4369 4578 4579
= 4045 56
refl 4040
law 4582
subst 4581 6 3659 4352 4583
subst 4568 4569 4369 4580 4584
refl 4565
law 4586
subst 4567 4040 4369 4585 4587
+ 1 4045
= 4071 4589
* 104 118
+ 3781 4591
= 4070 1
+ 1111 447
+ 3788 4594
+ 2448 1267
+ 4090 4596
= 4597 1
+ 1111 4074
+ 223 4599
+ 242 4112
+ 2448 486
= 4601 4602
spec 855 1111 856
spec 4603 4074 4604
+ 3787 4594
+ 223 4606
+ 4089 4596
+ 242 4608
= 4609 486
= 4608 1
+ 1111 4073
+ 103 4612
+ 118 4112
+ 2448 119
= 4614 4615
spec 3678 1111 3679
spec 4616 4073 4617
+ 447 4594
+ 103 4619
+ 1267 4596
+ 118 4621
= 4622 119
+ 1267 4112
+ 2448 1350
= 4624 4625
spec 4491 1111 4492
spec 4626 447 4627
refl 4620
law 4629
subst 4623 4619 4612 4628 4630
spec 4122 4594 4128
subst 4611 4620 4613 4631 4632
subst 4611 4613 4599 4618 4633
refl 4607
law 4635
subst 4610 4606 4599 4634 4636
spec 4135 4594 4136
subst 4598 4607 4600 4637 4638
subst 4598 4600 4076 4605 4639
+ 3788 4591
+ 4090 4069
= 4642 4133
= 4069 1
* 3592 118
spec 4303 118 4304
= 4069 1159
refl 4591
law 4648
subst 4647 104 3592 3668 4649
subst 4644 4645 4594 4646 4650
refl 4641
law 4652
subst 4643 4591 4594 4651 4653
+ 1 4069
= 4070 4655
= 4058 1
= 4058 1151
refl 3781
law 4659
subst 4658 3535 3596 4354 4660
subst 4657 3843 3788 4263 4661
refl 4592
law 4663
subst 4656 3781 3788 4662 4664
subst 4593 4641 4595 4654 4665
subst 4593 4595 4076 4640 4666
+ 4592 4040
refl 4668
law 4669
subst 4590 4592 4076 4667 4670
subst 4072 4565 4370 4588 4671
subst 4072 4370 4078 4564 4672
subst 4072 4078 4080 4368 4673
subst 4063 104 17 4068 4674
subst 4048 3535 287 4057 4675
mp 4042 4043 4676
intro 4677
mp 4039 308 4678
intro 4679
gen 4680
mp 107 308 4681
intro 4682
dne 4683
intro 4684
mp 3441 4685 4015
mp 4034 308 4686
intro 4687
gen 4688
mp 240 308 4689
intro 4690
dne 4691
intro 4692
intro 4693
gen 4694
gen 4695
gen 4696
gen 4697
mp 257 4030 4698
intro 4699
imp 123 80
= 104 118
imp 4702 80
all 4703
imp 4704 80
imp 3417 80
+ 224 223
+ 227 226
= 4707 4708
spec 177 1 308
mp 171 4710 308
+ 118 172
= 4712 287
* 103 172
+ 4714 3909
+ 199 3909
= 4715 4716
= 4714 199
* 118 172
= 4719 4714
imp 4720 3347
* 287 172
= 4722 200
= 287 5
imp 4723 4724
all 4725
spec 208 103 308
spec 4726 17 4727
spec 4721 1 4728
= 3456 211
= 3455 210
imp 4730 4731
* 287 147
+ 4733 1
= 4734 8
= 4733 5
imp 4735 4736
all 4737
spec 40 4714 308
spec 4738 199 4739
spec 4732 3909 4740
mp 4717 4741 308
mp 4718 4729 4742
intro 4743
+ 448 1267
+ 3455 4745
= 4746 1
* 103 4712
+ 242 4748
+ 287 6
* 118 4750
+ 448 4751
= 4752 1
* 17 4712
+ 447 4754
* 103 4750
+ 1267 4756
= 4757 1
+ 17 3909
+ 224 4759
+ 210 4745
= 1 4761
= 4761 1
+ 3906 3909
spec 3920 3909 3921
+ 1 4745
= 4761 4766
refl 4716
law 4768
subst 4767 199 3906 3959 4769
subst 4763 4764 4760 4765 4770
subst 4762 4716 4760 4771 4769
+ 224 3556
+ 447 4773
+ 103 448
+ 223 4775
+ 1267 4776
= 4777 1
+ 447 3556
+ 224 4779
+ 1267 4775
+ 223 4781
= 4782 3795
= 4781 1
+ 17 3447
+ 103 3514
= 4786 104
spec 4512 242 4513
refl 4785
law 4789
subst 4787 3447 3909 4788 4790
+ 1267 104
+ 103 1350
= 4792 4793
spec 4491 17 4492
spec 4794 242 4795
subst 4784 4785 4759 4791 4796
refl 4780
law 4798
subst 4783 4779 4759 4797 4799
+ 1267 3795
+ 223 1350
= 4801 4802
spec 4491 224 4492
spec 4803 3556 4804
subst 4778 4780 4760 4800 4805
= 4757 1350
= 4756 1
+ 51 3665
* 17 4809
+ 5 287
+ 51 4811
* 103 4812
= 4813 1
+ 224 242
+ 17 4815
spec 3849 242 3850
* 17 3665
+ 3612 4818
* 103 4811
+ 3854 4820
= 4821 1
+ 17 4818
+ 103 4820
= 4824 104
= 4820 1
+ 67 242
+ 126 448
= 4828 1638
refl 4827
law 4830
subst 4829 67 224 3867 4831
spec 3632 118 3876
subst 4826 4827 4815 4832 4833
refl 4823
law 4835
subst 4825 4818 4815 4834 4836
+ 1 4820
= 4821 4838
refl 4819
law 4840
subst 4839 3612 17 3884 4841
subst 4822 4823 4816 4837 4842
spec 3891 3665 3892
subst 4814 4819 4816 4843 4844
subst 4814 4816 4773 4817 4845
= 4756 1103
= 4750 1
+ 287 3659
= 4849 1
+ 51 4123
= 4851 3648
spec 4318 1 4319
refl 3673
law 4854
subst 4852 119 3665 4853 4855
spec 4326 1 4329
subst 4850 3673 4809 4856 4857
= 4750 2363
refl 4712
law 4860
subst 4859 172 3648 3707 4861
subst 4848 3672 4809 4858 4862
refl 4754
law 4864
subst 4847 4712 4809 4863 4865
subst 4808 4810 4773 4846 4866
refl 4755
law 4868
subst 4807 4754 4773 4867 4869
subst 4758 4774 4760 4806 4870
subst 4758 4760 4716 4772 4871
+ 448 1151
+ 1267 1103
= 4873 4874
= 1 4750
subst 4876 4712 287 308 4861
subst 4875 287 4712 4877 308
subst 4753 4755 4716 4872 4878
+ 242 3787
+ 226 4880
= 1 4752
+ 226 3787
+ 242 4883
+ 245 1
+ 448 4885
+ 245 507
= 4886 4887
spec 893 226 894
spec 4888 3787 4889
= 4752 507
= 4751 1
* 103 4809
* 118 4812
= 4894 1
+ 226 447
+ 103 4896
+ 118 4885
+ 245 119
= 4898 4899
spec 3678 226 3679
spec 4900 447 4901
* 103 3665
+ 3854 4903
* 118 4811
+ 4223 4905
= 4906 1
+ 103 4903
+ 118 4905
= 4909 119
= 4905 1
+ 1103 447
+ 335 1267
= 4913 4172
spec 1645 1 1646
refl 4912
law 4916
subst 4914 1103 226 4915 4917
spec 4242 1 4243
spec 3873 118 4919
subst 4911 4912 4896 4918 4920
refl 4908
law 4922
subst 4910 4903 4896 4921 4923
+ 1 4905
= 4906 4925
refl 4904
law 4927
subst 4926 3854 103 4252 4928
subst 4907 4908 4897 4924 4929
spec 4259 3665 4260
subst 4895 4904 4897 4930 4931
subst 4895 4897 4883 4902 4932
= 4751 1151
refl 4748
law 4935
subst 4934 4712 4809 4863 4936
subst 4892 4893 4883 4933 4937
refl 4749
law 4939
subst 4891 4748 4883 4938 4940
subst 4753 4884 4881 4890 4941
subst 4882 4749 4881 4942 4940
+ 226 103
+ 4944 3909
+ 245 118
+ 4946 4745
= 4947 1
+ 226 3913
+ 118 4745
+ 245 4950
= 4951 4885
+ 118 507
+ 448 119
= 4953 4954
spec 3678 242 3679
spec 4955 447 4956
refl 4949
law 4958
subst 4952 3913 4880 4957 4959
+ 4946 1
= 4961 4899
+ 446 5
+ 4963 1
= 4964 1327
all 4965
spec 23 226 308
spec 4966 103 4967
spec 4962 3909 4968
subst 4948 4949 4881 4960 4969
= 4746 4766
= 3455 1
* 118 3659
= 4973 1
+ 103 226
spec 3666 226 3667
+ 4223 335
= 4977 1
+ 103 1103
+ 118 335
= 4980 119
refl 4979
law 4982
subst 4981 1103 226 4915 4983
+ 1 335
= 4977 4985
refl 3890
law 4987
subst 4986 3854 103 4252 4988
subst 4978 4979 4975 4984 4989
spec 4259 1 4260
subst 4974 3890 4975 4990 4991
subst 4974 4975 4944 4976 4992
= 3455 1151
refl 4714
law 4995
subst 4994 172 3648 3707 4996
subst 4972 3889 4944 4993 4997
refl 4715
law 4999
subst 4971 4714 4944 4998 5000
subst 4747 4945 4881 4970 5001
subst 4747 4881 4749 4943 5002
subst 4747 4749 4716 4879 5003
mp 4717 4744 5004
intro 5005
= 2363 293
= 1 6
subst 3268 5 172 308 3270
refl 172
law 5010
subst 5008 172 5 5009 5011
subst 5007 5 172 5012 308
mp 4713 5006 5013
mp 221 308 5014
intro 5015
gen 5016
mp 175 4711 5017
intro 5018
dne 5019
intro 5020
= 103 118
= 118 1
= 118 119
= 1 5
refl 1
law 5026
subst 5025 1 0 308 5027
= 1 3994
refl 3992
law 5030
subst 5029 3992 103 3998 5031
subst 5024 0 1 5028 5032
subst 5023 104 118 308 5033
mp 5022 308 5034
intro 5035
mp 171 5021 5036
mp 37 308 5037
intro 5038
gen 5039
mp 4704 308 5040
intro 5041
dne 5042
intro 5043
= 1616 1
= 1 1700
+ 246 1
+ 1 246
= 5047 5048
spec 15 227 308
spec 5049 226 5050
refl 4708
law 5052
subst 5046 4708 228 5051 5053
subst 3259 228 4708 5054 308
= 1 243
= 486 3622
spec 15 223 308
spec 5057 224 5058
refl 225
law 5060
subst 5056 225 4707 5059 5061
subst 5045 225 4708 5055 5062
mp 4709 5044 5063
intro 5064
subst 2500 17 103 308 2508
mp 221 308 5066
intro 5067
mp 4706 5065 5068
intro 5069
= 2363 5
imp 5071 80
all 5072
imp 5073 80
imp 5074 80
= 8 287
imp 5076 80
all 5077
imp 5078 80
imp 5075 5079
spec 185 103 308
spec 5080 17 5081
mp 4701 5082 308
mp 4705 5070 5083
mp 95 308 5084
intro 5085
+ 287 172
= 5087 118
+ 448 446
+ 199 5089
+ 4714 5089
= 5090 5091
= 199 4714
= 4714 4719
imp 5094 5022
= 4719 200
= 118 5
imp 5096 5097
all 5098
spec 208 17 308
spec 5099 103 5100
spec 5095 1 5101
= 211 3456
= 210 3455
imp 5103 5104
= 3488 8
= 3479 5
imp 5106 5107
all 5108
spec 40 199 308
spec 5109 4714 5110
spec 5105 5089 5111
mp 5092 5112 308
mp 5093 5102 5113
subst 2500 17 103 5114 2508
intro 5115
+ 888 1292
+ 210 5117
= 5118 1
* 17 5087
+ 448 5120
+ 293 6
* 103 5122
+ 888 5123
= 5124 1
* 103 5087
+ 446 5126
* 118 5122
+ 1292 5128
= 5129 1
+ 446 4775
+ 226 5131
+ 3455 5117
= 1 5133
= 5133 1
+ 446 448
+ 4944 5136
+ 1292 888
+ 4946 5138
= 5139 1
+ 103 5136
+ 226 5141
+ 118 5138
+ 245 5143
= 5144 4885
+ 118 1331
+ 1292 119
= 5146 5147
spec 3678 446 3679
spec 5148 448 5149
refl 5142
law 5151
subst 5145 5141 5131 5150 5152
spec 4962 5136 4968
subst 5140 5142 5132 5153 5154
+ 4944 5089
+ 4946 5117
= 5157 4961
+ 1 888
= 890 5159
spec 15 448 308
spec 5160 446 5161
refl 5156
law 5163
subst 5158 5089 5136 5162 5164
+ 1 5117
= 5133 5166
refl 5091
law 5168
subst 5167 4714 4944 4998 5169
subst 5135 5156 5137 5165 5170
subst 5135 5137 5132 5155 5171
subst 5134 5091 5132 5172 5169
+ 226 4775
+ 446 5174
+ 1292 4885
+ 245 1331
= 5176 5177
+ 291 8
+ 291 1
+ 5 5180
= 5179 5181
all 5182
spec 34 446 308
spec 5183 226 5184
spec 5178 4775 5185
= 5129 1331
= 5128 1
+ 51 2359
* 103 5189
+ 5 293
+ 51 5191
* 118 5192
= 5193 1
+ 226 448
+ 103 5195
spec 4900 448 4901
* 103 2359
+ 3854 5198
* 118 5191
+ 4223 5200
= 5201 1
+ 103 5198
+ 118 5200
= 5204 119
= 5200 1
+ 1103 448
+ 335 888
= 5208 5159
refl 5207
law 5210
subst 5209 1103 226 4915 5211
spec 3873 287 4919
subst 5206 5207 5195 5212 5213
refl 5203
law 5215
subst 5205 5198 5195 5214 5216
+ 1 5200
= 5201 5218
refl 5199
law 5220
subst 5219 3854 103 4252 5221
subst 5202 5203 5196 5217 5222
spec 4259 2359 4260
subst 5194 5199 5196 5223 5224
subst 5194 5196 5174 5197 5225
= 5128 1151
= 5122 1
+ 293 3659
= 5229 1
+ 51 2365
= 5231 3648
refl 4325
law 5233
subst 5232 2363 2359 2368 5234
+ 293 3648
+ 51 941
= 5236 5237
spec 952 51 953
spec 5238 1 5239
subst 5230 4325 5189 5235 5240
= 5122 941
refl 5087
law 5243
subst 5242 172 3648 3707 5244
subst 5228 4324 5189 5241 5245
refl 5126
law 5247
subst 5227 5087 5189 5246 5248
subst 5188 5190 5174 5226 5249
refl 5127
law 5251
subst 5187 5126 5174 5250 5252
subst 5130 5175 5132 5186 5253
subst 5130 5132 5091 5173 5254
+ 888 1103
+ 1292 1151
= 5256 5257
= 1 5122
subst 5259 5087 118 308 5244
subst 5258 118 5087 5260 308
subst 5125 5127 5091 5255 5261
+ 17 5136
+ 224 5263
= 1 5124
+ 17 446
+ 224 5266
+ 448 5267
+ 103 1292
+ 223 5269
+ 888 5270
= 5271 1
+ 448 5266
+ 224 5273
+ 888 5269
+ 223 5275
= 5276 3795
= 5275 1
+ 17 5089
+ 103 5117
= 5280 104
refl 5279
law 5282
subst 5281 5089 5136 5162 5283
+ 888 104
+ 103 890
= 5285 5286
* 287 284
+ 5288 8
+ 5288 1
+ 5 5290
= 5289 5291
all 5292
spec 34 448 308
spec 5293 17 5294
spec 5287 446 5295
subst 5278 5279 5263 5284 5296
refl 5274
law 5298
subst 5277 5273 5263 5297 5299
+ 888 3795
+ 223 890
= 5301 5302
spec 5293 224 5294
spec 5303 5266 5304
subst 5272 5274 5264 5300 5305
= 5124 890
= 5123 1
* 17 5189
* 103 5192
= 5310 1
+ 224 446
+ 17 5312
spec 3849 446 3850
* 17 2359
+ 3612 5315
* 103 5191
+ 3854 5317
= 5318 1
+ 17 5315
+ 103 5317
= 5321 104
= 5317 1
+ 67 446
+ 126 1292
+ 1 1292
= 5325 5326
refl 5324
law 5328
subst 5327 67 224 3867 5329
spec 3632 287 3876
subst 5323 5324 5312 5330 5331
refl 5320
law 5333
subst 5322 5315 5312 5332 5334
+ 1 5317
= 5318 5336
refl 5316
law 5338
subst 5337 3612 17 3884 5339
subst 5319 5320 5313 5335 5340
spec 3891 2359 3892
subst 5311 5316 5313 5341 5342
subst 5311 5313 5267 5314 5343
= 5123 1103
refl 5120
law 5346
subst 5345 5087 5189 5246 5347
subst 5308 5309 5267 5344 5348
refl 5121
law 5350
subst 5307 5120 5267 5349 5351
subst 5125 5268 5264 5306 5352
subst 5265 5121 5264 5353 5351
+ 3906 5136
spec 3920 5136 3921
+ 3906 5089
+ 3908 5117
= 5358 3919
refl 5357
law 5360
subst 5359 5089 5136 5162 5361
= 5118 5166
refl 5090
law 5364
subst 5363 199 3906 3959 5365
subst 5119 5357 5355 5362 5366
subst 5119 5355 5264 5356 5367
subst 5119 5264 5121 5354 5368
subst 5119 5121 5091 5262 5369
mp 5092 5116 5370
intro 5371
= 941 287
subst 5373 5 172 5012 308
mp 5088 5372 5374
mp 221 308 5375
intro 5376
gen 5377
mp 175 4711 5378
intro 5379
dne 5380
intro 5381
= 287 1
= 287 2363
+ 287 0
= 1 5385
add0 118
law 5387
refl 3994
law 5389
subst 5386 3994 118 5388 5390
subst 5384 0 1 5028 5391
subst 5383 119 103 308 5392
mp 3347 308 5393
intro 5394
mp 171 5382 5395
mp 37 308 5396
intro 5397
gen 5398
mp 122 308 5399
intro 5400
dne 5401
mp 95 308 5402
intro 5403
mp 4701 5086 5404
intro 5405
dne 5406
intro 5407
intro 5408
gen 5409
gen 5410
gen 5411
gen 5412
mp 235 4700 5413
intro 5414
imp 108 80
imp 3422 3404
spec 101 17 308
spec 5417 5 5418
imp 4718 221
spec 5099 5 5100
spec 5420 1 5421
+ 212 1
= 5423 210
imp 5424 80
all 5425
imp 5426 80
= 3488 5
imp 5428 80
all 5429
imp 5430 80
= 8 3479
imp 5432 80
all 5433
imp 5434 80
imp 5435 3931
imp 5431 5436
spec 193 199 308
spec 5437 200 5438
mp 216 5439 308
= 7 6
imp 5441 80
all 5442
imp 5443 80
= 25 103
imp 5445 80
all 5446
imp 5447 80
+ 3482 1
= 5449 335
imp 5450 80
all 5451
imp 5452 80
imp 165 5453
imp 4705 5454
= 119 287
imp 5456 80
all 5457
imp 5458 80
= 125 4239
imp 5460 80
all 5461
imp 5462 80
imp 99 5463
imp 5459 5464
all 5465
= 2363 103
imp 5467 80
all 5468
imp 5469 80
+ 384 1
= 5471 126
imp 5472 80
all 5473
imp 5474 80
imp 99 5475
imp 5470 5476
all 5477
all 5478
spec 135 5 308
spec 5479 17 5480
spec 5466 172 5481
spec 5455 172 5482
imp 3404 80
= 8 118
imp 5485 80
all 5486
imp 5487 80
imp 5484 5488
spec 185 17 308
spec 5489 5 5490
mp 5416 5491 308
mp 5448 5483 5492
spec 83 172 308
mp 5444 5493 5494
mp 5427 5440 5495
mp 201 5422 5496
mp 37 5419 5497
mp 108 308 5498
intro 5499
mp 108 308 308
intro 5501
mp 5416 5500 5502
intro 5503
dne 5504
intro 5505
gen 5506
gen 5507
gen 5508
mp 220 5415 5509
intro 5510
= 200 199
imp 5093 3417
imp 4705 5513
= 4714 200
= 103 5
imp 5515 5516
imp 3400 5517
all 5518
spec 205 5 308
spec 5519 17 5520
spec 5514 1 5521
mp 5448 5522 5492
= 1 210
subst 5524 199 200 308 3957
mp 5512 5523 5525
subst 3268 5 17 5526 3270
mp 37 308 5527
intro 5528
imp 123 5420
imp 3471 5098
all 5531
spec 205 17 308
spec 5532 5 5533
spec 5530 1 5534
mp 108 5535 308
mp 201 5536 308
mp 37 308 5537
intro 5538
mp 5416 5529 5539
intro 5540
dne 5541
intro 5542
gen 5543
gen 5544
gen 5545
mp 209 5511 5546
intro 5547
= 4040 0
subst 5023 104 17 308 5033
intro 5550
+ 61 1
= 5552 0
= 3564 0
imp 5554 170
spec 197 61 308
spec 5555 1 5556
+ 227 5
= 5558 1
= 1 4045
mulS 1 5
law 5561
subst 5560 4040 5552 5562 4583
subst 5559 4040 0 308 5563
mp 5553 5557 5564
mp 170 5551 5565
intro 5566
+ 210 4040
+ 210 0
= 5568 5569
= 4589 3691
= 4045 0
imp 5571 5572
* 17 236
+ 1 5574
= 5575 13
= 5574 5
imp 5576 5577
all 5578
spec 46 4040 308
spec 5579 0 5580
spec 5573 210 5581
+ 3479 4045
= 5583 1
* 104 6
* 1149 147
= 5586 1
= 3482 1
+ 3479 0
= 1 5589
add0 210
law 5591
refl 5569
law 5593
subst 5590 5569 210 5592 5594
= 1 3479
refl 210
law 5597
subst 5596 210 212 308 5598
subst 5588 210 5569 5595 5599
* 1 147
= 5586 5601
refl 5585
law 5603
subst 5602 104 17 308 5604
subst 5587 212 5569 5600 5605
+ 61 3908
+ 1 5607
= 1 5586
* 3592 3659
* 3595 4312
= 5611 1
+ 4369 3908
+ 4375 1
+ 5 3564
= 5614 5615
spec 22 61 2030
spec 5616 3908 5617
+ 4569 3932
* 118 4312
+ 4570 5620
= 5621 1
+ 4369 3932
+ 4375 5620
= 5624 5614
= 5620 1
+ 103 223
spec 3666 223 3667
+ 4223 124
= 5629 1
+ 118 124
= 5631 119
refl 3941
law 5633
subst 5632 126 223 1647 5634
= 5629 1651
refl 3938
law 5637
subst 5636 3854 103 4252 5638
subst 5630 3941 5627 5635 5639
spec 4259 5 4260
subst 5626 3938 5627 5640 5641
subst 5626 5627 3908 5628 5642
refl 5623
law 5644
subst 5625 3932 3908 5643 5645
+ 1 5620
= 5621 5647
refl 5619
law 5649
subst 5648 4569 4369 4580 5650
subst 5622 5623 5613 5646 5651
spec 4303 3659 4304
subst 5612 5619 5613 5652 5653
subst 5612 5613 5608 5618 5654
* 3592 6
* 3595 147
= 5657 4301
refl 5656
law 5659
subst 5658 6 3659 4352 5660
subst 5602 104 3592 3668 5604
subst 5587 5656 5610 5661 5662
subst 5587 5610 5608 5655 5663
subst 5609 5585 5608 5664 5604
+ 3908 4369
+ 242 118
+ 5667 4375
= 5668 1
+ 61 103
+ 1 5670
+ 223 5671
+ 227 118
+ 5 5673
+ 242 5674
= 5675 1
+ 223 5670
+ 1 5677
+ 242 5673
+ 5 5679
= 5680 8
spec 4428 103 4429
refl 5678
law 5683
subst 5681 5677 5607 5682 5684
spec 851 5670 857
subst 5676 5678 5608 5685 5686
+ 103 4369
+ 223 5688
+ 118 4375
+ 242 5690
= 5691 486
= 5690 1
+ 103 61
+ 1 5694
+ 118 227
+ 5 5696
= 5697 8
spec 3666 61 3667
refl 5695
law 5700
subst 5698 5694 5670 5699 5701
spec 3804 61 4462
subst 5693 5695 5671 5702 5703
refl 5689
law 5705
subst 5692 5688 5671 5704 5706
+ 5667 1
= 5708 4219
spec 1008 103 1009
spec 5709 4369 5710
subst 5669 5689 5672 5707 5711
subst 5669 5672 5608 5687 5712
+ 3908 4040
+ 5667 4045
= 5715 5708
refl 5714
law 5717
subst 5716 4040 4369 4585 5718
= 5583 4589
= 3479 1
= 3479 1151
subst 5722 6 3659 4352 5598
subst 5721 3932 3908 5643 5723
refl 5568
law 5725
subst 5720 210 3908 5724 5726
subst 5584 5714 5666 5719 5727
subst 5584 5666 5608 5713 5728
subst 5584 5608 5585 5665 5729
subst 5584 5585 5569 5606 5730
mp 5570 5582 5731
mp 5549 5567 5732
mp 221 308 5733
intro 5734
gen 5735
mp 107 308 5736
intro 5737
dne 5738
intro 5739
intro 5740
gen 5741
gen 5742
gen 5743
mp 206 5548 5744
intro 5745
+ 5 172
= 5747 0
= 172 0
imp 5748 5749
imp 196 5750
all 5751
= 3691 0
= 0 0
imp 5753 5754
ind 196
refl 0
law 5757
intro 5758
mp 5755 5756 5759
= 9 0
nz 8
law 5762
s 18
= 5764 1
+ 17 6
= 1 5766
addS 5 1
law 5768
refl 5747
law 5770
subst 5767 5747 9 5769 5771
subst 5765 5747 0 308 5772
mp 5761 5763 5773
intro 5774
dne 5775
intro 5776
intro 5777
gen 5778
mp 5752 5760 5779
gen 5780
mp 198 5746 5781
intro 5782
= 148 17
imp 5784 80
all 5785
imp 5786 80
spec 160 5 308
= 237 17
imp 5789 80
all 5790
imp 5791 80
imp 99 3246
imp 5792 5793
= 2436 17
imp 5795 80
all 5796
imp 5797 80
imp 99 3421
imp 5798 5799
all 5800
spec 116 6 308
spec 5801 1 5802
spec 5794 5 5803
mp 166 3251 308
mp 165 5804 5805
mp 183 5806 308
mp 5787 5788 5807
intro 5808
dne 5809
intro 5810
intro 5811
gen 5812
gen 5813
mp 194 5783 5814
intro 5815
= 2436 103
imp 5817 80
all 5818
imp 5819 80
spec 5818 1 308
+ 118 17
= 1 5822
refl 137
law 5824
subst 5823 137 17 308 5825
subst 2500 17 137 5826 2508
= 3967 119
subst 3536 3440 3593 3709 3538
subst 3969 3593 3440 5829 4012
subst 5828 172 5 5009 5830
subst 3969 137 17 5827 5831
mp 5789 5821 5832
intro 5833
mp 5820 308 5834
intro 5835
gen 5836
mp 175 4711 5837
intro 5838
dne 5839
mp 5792 308 5840
intro 5841
= 103 104
= 1 3992
add0 17
law 5845
refl 4338
law 5847
subst 5844 4338 17 5846 5848
subst 5843 0 1 5028 5849
subst 3422 25 5 308 5850
mp 37 308 5851
intro 5852
dne 5853
mp 5792 308 5854
intro 5855
mp 171 5842 5856
intro 5857
dne 5858
mp 5792 308 5859
intro 5860
gen 5861
mp 98 308 5862
intro 5863
dne 5864
intro 5865
intro 5866
gen 5867
gen 5868
mp 190 5816 5869
intro 5870
imp 165 80
= 8 147
imp 5873 80
all 5874
imp 5875 80
imp 5872 5876
all 5877
imp 185 5878
all 5879
imp 88 80
imp 195 80
all 5882
imp 5883 80
imp 5881 5884
all 5885
ind 185
spec 88 1 308
mp 88 308 5888
intro 5889
dne 5890
intro 5891
gen 5892
mp 5886 5887 5893
= 25 236
imp 5895 80
all 5896
imp 5897 80
= 8 2435
imp 5899 80
all 5900
imp 5901 80
= 8 103
imp 5903 80
all 5904
imp 5905 80
spec 154 1 308
spec 153 17 5907
imp 112 80
spec 5489 1 308
= 2436 6
imp 5911 80
all 5912
imp 5913 80
imp 3404 5914
spec 154 17 308
spec 5915 1 5916
mp 112 5917 308
subst 3421 172 5 5009 5918
mp 5792 308 5919
intro 5920
mp 5909 5910 5921
mp 5906 5908 5922
subst 5902 172 5 5009 5923
mp 5898 308 5924
intro 5925
gen 5926
mp 175 4711 5927
intro 5928
dne 5929
mp 5876 308 5930
intro 5931
= 8 236
imp 5933 80
all 5934
imp 5935 80
spec 88 6 308
subst 5936 0 1 5028 5937
mp 5876 308 5938
intro 5939
mp 171 5932 5940
intro 5941
dne 5942
intro 5943
gen 5944
intro 5945
gen 5946
mp 5880 5894 5947
mp 186 5871 5948
intro 5949
imp 5749 80
= 6 172
imp 5952 80
all 5953
imp 5954 80
imp 5951 5955
imp 177 5956
all 5957
imp 5754 80
= 0 172
imp 5960 80
all 5961
imp 5962 80
imp 5959 5963
ind 177
mp 5754 308 5758
intro 5966
dne 5967
intro 5968
mp 5964 5965 5969
= 172 172
spec 5953 1 308
mp 5971 5972 5011
intro 5973
intro 5974
intro 5975
gen 5976
mp 5958 5970 5977
mp 178 5950 5978
intro 5979
mp 165 5804 308
spec 101 1 308
spec 100 5 5982
mp 5025 5983 3271
mp 183 5981 5984
mp 5787 5788 5985
intro 5986
intro 5987
gen 5988
gen 5989
mp 169 5980 5990
intro 5991
nz 1
law 5993
= 5747 3693
+ 1 6
= 5996 3691
= 6 0
imp 5997 5998
+ 1 147
= 6000 13
= 147 5
imp 6001 6002
all 6003
spec 46 172 308
spec 6004 0 6005
spec 5999 5 6006
= 5766 1
+ 147 5
= 6009 1
= 1 4338
refl 3693
law 6012
subst 6011 3693 5 4342 6013
subst 6010 5 3693 6014 308
+ 51 13
= 1 6009
+ 4312 5
= 6018 1
+ 51 18
= 6020 3648
spec 3740 1 3741
refl 3978
law 6023
subst 6021 8 13 6022 6024
+ 4312 1
+ 51 25
= 6026 6027
spec 3980 5 3981
spec 6028 1 6029
subst 6019 3978 6016 6025 6030
= 6009 13
refl 7
law 6033
subst 6032 6 3659 4352 6034
subst 6010 3977 6016 6031 6035
subst 6017 7 6016 6036 6034
+ 5 3648
+ 17 3659
= 6039 1
+ 17 3648
= 6041 6027
spec 3606 51 3607
spec 6042 1 6043
subst 6040 3978 6016 6025 6044
= 5766 25
subst 6046 172 3648 3707 5771
subst 6008 6038 6016 6045 6047
subst 6008 6016 7 6037 6048
subst 6008 7 3693 6015 6049
mp 5995 6007 6050
mp 5749 5994 6051
mp 80 308 6052
intro 6053
gen 6054
mp 158 308 6055
intro 6056
dne 6057
intro 6058
gen 6059
mp 161 5992 6060
intro 6061
= 237 147
imp 6063 80
all 6064
imp 6065 80
spec 6064 1 308
+ 236 5
= 6068 172
= 1 137
refl 25
law 6071
subst 6070 25 5 308 6072
subst 3268 5 25 6073 3270
= 6068 1
+ 51 42
s 25
s 137
= 1 6078
= 6078 1
+ 42 51
+ 5 103
+ 6082 51
= 6083 1
+ 1 4312
= 6038 3978
spec 34 1 308
spec 33 51 6087
spec 6086 17 6088
+ 1 4335
+ 5 3987
= 6091 8
spec 3935 51 3936
refl 6090
law 6094
subst 6092 4335 4312 6093 6095
+ 6082 1
= 6097 3604
spec 22 17 2030
spec 6098 51 6099
subst 6084 6090 6085 6096 6100
subst 6084 6085 6076 6089 6101
s 42
= 1 6083
+ 42 0
s 6105
+ 6082 0
s 6107
= 6108 172
add0 42
law 6110
refl 6106
law 6112
subst 6109 6105 42 6111 6113
addS 42 0
law 6115
subst 6084 6106 6103 6114 6116
refl 6081
law 6118
subst 6104 6081 6103 6117 6119
= 6078 172
spec 3935 1 3936
refl 6077
law 6123
subst 6121 25 42 6122 6124
subst 6080 6103 6081 6120 6125
subst 6080 6081 6076 6102 6126
subst 6079 6077 6076 6127 6124
+ 3970 5
= 6129 1
+ 51 137
= 6131 3648
refl 6027
law 6133
subst 6132 25 42 6122 6134
= 3971 3662
spec 3980 17 3981
spec 6136 1 6137
subst 6130 6027 6076 6135 6138
= 6068 13
= 236 1
= 1 3987
= 3987 1
= 3993 172
refl 4339
law 6145
subst 6144 4338 17 5846 6146
addS 17 0
law 6148
subst 6143 4339 147 6147 6149
refl 4335
law 6151
subst 6142 4335 147 6150 6152
subst 6141 4335 4312 6093 6153
refl 148
law 6155
subst 6140 147 4312 6154 6156
subst 6075 6026 6076 6139 6157
subst 6075 6076 6077 6128 6158
subst 6069 25 5 6074 6159
mp 149 6067 6160
intro 6161
mp 6066 308 6162
intro 6163
gen 6164
mp 98 308 6165
intro 6166
dne 6167
intro 6168
gen 6169
gen 6170
mp 155 6062 6171
intro 6172
spec 121 1 308
+ 104 5
= 6175 18
= 3818 104
= 1149 103
imp 6177 6178
+ 4315 1
= 6180 8
= 4315 5
imp 6181 6182
all 6183
spec 40 104 308
spec 6184 17 6185
spec 6179 5 6186
+ 1149 17
= 6188 1
+ 1 6082
+ 5822 5
= 1 6191
= 6191 1
+ 17 118
+ 6194 5
= 6195 1
+ 5 3592
spec 3606 1 3607
spec 32 103 6198
+ 17 1149
= 6200 25
refl 3604
law 6202
subst 6201 104 3592 3668 6203
+ 6194 1
+ 17 119
= 6205 6206
spec 3571 103 3572
spec 6207 1 6208
subst 6196 3604 6197 6204 6209
subst 6196 6197 6190 6199 6210
= 6191 13
spec 3666 5 3667
refl 138
law 6214
subst 6212 137 6082 6213 6215
subst 6193 6097 6190 6211 6216
subst 6192 138 6190 6217 6215
+ 3592 5
+ 3595 17
= 6220 1
+ 1 137
+ 5 5822
= 6223 8
refl 6222
law 6225
subst 6224 137 6082 6213 6226
+ 3595 1
= 6228 3803
spec 22 103 2030
spec 6229 5 6230
subst 6221 6222 6190 6227 6231
= 6188 42
refl 6175
law 6234
subst 6233 104 3592 3668 6235
subst 6189 6219 6190 6232 6236
subst 6189 6190 138 6218 6237
subst 6189 138 18 308 6238
mp 6176 6187 6239
mp 105 6174 6240
intro 6241
mp 123 308 6242
intro 6243
gen 6244
mp 141 308 6245
intro 6246
dne 6247
intro 6248
gen 6249
gen 6250
gen 6251
mp 146 6173 6252
intro 6253
+ 379 1
= 6255 124
imp 6256 80
all 6257
imp 6258 80
* 293 118
+ 6260 1
= 6261 379
imp 6262 80
all 6263
imp 6264 80
+ 223 1151
+ 379 6266
= 6267 124
spec 6263 6266 308
+ 242 61
+ 6260 6270
= 6271 226
+ 293 17
= 1 6273
refl 4123
law 6275
subst 6274 4123 118 308 6276
subst 3534 118 4123 6277 3541
* 6273 5
+ 242 6279
+ 6260 6280
* 6273 1
= 6281 6282
= 6281 1
+ 223 448
+ 1159 6285
+ 61 6286
* 4123 104
* 6273 1149
= 1 6289
= 6289 1
* 4811 3592
+ 17 293
* 6293 3595
= 6294 1
+ 1159 448
+ 3599 6296
+ 227 242
+ 2465 888
+ 6298 6299
= 6300 1
+ 223 6296
+ 61 6302
+ 242 6299
+ 227 6304
= 6305 3564
+ 2465 1
+ 242 6307
+ 2465 486
= 6308 6309
spec 855 1159 856
spec 6310 448 6311
refl 6303
law 6313
subst 6306 6302 6286 6312 6314
+ 6298 1
= 6316 4427
spec 3585 223 3586
spec 6317 6296 6318
subst 6301 6303 6287 6315 6319
* 287 3592
+ 3610 6321
* 293 3595
+ 3613 6323
= 6324 1
+ 3599 6321
+ 6298 6323
= 6327 6316
= 6323 1
+ 1653 379
* 293 5
+ 6331 6260
= 6332 1
+ 1159 379
+ 2465 6260
= 6335 6307
= 1580 3365
spec 63 287 308
spec 6337 103 6338
refl 6334
law 6340
subst 6336 379 448 6339 6341
+ 1 6260
= 6332 6343
spec 6337 1 6338
refl 6330
law 6346
subst 6344 1653 1159 6345 6347
subst 6333 6334 6296 6342 6348
* 293 8
+ 6331 1580
= 6350 6351
* 284 8
* 284 5
+ 6354 2291
= 6353 6355
all 6356
spec 71 287 308
spec 6357 1 6358
spec 6352 103 6359
subst 6329 6330 6296 6349 6360
refl 6326
law 6362
subst 6328 6321 6296 6361 6363
+ 1 6323
= 6324 6365
refl 6322
law 6367
subst 6366 3610 3599 3637 6368
subst 6325 6326 6297 6364 6369
* 6293 1
+ 67 1580
= 6371 6372
spec 1106 287 1107
spec 6373 3592 6374
subst 6295 6322 6297 6370 6375
subst 6295 6297 6287 6320 6376
* 4811 104
* 6293 1149
= 6379 6371
refl 6378
law 6381
subst 6380 104 3592 3668 6382
* 1 1149
= 6289 6384
spec 943 5 944
refl 6288
law 6387
subst 6385 4123 4811 6386 6388
subst 6291 6378 6292 6383 6389
subst 6291 6292 6287 6377 6390
subst 6290 6288 6287 6391 6388
+ 1159 223
+ 61 6393
+ 448 6394
+ 2465 242
+ 227 6396
+ 888 6397
= 6398 1
+ 448 6393
+ 61 6400
+ 888 6396
+ 227 6402
= 6403 3564
= 6402 1
+ 448 223
+ 1159 6406
+ 888 242
+ 2465 6408
= 6409 6307
spec 5160 223 5161
refl 6407
law 6412
subst 6410 6406 6285 6411 6413
+ 888 6307
+ 2465 890
= 6415 6416
spec 5293 1159 5294
spec 6417 223 6418
subst 6405 6407 6286 6414 6419
refl 6401
law 6421
subst 6404 6400 6286 6420 6422
+ 888 3564
+ 227 890
= 6424 6425
spec 5293 61 5294
spec 6426 6393 6427
subst 6399 6401 6287 6423 6428
* 4123 1
+ 223 6430
+ 448 6431
+ 888 6280
= 6433 890
= 6280 1
+ 61 1159
+ 223 6436
+ 227 2465
+ 242 6438
= 6439 1
+ 223 1159
+ 61 6441
+ 242 2465
+ 227 6443
= 6444 3564
spec 5057 1159 5058
refl 6442
law 6447
subst 6445 6441 6393 6446 6448
spec 4428 1159 4429
subst 6440 6442 6394 6449 6450
= 6280 486
= 6279 1
* 4811 1
* 6293 5
= 6455 1
+ 56 1653
+ 66 6331
= 6458 1
+ 61 1653
+ 227 6331
= 6461 3564
refl 6460
law 6463
subst 6462 1653 1159 6345 6464
+ 1 6331
= 6458 6466
refl 6457
law 6468
subst 6467 56 61 3626 6469
subst 6459 6460 6436 6465 6470
spec 6373 1 6374
subst 6456 6457 6436 6471 6472
= 6279 61
refl 6430
law 6475
subst 6474 4123 4811 6386 6476
subst 6453 6454 6436 6473 6477
refl 6431
law 6479
subst 6452 6430 6436 6478 6480
subst 6435 6437 6394 6451 6481
refl 6432
law 6483
subst 6434 6431 6394 6482 6484
+ 1 6280
= 6281 6486
+ 379 6431
refl 6488
law 6489
subst 6487 379 448 6339 6490
subst 6284 6432 6395 6485 6491
subst 6284 6395 6287 6429 6492
subst 6284 6287 6288 6392 6493
subst 6283 104 17 4068 6494
subst 6272 4123 118 6278 6495
mp 6268 6269 6496
intro 6497
mp 6265 308 6498
intro 6499
gen 6500
mp 107 308 6501
intro 6502
dne 6503
mp 6259 308 6504
intro 6505
gen 6506
mp 122 308 6507
intro 6508
dne 6509
intro 6510
intro 6511
gen 6512
gen 6513
gen 6514
gen 6515
mp 136 6254 6516
intro 6517
= 3802 17
spec 5468 8 308
+ 287 18
= 6521 1
= 6521 13
= 1 4315
refl 1149
law 6525
subst 6524 1149 103 308 6526
subst 2517 103 1149 6527 2524
+ 1 3595
+ 4315 5
= 1 6530
= 6530 1
+ 4176 5
= 6533 1
+ 5 3665
spec 32 118 6198
+ 17 4123
= 6537 25
refl 3803
law 6539
subst 6538 119 3665 4853 6540
+ 4176 1
+ 17 2363
= 6542 6543
spec 3571 118 3572
spec 6544 1 6545
subst 6534 3803 6535 6541 6546
subst 6534 6535 6529 6536 6547
= 6530 13
refl 3818
law 6550
subst 6549 1149 3595 4320 6551
subst 6532 6228 6529 6548 6552
subst 6531 3818 6529 6553 6551
+ 118 13
+ 5 17
+ 287 6556
= 6557 1
+ 1 1149
+ 5 4315
= 6560 8
refl 6559
law 6562
subst 6561 1149 3595 4320 6563
spec 4327 1 4328
spec 3677 5 6565
subst 6558 6559 6529 6564 6566
= 6521 2363
refl 3802
law 6569
subst 6568 8 13 6022 6570
subst 6522 6555 6529 6567 6571
subst 6522 6529 3818 6554 6572
subst 6523 1149 103 6528 6573
subst 6522 104 17 4068 6574
mp 6519 6520 6575
intro 6576
mp 5470 308 6577
intro 6578
gen 6579
mp 107 308 6580
intro 6581
dne 6582
mp 3400 308 6583
intro 6584
gen 6585
mp 107 308 6586
intro 6587
dne 6588
intro 6589
intro 6590
gen 6591
gen 6592
gen 6593
mp 117 6518 6594
intro 6595
= 3693 1
spec 97 0 308
= 4338 1
subst 6599 5 1 308 4342
mp 6597 6598 6600
intro 6601
intro 6602
gen 6603
gen 6604
mp 102 6596 6605
intro 6606
= 3685 172
spec 91 51 308
subst 5008 172 3648 3707 5011
subst 3690 3648 172 6610 3687
mp 6608 6609 6611
intro 6612
gen 6613
mp 94 6607 6614
intro 6615
spec 86 1 308
spec 3 1 308
mp 3 6617 6618
intro 6619
gen 6620
mp 89 6616 6621
intro 6622
= 3691 1
spec 81 0 308
mp 6624 6625 3697
intro 6626
gen 6627
mp 84 6623 6628
intro 6629
+ 103 17
* 6631 5
= 6632 1
* 1 18
* 5 6631
= 6635 1
+ 224 61
+ 223 227
= 6638 1
+ 67 61
+ 126 227
+ 126 1
= 6641 6642
spec 63 1 308
spec 62 5 6644
refl 6640
law 6646
subst 6643 61 56 6645 6647
= 6638 4574
spec 62 17 6644
refl 6637
law 6651
subst 6649 224 67 6650 6652
subst 6639 6640 74 6648 6653
* 5 104
+ 223 56
= 6655 6656
spec 70 17 4281
spec 6657 5 6658
subst 6636 6637 74 6654 6659
* 6631 1
* 1 6631
= 6661 6662
spec 63 18 308
spec 6663 1 6664
subst 6633 6634 74 6660 6665
gen 6666
gen 6667
gen 6668
mp 78 6630 6669
intro 6670
* 17 5747
+ 66 199
= 6672 6673
imp 69 6674
all 6675
* 5 3691
* 5 0
+ 56 6678
= 6677 6679
ind 69
* 17 3693
= 6682 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 6686 6687
* 17 0
= 1 6689
mul0 5
law 6691
refl 6678
law 6693
subst 6690 6678 0 6692 6694
refl 6685
law 6696
subst 6688 0 6678 6695 6697
= 1 6686
add0 56
law 6700
subst 6699 6685 56 6701 6697
subst 6684 6685 6679 6698 6702
= 6682 67
refl 6677
law 6705
subst 6704 3691 1 3697 6706
subst 6683 56 6679 6703 6707
mp 6680 6681 6708
* 103 5766
= 6710 1
* 17 9
* 103 5764
= 6713 1
+ 65 17
* 103 18
+ 6716 103
= 6717 1
+ 68 17
+ 334 126
+ 6720 103
= 6721 1
+ 67 17
+ 66 6723
+ 126 103
+ 334 6725
+ 334 1
= 6726 6727
mulS 17 1
law 6729
subst 5524 199 6723 6730 3957
refl 6724
law 6732
subst 6728 6723 199 6731 6733
+ 6720 1
+ 334 6642
= 6735 6736
+ 383 5
+ 6738 1
+ 383 8
= 6739 6740
all 6741
spec 23 66 308
spec 6742 67 6743
spec 6737 17 6744
subst 6722 6724 6673 6734 6745
= 6717 3592
refl 6715
law 6748
subst 6747 65 68 308 6749
subst 6718 6719 6673 6746 6750
mulS 17 8
law 6752
subst 6714 6715 6673 6751 6753
= 6710 1103
refl 6672
law 6756
subst 6755 5747 9 5769 6757
subst 6711 6712 6673 6754 6758
intro 6759
gen 6760
mp 6676 6709 6761
gen 6762
gen 6763
mp 72 6671 6764
intro 6765
* 172 5
= 200 6767
imp 62 6768
all 6769
= 1031 48
ind 62
= 6678 1
* 0 5
= 1 6774
spec 49 1 308
refl 48
law 6777
subst 6775 48 0 6776 6778
mul0 1
law 6780
subst 6773 0 48 6779 6781
mp 6771 6772 6782
+ 56 5
+ 66 17
= 6785 1
* 6 17
= 1 6787
spec 59 1 308
spec 58 5 6789
refl 6767
law 6791
subst 6788 6767 3719 6790 6792
= 6785 42
refl 6784
law 6795
subst 6794 56 61 308 6796
subst 6786 3719 6767 6793 6797
mulS 5 1
law 6799
subst 3735 6784 6767 6798 6800
intro 6801
gen 6802
mp 6770 6783 6803
gen 6804
mp 64 6766 6805
intro 6806
* 6 172
+ 200 172
= 6808 6809
imp 58 6810
all 6811
* 172 0
+ 1031 0
= 6813 6814
ind 58
* 6 0
= 6817 1
= 0 1
+ 6678 0
= 1 6820
add0 1031
law 6822
refl 6814
law 6824
subst 6821 6814 1031 6823 6825
= 1 6678
refl 1031
law 6828
subst 6827 1031 0 6781 6829
subst 6819 1031 6814 6826 6830
mul0 172
law 6832
subst 6818 0 6814 6831 6833
mp 6815 6816 6834
* 147 6
= 6836 1
+ 55 6
* 147 5
+ 6839 147
= 6840 1
+ 57 6
+ 66 5
+ 6843 147
= 6844 1
+ 57 5
s 6846
+ 6843 17
s 6848
= 6849 1
+ 6784 1
s 6851
+ 6785 5
s 6853
= 6854 1
+ 6784 172
+ 6785 6
= 6857 5996
= 1 212
subst 6859 200 6784 6800 3763
refl 6856
law 6861
subst 6858 6784 200 6860 6862
= 1 6857
addS 6784 1
law 6865
subst 6864 6856 6852 6866 6862
subst 6855 6856 6809 6863 6867
= 6849 172
+ 6843 1
+ 6687 5
= 6870 6871
+ 334 5
+ 6873 1
+ 6727 5
= 6874 6875
all 6876
spec 29 56 308
spec 6877 1 6878
spec 6872 5 6879
refl 6847
law 6881
subst 6869 6846 6851 6880 6882
subst 6850 6852 6809 6868 6883
addS 57 5
law 6885
subst 6845 6847 6809 6884 6886
= 6840 6000
refl 6838
law 6889
subst 6888 55 57 308 6890
subst 6841 6842 6809 6887 6891
mulS 6 1
law 6893
subst 6837 6838 6809 6892 6894
intro 6895
gen 6896
mp 6812 6835 6897
gen 6898
mp 60 6807 6899
intro 6900
= 1189 1
+ 1031 1
+ 6678 5
= 6904 1
= 6904 13
refl 6903
law 6907
subst 6906 1031 0 6781 6908
subst 6905 2 1 6618 6909
mulS 1 0
law 6911
subst 6902 6903 1 6910 6912
gen 6913
mp 54 6901 6914
intro 6915
* 0 172
= 6917 0
imp 49 6918
all 6919
* 0 0
= 6921 0
ind 49
mul0 0
law 6924
mp 6922 6923 6925
* 0 6
= 6927 1
+ 48 0
+ 6774 0
= 6930 1
add0 48
law 6932
subst 6931 48 0 308 6933
mulS 0 1
law 6935
subst 6928 6929 0 6934 6936
intro 6937
gen 6938
mp 6920 6926 6939
mp 50 6916 6940
intro 6941
= 104 25
imp 6943 221
= 119 8
imp 6945 5097
all 6946
spec 40 17 308
spec 6947 5 6948
spec 6944 1 6949
= 137 1
= 6082 1
spec 14 5 3686
subst 6952 13 8 6953 308
subst 6951 42 8 6954 6122
mp 36 6950 6955
intro 6956
gen 6957
gen 6958
gen 6959
mp 47 6942 6960
intro 6961
+ 17 172
= 6963 5747
imp 6964 37
imp 38 6965
all 6966
= 3693 3691
imp 6968 95
ind 38
subst 6599 3691 1 3697 308
subst 3241 3693 1 6971 6014
intro 6972
mp 6969 6970 6973
= 6077 9
inj 25 8
law 6976
+ 103 6
= 6978 1
subst 6979 5747 9 5769 308
= 1 6978
addS 17 1
law 6982
refl 6963
law 6984
subst 6981 6963 6077 6983 6985
subst 6080 6963 9 6980 6986
mp 6975 6977 6987
mp 36 308 6988
intro 6989
intro 6990
gen 6991
mp 6967 6974 6992
gen 6993
gen 6994
mp 41 6962 6995
intro 6996
+ 103 18
= 6998 1
+ 6631 5
= 7000 1
+ 6556 1
+ 17 103
+ 7003 1
+ 17 104
= 7004 7005
spec 3571 17 3572
spec 7006 1 7007
= 7000 13
spec 3935 5 3936
refl 19
law 7011
subst 7009 18 6556 7010 7012
subst 7001 7002 31 7008 7013
= 1 7000
+ 6631 1
+ 103 25
= 7016 7017
spec 3820 5 3821
spec 7018 1 7019
subst 7015 19 20 7020 7012
subst 6999 19 31 7014 7021
gen 7022
gen 7023
gen 7024
mp 35 6997 7025
intro 7026
+ 17 13
+ 137 17
= 1 7029
spec 3820 1 3821
spec 3570 5 7031
refl 26
law 7033
subst 7030 26 7028 7032 7034
= 6998 104
refl 20
law 7037
subst 7036 8 13 6022 7038
subst 6999 7028 26 7035 7039
subst 7001 20 26 7040 7020
gen 7041
gen 7042
gen 7043
mp 30 7027 7044
intro 7045
+ 18 172
+ 17 5747
= 7047 7048
imp 21 7049
all 7050
+ 8 0
+ 5 3691
= 7052 7053
ind 21
+ 18 0
= 7056 1
= 18 25
= 1 3693
refl 3691
law 7060
subst 7059 3691 1 3697 7061
refl 8
law 7063
subst 7058 1 3691 7062 7064
add0 8
law 7066
subst 7057 8 7053 7065 7067
mp 7054 7055 7068
+ 6631 6
= 7070 1
s 19
s 7000
= 7073 1
s 20
s 6998
= 7076 1
+ 17 9
+ 103 5764
= 7079 104
refl 7078
law 7081
subst 7080 9 5747 5772 7082
= 1 7079
addS 17 8
law 7085
subst 7084 7078 7075 7086 7082
subst 7077 7078 7048 7083 7087
= 7073 172
refl 7072
law 7090
subst 7089 19 20 308 7091
subst 7074 7075 7048 7088 7092
addS 18 1
law 7094
subst 7071 7072 7048 7093 7095
intro 7096
gen 7097
mp 7051 7069 7098
gen 7099
gen 7100
mp 24 7046 7101
intro 7102
+ 172 5
= 5747 7104
imp 14 7105
all 7106
= 3691 2
ind 14
+ 0 5
= 1 7110
refl 2
law 7112
subst 7111 2 1 6618 7113
subst 6597 1 2 7114 3697
mp 7108 7109 7115
s 13
+ 6 17
= 1 7118
spec 11 1 308
spec 10 5 7120
refl 7104
law 7122
subst 7119 7104 7117 7121 7123
= 5764 172
refl 9
law 7126
subst 7125 8 13 308 7127
subst 5765 7117 7104 7124 7128
subst 6008 9 7104 7129 5769
intro 7130
gen 7131
mp 7107 7116 7132
gen 7133
mp 16 7103 7134
intro 7135
+ 6 172
s 5747
= 7137 7138
imp 10 7139
all 7140
+ 172 0
= 7142 3692
ind 10
+ 6 0
= 7145 1
subst 5952 1 3691 7062 5011
add0 172
law 7148
subst 7146 172 3692 7147 7149
mp 7143 7144 7150
+ 147 6
= 7152 1
s 7
s 6009
= 7155 1
s 9
s 5764
= 7158 172
refl 7157
law 7160
subst 7159 9 5747 5772 7161
= 7155 172
refl 7154
law 7164
subst 7163 7 9 308 7165
subst 7156 7157 7138 7162 7166
addS 6 1
law 7168
subst 7153 7154 7138 7167 7169
intro 7170
gen 7171
mp 7141 7151 7172
gen 7173
mp 12 7136 7174
intro 7175
+ 0 172
= 7177 172
imp 3 7178
all 7179
+ 0 0
= 7181 0
ind 3
add0 0
law 7184
mp 7182 7183 7185
+ 0 6
= 7187 1
s 2
s 7110
= 7190 172
refl 7189
law 7192
subst 7191 2 1 308 7193
addS 0 1
law 7195
subst 7188 7189 172 7194 7196
intro 7197
gen 7198
mp 7180 7186 7199
mp 4 7176 7200"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (0 + n5)) + n8) = (0 + n4)) → False)) → False) → (((n2 + ((n5 * n6) + (n4 * n7))) = (n3 + ((n4 * n6) + (n5 * n7)))) → (((((∀ n8 : Nat, ((((n0 + n7) + n8) = (n1 + n6)) → False)) → False) → ((∀ n8 : Nat, ((((((n4 * n0) + (n5 * n1)) + n3) + n8) = (((n5 * n0) + (n4 * n1)) + n2)) → False)) → False)) → ((((∀ n8 : Nat, ((((((n4 * n0) + (n5 * n1)) + n3) + n8) = (((n5 * n0) + (n4 * n1)) + n2)) → False)) → False) → ((∀ n8 : Nat, ((((n0 + n7) + n8) = (n1 + n6)) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (0 + n5)) + n8) = (0 + n4))) → (((n2 + ((n5 * n6) + (n4 * n7))) = (n3 + ((n4 * n6) + (n5 * n7)))) → (((∃ n8 : Nat, (((n0 + n7) + n8) = (n1 + n6))) → (∃ n8 : Nat, (((((n4 * n0) + (n5 * n1)) + n3) + n8) = (((n5 * n0) + (n4 * n1)) + n2)))) ∧ ((∃ n8 : Nat, (((((n4 * n0) + (n5 * n1)) + n3) + n8) = (((n5 * n0) + (n4 * n1)) + n2))) → (∃ n8 : Nat, (((n0 + n7) + n8) = (n1 + n6))))))))))))))) :=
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
