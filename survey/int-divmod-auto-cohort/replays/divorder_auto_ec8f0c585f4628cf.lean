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
s 26
+ 27 4
v n7
+ 29 14
= 28 30
imp 31 9
all 32
imp 33 9
* 6 25
* 1 29
+ 35 36
+ 37 13
s 38
+ 39 4
* 1 25
* 6 29
+ 41 42
v n6
+ 43 44
= 40 45
imp 46 9
all 47
imp 48 9
imp 34 49
imp 49 34
imp 51 9
imp 50 52
imp 53 9
imp 24 54
imp 12 55
all 56
all 57
all 58
all 59
all 60
all 61
all 62
all 63"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
* 121 17
+ 127 1
* 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
+ 106 5
+ 140 1
= 141 18
imp 142 83
all 143
imp 144 83
imp 145 111
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 83
all 153
imp 154 83
imp 102 155
all 156
all 157
= 7 5
imp 159 83
all 160
imp 161 83
imp 162 83
all 163
= 151 5
imp 165 83
all 166
imp 167 83
imp 98 83
imp 168 169
all 170
all 171
= 1 0
imp 173 83
s 1
= 5 175
imp 176 83
all 177
imp 178 83
imp 174 179
all 180
imp 102 83
= 8 17
imp 183 83
all 184
imp 185 83
imp 182 186
all 187
all 188
imp 169 168
imp 102 190
all 191
all 192
imp 186 98
imp 102 194
all 195
all 196
= 8 0
imp 198 173
all 199
all 200
* 17 175
* 5 175
= 202 203
imp 204 37
imp 111 205
all 206
all 207
all 208
all 205
all 210
all 211
* 106 6
+ 213 1
* 17 6
= 214 215
imp 216 83
all 217
imp 218 83
imp 219 111
all 220
all 221
all 222
= 106 17
imp 224 83
* 5 106
* 1 17
+ 226 227
* 1 106
* 5 17
+ 229 230
= 228 231
imp 232 98
imp 225 233
all 234
all 235
all 236
all 237
s 106
+ 239 1
= 240 121
imp 241 83
all 242
imp 243 83
* 17 121
+ 245 226
+ 246 1
* 5 121
* 17 106
+ 248 249
= 247 250
imp 251 83
all 252
imp 253 83
imp 102 254
imp 244 255
all 256
all 257
all 258
all 259
imp 254 102
imp 244 261
all 262
all 263
all 264
all 265
s 246
+ 267 1
= 268 250
imp 269 83
all 270
imp 271 83
imp 168 272
imp 244 273
all 274
all 275
all 276
all 277
imp 272 168
imp 244 279
all 280
all 281
all 282
all 283
v n8
* 121 285
v n7
* 106 287
+ 286 288
v n5
+ 289 290
s 291
+ 292 1
* 106 285
* 121 287
+ 294 295
v n6
+ 296 297
= 293 298
imp 299 83
all 300
imp 301 83
+ 285 5
s 303
+ 304 1
+ 287 17
= 305 306
imp 307 83
all 308
imp 309 83
imp 302 310
imp 310 302
hyp
* 303 121
* 306 106
+ 314 315
s 316
+ 317 1
* 306 121
* 303 106
+ 319 320
= 318 321
imp 322 83
all 323
imp 324 83
v n9
* 290 326
+ 327 286
+ 328 297
s 329
+ 330 1
* 121 326
* 290 285
+ 332 333
+ 334 287
= 331 335
imp 336 83
all 337
imp 338 83
spec 337 1 313
* 106 17
* 121 5
+ 341 342
+ 297 343
* 344 0
+ 127 129
+ 290 346
* 347 51
+ 345 348
* 318 51
* 321 0
+ 350 351
+ 349 352
* 347 0
* 344 51
+ 354 355
* 321 51
* 318 0
+ 357 358
+ 356 359
= 353 360
+ 293 360
+ 298 360
= 362 363
+ 330 5
+ 365 1
+ 335 1
= 366 367
= 365 335
imp 368 369
v n10
* 297 371
+ 372 327
+ 373 287
s 374
+ 375 17
+ 376 1
= 377 8
= 376 5
imp 378 379
all 380
spec 40 293 313
spec 381 298 382
spec 370 360 383
mp 364 384 313
intro 385
* 290 106
+ 387 127
+ 297 388
* 389 0
* 121 106
* 290 17
+ 391 392
+ 287 393
* 394 51
+ 390 395
+ 285 106
* 397 290
+ 326 17
* 399 121
+ 398 400
* 401 51
* 399 290
* 397 121
+ 403 404
s 405
+ 406 5
* 407 0
+ 402 408
+ 396 409
+ 365 410
= 411 1
+ 298 353
+ 335 410
= 367 414
* 394 0
* 389 51
+ 416 417
* 407 51
* 401 0
+ 419 420
+ 418 421
= 1 422
refl 353
law 424
subst 423 353 360 313 425
refl 363
law 427
subst 415 360 353 426 428
+ 290 297
+ 286 430
+ 295 431
+ 294 432
+ 288 433
+ 245 434
+ 249 435
+ 248 436
+ 226 437
+ 1 438
+ 51 439
+ 335 422
= 1 441
= 441 1
+ 295 297
+ 294 444
+ 286 290
+ 288 446
+ 245 447
+ 249 448
+ 248 449
+ 226 450
+ 1 451
+ 51 452
+ 445 453
+ 333 287
+ 332 455
* 17 290
* 106 121
* 106 290
+ 327 297
+ 286 460
+ 459 461
+ 458 462
+ 457 463
+ 245 464
+ 5 465
+ 51 466
+ 456 467
= 468 1
+ 288 432
+ 245 470
+ 249 471
+ 248 472
+ 226 473
+ 1 474
+ 51 475
+ 294 476
+ 297 287
+ 327 478
+ 333 479
+ 286 480
+ 459 481
+ 458 482
+ 457 483
+ 245 484
+ 5 485
+ 51 486
+ 332 487
= 488 1
+ 294 475
+ 51 490
+ 332 486
+ 51 492
+ 51 1
= 493 494
= 492 1
+ 294 474
+ 1 497
+ 332 485
+ 5 499
= 500 8
= 499 1
+ 294 473
+ 226 503
+ 332 484
+ 245 505
+ 245 1
= 506 507
= 505 1
+ 294 472
+ 248 510
+ 332 483
+ 457 512
+ 457 1
= 513 514
= 512 1
+ 294 471
+ 249 517
+ 332 482
+ 458 519
+ 458 1
= 520 521
= 519 1
+ 294 470
+ 245 524
+ 332 481
+ 459 526
+ 459 1
= 527 528
+ 286 1
+ 332 530
+ 332 1
+ 286 532
= 531 533
* 290 371
+ 535 8
+ 535 1
+ 5 537
= 536 538
all 539
spec 34 294 313
spec 540 288 541
spec 534 432 542
refl 525
law 544
subst 529 524 434 543 545
+ 332 528
+ 459 532
= 547 548
spec 540 245 541
spec 549 470 550
subst 523 525 435 546 551
refl 518
law 553
subst 522 517 435 552 554
+ 332 521
+ 458 532
= 556 557
spec 540 249 541
spec 558 471 559
subst 516 518 436 555 560
refl 511
law 562
subst 515 510 436 561 563
+ 332 514
+ 457 532
= 565 566
spec 540 248 541
spec 567 472 568
subst 509 511 437 564 569
refl 504
law 571
subst 508 503 437 570 572
+ 332 507
+ 245 532
= 574 575
spec 540 226 541
spec 576 473 577
subst 502 504 438 573 578
refl 498
law 580
subst 501 497 438 579 581
+ 332 8
+ 5 532
= 583 584
spec 540 1 541
spec 585 474 586
subst 496 498 439 582 587
refl 491
law 589
subst 495 490 439 588 590
+ 332 494
+ 51 532
= 592 593
spec 540 51 541
spec 594 475 595
subst 489 491 440 591 596
+ 444 453
+ 294 598
+ 455 467
+ 332 600
= 601 532
= 600 1
+ 288 431
+ 245 604
+ 249 605
+ 248 606
+ 226 607
+ 1 608
+ 51 609
+ 295 610
+ 286 479
+ 459 612
+ 458 613
+ 457 614
+ 245 615
+ 5 616
+ 51 617
+ 333 618
= 619 1
+ 295 609
+ 51 621
+ 333 617
+ 51 623
= 624 494
= 623 1
+ 295 608
+ 1 627
+ 333 616
+ 5 629
= 630 8
= 629 1
+ 295 607
+ 226 633
+ 333 615
+ 245 635
= 636 507
= 635 1
+ 295 606
+ 248 639
+ 333 614
+ 457 641
= 642 514
= 641 1
+ 295 605
+ 249 645
+ 333 613
+ 458 647
= 648 521
= 647 1
+ 295 604
+ 245 651
+ 333 612
+ 459 653
= 654 528
+ 333 530
+ 333 1
+ 286 657
= 656 658
* 297 326
+ 660 8
+ 660 1
+ 5 662
= 661 663
all 664
spec 34 295 313
spec 665 288 666
spec 659 431 667
refl 652
law 669
subst 655 651 470 668 670
+ 333 528
+ 459 657
= 672 673
spec 665 245 666
spec 674 604 675
subst 650 652 471 671 676
refl 646
law 678
subst 649 645 471 677 679
+ 333 521
+ 458 657
= 681 682
spec 665 249 666
spec 683 605 684
subst 644 646 472 680 685
refl 640
law 687
subst 643 639 472 686 688
+ 333 514
+ 457 657
= 690 691
spec 665 248 666
spec 692 606 693
subst 638 640 473 689 694
refl 634
law 696
subst 637 633 473 695 697
+ 333 507
+ 245 657
= 699 700
spec 665 226 666
spec 701 607 702
subst 632 634 474 698 703
refl 628
law 705
subst 631 627 474 704 706
+ 333 8
+ 5 657
= 708 709
spec 665 1 666
spec 710 608 711
subst 626 628 475 707 712
refl 622
law 714
subst 625 621 475 713 715
+ 333 494
+ 51 657
= 717 718
spec 665 51 666
spec 719 609 720
subst 620 622 476 716 721
+ 297 453
+ 295 723
+ 287 467
+ 333 725
= 726 657
= 725 1
+ 297 452
+ 51 729
+ 287 466
+ 51 731
= 732 494
= 731 1
+ 297 451
+ 1 735
+ 287 465
+ 5 737
= 738 8
= 737 1
+ 297 450
+ 226 741
+ 287 464
+ 245 743
= 744 507
= 743 1
+ 297 449
+ 248 747
+ 287 463
+ 457 749
= 750 514
= 749 1
+ 297 448
+ 249 753
+ 287 462
+ 458 755
= 756 521
= 755 1
+ 297 447
+ 245 759
+ 287 461
+ 459 761
= 762 528
= 761 1
+ 297 446
+ 288 765
+ 287 460
+ 286 767
= 768 530
= 767 1
+ 297 290
+ 286 771
+ 287 297
+ 327 773
+ 327 1
= 774 775
+ 287 1
+ 1 287
= 777 778
spec 15 297 313
spec 779 290 780
refl 772
law 782
subst 776 771 430 781 783
+ 287 775
+ 327 777
= 785 786
+ 285 8
+ 285 1
+ 5 789
= 788 790
all 791
spec 34 297 313
spec 792 286 793
spec 787 290 794
subst 770 772 431 784 795
refl 766
law 797
subst 769 765 431 796 798
+ 287 530
+ 286 777
= 800 801
spec 792 288 793
spec 802 446 803
subst 764 766 604 799 804
refl 760
law 806
subst 763 759 604 805 807
+ 287 528
+ 459 777
= 809 810
spec 792 245 793
spec 811 447 812
subst 758 760 605 808 813
refl 754
law 815
subst 757 753 605 814 816
+ 287 521
+ 458 777
= 818 819
spec 792 249 793
spec 820 448 821
subst 752 754 606 817 822
refl 748
law 824
subst 751 747 606 823 825
+ 287 514
+ 457 777
= 827 828
spec 792 248 793
spec 829 449 830
subst 746 748 607 826 831
refl 742
law 833
subst 745 741 607 832 834
+ 287 507
+ 245 777
= 836 837
spec 792 226 793
spec 838 450 839
subst 740 742 608 835 840
refl 736
law 842
subst 739 735 608 841 843
+ 287 8
+ 5 777
= 845 846
spec 792 1 793
spec 847 451 848
subst 734 736 609 844 849
refl 730
law 851
subst 733 729 609 850 852
+ 287 494
+ 51 777
= 854 855
spec 792 51 793
spec 856 452 857
subst 728 730 610 853 858
refl 724
law 860
subst 727 723 610 859 861
+ 455 1
+ 333 777
= 863 864
+ 660 5
+ 866 1
= 867 661
all 868
spec 23 295 313
spec 869 297 870
spec 865 453 871
subst 603 724 611 862 872
subst 603 611 476 722 873
refl 599
law 875
subst 602 598 476 874 876
+ 456 1
+ 332 863
= 878 879
+ 535 5
+ 881 1
= 882 536
all 883
spec 23 294 313
spec 884 444 885
spec 880 453 886
subst 469 599 477 877 887
subst 469 477 440 597 888
+ 445 353
+ 456 422
= 891 878
= 422 1
+ 245 290
+ 226 894
+ 288 286
+ 249 896
+ 248 897
+ 1 898
+ 51 899
+ 895 900
+ 459 297
+ 245 902
+ 286 327
+ 458 904
+ 457 905
+ 5 906
+ 51 907
+ 903 908
= 909 1
+ 1 450
+ 51 911
+ 226 912
+ 5 464
+ 51 914
+ 245 915
= 916 1
+ 226 911
+ 51 918
+ 245 914
+ 51 920
= 921 494
+ 245 8
+ 5 507
= 923 924
+ 459 8
+ 5 528
= 926 927
all 928
spec 34 226 313
spec 929 1 930
spec 925 450 931
refl 919
law 933
subst 922 918 452 932 934
+ 245 494
+ 51 507
= 936 937
spec 929 51 930
spec 938 911 939
subst 917 919 453 935 940
+ 894 900
+ 226 942
+ 902 908
+ 245 944
= 945 507
= 944 1
+ 249 447
+ 248 948
+ 1 949
+ 51 950
+ 245 951
+ 458 461
+ 457 953
+ 5 954
+ 51 955
+ 459 956
= 957 1
+ 245 950
+ 51 959
+ 459 955
+ 51 961
= 962 494
= 961 1
+ 245 949
+ 1 965
+ 459 954
+ 5 967
= 968 8
= 967 1
+ 245 948
+ 248 971
+ 459 953
+ 457 973
= 974 514
+ 459 521
+ 458 528
= 976 977
* 121 297
+ 979 8
+ 979 1
+ 5 981
= 980 982
all 983
spec 34 245 313
spec 984 249 985
spec 978 447 986
refl 972
law 988
subst 975 971 449 987 989
+ 459 514
+ 457 528
= 991 992
spec 984 248 985
spec 993 948 994
subst 970 972 450 990 995
refl 966
law 997
subst 969 965 450 996 998
spec 984 1 985
spec 928 949 1000
subst 964 966 911 999 1001
refl 960
law 1003
subst 963 959 911 1002 1004
+ 459 494
+ 51 528
= 1006 1007
spec 984 51 985
spec 1008 950 1009
subst 958 960 912 1005 1010
+ 290 900
+ 245 1012
+ 297 908
+ 459 1014
= 1015 528
= 1014 1
+ 290 899
+ 51 1018
+ 297 907
+ 51 1020
= 1021 494
= 1020 1
+ 290 898
+ 1 1024
+ 297 906
+ 5 1026
= 1027 8
= 1026 1
+ 290 897
+ 248 1030
+ 297 905
+ 457 1032
= 1033 514
= 1032 1
+ 290 896
+ 249 1036
+ 297 904
+ 458 1038
= 1039 521
= 1038 1
+ 290 286
+ 288 1042
+ 297 327
+ 286 1044
= 1045 530
+ 297 1
+ 1 297
= 1047 1048
spec 15 290 313
spec 1049 286 1050
refl 1043
law 1052
subst 1046 1042 446 1051 1053
+ 297 530
+ 286 1047
= 1055 1056
all 847
spec 34 290 313
spec 1058 288 1059
spec 1057 286 1060
subst 1041 1043 447 1054 1061
refl 1037
law 1063
subst 1040 1036 447 1062 1064
+ 297 521
+ 458 1047
= 1066 1067
spec 1058 249 1059
spec 1068 896 1069
subst 1035 1037 948 1065 1070
refl 1031
law 1072
subst 1034 1030 948 1071 1073
+ 297 514
+ 457 1047
= 1075 1076
spec 1058 248 1059
spec 1077 897 1078
subst 1029 1031 949 1074 1079
refl 1025
law 1081
subst 1028 1024 949 1080 1082
+ 297 8
+ 5 1047
= 1084 1085
spec 1058 1 1059
spec 1086 898 1087
subst 1023 1025 950 1083 1088
refl 1019
law 1090
subst 1022 1018 950 1089 1091
+ 297 494
+ 51 1047
= 1093 1094
spec 1058 51 1059
spec 1095 899 1096
subst 1017 1019 951 1092 1097
refl 1013
law 1099
subst 1016 1012 951 1098 1100
+ 902 1
+ 459 1047
= 1102 1103
+ 979 5
+ 1105 1
= 1106 980
all 1107
spec 23 245 313
spec 1108 290 1109
spec 1104 900 1110
subst 947 1013 952 1101 1111
subst 947 952 912 1011 1112
refl 943
law 1114
subst 946 942 912 1113 1115
+ 903 1
+ 245 1102
= 1117 1118
+ 459 5
+ 1120 1
= 1121 926
all 1122
spec 23 226 313
spec 1123 894 1124
spec 1119 900 1125
subst 910 943 913 1116 1126
subst 910 913 453 941 1127
+ 895 352
+ 903 421
= 1130 1117
= 421 1
+ 900 0
add0 900
law 1134
+ 900 351
+ 908 420
+ 908 1
= 1137 1138
= 420 1
+ 245 296
+ 226 1141
* 1142 0
mul0 1142
law 1144
* 1 0
= 420 1146
= 401 1
+ 245 295
+ 226 294
+ 1149 1150
+ 459 333
+ 245 332
+ 1152 1153
= 1154 1
+ 226 296
+ 245 1156
+ 459 507
+ 245 528
= 1158 1159
spec 984 226 985
spec 1160 296 1161
+ 295 1150
+ 245 1163
+ 333 1153
+ 459 1165
= 1166 528
= 1165 1
+ 295 294
+ 226 1169
+ 333 332
+ 245 1171
= 1172 507
+ 1 333
= 657 1174
spec 15 295 313
spec 1175 294 1176
refl 1170
law 1178
subst 1173 1169 296 1177 1179
spec 701 294 702
subst 1168 1170 1156 1180 1181
refl 1164
law 1183
subst 1167 1163 1156 1182 1184
+ 1152 1
= 1186 673
spec 1108 295 1109
spec 1187 1150 1188
subst 1155 1164 1157 1185 1189
subst 1155 1157 1142 1162 1190
+ 1149 320
+ 1152 400
= 1193 1186
= 400 1
+ 5 285
* 1196 106
+ 17 326
* 1198 121
= 1199 1
* 285 106
+ 226 1201
* 326 121
+ 245 1203
= 1204 507
* 326 1
* 1 326
= 1206 1207
spec 66 285 313
spec 1208 106 1209
refl 1202
law 1211
subst 1205 1201 294 1210 1212
* 1198 1
+ 70 1206
= 1214 1215
* 140 1
* 106 1
+ 1218 59
= 1217 1219
all 1220
spec 80 5 313
spec 1221 285 1222
spec 1216 106 1223
subst 1200 1202 1150 1213 1224
* 1 121
= 400 1226
+ 326 1
+ 1 326
= 1228 1229
spec 15 285 313
spec 1230 5 1231
refl 320
law 1233
subst 1227 303 1196 1232 1234
subst 1195 1197 1150 1225 1235
refl 1192
law 1237
subst 1194 320 1150 1236 1238
+ 1 400
= 401 1240
= 398 1
+ 17 287
* 1243 121
+ 106 285
* 1245 290
= 1246 1
* 287 121
+ 245 1248
* 285 290
+ 459 1250
= 1251 528
* 285 1
* 1 285
= 1253 1254
spec 66 287 313
spec 1255 121 1256
refl 1249
law 1258
subst 1252 1248 295 1257 1259
* 1245 1
+ 1218 1253
= 1261 1262
+ 121 5
* 1264 1
* 121 1
+ 1266 59
= 1265 1267
all 1268
spec 80 17 313
spec 1269 287 1270
spec 1263 121 1271
subst 1247 1249 1149 1260 1272
* 1 290
= 398 1274
+ 1 285
= 789 1276
spec 15 287 313
spec 1277 17 1278
refl 319
law 1280
subst 1275 306 1243 1279 1281
subst 1242 1244 1149 1273 1282
refl 321
law 1284
subst 1241 319 1149 1283 1285
subst 1148 1192 1151 1239 1286
subst 1148 1151 1142 1191 1287
refl 351
law 1289
subst 1147 321 1142 1288 1290
subst 1140 1143 0 1145 1291
refl 1136
law 1293
subst 1139 351 0 1292 1294
+ 1 420
= 421 1296
= 419 1
* 900 51
* 908 51
= 1300 1
* 51 51
* 899 51
+ 1302 1303
* 907 51
+ 1302 1305
= 1306 1
+ 51 1303
+ 51 1305
= 1309 494
= 1305 1
* 898 51
+ 52 1312
* 5 51
* 906 51
+ 1314 1315
= 1316 1
+ 1 1312
+ 5 1315
= 1319 8
= 1315 1
* 248 51
* 897 51
+ 1322 1323
* 457 51
* 905 51
+ 1325 1326
= 1327 1
+ 248 1323
+ 457 1326
= 1330 514
= 1326 1
* 249 51
* 896 51
+ 1333 1334
* 458 51
* 904 51
+ 1336 1337
= 1338 1
+ 249 1334
+ 458 1337
= 1341 521
= 1337 1
* 288 51
* 286 51
+ 1344 1345
* 327 51
+ 1345 1347
= 1348 1
+ 288 1345
+ 286 1347
= 1351 530
spec 53 286 313
refl 1350
law 1354
subst 1352 1345 286 1353 1355
+ 1 1347
= 1348 1357
spec 53 288 313
refl 1346
law 1360
subst 1358 1344 288 1359 1361
subst 1349 1350 896 1356 1362
* 904 1
* 286 1
* 327 1
+ 1365 1366
= 1364 1367
+ 327 5
* 1369 1
+ 1366 59
= 1370 1371
all 1372
spec 80 288 313
spec 1373 286 1374
spec 1368 51 1375
subst 1343 1346 896 1363 1376
refl 1340
law 1378
subst 1342 1334 896 1377 1379
+ 1 1337
= 1338 1381
spec 53 249 313
refl 1335
law 1384
subst 1382 1333 249 1383 1385
subst 1339 1340 897 1380 1386
* 905 1
* 458 1
+ 1389 1364
= 1388 1390
* 121 290
+ 1392 5
* 1393 1
* 1392 1
+ 1395 59
= 1394 1396
all 1397
spec 80 249 313
spec 1398 896 1399
spec 1391 51 1400
subst 1332 1335 897 1387 1401
refl 1329
law 1403
subst 1331 1323 897 1402 1404
+ 1 1326
= 1327 1406
spec 53 248 313
refl 1324
law 1409
subst 1407 1322 248 1408 1410
subst 1328 1329 898 1405 1411
* 906 1
* 457 1
+ 1414 1388
= 1413 1415
* 106 297
+ 1417 5
* 1418 1
* 1417 1
+ 1420 59
= 1419 1421
all 1422
spec 80 248 313
spec 1423 897 1424
spec 1416 51 1425
subst 1321 1324 898 1412 1426
refl 1318
law 1428
subst 1320 1312 898 1427 1429
+ 1 1315
= 1316 1431
spec 53 1 313
refl 1313
law 1434
subst 1432 52 1 1433 1435
subst 1317 1318 899 1430 1436
* 907 1
+ 59 1413
= 1438 1439
spec 80 1 313
spec 79 898 1441
spec 1440 51 1442
subst 1311 1313 899 1437 1443
refl 1308
law 1445
subst 1310 1303 899 1444 1446
+ 1 1305
= 1306 1448
spec 56 51 313
refl 1304
law 1451
subst 1449 1302 51 1450 1452
subst 1307 1308 900 1447 1453
* 908 1
+ 55 1438
= 1455 1456
+ 51 5
* 1458 1
+ 55 59
= 1459 1460
all 1461
spec 80 51 313
spec 1462 899 1463
spec 1457 51 1464
subst 1301 1304 900 1454 1465
= 419 52
= 407 1
+ 51 898
+ 1469 1
+ 51 906
+ 1471 5
= 1472 1
+ 898 1
+ 51 1474
+ 906 5
+ 51 1476
= 1477 494
= 1476 1
+ 1 897
+ 248 1480
+ 457 8
+ 5 514
= 1482 1483
+ 1417 8
+ 1417 1
+ 5 1486
= 1485 1487
all 1488
spec 34 248 313
spec 1489 1 1490
spec 1484 897 1491
+ 897 1
+ 248 1493
+ 905 5
+ 457 1495
= 1496 514
= 1495 1
+ 1 896
+ 249 1499
+ 458 8
+ 5 521
= 1501 1502
+ 1392 8
+ 1392 1
+ 5 1505
= 1504 1506
all 1507
spec 34 249 313
spec 1508 1 1509
spec 1503 896 1510
+ 896 1
+ 249 1512
+ 904 5
+ 458 1514
= 1515 521
= 1514 1
+ 1 286
+ 288 1518
+ 286 8
+ 5 530
= 1520 1521
+ 327 8
+ 5 775
= 1523 1524
all 1525
spec 34 288 313
spec 1526 1 1527
spec 1522 286 1528
+ 288 530
+ 286 1369
= 1531 530
+ 1 327
= 775 1533
spec 15 286 313
spec 1534 1 1535
refl 1530
law 1537
subst 1532 530 1518 1536 1538
+ 904 1
+ 286 775
= 1540 1541
+ 1369 1
= 1543 1523
all 1544
spec 23 288 313
spec 1545 286 1546
spec 1542 1 1547
subst 1517 1530 1519 1539 1548
subst 1517 1519 1499 1529 1549
refl 1513
law 1551
subst 1516 1512 1499 1550 1552
+ 905 1
+ 458 1540
= 1554 1555
+ 1393 1
= 1557 1504
all 1558
spec 23 249 313
spec 1559 896 1560
spec 1556 1 1561
subst 1498 1513 1500 1553 1562
subst 1498 1500 1480 1511 1563
refl 1494
law 1565
subst 1497 1493 1480 1564 1566
+ 906 1
+ 457 1554
= 1568 1569
+ 1418 1
= 1571 1485
all 1572
spec 23 248 313
spec 1573 897 1574
spec 1570 1 1575
subst 1479 1494 1481 1567 1576
subst 1479 1481 899 1492 1577
refl 1475
law 1579
subst 1478 1474 899 1578 1580
+ 1471 1
+ 51 1568
= 1582 1583
+ 1458 1
+ 51 8
= 1585 1586
all 1587
spec 23 51 313
spec 1588 898 1589
spec 1584 1 1590
subst 1473 1475 900 1581 1591
= 407 13
= 406 1
+ 898 51
+ 906 51
= 1596 1
+ 51 897
+ 248 1598
+ 457 494
+ 51 514
= 1600 1601
spec 1489 51 1490
spec 1602 897 1603
+ 897 51
+ 248 1605
+ 905 51
+ 457 1607
= 1608 514
= 1607 1
+ 51 896
+ 249 1611
+ 458 494
+ 51 521
= 1613 1614
spec 1508 51 1509
spec 1615 896 1616
+ 896 51
+ 249 1618
+ 904 51
+ 458 1620
= 1621 521
= 1620 1
+ 51 286
+ 288 1624
+ 286 494
+ 51 530
= 1626 1627
spec 1526 51 1527
spec 1628 286 1629
+ 286 51
+ 288 1631
+ 327 51
+ 286 1633
= 1634 530
spec 1534 51 1535
refl 1632
law 1637
subst 1635 1631 1624 1636 1638
spec 1542 51 1547
subst 1623 1632 1625 1639 1640
subst 1623 1625 1611 1630 1641
refl 1619
law 1643
subst 1622 1618 1611 1642 1644
spec 1556 51 1561
subst 1610 1619 1612 1645 1646
subst 1610 1612 1598 1617 1647
refl 1606
law 1649
subst 1609 1605 1598 1648 1650
spec 1570 51 1575
subst 1597 1606 1599 1651 1652
subst 1597 1599 1469 1604 1653
s 898
= 1 1596
+ 898 0
s 1657
+ 906 0
s 1659
= 1660 175
add0 898
law 1662
refl 1658
law 1664
subst 1661 1657 898 1663 1665
addS 898 0
law 1667
subst 1597 1658 1655 1666 1668
refl 1595
law 1670
subst 1656 1595 1655 1669 1671
= 406 175
= 405 1
+ 248 286
+ 249 288
+ 1675 1676
+ 457 327
+ 458 286
+ 1678 1679
= 1680 1
+ 286 1676
+ 248 1682
+ 327 1679
+ 457 1684
= 1685 514
= 1684 1
+ 249 289
+ 458 328
= 1689 521
spec 1534 288 1535
refl 1688
law 1692
subst 1690 289 896 1691 1693
+ 327 521
+ 458 775
= 1695 1696
+ 372 8
+ 372 1
+ 5 1699
= 1698 1700
all 1701
spec 34 286 313
spec 1702 249 1703
spec 1697 288 1704
subst 1687 1688 897 1694 1705
refl 1683
law 1707
subst 1686 1682 897 1706 1708
+ 1678 1
+ 457 775
= 1710 1711
spec 1573 286 1574
spec 1712 1676 1713
subst 1681 1683 898 1709 1714
+ 1675 315
+ 1678 404
= 1717 1710
= 404 1
* 1243 106
* 1245 121
= 1721 1
* 287 106
+ 249 1723
* 285 121
+ 458 1725
= 1726 521
spec 1255 106 1256
refl 1724
law 1729
subst 1727 1723 288 1728 1730
spec 1263 106 1271
subst 1722 1724 1676 1731 1732
= 404 1226
refl 315
law 1735
subst 1734 306 1243 1279 1736
subst 1719 1720 1676 1733 1737
refl 1716
law 1739
subst 1718 315 1676 1738 1740
+ 1 404
= 405 1742
= 403 1
* 1196 121
* 1198 290
= 1746 1
+ 248 1725
* 326 290
+ 457 1749
= 1750 514
spec 1208 121 1209
refl 1748
law 1753
subst 1751 1725 286 1752 1754
spec 1216 121 1223
subst 1747 1748 1675 1755 1756
= 403 1274
refl 314
law 1759
subst 1758 303 1196 1232 1760
subst 1744 1745 1675 1757 1761
refl 316
law 1763
subst 1743 314 1675 1762 1764
subst 1674 1716 1677 1741 1765
subst 1674 1677 898 1715 1766
refl 317
law 1768
subst 1673 316 898 1767 1769
subst 1594 1655 1595 1672 1770
subst 1594 1595 1469 1654 1771
refl 318
law 1773
subst 1593 317 1469 1772 1774
subst 1468 1470 900 1592 1775
refl 350
law 1777
subst 1467 318 900 1776 1778
subst 1298 1299 900 1466 1779
refl 352
law 1781
subst 1297 350 900 1780 1782
subst 1132 1136 1133 1295 1783
subst 1132 1133 900 1135 1784
refl 1129
law 1786
subst 1131 352 900 1785 1787
+ 1 421
= 422 1789
= 418 1
+ 0 895
spec 3 895 313
+ 0 348
+ 0 417
= 1795 2
= 417 1
* 895 51
* 903 51
= 1799 1
* 226 51
* 894 51
+ 1801 1802
* 245 51
* 902 51
+ 1804 1805
= 1806 1
+ 226 1802
+ 245 1805
= 1809 507
= 1805 1
* 290 51
+ 1804 1812
* 459 51
* 297 51
+ 1814 1815
= 1816 1
+ 245 1812
+ 459 1815
= 1819 528
spec 53 290 313
refl 1818
law 1822
subst 1820 1812 290 1821 1823
+ 1 1815
= 1816 1825
spec 53 245 313
refl 1813
law 1828
subst 1826 1804 245 1827 1829
subst 1817 1818 894 1824 1830
* 902 1
* 459 1
* 297 1
+ 1833 1834
= 1832 1835
* 1105 1
* 979 1
+ 1838 59
= 1837 1839
all 1840
spec 80 245 313
spec 1841 290 1842
spec 1836 51 1843
subst 1811 1813 894 1831 1844
refl 1808
law 1846
subst 1810 1802 894 1845 1847
+ 1 1805
= 1806 1849
spec 53 226 313
refl 1803
law 1852
subst 1850 1801 226 1851 1853
subst 1807 1808 895 1848 1854
* 903 1
* 245 1
+ 1857 1832
= 1856 1858
* 1120 1
+ 1833 59
= 1860 1861
all 1862
spec 80 226 313
spec 1863 894 1864
spec 1859 51 1865
subst 1800 1803 895 1855 1866
= 417 52
= 389 1
+ 226 245
+ 290 1870
+ 245 459
+ 297 1872
= 1873 1
+ 290 245
+ 226 1875
+ 297 459
+ 245 1877
= 1878 507
spec 1049 245 1050
refl 1876
law 1881
subst 1879 1875 894 1880 1882
+ 297 507
+ 245 1047
= 1884 1885
spec 1058 226 1059
spec 1886 245 1887
subst 1874 1876 895 1883 1888
= 389 1047
= 388 1
+ 1 459
= 528 1892
spec 15 245 313
spec 1893 226 1894
+ 245 129
+ 459 127
= 1897 528
= 1266 1226
spec 66 106 313
spec 1899 5 1900
refl 1896
law 1902
subst 1898 129 226 1901 1903
+ 1 127
= 388 1905
* 290 1
= 1907 1274
spec 66 121 313
spec 1908 17 1909
refl 346
law 1911
subst 1906 127 245 1910 1912
subst 1891 1896 246 1904 1913
subst 1891 246 1870 1895 1914
refl 347
law 1916
subst 1890 346 1870 1915 1917
subst 1869 1871 895 1889 1918
refl 348
law 1920
subst 1868 347 895 1919 1921
subst 1797 1798 895 1867 1922
refl 1794
law 1924
subst 1796 348 895 1923 1925
+ 1 417
= 418 1927
= 416 1
+ 249 297
+ 248 1930
* 1931 0
mul0 1931
law 1933
= 416 1146
= 394 1
+ 297 250
+ 457 458
+ 287 1938
= 1939 1
+ 297 249
+ 248 1941
+ 287 458
+ 457 1943
= 1944 514
spec 779 249 780
refl 1942
law 1947
subst 1945 1941 1930 1946 1948
spec 829 249 830
subst 1940 1942 1931 1949 1950
= 394 777
= 393 1
+ 249 248
+ 1 458
= 521 1955
spec 15 249 313
spec 1956 248 1957
+ 249 342
+ 458 392
= 1960 521
spec 1908 5 1909
refl 1959
law 1963
subst 1961 342 248 1962 1964
+ 1 392
= 393 1966
spec 1899 17 1900
refl 343
law 1969
subst 1967 341 249 1968 1970
subst 1953 1959 1954 1965 1971
subst 1953 1954 250 1958 1972
refl 344
law 1974
subst 1952 343 250 1973 1975
subst 1936 1937 1931 1951 1976
refl 345
law 1978
subst 1935 344 1931 1977 1979
subst 1929 1932 0 1934 1980
refl 349
law 1982
subst 1928 345 0 1981 1983
subst 1791 1794 1792 1926 1984
subst 1791 1792 895 1793 1985
subst 1790 349 895 1986 425
subst 893 1129 901 1788 1987
subst 893 901 453 1128 1988
refl 890
law 1990
subst 892 353 453 1989 1991
+ 1 422
= 441 1993
+ 334 1
+ 332 657
= 1995 1996
spec 884 295 885
spec 1997 297 1998
refl 413
law 2000
subst 1994 298 445 1999 2001
subst 443 890 454 1992 2002
subst 443 454 440 889 2003
subst 442 413 440 2004 2001
+ 1 447
+ 51 2006
+ 245 445
+ 249 2008
+ 248 2009
+ 226 2010
+ 2007 2011
+ 5 461
+ 51 2013
+ 459 456
+ 458 2015
+ 457 2016
+ 245 2017
+ 2014 2018
= 2019 1
+ 2006 2011
+ 51 2021
+ 2013 2018
+ 51 2023
= 2024 494
= 2023 1
+ 447 2011
+ 1 2027
+ 461 2018
+ 5 2029
= 2030 8
= 2029 1
+ 245 433
+ 249 2033
+ 248 2034
+ 226 2035
+ 288 2036
+ 332 480
+ 459 2038
+ 458 2039
+ 457 2040
+ 245 2041
+ 286 2042
= 2043 1
+ 288 2035
+ 226 2045
+ 286 2041
+ 245 2047
= 2048 507
= 2047 1
+ 288 2034
+ 248 2051
+ 286 2040
+ 457 2053
= 2054 514
= 2053 1
+ 288 2033
+ 249 2057
+ 286 2039
+ 458 2059
= 2060 521
+ 286 528
+ 459 530
= 2062 2063
spec 1526 245 1527
spec 2064 433 2065
refl 2058
law 2067
subst 2061 2057 435 2066 2068
+ 286 521
+ 458 530
= 2070 2071
spec 1526 249 1527
spec 2072 2033 2073
subst 2056 2058 436 2069 2074
refl 2052
law 2076
subst 2055 2051 436 2075 2077
+ 286 514
+ 457 530
= 2079 2080
spec 1526 248 1527
spec 2081 2034 2082
subst 2050 2052 437 2078 2083
refl 2046
law 2085
subst 2049 2045 437 2084 2086
+ 286 507
+ 245 530
= 2088 2089
spec 1526 226 1527
spec 2090 2035 2091
subst 2044 2046 438 2087 2092
+ 446 2011
+ 288 2094
+ 460 2018
+ 286 2096
= 2097 530
= 2096 1
+ 295 430
+ 294 2100
+ 245 2101
+ 249 2102
+ 248 2103
+ 226 2104
+ 286 2105
+ 333 478
+ 332 2107
+ 459 2108
+ 458 2109
+ 457 2110
+ 245 2111
+ 327 2112
= 2113 1
+ 286 2104
+ 226 2115
+ 327 2111
+ 245 2117
= 2118 507
= 2117 1
+ 286 2103
+ 248 2121
+ 327 2110
+ 457 2123
= 2124 514
= 2123 1
+ 286 2102
+ 249 2127
+ 327 2109
+ 458 2129
= 2130 521
= 2129 1
+ 286 2101
+ 245 2133
+ 327 2108
+ 459 2135
= 2136 528
= 2135 1
+ 286 2100
+ 294 2139
+ 327 2107
+ 332 2141
= 2142 532
+ 327 657
+ 333 775
= 2144 2145
spec 1702 295 1703
spec 2146 430 2147
refl 2140
law 2149
subst 2143 2139 432 2148 2150
+ 327 532
+ 332 775
= 2152 2153
spec 1702 294 1703
spec 2154 2100 2155
subst 2138 2140 433 2151 2156
refl 2134
law 2158
subst 2137 2133 433 2157 2159
+ 327 528
+ 459 775
= 2161 2162
spec 1702 245 1703
spec 2163 2101 2164
subst 2132 2134 2033 2160 2165
refl 2128
law 2167
subst 2131 2127 2033 2166 2168
spec 1697 2102 1704
subst 2126 2128 2034 2169 2170
refl 2122
law 2172
subst 2125 2121 2034 2171 2173
+ 327 514
= 2175 1711
spec 1702 248 1703
spec 2176 2103 2177
subst 2120 2122 2035 2174 2178
refl 2116
law 2180
subst 2119 2115 2035 2179 2181
+ 327 507
+ 245 775
= 2183 2184
spec 1702 226 1703
spec 2185 2104 2186
subst 2114 2116 2036 2182 2187
+ 290 2011
+ 286 2189
+ 297 2018
+ 327 2191
= 2192 775
= 2191 1
+ 290 2010
+ 226 2195
+ 297 2017
+ 245 2197
= 2198 507
= 2197 1
+ 290 2009
+ 248 2201
+ 297 2016
+ 457 2203
= 2204 514
= 2203 1
+ 290 2008
+ 249 2207
+ 297 2015
+ 458 2209
= 2210 521
= 2209 1
+ 290 445
+ 245 2213
+ 297 456
+ 459 2215
= 2216 528
= 2215 1
+ 290 444
+ 294 2219
+ 297 455
+ 332 2221
= 2222 532
+ 297 657
+ 333 1047
= 2224 2225
spec 1058 295 1059
spec 2226 297 2227
refl 2220
law 2229
subst 2223 2219 2100 2228 2230
+ 297 532
+ 332 1047
= 2232 2233
spec 1058 294 1059
spec 2234 444 2235
subst 2218 2220 2101 2231 2236
refl 2214
law 2238
subst 2217 2213 2101 2237 2239
+ 297 528
= 2241 1103
spec 1058 245 1059
spec 2242 445 2243
subst 2212 2214 2102 2240 2244
refl 2208
law 2246
subst 2211 2207 2102 2245 2247
spec 1068 2008 1069
subst 2206 2208 2103 2248 2249
refl 2202
law 2251
subst 2205 2201 2103 2250 2252
spec 1077 2009 1078
subst 2200 2202 2104 2253 2254
refl 2196
law 2256
subst 2199 2195 2104 2255 2257
spec 1886 2010 1887
subst 2194 2196 2105 2258 2259
refl 2190
law 2261
subst 2193 2189 2105 2260 2262
+ 460 1
+ 327 1047
= 2264 2265
+ 372 5
+ 2267 1
= 2268 1698
all 2269
spec 23 286 313
spec 2270 290 2271
spec 2266 2011 2272
subst 2099 2190 2106 2263 2273
subst 2099 2106 2036 2188 2274
refl 2095
law 2276
subst 2098 2094 2036 2275 2277
+ 461 1
+ 286 2264
= 2279 2280
spec 1545 446 1546
spec 2281 2011 2282
subst 2032 2095 2037 2278 2283
subst 2032 2037 438 2093 2284
refl 2028
law 2286
subst 2031 2027 438 2285 2287
+ 2013 1
+ 5 2279
= 2289 2290
spec 23 1 313
spec 22 447 2292
spec 2291 2011 2293
subst 2026 2028 439 2288 2294
refl 2022
law 2296
subst 2025 2021 439 2295 2297
+ 2014 1
+ 51 2289
= 2299 2300
spec 1588 2006 1589
spec 2301 2011 2302
subst 2020 2022 440 2298 2303
+ 2007 360
+ 2014 410
= 2306 2299
= 410 1
+ 1931 1142
+ 458 287
+ 457 2310
+ 459 334
+ 245 2312
+ 2311 2313
= 2314 1
+ 226 2009
+ 248 2316
+ 457 507
+ 245 514
= 2318 2319
spec 1489 226 1490
spec 2320 2009 2321
+ 1930 1142
+ 248 2323
+ 2310 2313
+ 457 2325
= 2326 514
= 2325 1
+ 226 2008
+ 249 2329
+ 458 507
+ 245 521
= 2331 2332
spec 1508 226 1509
spec 2333 2008 2334
+ 297 1142
+ 249 2336
+ 287 2313
+ 458 2338
= 2339 521
= 2338 1
+ 297 1141
+ 226 2342
+ 287 2312
+ 245 2344
= 2345 507
= 2344 1
+ 297 296
+ 245 2348
+ 287 334
+ 459 2350
= 2351 528
= 2350 1
+ 297 295
+ 294 2354
+ 287 333
+ 332 2356
= 2357 532
spec 779 295 780
refl 2355
law 2360
subst 2358 2354 444 2359 2361
+ 287 532
+ 332 777
= 2363 2364
spec 792 294 793
spec 2365 295 2366
subst 2353 2355 445 2362 2367
refl 2349
law 2369
subst 2352 2348 445 2368 2370
spec 811 296 812
subst 2347 2349 2008 2371 2372
refl 2343
law 2374
subst 2346 2342 2008 2373 2375
spec 838 1141 839
subst 2341 2343 2329 2376 2377
refl 2337
law 2379
subst 2340 2336 2329 2378 2380
+ 2310 1
= 2382 819
spec 1559 297 1560
spec 2383 1142 2384
subst 2328 2337 2330 2381 2385
subst 2328 2330 2316 2335 2386
refl 2324
law 2388
subst 2327 2323 2316 2387 2389
+ 2311 1
+ 457 2382
= 2391 2392
spec 1573 1930 1574
spec 2393 1142 2394
subst 2315 2324 2317 2390 2395
subst 2315 2317 2011 2322 2396
+ 1931 359
+ 2311 409
= 2399 2391
= 409 1
+ 1142 0
add0 1142
law 2403
+ 1142 358
+ 2313 408
+ 2313 1
= 2406 2407
= 408 1
* 900 0
mul0 900
law 2411
= 408 1146
refl 358
law 2414
subst 2413 318 900 1776 2415
subst 2409 2410 0 2412 2416
refl 2405
law 2418
subst 2408 358 0 2417 2419
+ 1 408
= 409 2421
= 402 1
* 1142 51
* 2313 51
= 2425 1
* 1141 51
+ 1801 2427
* 2312 51
+ 1804 2429
= 2430 1
+ 226 2427
+ 245 2429
= 2433 507
= 2429 1
* 296 51
+ 1804 2436
* 334 51
+ 1814 2438
= 2439 1
+ 245 2436
+ 459 2438
= 2442 528
= 2438 1
* 294 51
* 295 51
+ 2445 2446
* 332 51
* 333 51
+ 2448 2449
= 2450 1
+ 294 2446
+ 332 2449
= 2453 532
spec 53 295 313
refl 2452
law 2456
subst 2454 2446 295 2455 2457
+ 1 2449
= 2450 2459
spec 53 294 313
refl 2447
law 2462
subst 2460 2445 294 2461 2463
subst 2451 2452 296 2458 2464
* 334 1
* 332 1
* 333 1
+ 2467 2468
= 2466 2469
* 881 1
* 535 1
+ 2472 59
= 2471 2473
all 2474
spec 80 294 313
spec 2475 295 2476
spec 2470 51 2477
subst 2444 2447 296 2465 2478
refl 2441
law 2480
subst 2443 2436 296 2479 2481
+ 1 2438
= 2439 2483
refl 2437
law 2485
subst 2484 1804 245 1827 2486
subst 2440 2441 1141 2482 2487
* 2312 1
+ 1833 2466
= 2489 2490
spec 1841 296 1842
spec 2491 51 2492
subst 2435 2437 1141 2488 2493
refl 2432
law 2495
subst 2434 2427 1141 2494 2496
+ 1 2429
= 2430 2498
refl 2428
law 2500
subst 2499 1801 226 1851 2501
subst 2431 2432 1142 2497 2502
* 2313 1
+ 1857 2489
= 2504 2505
spec 1863 1141 1864
spec 2506 51 2507
subst 2426 2428 1142 2503 2508
= 402 52
refl 357
law 2511
subst 2510 321 1142 1288 2512
subst 2423 2424 1142 2509 2513
refl 359
law 2515
subst 2422 357 1142 2514 2516
subst 2401 2405 2402 2420 2517
subst 2401 2402 1142 2404 2518
refl 2398
law 2520
subst 2400 359 1142 2519 2521
+ 1 409
= 410 2523
= 396 1
+ 0 1931
spec 3 1931 313
+ 0 355
+ 0 395
= 2529 2
= 395 1
* 1931 51
* 2311 51
= 2533 1
* 1930 51
+ 1322 2535
* 2310 51
+ 1325 2537
= 2538 1
+ 248 2535
+ 457 2537
= 2541 514
= 2537 1
+ 1333 1815
* 287 51
+ 1336 2545
= 2546 1
+ 249 1815
+ 458 2545
= 2549 521
spec 53 297 313
refl 2548
law 2552
subst 2550 1815 297 2551 2553
+ 1 2545
= 2546 2555
refl 2544
law 2557
subst 2556 1333 249 1383 2558
subst 2547 2548 1930 2554 2559
* 2310 1
* 287 1
+ 1389 2562
= 2561 2563
spec 1398 297 1399
spec 2564 51 2565
subst 2543 2544 1930 2560 2566
refl 2540
law 2568
subst 2542 2535 1930 2567 2569
+ 1 2537
= 2538 2571
refl 2536
law 2573
subst 2572 1322 248 1408 2574
subst 2539 2540 1931 2570 2575
* 2311 1
+ 1414 2561
= 2577 2578
spec 1423 1930 1424
spec 2579 51 2580
subst 2534 2536 1931 2576 2581
= 395 52
refl 355
law 2584
subst 2583 344 1931 1977 2585
subst 2531 2532 1931 2582 2586
refl 2528
law 2588
subst 2530 355 1931 2587 2589
+ 1 395
= 396 2591
= 390 1
* 895 0
mul0 895
law 2595
= 390 1146
refl 354
law 2598
subst 2597 347 895 1919 2599
subst 2593 2594 0 2596 2600
refl 356
law 2602
subst 2592 354 0 2601 2603
subst 2525 2528 2526 2590 2604
subst 2525 2526 1931 2527 2605
refl 360
law 2607
subst 2524 356 1931 2606 2608
subst 2308 2398 2309 2522 2609
subst 2308 2309 2011 2397 2610
refl 2305
law 2612
subst 2307 360 2011 2611 2613
+ 1 410
= 411 2615
= 365 1
+ 51 447
+ 2618 1
+ 51 461
+ 2620 5
= 2621 1
+ 447 1
+ 51 2623
+ 461 5
+ 51 2625
= 2626 494
= 2625 1
+ 1 446
+ 288 2629
spec 1522 446 1528
+ 446 1
+ 288 2632
+ 460 5
+ 286 2634
= 2635 530
= 2634 1
+ 1 290
+ 286 2638
spec 1702 1 1703
spec 1525 290 2640
+ 290 1
+ 286 2642
+ 297 5
+ 327 2644
= 2645 775
spec 1049 1 1050
refl 2643
law 2648
subst 2646 2642 2638 2647 2649
spec 2266 1 2272
subst 2637 2643 2639 2650 2651
subst 2637 2639 2629 2641 2652
refl 2633
law 2654
subst 2636 2632 2629 2653 2655
spec 2281 1 2282
subst 2628 2633 2630 2656 2657
subst 2628 2630 2006 2631 2658
refl 2624
law 2660
subst 2627 2623 2006 2659 2661
+ 2620 1
+ 51 2279
= 2663 2664
spec 1588 447 1589
spec 2665 1 2666
subst 2622 2624 2007 2662 2667
= 365 13
= 330 1
+ 447 51
+ 461 51
= 2672 1
+ 51 446
+ 288 2674
spec 1628 446 1629
+ 446 51
+ 288 2677
+ 460 51
+ 286 2679
= 2680 530
= 2679 1
+ 51 290
+ 286 2683
+ 327 494
+ 51 775
= 2685 2686
spec 1702 51 1703
spec 2687 290 2688
+ 290 51
+ 286 2690
+ 297 51
+ 327 2692
= 2693 775
spec 1049 51 1050
refl 2691
law 2696
subst 2694 2690 2683 2695 2697
spec 2266 51 2272
subst 2682 2691 2684 2698 2699
subst 2682 2684 2674 2689 2700
refl 2678
law 2702
subst 2681 2677 2674 2701 2703
spec 2281 51 2282
subst 2673 2678 2675 2704 2705
subst 2673 2675 2618 2676 2706
s 447
= 1 2672
+ 447 0
s 2710
+ 461 0
s 2712
= 2713 175
add0 447
law 2715
refl 2711
law 2717
subst 2714 2710 447 2716 2718
addS 447 0
law 2720
subst 2673 2711 2708 2719 2721
refl 2671
law 2723
subst 2709 2671 2708 2722 2724
= 330 175
= 329 1
+ 896 290
spec 1542 290 1547
= 329 1048
refl 291
law 2731
subst 2730 289 896 1691 2732
subst 2727 2728 447 2729 2733
refl 292
law 2735
subst 2726 291 447 2734 2736
subst 2670 2708 2671 2725 2737
subst 2670 2671 2618 2707 2738
refl 293
law 2740
subst 2669 292 2618 2739 2741
subst 2617 2619 2007 2668 2742
refl 362
law 2744
subst 2616 293 2007 2743 2745
subst 412 2305 2012 2614 2746
subst 412 2012 440 2304 2747
subst 412 440 413 2005 2748
subst 412 413 363 429 2749
mp 364 386 2750
intro 2751
+ 52 420
+ 418 2753
+ 402 1146
+ 396 2755
= 2754 2756
= 1 407
subst 2758 318 321 313 1774
+ 1146 417
+ 402 420
+ 2760 2761
+ 390 52
+ 2763 2761
= 2762 2764
= 1 394
subst 2766 344 347 313 1975
+ 354 348
+ 357 351
+ 2768 2769
refl 2770
law 2771
subst 2765 347 344 2767 2772
subst 2757 321 318 2759 2773
mp 361 2752 2774
mp 299 340 2775
intro 2776
mp 339 313 2777
intro 2778
gen 2779
mp 324 313 2780
intro 2781
dne 2782
intro 2783
s 121
+ 2785 1
= 2786 290
imp 2787 83
all 2788
imp 2789 83
s 399
+ 2791 1
= 2792 5
imp 2793 83
all 2794
imp 2795 83
+ 403 248
s 2797
+ 2798 1
* 5 290
+ 2800 400
= 2799 2801
imp 2802 83
all 2803
imp 2804 83
imp 2796 2805
imp 2790 2806
s 290
+ 2808 1
= 2809 297
imp 2810 83
all 2811
imp 2812 83
* 17 297
+ 2814 2800
s 2815
+ 2816 1
* 5 297
+ 2818 457
= 2817 2819
imp 2820 83
all 2821
imp 2822 83
imp 168 2823
imp 2813 2824
all 2825
= 240 287
imp 2827 83
all 2828
imp 2829 83
* 17 287
+ 2831 226
s 2832
+ 2833 1
* 5 287
+ 2835 249
= 2834 2836
imp 2837 83
all 2838
imp 2839 83
imp 168 2840
imp 2830 2841
all 2842
all 2843
spec 277 106 313
spec 2844 17 2845
spec 2826 777 2846
spec 2807 2644 2847
= 7 290
imp 2849 83
all 2850
imp 2851 83
+ 0 17
= 1 106
+ 0 106
= 1 2855
spec 3 17 313
refl 2853
law 2858
subst 2856 2853 17 2857 2859
refl 17
law 2861
subst 2854 17 2853 2860 2862
+ 0 121
s 2864
+ 2865 1
= 2866 5
imp 2867 83
all 2868
imp 2869 83
= 1 121
= 1 2864
spec 3 106 313
refl 2855
law 2874
subst 2872 2855 106 2873 2875
refl 106
law 2877
subst 2871 106 2855 2876 2878
subst 2870 2855 106 2879 313
subst 2852 2853 17 2863 2880
mp 244 2848 2881
mp 310 2882 313
mp 325 2784 2883
intro 2884
mp 312 313 2885
intro 313
imp 2805 2796
imp 2790 2888
imp 2823 168
imp 2813 2890
all 2891
imp 2840 168
imp 2830 2893
all 2894
all 2895
spec 283 106 313
spec 2896 17 2897
spec 2892 777 2898
spec 2889 2644 2899
mp 244 2900 2881
mp 325 2901 313
mp 310 2887 2902
intro 2903
+ 406 1
= 2905 401
imp 2906 83
all 2907
imp 2908 83
spec 2907 1 313
+ 355 354
* 293 51
* 298 0
+ 2912 2913
+ 2911 2914
+ 348 345
* 298 51
* 293 0
+ 2917 2918
+ 2916 2919
= 2915 2920
+ 318 2920
+ 321 2920
= 2922 2923
+ 407 1
+ 401 1
= 2925 2926
= 407 401
imp 2927 2928
+ 371 106
* 2930 297
+ 326 121
* 2932 290
+ 2931 2933
s 2934
+ 2935 17
+ 2936 1
= 2937 8
= 2936 5
imp 2938 2939
all 2940
spec 40 318 313
spec 2941 321 2942
spec 2929 2920 2943
mp 2924 2944 313
intro 2945
+ 417 416
* 335 51
* 365 0
+ 2948 2949
+ 2947 2950
+ 407 2951
= 2952 1
+ 321 2915
+ 401 2951
= 2926 2955
+ 395 390
* 365 51
* 335 0
+ 2958 2959
+ 2957 2960
= 1 2961
refl 2915
law 2963
subst 2962 2915 2920 313 2964
refl 2923
law 2966
subst 2956 2920 2915 2965 2967
+ 401 2961
= 1 2969
= 2969 1
+ 249 604
+ 248 2972
+ 1 2973
+ 51 2974
+ 1142 2975
+ 458 612
+ 457 2977
+ 5 2978
+ 51 2979
+ 2313 2980
= 2981 1
+ 1 437
+ 51 2983
+ 226 2984
+ 286 2038
+ 459 2986
+ 458 2987
+ 457 2988
+ 5 2989
+ 51 2990
+ 245 2991
= 2992 1
+ 226 2983
+ 51 2994
+ 245 2990
+ 51 2996
= 2997 494
spec 925 437 931
refl 2995
law 3000
subst 2998 2994 439 2999 3001
spec 938 2983 939
subst 2993 2995 440 3002 3003
+ 1141 2975
+ 226 3005
+ 2312 2980
+ 245 3007
= 3008 507
= 3007 1
+ 249 434
+ 248 3011
+ 1 3012
+ 51 3013
+ 245 3014
+ 458 2986
+ 457 3016
+ 5 3017
+ 51 3018
+ 459 3019
= 3020 1
+ 245 3013
+ 51 3022
+ 459 3018
+ 51 3024
= 3025 494
= 3024 1
+ 245 3012
+ 1 3028
+ 459 3017
+ 5 3030
= 3031 8
= 3030 1
+ 245 3011
+ 248 3034
+ 459 3016
+ 457 3036
= 3037 514
spec 978 434 986
refl 3035
law 3040
subst 3038 3034 436 3039 3041
spec 993 3011 994
subst 3033 3035 437 3042 3043
refl 3029
law 3045
subst 3032 3028 437 3044 3046
spec 928 3012 1000
subst 3027 3029 2983 3047 3048
refl 3023
law 3050
subst 3026 3022 2983 3049 3051
spec 1008 3013 1009
subst 3021 3023 2984 3052 3053
+ 296 2975
+ 245 3055
+ 334 2980
+ 459 3057
= 3058 528
= 3057 1
+ 249 470
+ 248 3061
+ 1 3062
+ 51 3063
+ 294 3064
+ 458 481
+ 457 3066
+ 5 3067
+ 51 3068
+ 332 3069
= 3070 1
+ 294 3063
+ 51 3072
+ 332 3068
+ 51 3074
= 3075 494
= 3074 1
+ 294 3062
+ 1 3078
+ 332 3067
+ 5 3080
= 3081 8
= 3080 1
+ 294 3061
+ 248 3084
+ 332 3066
+ 457 3086
= 3087 514
= 3086 1
+ 249 524
+ 458 526
= 3091 521
refl 3090
law 3093
subst 3092 524 434 543 3094
spec 558 470 559
subst 3089 3090 3011 3095 3096
refl 3085
law 3098
subst 3088 3084 3011 3097 3099
spec 567 3061 568
subst 3083 3085 3012 3100 3101
refl 3079
law 3103
subst 3082 3078 3012 3102 3104
spec 585 3062 586
subst 3077 3079 3013 3105 3106
refl 3073
law 3108
subst 3076 3072 3013 3107 3109
spec 594 3063 595
subst 3071 3073 3014 3110 3111
+ 295 2975
+ 294 3113
+ 333 2980
+ 332 3115
= 3116 532
= 3115 1
+ 295 2974
+ 51 3119
+ 333 2979
+ 51 3121
= 3122 494
= 3121 1
+ 295 2973
+ 1 3125
+ 333 2978
+ 5 3127
= 3128 8
= 3127 1
+ 295 2972
+ 248 3131
+ 333 2977
+ 457 3133
= 3134 514
= 3133 1
+ 249 651
+ 458 653
= 3138 521
refl 3137
law 3140
subst 3139 651 470 668 3141
spec 683 604 684
subst 3136 3137 3061 3142 3143
refl 3132
law 3145
subst 3135 3131 3061 3144 3146
spec 692 2972 693
subst 3130 3132 3062 3147 3148
refl 3126
law 3150
subst 3129 3125 3062 3149 3151
spec 710 2973 711
subst 3124 3126 3063 3152 3153
refl 3120
law 3155
subst 3123 3119 3063 3154 3156
spec 719 2974 720
subst 3118 3120 3064 3157 3158
refl 3114
law 3160
subst 3117 3113 3064 3159 3161
spec 1997 2975 1998
subst 3060 3114 3065 3162 3163
subst 3060 3065 3014 3112 3164
refl 3056
law 3166
subst 3059 3055 3014 3165 3167
+ 2312 1
+ 459 1995
= 3169 3170
spec 1108 296 1109
spec 3171 2975 3172
subst 3010 3056 3015 3168 3173
subst 3010 3015 2984 3054 3174
refl 3006
law 3176
subst 3009 3005 2984 3175 3177
+ 245 3169
= 2407 3179
spec 1123 1141 1124
spec 3180 2975 3181
subst 2982 3006 2985 3178 3182
subst 2982 2985 440 3004 3183
+ 1142 2915
+ 2313 2961
= 3186 2407
= 2961 1
+ 1931 2007
+ 2311 2014
= 3190 1
+ 1 2972
+ 51 3192
+ 248 3193
+ 5 2977
+ 51 3195
+ 457 3196
= 3197 1
+ 248 3192
+ 51 3199
+ 457 3195
+ 51 3201
= 3202 494
spec 1484 2972 1491
refl 3200
law 3205
subst 3203 3199 2974 3204 3206
spec 1602 3192 1603
subst 3198 3200 2975 3207 3208
+ 1930 2007
+ 248 3210
+ 2310 2014
+ 457 3212
= 3213 514
= 3212 1
+ 1 604
+ 51 3216
+ 249 3217
+ 5 612
+ 51 3219
+ 458 3220
= 3221 1
+ 249 3216
+ 51 3223
+ 458 3219
+ 51 3225
= 3226 494
spec 1503 604 1510
refl 3224
law 3229
subst 3227 3223 3192 3228 3230
spec 1615 3216 1616
subst 3222 3224 3193 3231 3232
+ 297 2007
+ 249 3234
+ 287 2014
+ 458 3236
= 3237 521
= 3236 1
+ 297 2006
+ 51 3240
+ 287 2013
+ 51 3242
= 3243 494
= 3242 1
+ 1 759
+ 5 761
= 3247 8
refl 3246
law 3249
subst 3248 759 604 805 3250
spec 847 447 848
subst 3245 3246 3216 3251 3252
refl 3241
law 3254
subst 3244 3240 3216 3253 3255
spec 856 2006 857
subst 3239 3241 3217 3256 3257
refl 3235
law 3259
subst 3238 3234 3217 3258 3260
spec 2383 2007 2384
subst 3215 3235 3218 3261 3262
subst 3215 3218 3193 3233 3263
refl 3211
law 3265
subst 3214 3210 3193 3264 3266
spec 2393 2007 2394
subst 3191 3211 3194 3267 3268
subst 3191 3194 2975 3209 3269
+ 1931 2914
+ 2311 2960
= 3272 2391
= 2960 1
+ 2007 0
add0 2007
law 3276
+ 2007 2913
+ 2014 2959
= 3279 2299
= 2959 1
* 445 0
mul0 445
law 3283
= 2959 1146
refl 2913
law 3286
subst 3285 298 445 1999 3287
subst 3281 3282 0 3284 3288
refl 3278
law 3290
subst 3280 2913 0 3289 3291
+ 1 2959
= 2960 3293
= 2958 1
* 2007 51
* 2014 51
= 3297 1
* 2006 51
+ 1302 3299
* 2013 51
+ 1302 3301
= 3302 1
+ 51 3299
+ 51 3301
= 3305 494
= 3301 1
* 447 51
+ 52 3308
* 461 51
+ 1314 3310
= 3311 1
+ 1 3308
+ 5 3310
= 3314 8
= 3310 1
* 446 51
+ 1344 3317
* 460 51
+ 1345 3319
= 3320 1
+ 288 3317
+ 286 3319
= 3323 530
= 3319 1
+ 1345 1812
+ 1347 1815
= 3327 1
+ 286 1812
+ 327 1815
= 3330 775
refl 3329
law 3332
subst 3331 1812 290 1821 3333
= 3327 1825
refl 3326
law 3336
subst 3335 1345 286 1353 3337
subst 3328 3329 446 3334 3338
* 460 1
+ 1366 1834
= 3340 3341
* 2267 1
* 372 1
+ 3344 59
= 3343 3345
all 3346
spec 80 286 313
spec 3347 290 3348
spec 3342 51 3349
subst 3325 3326 446 3339 3350
refl 3322
law 3352
subst 3324 3317 446 3351 3353
+ 1 3319
= 3320 3355
refl 3318
law 3357
subst 3356 1344 288 1359 3358
subst 3321 3322 447 3354 3359
* 461 1
+ 1365 3340
= 3361 3362
spec 1373 446 1374
spec 3363 51 3364
subst 3316 3318 447 3360 3365
refl 3313
law 3367
subst 3315 3308 447 3366 3368
+ 1 3310
= 3311 3370
refl 3309
law 3372
subst 3371 52 1 1433 3373
subst 3312 3313 2006 3369 3374
* 2013 1
+ 59 3361
= 3376 3377
spec 79 447 1441
spec 3378 51 3379
subst 3307 3309 2006 3375 3380
refl 3304
law 3382
subst 3306 3299 2006 3381 3383
+ 1 3301
= 3302 3385
refl 3300
law 3387
subst 3386 1302 51 1450 3388
subst 3303 3304 2007 3384 3389
* 2014 1
+ 55 3376
= 3391 3392
spec 1462 2006 1463
spec 3393 51 3394
subst 3298 3300 2007 3390 3395
= 2958 52
refl 2912
law 3398
subst 3397 293 2007 2743 3399
subst 3295 3296 2007 3396 3400
refl 2914
law 3402
subst 3294 2912 2007 3401 3403
subst 3274 3278 3275 3292 3404
subst 3274 3275 2007 3277 3405
refl 3271
law 3407
subst 3273 2914 2007 3406 3408
+ 1 2960
= 2961 3410
= 2957 1
+ 1931 0
add0 1931
law 3414
+ 1931 354
+ 2311 390
= 3417 2391
refl 3416
law 3419
subst 3418 354 0 2601 3420
+ 1 390
= 2957 3422
refl 2911
law 3424
subst 3423 355 1931 2587 3425
subst 3412 3416 3413 3421 3426
subst 3412 3413 1931 3415 3427
subst 3411 2911 1931 3428 2964
subst 3188 3271 3189 3409 3429
subst 3188 3189 2975 3270 3430
refl 3185
law 3432
subst 3187 2915 2975 3431 3433
+ 1 2961
= 2969 3435
refl 2954
law 3437
subst 3436 321 1142 1288 3438
subst 2971 3185 2976 3434 3439
subst 2971 2976 440 3184 3440
subst 2970 2954 440 3441 3438
+ 226 2102
+ 900 3443
+ 245 2109
+ 908 3445
= 3446 1
+ 899 3443
+ 51 3448
+ 907 3445
+ 51 3450
= 3451 494
= 3450 1
+ 898 3443
+ 1 3454
+ 906 3445
+ 5 3456
= 3457 8
= 3456 1
+ 226 436
+ 248 3460
spec 2320 436 2321
+ 897 3443
+ 248 3463
+ 905 3445
+ 457 3465
= 3466 514
= 3465 1
+ 226 435
+ 249 3469
spec 2333 435 2334
+ 896 3443
+ 249 3472
+ 904 3445
+ 458 3474
= 3475 521
= 3474 1
+ 226 2033
+ 288 3478
+ 245 2039
+ 286 3480
= 3481 1
+ 226 2057
+ 245 2059
= 3484 507
refl 3483
law 3486
subst 3485 2057 435 2066 3487
spec 2090 2033 2091
subst 3482 3483 3469 3488 3489
+ 286 3443
+ 288 3491
+ 327 3445
+ 286 3493
= 3494 530
= 3493 1
+ 226 2127
+ 245 2129
= 3498 507
refl 3497
law 3500
subst 3499 2127 2033 2166 3501
spec 2185 2102 2186
subst 3496 3497 3478 3502 3503
refl 3492
law 3505
subst 3495 3491 3478 3504 3506
spec 1542 3443 1547
subst 3477 3492 3479 3507 3508
subst 3477 3479 3469 3490 3509
refl 3473
law 3511
subst 3476 3472 3469 3510 3512
spec 1556 3443 1561
subst 3468 3473 3470 3513 3514
subst 3468 3470 3460 3471 3515
refl 3464
law 3517
subst 3467 3463 3460 3516 3518
spec 1570 3443 1575
subst 3459 3464 3461 3519 3520
subst 3459 3461 438 3462 3521
refl 3455
law 3523
subst 3458 3454 438 3522 3524
+ 907 1
+ 5 1568
= 3526 3527
spec 22 898 2292
spec 3528 3443 3529
subst 3453 3455 439 3525 3530
refl 3449
law 3532
subst 3452 3448 439 3531 3533
+ 51 3526
= 1138 3535
spec 1588 899 1589
spec 3536 3443 3537
subst 3447 3449 440 3534 3538
+ 900 2920
+ 908 2951
= 3541 1138
= 2951 1
+ 895 445
+ 903 456
= 3545 1
+ 894 445
+ 226 3547
+ 902 456
+ 245 3549
= 3550 507
= 3549 1
spec 1104 445 1110
subst 3552 2214 2102 2240 3553
refl 3548
law 3555
subst 3551 3547 2102 3554 3556
spec 1119 445 1125
subst 3546 3548 3443 3557 3558
+ 895 2919
+ 903 2950
= 3561 1117
= 2950 1
+ 445 0
add0 445
law 3565
+ 445 2918
+ 456 2949
= 3568 878
= 2949 1
* 2007 0
mul0 2007
law 3572
= 2949 1146
refl 2918
law 3575
subst 3574 293 2007 2743 3576
subst 3570 3571 0 3573 3577
refl 3567
law 3579
subst 3569 2918 0 3578 3580
+ 1 2949
= 2950 3582
= 2948 1
* 445 51
* 456 51
= 3586 1
* 444 51
+ 2445 3588
* 455 51
+ 2448 3590
= 3591 1
+ 294 3588
+ 332 3590
= 3594 532
= 3590 1
+ 2446 1815
+ 2449 2545
= 3598 1
+ 295 1815
+ 333 2545
= 3601 657
refl 3600
law 3603
subst 3602 1815 297 2551 3604
= 3598 2555
refl 3597
law 3607
subst 3606 2446 295 2455 3608
subst 3599 3600 444 3605 3609
* 455 1
+ 2468 2562
= 3611 3612
* 866 1
* 660 1
+ 3615 59
= 3614 3616
all 3617
spec 80 295 313
spec 3618 297 3619
spec 3613 51 3620
subst 3596 3597 444 3610 3621
refl 3593
law 3623
subst 3595 3588 444 3622 3624
+ 1 3590
= 3591 3626
refl 3589
law 3628
subst 3627 2445 294 2461 3629
subst 3592 3593 445 3625 3630
* 456 1
+ 2467 3611
= 3632 3633
spec 2475 444 2476
spec 3634 51 3635
subst 3587 3589 445 3631 3636
= 2948 52
refl 2917
law 3639
subst 3638 298 445 1999 3640
subst 3584 3585 445 3637 3641
refl 2919
law 3643
subst 3583 2917 445 3642 3644
subst 3563 3567 3564 3581 3645
subst 3563 3564 445 3566 3646
refl 3560
law 3648
subst 3562 2919 445 3647 3649
+ 1 2950
= 2951 3651
= 2947 1
+ 895 0
add0 895
law 3655
+ 895 345
+ 903 416
= 3658 1117
refl 3657
law 3660
subst 3659 345 0 1981 3661
+ 1 416
= 2947 3663
refl 2916
law 3665
subst 3664 348 895 1923 3666
subst 3653 3657 3654 3662 3667
subst 3653 3654 895 3656 3668
refl 2920
law 3670
subst 3652 2916 895 3669 3671
subst 3543 3560 3544 3650 3672
subst 3543 3544 3443 3559 3673
refl 3540
law 3675
subst 3542 2920 3443 3674 3676
+ 1 2951
= 2952 3678
refl 2922
law 3680
subst 3679 318 900 1776 3681
subst 2953 3540 3444 3677 3682
subst 2953 3444 440 3539 3683
subst 2953 440 2954 3442 3684
subst 2953 2954 2923 2968 3685
mp 2924 2946 3686
intro 3687
+ 52 2959
+ 2957 3689
+ 2948 1146
+ 2947 3691
= 3690 3692
= 1 365
subst 3694 293 298 313 2741
+ 52 390
+ 2948 2959
+ 3696 3697
+ 417 1146
+ 3699 3697
= 3698 3700
+ 348 354
+ 2917 2913
+ 3702 3703
refl 3704
law 3705
subst 3701 347 344 2767 3706
subst 3693 298 293 3695 3707
mp 2921 3688 3708
mp 322 2910 3709
intro 3710
mp 2909 313 3711
intro 3712
gen 3713
mp 301 313 3714
intro 3715
dne 3716
mp 325 2904 3717
intro 3718
mp 311 2886 3719
intro 3720
intro 3721
intro 3722
gen 3723
gen 3724
gen 3725
gen 3726
gen 3727
gen 3728
gen 3729
gen 3730
intro 3731
= 17 1
imp 3733 83
= 240 5
imp 3735 83
all 3736
imp 3737 83
imp 3734 3738
imp 115 3739
spec 192 5 313
spec 3740 1 3741
mp 102 3742 313
+ 459 245
s 3744
+ 3745 1
= 3746 5
imp 3747 83
all 3748
imp 3749 83
= 246 1
imp 3751 83
imp 3750 3752
spec 171 228 313
spec 3753 231 3754
mp 272 3755 313
+ 1226 226
+ 248 229
= 3757 3758
= 1 17
refl 5
law 3761
subst 3760 5 1 313 3762
+ 229 227
refl 3764
law 3765
subst 3759 1 5 3763 3766
mp 232 3756 3767
intro 3768
mp 169 3743 3769
intro 3770
+ 459 248
+ 3772 1
+ 2800 458
= 3773 3774
imp 3775 83
all 3776
imp 3777 83
imp 3778 115
imp 2790 3779
+ 2815 1
= 3781 2819
imp 3782 83
all 3783
imp 3784 83
imp 3785 102
imp 2813 3786
all 3787
+ 2832 1
= 3789 2836
imp 3790 83
all 3791
imp 3792 83
imp 3793 102
imp 2830 3794
all 3795
all 3796
spec 265 106 313
spec 3797 17 3798
spec 3788 5 3799
spec 3780 1 3800
mp 244 3801 313
= 247 267
imp 3803 83
all 3804
imp 3805 83
+ 3744 1
= 3807 3745
imp 3808 83
all 3809
imp 3810 83
= 3807 5
imp 3812 83
all 3813
imp 3814 83
imp 3750 3815
imp 3811 3816
+ 979 459
+ 3818 1
= 3819 17
imp 3820 83
all 3821
imp 3822 83
= 3819 5
imp 3824 83
all 3825
imp 3826 83
imp 102 3827
imp 3823 3828
all 3829
s 228
spec 119 228 313
spec 3830 3831 3832
spec 3817 231 3833
spec 96 228 313
mp 3806 3834 3835
mp 272 3836 313
mp 254 3802 3837
mp 102 3771 3838
intro 3839
intro 3840
gen 3841
gen 3842
gen 3843
gen 3844
mp 284 3732 3845
intro 3846
imp 232 83
imp 3752 3750
imp 3815 3849
spec 192 228 313
spec 3850 231 3851
mp 254 3852 313
imp 3738 3734
spec 171 5 313
spec 3854 1 3855
mp 168 3856 313
= 121 106
imp 3858 83
+ 245 229
+ 1226 249
= 3860 3861
imp 3862 3733
imp 3859 3863
= 290 121
imp 3865 83
+ 2800 1226
+ 1274 248
= 3867 3868
imp 3869 98
imp 3866 3870
all 3871
= 297 17
imp 3873 83
+ 2818 227
* 1 297
+ 3876 230
= 3875 3877
imp 3878 98
imp 3874 3879
all 3880
all 3881
spec 237 106 313
spec 3882 17 3883
spec 3872 5 3884
spec 3864 1 3885
mp 225 3886 313
mp 232 3887 313
mp 98 3857 3888
intro 3889
mp 3848 3853 3890
intro 3891
imp 115 3778
imp 2790 3893
imp 102 3785
imp 2813 3895
all 3896
imp 102 3793
imp 2830 3898
all 3899
all 3900
spec 259 106 313
spec 3901 17 3902
spec 3897 5 3903
spec 3894 1 3904
mp 244 3905 313
= 25 150
imp 3907 83
all 3908
imp 3909 83
= 107 239
imp 3911 83
all 3912
imp 3913 83
imp 3738 115
imp 3914 3915
= 122 17
imp 3917 83
all 3918
imp 3919 83
= 122 5
imp 3921 83
all 3922
imp 3923 83
imp 102 3924
imp 3920 3925
all 3926
spec 119 5 313
spec 3927 6 3928
spec 3916 1 3929
spec 96 5 313
mp 3910 3930 3931
mp 168 3932 313
mp 102 3906 3933
mp 254 3892 3934
intro 3935
= 17 106
= 2786 5
imp 3938 83
all 3939
imp 3940 83
= 106 1
imp 3942 83
imp 3941 3943
spec 171 17 313
spec 3944 106 3945
mp 244 3946 313
subst 2871 106 17 313 2878
mp 3937 3947 3948
intro 3949
mp 225 3936 3950
intro 3951
intro 3952
gen 3953
gen 3954
gen 3955
gen 3956
mp 278 3847 3957
intro 3958
+ 106 175
= 3960 121
+ 249 226
+ 202 3962
= 3963 246
+ 203 3962
= 3965 250
+ 458 245
+ 213 3967
+ 3968 1
+ 215 3967
= 3969 3970
imp 3971 83
all 3972
imp 3973 83
* 121 6
+ 3975 1
= 3976 213
imp 3977 83
all 3978
imp 3979 83
imp 3980 126
* 290 6
+ 3982 1
= 3983 215
imp 3984 83
all 3985
imp 3986 83
= 2642 17
imp 3988 83
all 3989
imp 3990 83
imp 3987 3991
all 3992
spec 222 17 313
spec 3993 5 3994
spec 3981 1 3995
mp 219 3996 313
intro 3997
* 121 150
+ 3999 5
+ 4000 1
* 106 150
+ 4002 5
= 4001 4003
imp 4004 83
all 4005
imp 4006 83
+ 3999 1
= 4008 4002
imp 4009 83
all 4010
imp 4011 83
imp 4007 4012
* 290 239
+ 4014 5
+ 4015 1
= 4016 18
imp 4017 83
all 4018
imp 4019 83
+ 4014 1
= 4021 17
imp 4022 83
all 4023
imp 4024 83
imp 4020 4025
all 4026
spec 148 202 313
spec 4027 203 4028
spec 4013 3962 4029
mp 3974 4030 313
mp 219 3998 4031
intro 4032
+ 1392 459
+ 4002 4034
= 8 4035
imp 4036 83
all 4037
imp 4038 83
= 1 3968
refl 3963
law 4041
subst 4040 3963 246 313 4042
= 1 3970
refl 3965
law 4045
subst 4044 3965 250 313 4046
subst 3827 250 3965 4047 313
subst 4039 246 3963 4043 4048
mp 3974 4033 4049
intro 4050
+ 70 458
= 3970 4052
= 1 290
+ 121 6
= 1 4055
refl 3960
law 4057
subst 4056 3960 121 313 4058
refl 121
law 4060
subst 4054 121 3960 4059 4061
= 3970 1
+ 226 249
+ 5 4064
+ 64 4065
* 5 3960
+ 4067 249
* 17 4055
+ 4069 458
= 1 4070
= 4070 1
+ 5 226
+ 64 4073
+ 4074 249
+ 17 245
+ 230 4076
+ 4077 458
= 4078 1
+ 4073 249
+ 64 4080
+ 4076 458
+ 230 4082
+ 230 1
= 4083 4084
+ 4076 1
+ 17 507
= 4086 4087
+ 106 8
= 141 4089
all 4090
spec 23 5 313
spec 4091 226 4092
spec 4088 249 4093
refl 4081
law 4095
subst 4085 4080 4065 4094 4096
+ 4077 1
+ 230 4086
= 4098 4099
+ 249 5
+ 4101 1
+ 249 8
= 4102 4103
all 4104
spec 23 64 313
spec 4105 4073 4106
spec 4100 249 4107
subst 4079 4081 4066 4097 4108
= 4070 1955
= 4069 1
+ 1 106
+ 51 4112
* 5 4113
+ 5 121
+ 51 4115
* 17 4116
= 4117 1
+ 64 226
+ 5 4119
+ 17 4084
+ 230 25
= 4121 4122
+ 5 107
= 4089 4124
all 4125
spec 34 5 313
spec 4126 64 4127
spec 4123 226 4128
* 5 4112
+ 1314 4130
* 17 51
* 17 4115
+ 4132 4133
= 4134 1
+ 5 4130
+ 17 4133
= 4137 25
= 4133 1
+ 59 226
+ 69 245
+ 1 245
= 4141 4142
= 70 227
spec 66 5 313
spec 4144 1 4145
refl 4140
law 4147
subst 4143 59 64 4146 4148
* 106 8
+ 129 1218
= 4150 4151
all 4152
spec 74 5 313
spec 4153 1 4154
spec 72 106 4155
subst 4139 4140 4119 4149 4156
refl 4136
law 4158
subst 4138 4130 4119 4157 4159
+ 1 4133
= 4134 4161
spec 53 5 313
refl 4131
law 4164
subst 4162 1314 5 4163 4165
subst 4135 4136 4120 4160 4166
* 17 494
+ 4132 70
= 4168 4169
spec 4153 51 4154
spec 4170 4112 4171
subst 4118 4131 4120 4167 4172
subst 4118 4120 4074 4129 4173
= 4069 70
= 4055 1
+ 106 494
+ 121 1458
= 4178 1
+ 51 107
+ 51 1264
= 4181 494
+ 1 121
= 122 4183
spec 15 106 313
spec 4184 1 4185
refl 4180
law 4187
subst 4182 107 4112 4186 4188
+ 121 494
+ 51 122
= 4190 4191
+ 290 8
+ 5 2642
= 4193 4194
all 4195
spec 34 106 313
spec 4196 51 4197
spec 4192 1 4198
subst 4179 4180 4113 4189 4199
= 4055 122
= 6 1
+ 1 51
spec 15 1 313
spec 14 51 4204
+ 5 51
= 1 4206
= 4206 1
+ 1 0
s 4209
+ 5 0
s 4211
= 4212 175
add0 1
law 4214
refl 4210
law 4216
subst 4213 4209 1 4215 4217
addS 1 0
law 4219
subst 4208 4210 175 4218 4220
refl 4203
law 4222
subst 4207 4203 175 4221 4223
subst 4202 4203 494 4205 4224
subst 4201 175 494 4225 4058
subst 4176 4177 4113 4200 4226
refl 4067
law 4228
subst 4175 3960 4113 4227 4229
subst 4111 4114 4074 4174 4230
refl 4068
law 4232
subst 4110 4067 4074 4231 4233
subst 4072 4075 4066 4109 4234
subst 4071 4068 4066 4235 4233
+ 64 5
+ 4237 4064
+ 230 17
+ 4239 1
= 4240 4122
spec 4105 5 4106
spec 4241 4064 4242
+ 4237 3962
+ 4239 3967
= 4245 4240
spec 1956 226 1957
refl 4244
law 4248
subst 4246 3962 4064 4247 4249
+ 1 3967
= 3970 4251
= 215 1
* 5 494
* 17 1458
= 4255 1
+ 5 64
= 25 42
spec 15 5 313
spec 4258 64 4259
+ 1314 59
+ 4132 69
= 4262 1
+ 5 59
+ 17 69
= 4265 25
refl 4264
law 4267
subst 4266 59 64 4146 4268
+ 1 69
= 4262 4270
refl 4261
law 4272
subst 4271 1314 5 4163 4273
subst 4263 4264 4257 4269 4274
spec 4170 1 4171
subst 4256 4261 4257 4275 4276
subst 4256 4257 4237 4260 4277
= 215 70
refl 203
law 4280
subst 4279 175 494 4225 4281
subst 4253 4254 4237 4278 4282
subst 4252 203 4237 4283 4046
subst 4063 4244 4238 4250 4284
subst 4063 4238 4066 4243 4285
subst 4063 4066 4068 4236 4286
subst 4053 3960 121 4062 4287
mp 3966 4051 4288
intro 4289
+ 1218 245
= 3968 4291
= 3968 1
+ 17 249
+ 226 4294
+ 227 4295
* 17 3960
+ 4297 226
* 106 4055
+ 4299 245
= 1 4300
= 4300 1
+ 227 4294
+ 4303 226
+ 106 458
+ 226 4305
+ 4306 245
= 4307 1
+ 4294 226
+ 227 4309
+ 4305 245
+ 226 4311
+ 226 1
= 4312 4313
= 4311 1
+ 17 4064
+ 106 507
+ 245 107
= 4317 4318
+ 121 8
+ 5 122
= 4320 4321
all 4322
spec 34 17 313
spec 4323 226 4324
spec 4319 249 4325
+ 17 3962
+ 106 3967
= 4328 107
refl 4327
law 4330
subst 4329 3962 4064 4247 4331
+ 4305 1
+ 106 521
= 4333 4334
+ 1264 1
= 4336 4320
all 4337
spec 23 17 313
spec 4338 249 4339
spec 4335 226 4340
subst 4315 4327 4316 4332 4341
subst 4315 4316 4295 4326 4342
refl 4310
law 4344
subst 4314 4309 4295 4343 4345
+ 4306 1
+ 226 4333
= 4347 4348
+ 245 5
+ 4350 1
= 4351 923
all 4352
spec 23 227 313
spec 4353 4294 4354
spec 4349 226 4355
subst 4308 4310 4296 4346 4356
= 4300 4142
= 4299 1
* 17 4113
* 106 4116
= 4361 1
+ 227 249
+ 17 4363
+ 106 4313
+ 226 107
= 4365 4366
spec 4323 227 4324
spec 4367 249 4368
* 17 4112
+ 4132 4370
* 106 51
* 106 4115
+ 4372 4373
= 4374 1
+ 17 4370
+ 106 4373
= 4377 107
= 4373 1
+ 70 249
+ 129 458
= 4381 1955
= 1218 229
spec 66 17 313
spec 4383 1 4384
refl 4380
law 4386
subst 4382 70 227 4385 4387
* 121 8
+ 342 1266
= 4389 4390
all 4391
spec 74 17 313
spec 4392 1 4393
spec 4152 106 4394
subst 4379 4380 4363 4388 4395
refl 4376
law 4397
subst 4378 4370 4363 4396 4398
+ 1 4373
= 4374 4400
spec 53 17 313
refl 4371
law 4403
subst 4401 4132 17 4402 4404
subst 4375 4376 4364 4399 4405
* 106 494
+ 4372 1218
= 4407 4408
spec 4392 51 4393
spec 4409 4112 4410
subst 4362 4371 4364 4406 4411
subst 4362 4364 4303 4369 4412
= 4299 1218
refl 4297
law 4415
subst 4414 3960 4113 4227 4416
subst 4359 4360 4303 4413 4417
refl 4298
law 4419
subst 4358 4297 4303 4418 4420
subst 4302 4304 4296 4357 4421
subst 4301 4298 4296 4422 4420
+ 227 17
+ 4424 4064
+ 226 106
+ 245 458
+ 4426 4427
= 4428 1
+ 227 4316
+ 106 4427
+ 226 4431
= 4432 4313
refl 4430
law 4434
subst 4433 4316 4295 4326 4435
+ 4426 1
= 4437 4366
spec 4353 17 4354
spec 4438 4064 4439
subst 4429 4430 4296 4436 4440
+ 4424 3962
+ 4426 3967
= 4443 4437
refl 4442
law 4445
subst 4444 3962 4064 4247 4446
= 3968 4251
= 213 1
* 106 1458
= 4450 1
+ 17 227
= 107 4112
spec 15 17 313
spec 4453 227 4454
+ 4372 129
= 4456 1
+ 17 70
+ 106 129
= 4459 107
refl 4458
law 4461
subst 4460 70 227 4385 4462
+ 1 129
= 4456 4464
refl 4169
law 4466
subst 4465 4132 17 4402 4467
subst 4457 4458 4452 4463 4468
spec 4409 1 4410
subst 4451 4169 4452 4469 4470
subst 4451 4452 4424 4455 4471
= 213 1218
refl 202
law 4474
subst 4473 175 494 4225 4475
subst 4449 4168 4424 4472 4476
subst 4448 202 4424 4477 4042
subst 4293 4442 4425 4447 4478
subst 4293 4425 4296 4441 4479
subst 4293 4296 4298 4423 4480
subst 4292 3960 121 4062 4481
mp 3964 4290 4482
intro 4483
+ 2785 5
= 1 4485
= 4485 1
+ 51 106
+ 4488 1
+ 51 121
+ 4490 5
= 4491 1
+ 4490 1
= 4493 4191
spec 1588 106 1589
spec 4494 1 4495
subst 4492 4180 4113 4189 4496
= 4485 13
= 2785 1
+ 106 51
spec 4184 51 4185
+ 121 51
= 1 4502
= 4502 1
+ 106 0
s 4505
+ 121 0
s 4507
= 4508 175
add0 106
law 4510
refl 4506
law 4512
subst 4509 4505 106 4511 4513
addS 106 0
law 4515
subst 4504 4506 239 4514 4516
refl 4500
law 4518
subst 4503 4500 239 4517 4519
subst 4499 4500 4488 4501 4520
refl 240
law 4522
subst 4498 239 4488 4521 4523
subst 4487 4489 4113 4497 4524
subst 4486 240 4113 4525 4523
subst 4176 4113 240 4526 4227
subst 4176 240 121 313 4527
mp 3961 4484 4528
mp 111 313 4529
intro 4530
gen 4531
mp 243 313 4532
intro 4533
dne 4534
intro 4535
intro 4536
gen 4537
gen 4538
gen 4539
gen 4540
mp 266 3959 4541
intro 4542
= 3807 1938
imp 4544 83
all 4545
imp 4546 83
+ 1417 1392
= 3819 4548
imp 4549 83
all 4550
imp 4551 83
* 1 6
+ 3744 4553
= 4554 1938
spec 4550 4553 313
+ 1266 459
* 5 150
+ 4557 4558
+ 1218 1392
= 4559 4560
= 1 297
+ 290 150
= 1 4563
refl 4055
law 4565
subst 4564 4055 290 313 4566
refl 290
law 4568
subst 4562 290 4055 4567 4569
* 121 4563
+ 4571 1274
+ 4572 4558
* 1 4563
+ 4574 1392
= 4573 4575
= 1 1264
refl 107
law 4578
subst 4577 107 17 313 4579
subst 2854 17 107 4580 2862
* 1264 290
+ 4571 4582
+ 4583 4558
= 4584 1
+ 458 458
+ 106 4586
+ 226 4587
+ 1226 4588
+ 64 4589
+ 1 4590
* 107 4055
+ 4592 458
* 1264 4563
+ 4594 1392
= 1 4595
= 4595 1
+ 1226 4306
+ 64 4598
+ 1 4599
+ 4600 458
+ 121 1392
+ 245 4602
+ 2800 4603
+ 230 4604
+ 5 4605
+ 4606 1392
= 4607 1
+ 4599 458
+ 1 4609
+ 4605 1392
+ 5 4611
= 4612 8
= 4611 1
+ 4598 458
+ 64 4615
+ 4604 1392
+ 230 4617
= 4618 4084
= 4617 1
+ 4306 458
+ 1226 4621
+ 4603 1392
+ 2800 4623
+ 2800 1
= 4624 4625
= 4623 1
+ 4305 458
+ 226 4628
+ 4602 1392
+ 245 4630
= 4631 507
+ 4602 1
+ 121 1505
= 4633 4634
+ 290 5
+ 4636 1
= 4637 4193
all 4638
spec 23 106 313
spec 4639 458 4640
spec 4635 458 4641
refl 4629
law 4643
subst 4632 4628 4587 4642 4644
+ 4603 1
+ 245 4633
= 4646 4647
spec 1123 4305 1124
spec 4648 458 4649
subst 4627 4629 4588 4645 4650
refl 4622
law 4652
subst 4626 4621 4588 4651 4653
+ 4604 1
+ 2800 4646
= 4655 4656
+ 2814 5
+ 4658 1
+ 2814 8
= 4659 4660
all 4661
spec 23 1226 313
spec 4662 4306 4663
spec 4657 458 4664
subst 4620 4622 4589 4654 4665
refl 4616
law 4667
subst 4619 4615 4589 4666 4668
+ 4605 1
+ 230 4655
= 4670 4671
spec 4105 4598 4106
spec 4672 458 4673
subst 4614 4616 4590 4669 4674
refl 4610
law 4676
subst 4613 4609 4590 4675 4677
+ 4606 1
+ 5 4670
= 4679 4680
spec 22 4599 2292
spec 4681 458 4682
subst 4608 4610 4591 4678 4683
+ 1 1392
= 4595 4685
= 4594 1
* 4112 4116
+ 17 290
+ 51 4689
* 4115 4690
= 4691 1
+ 64 1226
+ 1 4693
+ 4694 4306
+ 230 2800
+ 5 4696
+ 4697 4603
= 4698 1
+ 4693 4306
+ 1 4700
+ 4696 4603
+ 5 4702
= 4703 8
+ 4696 1
+ 230 4625
= 4705 4706
spec 4105 1226 4106
spec 4707 4306 4708
refl 4701
law 4710
subst 4704 4700 4599 4709 4711
+ 4697 1
+ 5 4705
= 4713 4714
spec 22 4693 2292
spec 4715 4306 4716
subst 4699 4701 4600 4712 4717
* 1 4116
+ 4719 4361
* 5 4690
* 121 4690
+ 4721 4722
= 4723 1
+ 4694 4361
+ 4697 4722
= 4726 4713
= 4722 1
+ 226 458
+ 106 4729
+ 121 507
+ 245 122
= 4731 4732
spec 4196 226 4197
spec 4733 458 4734
* 121 51
* 121 4689
+ 4736 4737
= 4738 1
+ 121 4737
= 4740 122
= 4737 1
+ 127 1392
= 4743 4685
refl 4381
law 4745
subst 4744 129 226 1901 4746
* 121 25
+ 127 1266
= 4748 4749
* 290 8
* 290 5
+ 4752 1907
= 4751 4753
all 4754
spec 74 106 313
spec 4755 5 4756
spec 4750 121 4757
subst 4742 4381 4729 4747 4758
refl 4377
law 4760
subst 4741 4373 4729 4759 4761
+ 1 4737
= 4738 4763
spec 53 106 313
refl 4374
law 4766
subst 4764 4372 106 4765 4767
subst 4739 4377 4730 4762 4768
* 121 494
+ 4736 1266
= 4770 4771
spec 4755 51 4756
spec 4772 4115 4773
subst 4728 4374 4730 4769 4774
subst 4728 4730 4306 4735 4775
refl 4725
law 4777
subst 4727 4361 4306 4776 4778
+ 1 4722
= 4723 4780
= 4721 1
* 1 4115
+ 52 4783
* 5 4689
+ 1314 4785
= 4786 1
+ 1 4783
+ 5 4785
= 4789 8
* 5 25
+ 230 59
= 4791 4792
spec 74 1 313
spec 73 5 4794
spec 4793 121 4795
refl 4788
law 4797
subst 4790 4783 4693 4796 4798
+ 1 4785
= 4786 4800
refl 4784
law 4802
subst 4801 52 1 1433 4803
subst 4787 4788 4694 4799 4804
= 4254 4261
spec 73 51 4794
spec 4806 4115 4807
subst 4782 4784 4694 4805 4808
refl 4720
law 4810
subst 4781 4719 4694 4809 4811
subst 4724 4725 4695 4779 4812
* 4115 1
+ 59 1266
= 4814 4815
spec 79 106 1441
spec 4816 4116 4817
subst 4692 4720 4695 4813 4818
subst 4692 4695 4600 4718 4819
* 4112 4055
* 4115 4563
= 4822 4814
= 4563 1
+ 51 17
+ 290 4825
= 4826 1
+ 290 17
+ 51 4828
= 4829 494
= 2642 2638
spec 15 121 313
spec 4831 5 4832
refl 4181
law 4834
subst 4830 1264 4115 4833 4835
+ 290 494
+ 51 2642
= 4837 4838
all 1086
spec 34 121 313
spec 4840 51 4841
spec 4839 5 4842
subst 4827 4181 4116 4836 4843
= 4563 2642
= 150 1
spec 4258 51 4259
+ 17 51
= 1 4848
= 4848 1
+ 17 0
s 4851
= 4852 175
add0 5
law 4854
refl 4212
law 4856
subst 4853 4211 5 4855 4857
addS 5 0
law 4859
subst 4850 4212 6 4858 4860
refl 4206
law 4862
subst 4849 4206 6 4861 4863
subst 4846 4206 1458 4847 4864
subst 4845 6 1458 4865 4566
subst 4824 4178 4116 4844 4866
refl 4821
law 4868
subst 4823 4055 4116 4867 4869
= 4594 4574
refl 4592
law 4872
subst 4871 107 4112 4186 4873
subst 4687 4821 4688 4870 4874
subst 4687 4688 4600 4820 4875
refl 4593
law 4877
subst 4686 4592 4600 4876 4878
subst 4597 4601 4591 4684 4879
subst 4596 4593 4591 4880 4878
+ 1 64
+ 4589 4882
+ 1392 1392
+ 121 4884
+ 245 4885
+ 2800 4886
+ 5 230
+ 4887 4888
= 4889 1
+ 64 4588
+ 1 4891
+ 1226 4892
+ 230 4886
+ 5 4894
+ 2800 4895
= 4896 1
+ 1226 4891
+ 1 4898
+ 2800 4894
+ 5 4900
= 4901 8
+ 2800 4084
= 4903 4706
+ 2814 1
+ 5 4905
= 4660 4906
all 4907
spec 34 1226 313
spec 4908 64 4909
spec 4904 4588 4910
refl 4899
law 4912
subst 4902 4898 4590 4911 4913
+ 2800 8
+ 5 4625
= 4915 4916
spec 4908 1 4909
spec 4917 4891 4918
subst 4897 4899 4591 4914 4919
+ 4588 4882
+ 1226 4921
+ 4886 4888
+ 2800 4923
= 4924 4625
= 4923 1
+ 64 4587
+ 1 4927
+ 226 4928
+ 230 4885
+ 5 4930
+ 245 4931
= 4932 1
+ 226 4927
+ 1 4934
+ 245 4930
+ 5 4936
= 4937 8
+ 245 4084
+ 230 507
= 4939 4940
spec 929 64 930
spec 4941 4587 4942
refl 4935
law 4944
subst 4938 4934 4891 4943 4945
spec 925 4927 931
subst 4933 4935 4892 4946 4947
+ 4587 4882
+ 226 4949
+ 4885 4888
+ 245 4951
= 4952 507
= 4951 1
+ 64 4586
+ 1 4955
+ 106 4956
+ 230 4884
+ 5 4958
+ 121 4959
= 4960 1
+ 106 4955
+ 1 4962
+ 121 4958
+ 5 4964
= 4965 8
+ 121 4084
+ 230 122
= 4967 4968
spec 4196 64 4197
spec 4969 4586 4970
refl 4963
law 4972
subst 4966 4962 4927 4971 4973
spec 4196 1 4197
spec 4322 4955 4975
subst 4961 4963 4928 4974 4976
+ 4586 4882
+ 106 4978
+ 4884 4888
+ 121 4980
= 4981 122
= 4980 1
+ 64 458
+ 1 4984
+ 458 4985
+ 230 1392
+ 5 4987
+ 1392 4988
= 4989 1
+ 458 4984
+ 1 4991
+ 1392 4987
+ 5 4993
= 4994 8
+ 1392 4084
+ 230 1505
= 4996 4997
* 290 297
+ 4999 8
+ 4999 1
+ 5 5001
= 5000 5002
all 5003
spec 34 458 313
spec 5004 64 5005
spec 4998 458 5006
refl 4992
law 5008
subst 4995 4991 4955 5007 5009
spec 5004 1 5005
spec 1507 4984 5011
subst 4990 4992 4956 5010 5012
+ 458 4882
+ 458 5014
+ 1392 4888
+ 1392 5016
= 5017 1505
= 5016 1
+ 458 64
+ 1 5020
+ 1392 230
+ 5 5022
= 5023 8
= 1505 4685
spec 15 458 313
spec 5025 64 5026
refl 5021
law 5028
subst 5024 5020 4984 5027 5029
spec 1507 64 5011
subst 5019 5021 4985 5030 5031
refl 5015
law 5033
subst 5018 5014 4985 5032 5034
+ 4884 1
+ 1392 1505
= 5036 5037
+ 4999 5
+ 5039 1
= 5040 5000
all 5041
spec 23 458 313
spec 5042 458 5043
spec 5038 4882 5044
subst 4983 5015 4986 5035 5045
subst 4983 4986 4956 5013 5046
refl 4979
law 5048
subst 4982 4978 4956 5047 5049
+ 4885 1
+ 121 5036
= 5051 5052
spec 4639 4586 4640
spec 5053 4882 5054
subst 4954 4979 4957 5050 5055
subst 4954 4957 4928 4977 5056
refl 4950
law 5058
subst 4953 4949 4928 5057 5059
+ 4886 1
+ 245 5051
= 5061 5062
spec 1123 4587 1124
spec 5063 4882 5064
subst 4926 4950 4929 5060 5065
subst 4926 4929 4892 4948 5066
refl 4922
law 5068
subst 4925 4921 4892 5067 5069
+ 4887 1
+ 2800 5061
= 5071 5072
spec 4662 4588 4663
spec 5073 4882 5074
subst 4890 4922 4893 5070 5075
subst 4890 4893 4591 4920 5076
+ 4589 4553
+ 4887 4558
= 5079 5071
= 4558 1
* 1 1458
* 5 4825
= 5083 1
+ 52 64
+ 1314 230
+ 1 230
= 5086 5087
refl 5085
law 5089
subst 5088 52 1 1433 5090
spec 4806 5 4807
subst 5084 5085 4882 5091 5092
= 4558 59
refl 4553
law 5095
subst 5094 6 1458 4865 5096
subst 5081 5082 4882 5093 5097
refl 5078
law 5099
subst 5080 4553 4882 5098 5100
+ 1 4558
= 4584 5102
* 107 121
+ 4299 5104
= 4583 1
+ 1226 458
+ 4306 5107
+ 2800 1392
+ 4603 5109
= 5110 1
+ 1226 4587
+ 226 5112
+ 245 4625
+ 2800 507
= 5114 5115
spec 929 1226 930
spec 5116 4587 5117
+ 4305 5107
+ 226 5119
+ 4602 5109
+ 245 5121
= 5122 507
= 5121 1
+ 1226 4586
+ 106 5125
+ 121 4625
+ 2800 122
= 5127 5128
spec 4196 1226 4197
spec 5129 4586 5130
+ 458 5107
+ 106 5132
+ 1392 5109
+ 121 5134
= 5135 122
+ 1392 4625
+ 2800 1505
= 5137 5138
spec 5004 1226 5005
spec 5139 458 5140
refl 5133
law 5142
subst 5136 5132 5125 5141 5143
spec 4635 5107 4641
subst 5124 5133 5126 5144 5145
subst 5124 5126 5112 5131 5146
refl 5120
law 5148
subst 5123 5119 5112 5147 5149
spec 4648 5107 4649
subst 5111 5120 5113 5150 5151
subst 5111 5113 4589 5118 5152
+ 4306 5104
+ 4603 4582
= 5155 4646
= 4582 1
* 4112 121
spec 4816 121 4817
= 4582 1274
refl 5104
law 5161
subst 5160 107 4112 4186 5162
subst 5157 5158 5107 5159 5163
refl 5154
law 5165
subst 5156 5104 5107 5164 5166
+ 1 4582
= 4583 5168
= 4571 1
= 4571 1266
refl 4299
law 5172
subst 5171 4055 4116 4867 5173
subst 5170 4361 4306 4776 5174
refl 5105
law 5176
subst 5169 4299 4306 5175 5177
subst 5106 5154 5108 5167 5178
subst 5106 5108 4589 5153 5179
+ 5105 4553
refl 5181
law 5182
subst 5103 5105 4589 5180 5183
subst 4585 5078 4883 5101 5184
subst 4585 4883 4591 5077 5185
subst 4585 4591 4593 4881 5186
subst 4576 107 17 4581 5187
subst 4561 4055 290 4570 5188
mp 4555 4556 5189
intro 5190
mp 4552 313 5191
intro 5192
gen 5193
mp 110 313 5194
intro 5195
dne 5196
intro 5197
mp 3961 5198 4528
mp 4547 313 5199
intro 5200
gen 5201
mp 243 313 5202
intro 5203
dne 5204
intro 5205
intro 5206
gen 5207
gen 5208
gen 5209
gen 5210
mp 260 4543 5211
intro 5212
imp 126 83
= 107 121
imp 5215 83
all 5216
imp 5217 83
imp 3937 83
+ 227 226
+ 230 229
= 5220 5221
spec 180 1 313
mp 174 5223 313
+ 121 175
= 5225 290
* 106 175
+ 5227 4427
+ 202 4427
= 5228 5229
= 5227 202
* 121 175
= 5232 5227
imp 5233 3858
* 290 175
= 5235 203
= 290 5
imp 5236 5237
all 5238
spec 211 106 313
spec 5239 17 5240
spec 5234 1 5241
= 3976 214
= 3975 213
imp 5243 5244
* 290 150
+ 5246 1
= 5247 8
= 5246 5
imp 5248 5249
all 5250
spec 40 5227 313
spec 5251 202 5252
spec 5245 4427 5253
mp 5230 5254 313
mp 5231 5242 5255
intro 5256
+ 459 1392
+ 3975 5258
= 5259 1
* 106 5225
+ 245 5261
+ 290 6
* 121 5263
+ 459 5264
= 5265 1
* 17 5225
+ 458 5267
* 106 5263
+ 1392 5269
= 5270 1
+ 17 4427
+ 227 5272
+ 213 5258
= 1 5274
= 5274 1
+ 4424 4427
spec 4438 4427 4439
+ 1 5258
= 5274 5279
refl 5229
law 5281
subst 5280 202 4424 4477 5282
subst 5276 5277 5273 5278 5283
subst 5275 5229 5273 5284 5282
+ 227 4076
+ 458 5286
+ 106 459
+ 226 5288
+ 1392 5289
= 5290 1
+ 458 4076
+ 227 5292
+ 1392 5288
+ 226 5294
= 5295 4313
= 5294 1
+ 17 3967
+ 106 4034
= 5299 107
spec 5025 245 5026
refl 5298
law 5302
subst 5300 3967 4427 5301 5303
+ 1392 107
+ 106 1505
= 5305 5306
spec 5004 17 5005
spec 5307 245 5308
subst 5297 5298 5272 5304 5309
refl 5293
law 5311
subst 5296 5292 5272 5310 5312
+ 1392 4313
+ 226 1505
= 5314 5315
spec 5004 227 5005
spec 5316 4076 5317
subst 5291 5293 5273 5313 5318
= 5270 1505
= 5269 1
+ 51 4183
* 17 5322
+ 5 290
+ 51 5324
* 106 5325
= 5326 1
+ 227 245
+ 17 5328
spec 4367 245 4368
* 17 4183
+ 4132 5331
* 106 5324
+ 4372 5333
= 5334 1
+ 17 5331
+ 106 5333
= 5337 107
= 5333 1
+ 70 245
+ 129 459
= 5341 1892
refl 5340
law 5343
subst 5342 70 227 4385 5344
spec 4152 121 4394
subst 5339 5340 5328 5345 5346
refl 5336
law 5348
subst 5338 5331 5328 5347 5349
+ 1 5333
= 5334 5351
refl 5332
law 5353
subst 5352 4132 17 4402 5354
subst 5335 5336 5329 5350 5355
spec 4409 4183 4410
subst 5327 5332 5329 5356 5357
subst 5327 5329 5286 5330 5358
= 5269 1218
= 5263 1
+ 290 1458
= 5362 1
+ 51 4636
= 5364 494
spec 4831 1 4832
refl 4191
law 5367
subst 5365 122 4183 5366 5368
spec 4839 1 4842
subst 5363 4191 5322 5369 5370
= 5263 2642
refl 5225
law 5373
subst 5372 175 494 4225 5374
subst 5361 4190 5322 5371 5375
refl 5267
law 5377
subst 5360 5225 5322 5376 5378
subst 5321 5323 5286 5359 5379
refl 5268
law 5381
subst 5320 5267 5286 5380 5382
subst 5271 5287 5273 5319 5383
subst 5271 5273 5229 5285 5384
+ 459 1266
+ 1392 1218
= 5386 5387
= 1 5263
subst 5389 5225 290 313 5374
subst 5388 290 5225 5390 313
subst 5266 5268 5229 5385 5391
+ 245 4305
+ 229 5393
= 1 5265
+ 229 4305
+ 245 5396
+ 248 1
+ 459 5398
+ 248 528
= 5399 5400
spec 984 229 985
spec 5401 4305 5402
= 5265 528
= 5264 1
* 106 5322
* 121 5325
= 5407 1
+ 229 458
+ 106 5409
+ 121 5398
+ 248 122
= 5411 5412
spec 4196 229 4197
spec 5413 458 5414
* 106 4183
+ 4372 5416
* 121 5324
+ 4736 5418
= 5419 1
+ 106 5416
+ 121 5418
= 5422 122
= 5418 1
+ 1218 458
+ 342 1392
= 5426 4685
spec 1899 1 1900
refl 5425
law 5429
subst 5427 1218 229 5428 5430
spec 4755 1 4756
spec 4391 121 5432
subst 5424 5425 5409 5431 5433
refl 5421
law 5435
subst 5423 5416 5409 5434 5436
+ 1 5418
= 5419 5438
refl 5417
law 5440
subst 5439 4372 106 4765 5441
subst 5420 5421 5410 5437 5442
spec 4772 4183 4773
subst 5408 5417 5410 5443 5444
subst 5408 5410 5396 5415 5445
= 5264 1266
refl 5261
law 5448
subst 5447 5225 5322 5376 5449
subst 5405 5406 5396 5446 5450
refl 5262
law 5452
subst 5404 5261 5396 5451 5453
subst 5266 5397 5394 5403 5454
subst 5395 5262 5394 5455 5453
+ 229 106
+ 5457 4427
+ 248 121
+ 5459 5258
= 5460 1
+ 229 4431
+ 121 5258
+ 248 5463
= 5464 5398
+ 121 528
+ 459 122
= 5466 5467
spec 4196 245 4197
spec 5468 458 5469
refl 5462
law 5471
subst 5465 4431 5393 5470 5472
+ 5459 1
= 5474 5412
+ 457 5
+ 5476 1
= 5477 1482
all 5478
spec 23 229 313
spec 5479 106 5480
spec 5475 4427 5481
subst 5461 5462 5394 5473 5482
= 5259 5279
= 3975 1
* 121 1458
= 5486 1
+ 106 229
spec 4184 229 4185
+ 4736 342
= 5490 1
+ 106 1218
+ 121 342
= 5493 122
refl 5492
law 5495
subst 5494 1218 229 5428 5496
+ 1 342
= 5490 5498
refl 4408
law 5500
subst 5499 4372 106 4765 5501
subst 5491 5492 5488 5497 5502
spec 4772 1 4773
subst 5487 4408 5488 5503 5504
subst 5487 5488 5457 5489 5505
= 3975 1266
refl 5227
law 5508
subst 5507 175 494 4225 5509
subst 5485 4407 5457 5506 5510
refl 5228
law 5512
subst 5484 5227 5457 5511 5513
subst 5260 5458 5394 5483 5514
subst 5260 5394 5262 5456 5515
subst 5260 5262 5229 5392 5516
mp 5230 5257 5517
intro 5518
= 2642 297
= 1 6
subst 3760 5 175 313 3762
refl 175
law 5523
subst 5521 175 5 5522 5524
subst 5520 5 175 5525 313
mp 5226 5519 5526
mp 224 313 5527
intro 5528
gen 5529
mp 178 5224 5530
intro 5531
dne 5532
intro 5533
= 106 121
= 121 1
= 121 122
= 1 5
refl 1
law 5539
subst 5538 1 0 313 5540
= 1 4507
refl 4505
law 5543
subst 5542 4505 106 4511 5544
subst 5537 0 1 5541 5545
subst 5536 107 121 313 5546
mp 5535 313 5547
intro 5548
mp 174 5534 5549
mp 37 313 5550
intro 5551
gen 5552
mp 5217 313 5553
intro 5554
dne 5555
intro 5556
= 1870 1
= 1 1954
+ 249 1
+ 1 249
= 5560 5561
spec 15 230 313
spec 5562 229 5563
refl 5221
law 5565
subst 5559 5221 231 5564 5566
subst 3751 231 5221 5567 313
= 1 246
= 507 4142
spec 15 226 313
spec 5570 227 5571
refl 228
law 5573
subst 5569 228 5220 5572 5574
subst 5558 228 5221 5568 5575
mp 5222 5557 5576
intro 5577
subst 2854 17 106 313 2862
mp 224 313 5579
intro 5580
mp 5219 5578 5581
intro 5582
= 2642 5
imp 5584 83
all 5585
imp 5586 83
imp 5587 83
= 8 290
imp 5589 83
all 5590
imp 5591 83
imp 5588 5592
spec 188 106 313
spec 5593 17 5594
mp 5214 5595 313
mp 5218 5583 5596
mp 98 313 5597
intro 5598
+ 290 175
= 5600 121
+ 459 457
+ 202 5602
+ 5227 5602
= 5603 5604
= 202 5227
= 5227 5232
imp 5607 5535
= 5232 203
= 121 5
imp 5609 5610
all 5611
spec 211 17 313
spec 5612 106 5613
spec 5608 1 5614
= 214 3976
= 213 3975
imp 5616 5617
= 4008 8
= 3999 5
imp 5619 5620
all 5621
spec 40 202 313
spec 5622 5227 5623
spec 5618 5602 5624
mp 5605 5625 313
mp 5606 5615 5626
subst 2854 17 106 5627 2862
intro 5628
+ 979 1417
+ 213 5630
= 5631 1
* 17 5600
+ 459 5633
+ 297 6
* 106 5635
+ 979 5636
= 5637 1
* 106 5600
+ 457 5639
* 121 5635
+ 1417 5641
= 5642 1
+ 457 5288
+ 229 5644
+ 3975 5630
= 1 5646
= 5646 1
+ 457 459
+ 5457 5649
+ 1417 979
+ 5459 5651
= 5652 1
+ 106 5649
+ 229 5654
+ 121 5651
+ 248 5656
= 5657 5398
+ 121 1486
+ 1417 122
= 5659 5660
spec 4196 457 4197
spec 5661 459 5662
refl 5655
law 5664
subst 5658 5654 5644 5663 5665
spec 5475 5649 5481
subst 5653 5655 5645 5666 5667
+ 5457 5602
+ 5459 5630
= 5670 5474
+ 1 979
= 981 5672
spec 15 459 313
spec 5673 457 5674
refl 5669
law 5676
subst 5671 5602 5649 5675 5677
+ 1 5630
= 5646 5679
refl 5604
law 5681
subst 5680 5227 5457 5511 5682
subst 5648 5669 5650 5678 5683
subst 5648 5650 5645 5668 5684
subst 5647 5604 5645 5685 5682
+ 229 5288
+ 457 5687
+ 1417 5398
+ 248 1486
= 5689 5690
+ 295 8
+ 295 1
+ 5 5693
= 5692 5694
all 5695
spec 34 457 313
spec 5696 229 5697
spec 5691 5288 5698
= 5642 1486
= 5641 1
+ 51 2638
* 106 5702
+ 5 297
+ 51 5704
* 121 5705
= 5706 1
+ 229 459
+ 106 5708
spec 5413 459 5414
* 106 2638
+ 4372 5711
* 121 5704
+ 4736 5713
= 5714 1
+ 106 5711
+ 121 5713
= 5717 122
= 5713 1
+ 1218 459
+ 342 979
= 5721 5672
refl 5720
law 5723
subst 5722 1218 229 5428 5724
spec 4391 290 5432
subst 5719 5720 5708 5725 5726
refl 5716
law 5728
subst 5718 5711 5708 5727 5729
+ 1 5713
= 5714 5731
refl 5712
law 5733
subst 5732 4372 106 4765 5734
subst 5715 5716 5709 5730 5735
spec 4772 2638 4773
subst 5707 5712 5709 5736 5737
subst 5707 5709 5687 5710 5738
= 5641 1266
= 5635 1
+ 297 1458
= 5742 1
+ 51 2644
= 5744 494
refl 4838
law 5746
subst 5745 2642 2638 2647 5747
spec 1095 1 1096
subst 5743 4838 5702 5748 5749
= 5635 1047
refl 5600
law 5752
subst 5751 175 494 4225 5753
subst 5741 4837 5702 5750 5754
refl 5639
law 5756
subst 5740 5600 5702 5755 5757
subst 5701 5703 5687 5739 5758
refl 5640
law 5760
subst 5700 5639 5687 5759 5761
subst 5643 5688 5645 5699 5762
subst 5643 5645 5604 5686 5763
+ 979 1218
+ 1417 1266
= 5765 5766
= 1 5635
subst 5768 5600 121 313 5753
subst 5767 121 5600 5769 313
subst 5638 5640 5604 5764 5770
+ 17 5649
+ 227 5772
= 1 5637
+ 17 457
+ 227 5775
+ 459 5776
+ 106 1417
+ 226 5778
+ 979 5779
= 5780 1
+ 459 5775
+ 227 5782
+ 979 5778
+ 226 5784
= 5785 4313
= 5784 1
+ 17 5602
+ 106 5630
= 5789 107
refl 5788
law 5791
subst 5790 5602 5649 5675 5792
+ 979 107
+ 106 981
= 5794 5795
* 290 287
+ 5797 8
+ 5797 1
+ 5 5799
= 5798 5800
all 5801
spec 34 459 313
spec 5802 17 5803
spec 5796 457 5804
subst 5787 5788 5772 5793 5805
refl 5783
law 5807
subst 5786 5782 5772 5806 5808
+ 979 4313
+ 226 981
= 5810 5811
spec 5802 227 5803
spec 5812 5775 5813
subst 5781 5783 5773 5809 5814
= 5637 981
= 5636 1
* 17 5702
* 106 5705
= 5819 1
+ 227 457
+ 17 5821
spec 4367 457 4368
* 17 2638
+ 4132 5824
* 106 5704
+ 4372 5826
= 5827 1
+ 17 5824
+ 106 5826
= 5830 107
= 5826 1
+ 70 457
+ 129 1417
+ 1 1417
= 5834 5835
refl 5833
law 5837
subst 5836 70 227 4385 5838
spec 4152 290 4394
subst 5832 5833 5821 5839 5840
refl 5829
law 5842
subst 5831 5824 5821 5841 5843
+ 1 5826
= 5827 5845
refl 5825
law 5847
subst 5846 4132 17 4402 5848
subst 5828 5829 5822 5844 5849
spec 4409 2638 4410
subst 5820 5825 5822 5850 5851
subst 5820 5822 5776 5823 5852
= 5636 1218
refl 5633
law 5855
subst 5854 5600 5702 5755 5856
subst 5817 5818 5776 5853 5857
refl 5634
law 5859
subst 5816 5633 5776 5858 5860
subst 5638 5777 5773 5815 5861
subst 5774 5634 5773 5862 5860
+ 4424 5649
spec 4438 5649 4439
+ 4424 5602
+ 4426 5630
= 5867 4437
refl 5866
law 5869
subst 5868 5602 5649 5675 5870
= 5631 5679
refl 5603
law 5873
subst 5872 202 4424 4477 5874
subst 5632 5866 5864 5871 5875
subst 5632 5864 5773 5865 5876
subst 5632 5773 5634 5863 5877
subst 5632 5634 5604 5771 5878
mp 5605 5629 5879
intro 5880
= 1047 290
subst 5882 5 175 5525 313
mp 5601 5881 5883
mp 224 313 5884
intro 5885
gen 5886
mp 178 5224 5887
intro 5888
dne 5889
intro 5890
= 290 1
= 290 2642
+ 290 0
= 1 5894
add0 121
law 5896
refl 4507
law 5898
subst 5895 4507 121 5897 5899
subst 5893 0 1 5541 5900
subst 5892 122 106 313 5901
mp 3858 313 5902
intro 5903
mp 174 5891 5904
mp 37 313 5905
intro 5906
gen 5907
mp 125 313 5908
intro 5909
dne 5910
mp 98 313 5911
intro 5912
mp 5214 5599 5913
intro 5914
dne 5915
intro 5916
intro 5917
gen 5918
gen 5919
gen 5920
gen 5921
mp 238 5213 5922
intro 5923
imp 111 83
imp 3942 3924
spec 104 17 313
spec 5926 5 5927
imp 5231 224
spec 5612 5 5613
spec 5929 1 5930
+ 215 1
= 5932 213
imp 5933 83
all 5934
imp 5935 83
= 4008 5
imp 5937 83
all 5938
imp 5939 83
= 8 3999
imp 5941 83
all 5942
imp 5943 83
imp 5944 4449
imp 5940 5945
spec 196 202 313
spec 5946 203 5947
mp 219 5948 313
= 7 6
imp 5950 83
all 5951
imp 5952 83
= 25 106
imp 5954 83
all 5955
imp 5956 83
+ 4002 1
= 5958 342
imp 5959 83
all 5960
imp 5961 83
imp 168 5962
imp 5218 5963
= 122 290
imp 5965 83
all 5966
imp 5967 83
= 128 4752
imp 5969 83
all 5970
imp 5971 83
imp 102 5972
imp 5968 5973
all 5974
= 2642 106
imp 5976 83
all 5977
imp 5978 83
+ 392 1
= 5980 129
imp 5981 83
all 5982
imp 5983 83
imp 102 5984
imp 5979 5985
all 5986
all 5987
spec 138 5 313
spec 5988 17 5989
spec 5975 175 5990
spec 5964 175 5991
imp 3924 83
= 8 121
imp 5994 83
all 5995
imp 5996 83
imp 5993 5997
spec 188 17 313
spec 5998 5 5999
mp 5925 6000 313
mp 5957 5992 6001
spec 86 175 313
mp 5953 6002 6003
mp 5936 5949 6004
mp 204 5931 6005
mp 37 5928 6006
mp 111 313 6007
intro 6008
mp 111 313 313
intro 6010
mp 5925 6009 6011
intro 6012
dne 6013
intro 6014
gen 6015
gen 6016
gen 6017
mp 223 5924 6018
intro 6019
= 203 202
imp 5606 3937
imp 5218 6022
= 5227 203
= 106 5
imp 6024 6025
imp 3920 6026
all 6027
spec 208 5 313
spec 6028 17 6029
spec 6023 1 6030
mp 5957 6031 6001
= 1 213
subst 6033 202 203 313 4475
mp 6021 6032 6034
subst 3760 5 17 6035 3762
mp 37 313 6036
intro 6037
imp 126 5929
imp 3991 5611
all 6040
spec 208 17 313
spec 6041 5 6042
spec 6039 1 6043
mp 111 6044 313
mp 204 6045 313
mp 37 313 6046
intro 6047
mp 5925 6038 6048
intro 6049
dne 6050
intro 6051
gen 6052
gen 6053
gen 6054
mp 212 6020 6055
intro 6056
= 4553 0
subst 5536 107 17 313 5546
intro 6059
+ 64 1
= 6061 0
= 4084 0
imp 6063 173
spec 200 64 313
spec 6064 1 6065
+ 230 5
= 6067 1
= 1 4558
mulS 1 5
law 6070
subst 6069 4553 6061 6071 5096
subst 6068 4553 0 313 6072
mp 6062 6066 6073
mp 173 6060 6074
intro 6075
+ 213 4553
+ 213 0
= 6077 6078
= 5102 4209
= 4558 0
imp 6080 6081
* 17 239
+ 1 6083
= 6084 13
= 6083 5
imp 6085 6086
all 6087
spec 46 4553 313
spec 6088 0 6089
spec 6082 213 6090
+ 3999 4558
= 6092 1
* 107 6
* 1264 150
= 6095 1
= 4002 1
+ 3999 0
= 1 6098
add0 213
law 6100
refl 6078
law 6102
subst 6099 6078 213 6101 6103
= 1 3999
refl 213
law 6106
subst 6105 213 215 313 6107
subst 6097 213 6078 6104 6108
* 1 150
= 6095 6110
refl 6094
law 6112
subst 6111 107 17 313 6113
subst 6096 215 6078 6109 6114
+ 64 4426
+ 1 6116
= 1 6095
* 4112 1458
* 4115 4825
= 6120 1
+ 4882 4426
+ 4888 1
+ 5 4084
= 6123 6124
spec 22 64 2292
spec 6125 4426 6126
+ 5082 4450
* 121 4825
+ 5083 6129
= 6130 1
+ 4882 4450
+ 4888 6129
= 6133 6123
= 6129 1
+ 106 226
spec 4184 226 4185
+ 4736 127
= 6138 1
+ 121 127
= 6140 122
refl 4459
law 6142
subst 6141 129 226 1901 6143
= 6138 1905
refl 4456
law 6146
subst 6145 4372 106 4765 6147
subst 6139 4459 6136 6144 6148
spec 4772 5 4773
subst 6135 4456 6136 6149 6150
subst 6135 6136 4426 6137 6151
refl 6132
law 6153
subst 6134 4450 4426 6152 6154
+ 1 6129
= 6130 6156
refl 6128
law 6158
subst 6157 5082 4882 5093 6159
subst 6131 6132 6122 6155 6160
spec 4816 1458 4817
subst 6121 6128 6122 6161 6162
subst 6121 6122 6117 6127 6163
* 4112 6
* 4115 150
= 6166 4814
refl 6165
law 6168
subst 6167 6 1458 4865 6169
subst 6111 107 4112 4186 6113
subst 6096 6165 6119 6170 6171
subst 6096 6119 6117 6164 6172
subst 6118 6094 6117 6173 6113
+ 4426 4882
+ 245 121
+ 6176 4888
= 6177 1
+ 64 106
+ 1 6179
+ 226 6180
+ 230 121
+ 5 6182
+ 245 6183
= 6184 1
+ 226 6179
+ 1 6186
+ 245 6182
+ 5 6188
= 6189 8
spec 4941 106 4942
refl 6187
law 6192
subst 6190 6186 6116 6191 6193
spec 925 6179 931
subst 6185 6187 6117 6194 6195
+ 106 4882
+ 226 6197
+ 121 4888
+ 245 6199
= 6200 507
= 6199 1
+ 106 64
+ 1 6203
+ 121 230
+ 5 6205
= 6206 8
spec 4184 64 4185
refl 6204
law 6209
subst 6207 6203 6179 6208 6210
spec 4322 64 4975
subst 6202 6204 6180 6211 6212
refl 6198
law 6214
subst 6201 6197 6180 6213 6215
+ 6176 1
= 6217 4732
spec 1123 106 1124
spec 6218 4882 6219
subst 6178 6198 6181 6216 6220
subst 6178 6181 6117 6196 6221
+ 4426 4553
+ 6176 4558
= 6224 6217
refl 6223
law 6226
subst 6225 4553 4882 5098 6227
= 6092 5102
= 3999 1
= 3999 1266
subst 6231 6 1458 4865 6107
subst 6230 4450 4426 6152 6232
refl 6077
law 6234
subst 6229 213 4426 6233 6235
subst 6093 6223 6175 6228 6236
subst 6093 6175 6117 6222 6237
subst 6093 6117 6094 6174 6238
subst 6093 6094 6078 6115 6239
mp 6079 6091 6240
mp 6058 6076 6241
mp 224 313 6242
intro 6243
gen 6244
mp 110 313 6245
intro 6246
dne 6247
intro 6248
intro 6249
gen 6250
gen 6251
gen 6252
mp 209 6057 6253
intro 6254
+ 5 175
= 6256 0
= 175 0
imp 6257 6258
imp 199 6259
all 6260
= 4209 0
= 0 0
imp 6262 6263
ind 199
refl 0
law 6266
intro 6267
mp 6264 6265 6268
= 9 0
nz 8
law 6271
s 18
= 6273 1
+ 17 6
= 1 6275
addS 5 1
law 6277
refl 6256
law 6279
subst 6276 6256 9 6278 6280
subst 6274 6256 0 313 6281
mp 6270 6272 6282
intro 6283
dne 6284
intro 6285
intro 6286
gen 6287
mp 6261 6269 6288
gen 6289
mp 201 6255 6290
intro 6291
= 151 17
imp 6293 83
all 6294
imp 6295 83
spec 163 5 313
= 240 17
imp 6298 83
all 6299
imp 6300 83
imp 102 3738
imp 6301 6302
= 2786 17
imp 6304 83
all 6305
imp 6306 83
imp 102 3941
imp 6307 6308
all 6309
spec 119 6 313
spec 6310 1 6311
spec 6303 5 6312
mp 169 3743 313
mp 168 6313 6314
mp 186 6315 313
mp 6296 6297 6316
intro 6317
dne 6318
intro 6319
intro 6320
gen 6321
gen 6322
mp 197 6292 6323
intro 6324
= 2786 106
imp 6326 83
all 6327
imp 6328 83
spec 6327 1 313
+ 121 17
= 1 6331
refl 140
law 6333
subst 6332 140 17 313 6334
subst 2854 17 140 6335 2862
= 4485 122
subst 4056 3960 4113 4227 4058
subst 4487 4113 3960 6338 4525
subst 6337 175 5 5522 6339
subst 4487 140 17 6336 6340
mp 6298 6330 6341
intro 6342
mp 6329 313 6343
intro 6344
gen 6345
mp 178 5224 6346
intro 6347
dne 6348
mp 6301 313 6349
intro 6350
= 106 107
= 1 4505
add0 17
law 6354
refl 4851
law 6356
subst 6353 4851 17 6355 6357
subst 6352 0 1 5541 6358
subst 3942 25 5 313 6359
mp 37 313 6360
intro 6361
dne 6362
mp 6301 313 6363
intro 6364
mp 174 6351 6365
intro 6366
dne 6367
mp 6301 313 6368
intro 6369
gen 6370
mp 101 313 6371
intro 6372
dne 6373
intro 6374
intro 6375
gen 6376
gen 6377
mp 193 6325 6378
intro 6379
imp 168 83
= 8 150
imp 6382 83
all 6383
imp 6384 83
imp 6381 6385
all 6386
imp 188 6387
all 6388
imp 91 83
imp 198 83
all 6391
imp 6392 83
imp 6390 6393
all 6394
ind 188
spec 91 1 313
mp 91 313 6397
intro 6398
dne 6399
intro 6400
gen 6401
mp 6395 6396 6402
= 25 239
imp 6404 83
all 6405
imp 6406 83
= 8 2785
imp 6408 83
all 6409
imp 6410 83
= 8 106
imp 6412 83
all 6413
imp 6414 83
spec 157 1 313
spec 156 17 6416
imp 115 83
spec 5998 1 313
= 2786 6
imp 6420 83
all 6421
imp 6422 83
imp 3924 6423
spec 157 17 313
spec 6424 1 6425
mp 115 6426 313
subst 3941 175 5 5522 6427
mp 6301 313 6428
intro 6429
mp 6418 6419 6430
mp 6415 6417 6431
subst 6411 175 5 5522 6432
mp 6407 313 6433
intro 6434
gen 6435
mp 178 5224 6436
intro 6437
dne 6438
mp 6385 313 6439
intro 6440
= 8 239
imp 6442 83
all 6443
imp 6444 83
spec 91 6 313
subst 6445 0 1 5541 6446
mp 6385 313 6447
intro 6448
mp 174 6441 6449
intro 6450
dne 6451
intro 6452
gen 6453
intro 6454
gen 6455
mp 6389 6403 6456
mp 189 6380 6457
intro 6458
imp 6258 83
= 6 175
imp 6461 83
all 6462
imp 6463 83
imp 6460 6464
imp 180 6465
all 6466
imp 6263 83
= 0 175
imp 6469 83
all 6470
imp 6471 83
imp 6468 6472
ind 180
mp 6263 313 6267
intro 6475
dne 6476
intro 6477
mp 6473 6474 6478
= 175 175
spec 6462 1 313
mp 6480 6481 5524
intro 6482
intro 6483
intro 6484
gen 6485
mp 6467 6479 6486
mp 181 6459 6487
intro 6488
mp 168 6313 313
spec 104 1 313
spec 103 5 6491
mp 5538 6492 3763
mp 186 6490 6493
mp 6296 6297 6494
intro 6495
intro 6496
gen 6497
gen 6498
mp 172 6489 6499
intro 6500
nz 1
law 6502
= 6256 4211
+ 1 6
= 6505 4209
= 6 0
imp 6506 6507
+ 1 150
= 6509 13
= 150 5
imp 6510 6511
all 6512
spec 46 175 313
spec 6513 0 6514
spec 6508 5 6515
= 6275 1
+ 150 5
= 6518 1
= 1 4851
refl 4211
law 6521
subst 6520 4211 5 4855 6522
subst 6519 5 4211 6523 313
+ 51 13
= 1 6518
+ 4825 5
= 6527 1
+ 51 18
= 6529 494
spec 4258 1 4259
refl 1586
law 6532
subst 6530 8 13 6531 6533
+ 4825 1
+ 51 25
= 6535 6536
spec 1588 5 1589
spec 6537 1 6538
subst 6528 1586 6525 6534 6539
= 6518 13
refl 7
law 6542
subst 6541 6 1458 4865 6543
subst 6519 1585 6525 6540 6544
subst 6526 7 6525 6545 6543
+ 5 494
+ 17 1458
= 6548 1
+ 17 494
= 6550 6536
spec 4126 51 4127
spec 6551 1 6552
subst 6549 1586 6525 6534 6553
= 6275 25
subst 6555 175 494 4225 6280
subst 6517 6547 6525 6554 6556
subst 6517 6525 7 6546 6557
subst 6517 7 4211 6524 6558
mp 6504 6516 6559
mp 6258 6503 6560
mp 83 313 6561
intro 6562
gen 6563
mp 161 313 6564
intro 6565
dne 6566
intro 6567
gen 6568
mp 164 6501 6569
intro 6570
= 240 150
imp 6572 83
all 6573
imp 6574 83
spec 6573 1 313
+ 239 5
= 6577 175
= 1 140
refl 25
law 6580
subst 6579 25 5 313 6581
subst 3760 5 25 6582 3762
= 6577 1
+ 51 42
s 25
s 140
= 1 6587
= 6587 1
+ 42 51
+ 5 106
+ 6591 51
= 6592 1
+ 1 4825
= 6547 1586
spec 34 1 313
spec 33 51 6596
spec 6595 17 6597
+ 1 4848
+ 5 4500
= 6600 8
spec 4453 51 4454
refl 6599
law 6603
subst 6601 4848 4825 6602 6604
+ 6591 1
= 6606 4124
spec 22 17 2292
spec 6607 51 6608
subst 6593 6599 6594 6605 6609
subst 6593 6594 6585 6598 6610
s 42
= 1 6592
+ 42 0
s 6614
+ 6591 0
s 6616
= 6617 175
add0 42
law 6619
refl 6615
law 6621
subst 6618 6614 42 6620 6622
addS 42 0
law 6624
subst 6593 6615 6612 6623 6625
refl 6590
law 6627
subst 6613 6590 6612 6626 6628
= 6587 175
spec 4453 1 4454
refl 6586
law 6632
subst 6630 25 42 6631 6633
subst 6589 6612 6590 6629 6634
subst 6589 6590 6585 6611 6635
subst 6588 6586 6585 6636 6633
+ 4488 5
= 6638 1
+ 51 140
= 6640 494
refl 6536
law 6642
subst 6641 25 42 6631 6643
= 4489 4180
spec 1588 17 1589
spec 6645 1 6646
subst 6639 6536 6585 6644 6647
= 6577 13
= 239 1
= 1 4500
= 4500 1
= 4506 175
refl 4852
law 6654
subst 6653 4851 17 6355 6655
addS 17 0
law 6657
subst 6652 4852 150 6656 6658
refl 4848
law 6660
subst 6651 4848 150 6659 6661
subst 6650 4848 4825 6602 6662
refl 151
law 6664
subst 6649 150 4825 6663 6665
subst 6584 6535 6585 6648 6666
subst 6584 6585 6586 6637 6667
subst 6578 25 5 6583 6668
mp 152 6576 6669
intro 6670
mp 6575 313 6671
intro 6672
gen 6673
mp 101 313 6674
intro 6675
dne 6676
intro 6677
gen 6678
gen 6679
mp 158 6571 6680
intro 6681
spec 124 1 313
+ 107 5
= 6684 18
= 4336 107
= 1264 106
imp 6686 6687
+ 4828 1
= 6689 8
= 4828 5
imp 6690 6691
all 6692
spec 40 107 313
spec 6693 17 6694
spec 6688 5 6695
+ 1264 17
= 6697 1
+ 1 6591
+ 6331 5
= 1 6700
= 6700 1
+ 17 121
+ 6703 5
= 6704 1
+ 5 4112
spec 4126 1 4127
spec 32 106 6707
+ 17 1264
= 6709 25
refl 4124
law 6711
subst 6710 107 4112 4186 6712
+ 6703 1
+ 17 122
= 6714 6715
spec 4091 106 4092
spec 6716 1 6717
subst 6705 4124 6706 6713 6718
subst 6705 6706 6699 6708 6719
= 6700 13
spec 4184 5 4185
refl 141
law 6723
subst 6721 140 6591 6722 6724
subst 6702 6606 6699 6720 6725
subst 6701 141 6699 6726 6724
+ 4112 5
+ 4115 17
= 6729 1
+ 1 140
+ 5 6331
= 6732 8
refl 6731
law 6734
subst 6733 140 6591 6722 6735
+ 4115 1
= 6737 4321
spec 22 106 2292
spec 6738 5 6739
subst 6730 6731 6699 6736 6740
= 6697 42
refl 6684
law 6743
subst 6742 107 4112 4186 6744
subst 6698 6728 6699 6741 6745
subst 6698 6699 141 6727 6746
subst 6698 141 18 313 6747
mp 6685 6696 6748
mp 108 6683 6749
intro 6750
mp 126 313 6751
intro 6752
gen 6753
mp 144 313 6754
intro 6755
dne 6756
intro 6757
gen 6758
gen 6759
gen 6760
mp 149 6682 6761
intro 6762
+ 387 1
= 6764 127
imp 6765 83
all 6766
imp 6767 83
* 297 121
+ 6769 1
= 6770 387
imp 6771 83
all 6772
imp 6773 83
+ 226 1266
+ 387 6775
= 6776 127
spec 6772 6775 313
+ 245 64
+ 6769 6779
= 6780 229
+ 297 17
= 1 6782
refl 4636
law 6784
subst 6783 4636 121 313 6785
subst 4054 121 4636 6786 4061
* 6782 5
+ 245 6788
+ 6769 6789
* 6782 1
= 6790 6791
= 6790 1
+ 226 459
+ 1274 6794
+ 64 6795
* 4636 107
* 6782 1264
= 1 6798
= 6798 1
* 5324 4112
+ 17 297
* 6802 4115
= 6803 1
+ 1274 459
+ 4119 6805
+ 230 245
+ 2818 979
+ 6807 6808
= 6809 1
+ 226 6805
+ 64 6811
+ 245 6808
+ 230 6813
= 6814 4084
+ 2818 1
+ 245 6816
+ 2818 507
= 6817 6818
spec 929 1274 930
spec 6819 459 6820
refl 6812
law 6822
subst 6815 6811 6795 6821 6823
+ 6807 1
= 6825 4940
spec 4105 226 4106
spec 6826 6805 6827
subst 6810 6812 6796 6824 6828
* 290 4112
+ 4130 6830
* 297 4115
+ 4133 6832
= 6833 1
+ 4119 6830
+ 6807 6832
= 6836 6825
= 6832 1
+ 1907 387
* 297 5
+ 6840 6769
= 6841 1
+ 1274 387
+ 2818 6769
= 6844 6816
= 1834 3876
spec 66 290 313
spec 6846 106 6847
refl 6843
law 6849
subst 6845 387 459 6848 6850
+ 1 6769
= 6841 6852
spec 6846 1 6847
refl 6839
law 6855
subst 6853 1907 1274 6854 6856
subst 6842 6843 6805 6851 6857
* 297 8
+ 6840 1834
= 6859 6860
* 287 8
* 287 5
+ 6863 2562
= 6862 6864
all 6865
spec 74 290 313
spec 6866 1 6867
spec 6861 106 6868
subst 6838 6839 6805 6858 6869
refl 6835
law 6871
subst 6837 6830 6805 6870 6872
+ 1 6832
= 6833 6874
refl 6831
law 6876
subst 6875 4130 4119 4157 6877
subst 6834 6835 6806 6873 6878
* 6802 1
+ 70 1834
= 6880 6881
spec 1221 290 1222
spec 6882 4112 6883
subst 6804 6831 6806 6879 6884
subst 6804 6806 6796 6829 6885
* 5324 107
* 6802 1264
= 6888 6880
refl 6887
law 6890
subst 6889 107 4112 4186 6891
* 1 1264
= 6798 6893
spec 1049 5 1050
refl 6797
law 6896
subst 6894 4636 5324 6895 6897
subst 6800 6887 6801 6892 6898
subst 6800 6801 6796 6886 6899
subst 6799 6797 6796 6900 6897
+ 1274 226
+ 64 6902
+ 459 6903
+ 2818 245
+ 230 6905
+ 979 6906
= 6907 1
+ 459 6902
+ 64 6909
+ 979 6905
+ 230 6911
= 6912 4084
= 6911 1
+ 459 226
+ 1274 6915
+ 979 245
+ 2818 6917
= 6918 6816
spec 5673 226 5674
refl 6916
law 6921
subst 6919 6915 6794 6920 6922
+ 979 6816
+ 2818 981
= 6924 6925
spec 5802 1274 5803
spec 6926 226 6927
subst 6914 6916 6795 6923 6928
refl 6910
law 6930
subst 6913 6909 6795 6929 6931
+ 979 4084
+ 230 981
= 6933 6934
spec 5802 64 5803
spec 6935 6902 6936
subst 6908 6910 6796 6932 6937
* 4636 1
+ 226 6939
+ 459 6940
+ 979 6789
= 6942 981
= 6789 1
+ 64 1274
+ 226 6945
+ 230 2818
+ 245 6947
= 6948 1
+ 226 1274
+ 64 6950
+ 245 2818
+ 230 6952
= 6953 4084
spec 5570 1274 5571
refl 6951
law 6956
subst 6954 6950 6902 6955 6957
spec 4941 1274 4942
subst 6949 6951 6903 6958 6959
= 6789 507
= 6788 1
* 5324 1
* 6802 5
= 6964 1
+ 59 1907
+ 69 6840
= 6967 1
+ 64 1907
+ 230 6840
= 6970 4084
refl 6969
law 6972
subst 6971 1907 1274 6854 6973
+ 1 6840
= 6967 6975
refl 6966
law 6977
subst 6976 59 64 4146 6978
subst 6968 6969 6945 6974 6979
spec 6882 1 6883
subst 6965 6966 6945 6980 6981
= 6788 64
refl 6939
law 6984
subst 6983 4636 5324 6895 6985
subst 6962 6963 6945 6982 6986
refl 6940
law 6988
subst 6961 6939 6945 6987 6989
subst 6944 6946 6903 6960 6990
refl 6941
law 6992
subst 6943 6940 6903 6991 6993
+ 1 6789
= 6790 6995
+ 387 6940
refl 6997
law 6998
subst 6996 387 459 6848 6999
subst 6793 6941 6904 6994 7000
subst 6793 6904 6796 6938 7001
subst 6793 6796 6797 6901 7002
subst 6792 107 17 4581 7003
subst 6781 4636 121 6787 7004
mp 6777 6778 7005
intro 7006
mp 6774 313 7007
intro 7008
gen 7009
mp 110 313 7010
intro 7011
dne 7012
mp 6768 313 7013
intro 7014
gen 7015
mp 125 313 7016
intro 7017
dne 7018
intro 7019
intro 7020
gen 7021
gen 7022
gen 7023
gen 7024
mp 139 6763 7025
intro 7026
= 4320 17
spec 5977 8 313
+ 290 18
= 7030 1
= 7030 13
= 1 4828
refl 1264
law 7034
subst 7033 1264 106 313 7035
subst 2871 106 1264 7036 2878
+ 1 4115
+ 4828 5
= 1 7039
= 7039 1
+ 4689 5
= 7042 1
+ 5 4183
spec 32 121 6707
+ 17 4636
= 7046 25
refl 4321
law 7048
subst 7047 122 4183 5366 7049
+ 4689 1
+ 17 2642
= 7051 7052
spec 4091 121 4092
spec 7053 1 7054
subst 7043 4321 7044 7050 7055
subst 7043 7044 7038 7045 7056
= 7039 13
refl 4336
law 7059
subst 7058 1264 4115 4833 7060
subst 7041 6737 7038 7057 7061
subst 7040 4336 7038 7062 7060
+ 121 13
+ 5 17
+ 290 7065
= 7066 1
+ 1 1264
+ 5 4828
= 7069 8
refl 7068
law 7071
subst 7070 1264 4115 4833 7072
spec 4840 1 4841
spec 4195 5 7074
subst 7067 7068 7038 7073 7075
= 7030 2642
refl 4320
law 7078
subst 7077 8 13 6531 7079
subst 7031 7064 7038 7076 7080
subst 7031 7038 4336 7063 7081
subst 7032 1264 106 7037 7082
subst 7031 107 17 4581 7083
mp 7028 7029 7084
intro 7085
mp 5979 313 7086
intro 7087
gen 7088
mp 110 313 7089
intro 7090
dne 7091
mp 3920 313 7092
intro 7093
gen 7094
mp 110 313 7095
intro 7096
dne 7097
intro 7098
intro 7099
gen 7100
gen 7101
gen 7102
mp 120 7027 7103
intro 7104
= 4211 1
spec 100 0 313
= 4851 1
subst 7108 5 1 313 4855
mp 7106 7107 7109
intro 7110
intro 7111
gen 7112
gen 7113
mp 105 7105 7114
intro 7115
= 4203 175
spec 94 51 313
subst 5521 175 494 4225 5524
subst 4208 494 175 7119 4205
mp 7117 7118 7120
intro 7121
gen 7122
mp 97 7116 7123
intro 7124
spec 89 1 313
spec 3 1 313
mp 3 7126 7127
intro 7128
gen 7129
mp 92 7125 7130
intro 7131
= 4209 1
spec 84 0 313
mp 7133 7134 4215
intro 7135
gen 7136
mp 87 7132 7137
intro 7138
+ 106 17
* 7140 5
= 7141 1
* 1 18
* 5 7140
= 7144 1
+ 227 64
+ 226 230
= 7147 1
+ 70 64
+ 129 230
+ 129 1
= 7150 7151
spec 66 1 313
spec 65 5 7153
refl 7149
law 7155
subst 7152 64 59 7154 7156
= 7147 5087
spec 65 17 7153
refl 7146
law 7160
subst 7158 227 70 7159 7161
subst 7148 7149 77 7157 7162
* 5 107
+ 226 59
= 7164 7165
spec 73 17 4794
spec 7166 5 7167
subst 7145 7146 77 7163 7168
* 7140 1
* 1 7140
= 7170 7171
spec 66 18 313
spec 7172 1 7173
subst 7142 7143 77 7169 7174
gen 7175
gen 7176
gen 7177
mp 81 7139 7178
intro 7179
* 17 6256
+ 69 202
= 7181 7182
imp 72 7183
all 7184
* 5 4209
* 5 0
+ 59 7187
= 7186 7188
ind 72
* 17 4211
= 7191 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 7195 7196
* 17 0
= 1 7198
mul0 5
law 7200
refl 7187
law 7202
subst 7199 7187 0 7201 7203
refl 7194
law 7205
subst 7197 0 7187 7204 7206
= 1 7195
add0 59
law 7209
subst 7208 7194 59 7210 7206
subst 7193 7194 7188 7207 7211
= 7191 70
refl 7186
law 7214
subst 7213 4209 1 4215 7215
subst 7192 59 7188 7212 7216
mp 7189 7190 7217
* 106 6275
= 7219 1
* 17 9
* 106 6273
= 7222 1
+ 68 17
* 106 18
+ 7225 106
= 7226 1
+ 71 17
+ 341 129
+ 7229 106
= 7230 1
+ 70 17
+ 69 7232
+ 129 106
+ 341 7234
+ 341 1
= 7235 7236
mulS 17 1
law 7238
subst 6033 202 7232 7239 4475
refl 7233
law 7241
subst 7237 7232 202 7240 7242
+ 7229 1
+ 341 7151
= 7244 7245
+ 391 5
+ 7247 1
+ 391 8
= 7248 7249
all 7250
spec 23 69 313
spec 7251 70 7252
spec 7246 17 7253
subst 7231 7233 7182 7243 7254
= 7226 4112
refl 7224
law 7257
subst 7256 68 71 313 7258
subst 7227 7228 7182 7255 7259
mulS 17 8
law 7261
subst 7223 7224 7182 7260 7262
= 7219 1218
refl 7181
law 7265
subst 7264 6256 9 6278 7266
subst 7220 7221 7182 7263 7267
intro 7268
gen 7269
mp 7185 7218 7270
gen 7271
gen 7272
mp 75 7180 7273
intro 7274
* 175 5
= 203 7276
imp 65 7277
all 7278
= 1146 48
ind 65
= 7187 1
* 0 5
= 1 7283
spec 49 1 313
refl 48
law 7286
subst 7284 48 0 7285 7287
mul0 1
law 7289
subst 7282 0 48 7288 7290
mp 7280 7281 7291
+ 59 5
+ 69 17
= 7294 1
* 6 17
= 1 7296
spec 62 1 313
spec 61 5 7298
refl 7276
law 7300
subst 7297 7276 4237 7299 7301
= 7294 42
refl 7293
law 7304
subst 7303 59 64 313 7305
subst 7295 4237 7276 7302 7306
mulS 5 1
law 7308
subst 4253 7293 7276 7307 7309
intro 7310
gen 7311
mp 7279 7292 7312
gen 7313
mp 67 7275 7314
intro 7315
* 6 175
+ 203 175
= 7317 7318
imp 61 7319
all 7320
* 175 0
+ 1146 0
= 7322 7323
ind 61
* 6 0
= 7326 1
= 0 1
+ 7187 0
= 1 7329
add0 1146
law 7331
refl 7323
law 7333
subst 7330 7323 1146 7332 7334
= 1 7187
refl 1146
law 7337
subst 7336 1146 0 7290 7338
subst 7328 1146 7323 7335 7339
mul0 175
law 7341
subst 7327 0 7323 7340 7342
mp 7324 7325 7343
* 150 6
= 7345 1
+ 58 6
* 150 5
+ 7348 150
= 7349 1
+ 60 6
+ 69 5
+ 7352 150
= 7353 1
+ 60 5
s 7355
+ 7352 17
s 7357
= 7358 1
+ 7293 1
s 7360
+ 7294 5
s 7362
= 7363 1
+ 7293 175
+ 7294 6
= 7366 6505
= 1 215
subst 7368 203 7293 7309 4281
refl 7365
law 7370
subst 7367 7293 203 7369 7371
= 1 7366
addS 7293 1
law 7374
subst 7373 7365 7361 7375 7371
subst 7364 7365 7318 7372 7376
= 7358 175
+ 7352 1
+ 7196 5
= 7379 7380
+ 341 5
+ 7382 1
+ 7236 5
= 7383 7384
all 7385
spec 29 59 313
spec 7386 1 7387
spec 7381 5 7388
refl 7356
law 7390
subst 7378 7355 7360 7389 7391
subst 7359 7361 7318 7377 7392
addS 60 5
law 7394
subst 7354 7356 7318 7393 7395
= 7349 6509
refl 7347
law 7398
subst 7397 58 60 313 7399
subst 7350 7351 7318 7396 7400
mulS 6 1
law 7402
subst 7346 7347 7318 7401 7403
intro 7404
gen 7405
mp 7321 7344 7406
gen 7407
mp 63 7316 7408
intro 7409
* 51 175
= 7411 175
imp 56 7412
all 7413
* 51 0
= 7415 0
ind 56
mul0 51
law 7418
mp 7416 7417 7419
* 51 6
= 7421 1
+ 55 51
* 51 5
+ 7424 51
= 7425 1
+ 55 0
s 7427
+ 7424 0
s 7429
= 7430 1
s 55
s 7424
= 7433 175
refl 7432
law 7435
subst 7434 55 1 313 7436
= 7430 175
add0 55
law 7439
refl 7428
law 7441
subst 7438 7427 55 7440 7442
subst 7431 7432 175 7437 7443
addS 55 0
law 7445
subst 7426 7428 175 7444 7446
mulS 51 1
law 7448
subst 7422 7423 175 7447 7449
intro 7450
gen 7451
mp 7414 7420 7452
mp 57 7410 7453
intro 7454
= 1314 1
+ 1146 1
+ 7187 5
= 7458 1
= 7458 13
refl 7457
law 7461
subst 7460 1146 0 7290 7462
subst 7459 2 1 7127 7463
mulS 1 0
law 7465
subst 7456 7457 1 7464 7466
gen 7467
mp 54 7455 7468
intro 7469
* 0 175
= 7471 0
imp 49 7472
all 7473
* 0 0
= 7475 0
ind 49
mul0 0
law 7478
mp 7476 7477 7479
* 0 6
= 7481 1
+ 48 0
+ 7283 0
= 7484 1
add0 48
law 7486
subst 7485 48 0 313 7487
mulS 0 1
law 7489
subst 7482 7483 0 7488 7490
intro 7491
gen 7492
mp 7474 7480 7493
mp 50 7470 7494
intro 7495
= 107 25
imp 7497 224
= 122 8
imp 7499 5610
all 7500
spec 40 17 313
spec 7501 5 7502
spec 7498 1 7503
= 140 1
= 6591 1
spec 14 5 4204
subst 7506 13 8 7507 313
subst 7505 42 8 7508 6631
mp 36 7504 7509
intro 7510
gen 7511
gen 7512
gen 7513
mp 47 7496 7514
intro 7515
+ 17 175
= 7517 6256
imp 7518 37
imp 38 7519
all 7520
= 4211 4209
imp 7522 98
ind 38
subst 7108 4209 1 4215 313
subst 3733 4211 1 7525 6523
intro 7526
mp 7523 7524 7527
= 6586 9
inj 25 8
law 7530
+ 106 6
= 7532 1
subst 7533 6256 9 6278 313
= 1 7532
addS 17 1
law 7536
refl 7517
law 7538
subst 7535 7517 6586 7537 7539
subst 6589 7517 9 7534 7540
mp 7529 7531 7541
mp 36 313 7542
intro 7543
intro 7544
gen 7545
mp 7521 7528 7546
gen 7547
gen 7548
mp 41 7516 7549
intro 7550
+ 106 18
= 7552 1
+ 7140 5
= 7554 1
+ 7065 1
+ 17 106
+ 7557 1
+ 17 107
= 7558 7559
spec 4091 17 4092
spec 7560 1 7561
= 7554 13
spec 4453 5 4454
refl 19
law 7565
subst 7563 18 7065 7564 7566
subst 7555 7556 31 7562 7567
= 1 7554
+ 7140 1
+ 106 25
= 7570 7571
spec 4338 5 4339
spec 7572 1 7573
subst 7569 19 20 7574 7566
subst 7553 19 31 7568 7575
gen 7576
gen 7577
gen 7578
mp 35 7551 7579
intro 7580
+ 17 13
+ 140 17
= 1 7583
spec 4338 1 4339
spec 4090 5 7585
refl 26
law 7587
subst 7584 26 7582 7586 7588
= 7552 107
refl 20
law 7591
subst 7590 8 13 6531 7592
subst 7553 7582 26 7589 7593
subst 7555 20 26 7594 7574
gen 7595
gen 7596
gen 7597
mp 30 7581 7598
intro 7599
+ 18 175
+ 17 6256
= 7601 7602
imp 21 7603
all 7604
+ 8 0
+ 5 4209
= 7606 7607
ind 21
+ 18 0
= 7610 1
= 18 25
= 1 4211
refl 4209
law 7614
subst 7613 4209 1 4215 7615
refl 8
law 7617
subst 7612 1 4209 7616 7618
add0 8
law 7620
subst 7611 8 7607 7619 7621
mp 7608 7609 7622
+ 7140 6
= 7624 1
s 19
s 7554
= 7627 1
s 20
s 7552
= 7630 1
+ 17 9
+ 106 6273
= 7633 107
refl 7632
law 7635
subst 7634 9 6256 6281 7636
= 1 7633
addS 17 8
law 7639
subst 7638 7632 7629 7640 7636
subst 7631 7632 7602 7637 7641
= 7627 175
refl 7626
law 7644
subst 7643 19 20 313 7645
subst 7628 7629 7602 7642 7646
addS 18 1
law 7648
subst 7625 7626 7602 7647 7649
intro 7650
gen 7651
mp 7605 7623 7652
gen 7653
gen 7654
mp 24 7600 7655
intro 7656
+ 175 5
= 6256 7658
imp 14 7659
all 7660
= 4209 2
ind 14
+ 0 5
= 1 7664
refl 2
law 7666
subst 7665 2 1 7127 7667
subst 7106 1 2 7668 4215
mp 7662 7663 7669
s 13
+ 6 17
= 1 7672
spec 11 1 313
spec 10 5 7674
refl 7658
law 7676
subst 7673 7658 7671 7675 7677
= 6273 175
refl 9
law 7680
subst 7679 8 13 313 7681
subst 6274 7671 7658 7678 7682
subst 6517 9 7658 7683 6278
intro 7684
gen 7685
mp 7661 7670 7686
gen 7687
mp 16 7657 7688
intro 7689
+ 6 175
s 6256
= 7691 7692
imp 10 7693
all 7694
+ 175 0
= 7696 4210
ind 10
+ 6 0
= 7699 1
subst 6461 1 4209 7616 5524
add0 175
law 7702
subst 7700 175 4210 7701 7703
mp 7697 7698 7704
+ 150 6
= 7706 1
s 7
s 6518
= 7709 1
s 9
s 6273
= 7712 175
refl 7711
law 7714
subst 7713 9 6256 6281 7715
= 7709 175
refl 7708
law 7718
subst 7717 7 9 313 7719
subst 7710 7711 7692 7716 7720
addS 6 1
law 7722
subst 7707 7708 7692 7721 7723
intro 7724
gen 7725
mp 7695 7705 7726
gen 7727
mp 12 7690 7728
intro 7729
+ 0 175
= 7731 175
imp 3 7732
all 7733
+ 0 0
= 7735 0
ind 3
add0 0
law 7738
mp 7736 7737 7739
+ 0 6
= 7741 1
s 2
s 7664
= 7744 175
refl 7743
law 7746
subst 7745 2 1 313 7747
addS 0 1
law 7749
subst 7742 7743 175 7748 7750
intro 7751
gen 7752
mp 7734 7740 7753
mp 4 7730 7754"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (0 + n5)) + n8) = (0 + n4)) → False)) → False) → (((n2 + ((n5 * n6) + (n4 * n7))) = (n3 + ((n4 * n6) + (n5 * n7)))) → (((((∀ n8 : Nat, ((((Nat.succ (n0 + n7)) + n8) = (n1 + n6)) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ (((n4 * n0) + (n5 * n1)) + n3)) + n8) = (((n5 * n0) + (n4 * n1)) + n2)) → False)) → False)) → ((((∀ n8 : Nat, ((((Nat.succ (((n4 * n0) + (n5 * n1)) + n3)) + n8) = (((n5 * n0) + (n4 * n1)) + n2)) → False)) → False) → ((∀ n8 : Nat, ((((Nat.succ (n0 + n7)) + n8) = (n1 + n6)) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (0 + n5)) + n8) = (0 + n4))) → (((n2 + ((n5 * n6) + (n4 * n7))) = (n3 + ((n4 * n6) + (n5 * n7)))) → (((∃ n8 : Nat, (((Nat.succ (n0 + n7)) + n8) = (n1 + n6))) → (∃ n8 : Nat, (((Nat.succ (((n4 * n0) + (n5 * n1)) + n3)) + n8) = (((n5 * n0) + (n4 * n1)) + n2)))) ∧ ((∃ n8 : Nat, (((Nat.succ (((n4 * n0) + (n5 * n1)) + n3)) + n8) = (((n5 * n0) + (n4 * n1)) + n2))) → (∃ n8 : Nat, (((Nat.succ (n0 + n7)) + n8) = (n1 + n6))))))))))))))) :=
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
