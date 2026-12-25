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
  peanis_table% "v n7
v n4
v n1
* 1 2
v n5
v n0
* 4 5
+ 3 6
+ 0 7
v n6
* 4 2
* 1 5
+ 10 11
+ 9 12
= 8 13
z
+ 4 15
+ 1 15
= 16 17
bot
imp 18 19
v n2
* 21 2
v n3
* 23 5
+ 22 24
+ 15 25
+ 4 26
* 23 2
* 21 5
+ 28 29
+ 15 30
+ 1 31
= 27 32
imp 33 19
all 34
imp 35 19
imp 36 19
all 37
imp 38 19
* 0 4
* 9 1
+ 40 41
v n8
* 43 2
v n9
* 45 5
+ 44 46
+ 15 47
+ 42 48
* 9 4
* 0 1
+ 50 51
* 45 2
* 43 5
+ 53 54
+ 15 55
+ 52 56
= 49 57
imp 58 19
all 59
imp 60 19
imp 61 19
all 62
imp 63 19
imp 39 64
imp 64 39
imp 66 19
imp 65 67
imp 68 19
imp 20 69
imp 14 70
all 71
all 72
all 73
all 74
all 75
all 76
all 77
all 78"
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
= 2 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 25 5
imp 91 86
all 92
imp 93 86
s 17
+ 95 1
= 96 6
imp 97 86
all 98
imp 99 86
imp 94 100
all 101
all 102
= 1 0
imp 104 86
s 1
= 5 106
imp 107 86
all 108
imp 109 86
imp 105 110
all 111
imp 94 86
= 8 17
imp 114 86
all 115
imp 116 86
imp 113 117
all 118
all 119
= 8 0
imp 121 104
all 122
all 123
v n3
+ 125 1
= 126 17
imp 127 86
all 128
imp 129 86
* 17 106
* 5 106
= 131 132
imp 133 37
imp 130 134
all 135
all 136
all 137
all 134
all 139
all 140
= 125 17
imp 142 86
* 5 125
* 1 17
+ 144 145
* 1 125
* 5 17
+ 147 148
= 146 149
= 5 1
imp 150 151
imp 143 152
all 153
all 154
all 155
all 156
v n7
v n5
* 158 159
v n6
v n4
* 161 162
+ 160 163
v n8
* 165 5
v n9
* 167 1
+ 166 168
+ 0 169
+ 164 170
* 161 159
* 158 162
+ 172 173
* 167 5
* 165 1
+ 175 176
+ 0 177
+ 174 178
= 171 179
imp 180 86
all 181
imp 182 86
imp 183 86
all 184
imp 185 86
* 125 1
+ 66 187
+ 0 188
+ 159 189
* 125 5
+ 191 67
+ 0 192
+ 162 193
= 190 194
imp 195 86
all 196
imp 197 86
imp 198 86
all 199
imp 200 86
imp 186 201
imp 201 186
hyp
* 165 161
+ 205 160
v n10
* 207 1
+ 175 208
+ 0 209
+ 206 210
* 158 161
* 165 159
+ 212 213
* 207 5
+ 215 168
+ 0 216
+ 214 217
= 211 218
imp 219 86
all 220
imp 221 86
imp 222 86
all 223
imp 224 86
* 167 158
+ 226 205
v n11
* 228 1
+ 215 229
+ 0 230
+ 227 231
* 165 158
* 167 161
+ 233 234
* 228 5
+ 236 208
+ 0 237
+ 235 238
= 232 239
imp 240 86
all 241
imp 242 86
imp 243 86
all 244
imp 245 86
* 167 17
+ 247 208
+ 0 248
+ 206 249
* 207 17
+ 251 168
+ 0 252
+ 214 253
= 250 254
imp 255 86
all 256
imp 257 86
spec 244 5 204
spec 256 1 204
* 161 125
* 158 17
+ 261 262
+ 167 263
* 264 1
* 158 125
* 161 17
+ 266 267
+ 165 268
* 269 5
+ 265 270
* 190 158
* 194 161
+ 272 273
+ 271 274
* 269 1
* 264 5
+ 276 277
* 194 158
* 190 161
+ 279 280
+ 278 281
= 275 282
+ 171 282
+ 179 282
= 284 285
+ 247 215
+ 0 287
+ 206 288
+ 289 1
+ 251 175
+ 0 291
+ 214 292
+ 293 1
= 290 294
= 289 293
imp 295 296
* 207 125
* 228 17
+ 298 299
+ 0 300
+ 227 301
+ 302 1
= 303 8
= 302 5
imp 304 305
all 306
spec 40 171 204
spec 307 179 308
spec 297 282 309
mp 286 310 204
intro 311
* 165 162
+ 313 266
+ 167 314
* 315 5
* 165 125
+ 173 317
+ 207 318
* 319 17
+ 316 320
* 162 17
+ 322 191
+ 0 323
+ 159 324
* 325 165
* 125 17
* 162 5
+ 327 328
+ 0 329
+ 161 330
* 331 158
+ 326 332
+ 321 333
+ 289 334
= 335 1
+ 179 275
+ 293 334
= 294 338
* 319 5
* 315 17
+ 340 341
* 331 165
* 325 158
+ 343 344
+ 342 345
= 1 346
refl 275
law 348
subst 347 275 282 204 349
refl 285
law 351
subst 339 282 275 350 352
* 17 161
* 1 354
* 17 158
* 1 356
* 125 161
* 1 358
* 125 158
* 1 360
* 1 165
* 1 167
* 5 354
* 5 356
* 5 358
* 5 360
* 5 165
* 5 167
* 162 161
* 162 158
* 159 161
* 159 158
+ 372 373
+ 371 374
+ 370 375
+ 369 376
+ 368 377
+ 367 378
+ 366 379
+ 365 380
+ 364 381
+ 363 382
+ 362 383
+ 361 384
+ 359 385
+ 357 386
+ 355 387
+ 293 346
= 1 389
= 389 1
+ 371 372
+ 369 392
+ 362 393
+ 370 373
+ 368 395
+ 367 396
+ 366 397
+ 365 398
+ 364 399
+ 363 400
+ 361 401
+ 359 402
+ 357 403
+ 355 404
+ 394 405
* 17 207
* 159 165
* 161 158
+ 408 409
+ 407 410
+ 369 411
* 125 165
* 5 413
* 5 371
* 162 165
* 5 416
* 5 207
* 17 360
* 17 413
* 17 371
* 17 416
* 17 167
* 161 165
+ 373 424
+ 423 425
+ 422 426
+ 421 427
+ 420 428
+ 419 429
+ 418 430
+ 417 431
+ 415 432
+ 414 433
+ 367 434
+ 412 435
= 436 1
+ 361 383
+ 359 438
+ 357 439
+ 355 440
+ 362 441
+ 409 424
+ 408 443
+ 373 444
+ 407 445
+ 423 446
+ 422 447
+ 421 448
+ 420 449
+ 419 450
+ 418 451
+ 417 452
+ 415 453
+ 414 454
+ 367 455
+ 369 456
= 457 1
+ 362 440
+ 355 459
+ 369 455
+ 367 461
+ 367 1
= 462 463
= 461 1
+ 362 439
+ 357 466
+ 369 454
+ 414 468
+ 414 1
= 469 470
= 468 1
+ 362 438
+ 359 473
+ 369 453
+ 415 475
+ 415 1
= 476 477
+ 417 1
+ 369 479
+ 369 1
+ 417 481
= 480 482
+ 407 8
+ 407 1
+ 5 485
= 484 486
all 487
spec 34 362 204
spec 488 361 489
spec 483 383 490
refl 474
law 492
subst 478 473 385 491 493
+ 369 477
+ 415 481
= 495 496
spec 488 359 489
spec 497 438 498
subst 472 474 386 494 499
refl 467
law 501
subst 471 466 386 500 502
+ 369 470
+ 414 481
= 504 505
spec 488 357 489
spec 506 439 507
subst 465 467 387 503 508
refl 460
law 510
subst 464 459 387 509 511
+ 369 463
+ 367 481
= 513 514
spec 488 355 489
spec 515 440 516
subst 458 460 388 512 517
+ 393 405
+ 362 519
+ 411 435
+ 369 521
= 522 481
= 521 1
+ 368 376
+ 367 525
+ 366 526
+ 365 527
+ 364 528
+ 363 529
+ 361 530
+ 359 531
+ 357 532
+ 355 533
+ 369 534
+ 423 445
+ 422 536
+ 421 537
+ 420 538
+ 419 539
+ 418 540
+ 417 541
+ 415 542
+ 414 543
+ 367 544
+ 407 545
= 546 1
+ 369 533
+ 355 548
+ 407 544
+ 367 550
= 551 463
= 550 1
+ 369 532
+ 357 554
+ 407 543
+ 414 556
= 557 470
= 556 1
+ 369 531
+ 359 560
+ 407 542
+ 415 562
= 563 477
= 562 1
+ 369 530
+ 361 566
+ 407 541
+ 417 568
= 569 479
= 568 1
+ 369 529
+ 363 572
+ 407 540
+ 418 574
+ 418 1
= 575 576
= 574 1
+ 369 528
+ 364 579
+ 407 539
+ 419 581
+ 419 1
= 582 583
= 581 1
+ 369 527
+ 365 586
+ 407 538
+ 420 588
+ 420 1
= 589 590
= 588 1
+ 369 526
+ 366 593
+ 407 537
+ 421 595
+ 421 1
= 596 597
= 595 1
+ 369 525
+ 367 600
+ 407 536
+ 422 602
+ 422 1
= 603 604
+ 423 1
+ 407 606
+ 423 485
= 607 608
* 125 228
+ 610 8
+ 610 1
+ 5 612
= 611 613
all 614
spec 34 369 204
spec 615 368 616
spec 609 376 617
refl 601
law 619
subst 605 600 378 618 620
+ 407 604
+ 422 485
= 622 623
spec 615 367 616
spec 624 525 625
subst 599 601 379 621 626
refl 594
law 628
subst 598 593 379 627 629
+ 407 597
+ 421 485
= 631 632
spec 615 366 616
spec 633 526 634
subst 592 594 380 630 635
refl 587
law 637
subst 591 586 380 636 638
+ 407 590
+ 420 485
= 640 641
spec 615 365 616
spec 642 527 643
subst 585 587 381 639 644
refl 580
law 646
subst 584 579 381 645 647
+ 407 583
+ 419 485
= 649 650
spec 615 364 616
spec 651 528 652
subst 578 580 382 648 653
refl 573
law 655
subst 577 572 382 654 656
+ 407 576
+ 418 485
= 658 659
spec 615 363 616
spec 660 529 661
subst 571 573 383 657 662
refl 567
law 664
subst 570 566 383 663 665
+ 407 479
+ 417 485
= 667 668
spec 615 361 616
spec 669 530 670
subst 565 567 438 666 671
refl 561
law 673
subst 564 560 438 672 674
+ 407 477
+ 415 485
= 676 677
spec 615 359 616
spec 678 531 679
subst 559 561 439 675 680
refl 555
law 682
subst 558 554 439 681 683
+ 407 470
+ 414 485
= 685 686
spec 615 357 616
spec 687 532 688
subst 553 555 440 684 689
refl 549
law 691
subst 552 548 440 690 692
+ 407 463
+ 367 485
= 694 695
spec 615 355 616
spec 696 533 697
subst 547 549 441 693 698
+ 392 405
+ 369 700
+ 410 435
+ 407 702
= 703 485
= 702 1
+ 370 374
+ 368 706
+ 367 707
+ 366 708
+ 365 709
+ 364 710
+ 363 711
+ 361 712
+ 359 713
+ 357 714
+ 355 715
+ 371 716
+ 373 443
+ 423 718
+ 422 719
+ 421 720
+ 420 721
+ 419 722
+ 418 723
+ 417 724
+ 415 725
+ 414 726
+ 367 727
+ 408 728
= 729 1
+ 371 715
+ 355 731
+ 408 727
+ 367 733
= 734 463
= 733 1
+ 371 714
+ 357 737
+ 408 726
+ 414 739
= 740 470
= 739 1
+ 371 713
+ 359 743
+ 408 725
+ 415 745
= 746 477
= 745 1
+ 371 712
+ 361 749
+ 408 724
+ 417 751
= 752 479
= 751 1
+ 371 711
+ 363 755
+ 408 723
+ 418 757
= 758 576
= 757 1
+ 371 710
+ 364 761
+ 408 722
+ 419 763
= 764 583
= 763 1
+ 371 709
+ 365 767
+ 408 721
+ 420 769
= 770 590
= 769 1
+ 371 708
+ 366 773
+ 408 720
+ 421 775
= 776 597
= 775 1
+ 371 707
+ 367 779
+ 408 719
+ 422 781
= 782 604
= 781 1
+ 371 706
+ 368 785
+ 408 718
+ 423 787
= 788 606
+ 373 1
+ 408 790
+ 408 1
+ 373 792
= 791 793
* 161 167
+ 795 8
+ 795 1
+ 5 797
= 796 798
all 799
spec 34 371 204
spec 800 370 801
spec 794 374 802
refl 786
law 804
subst 789 785 376 803 805
+ 408 606
+ 423 792
= 807 808
spec 800 368 801
spec 809 706 810
subst 784 786 525 806 811
refl 780
law 813
subst 783 779 525 812 814
+ 408 604
+ 422 792
= 816 817
spec 800 367 801
spec 818 707 819
subst 778 780 526 815 820
refl 774
law 822
subst 777 773 526 821 823
+ 408 597
+ 421 792
= 825 826
spec 800 366 801
spec 827 708 828
subst 772 774 527 824 829
refl 768
law 831
subst 771 767 527 830 832
+ 408 590
+ 420 792
= 834 835
spec 800 365 801
spec 836 709 837
subst 766 768 528 833 838
refl 762
law 840
subst 765 761 528 839 841
+ 408 583
+ 419 792
= 843 844
spec 800 364 801
spec 845 710 846
subst 760 762 529 842 847
refl 756
law 849
subst 759 755 529 848 850
+ 408 576
+ 418 792
= 852 853
spec 800 363 801
spec 854 711 855
subst 754 756 530 851 856
refl 750
law 858
subst 753 749 530 857 859
+ 408 479
+ 417 792
= 861 862
spec 800 361 801
spec 863 712 864
subst 748 750 531 860 865
refl 744
law 867
subst 747 743 531 866 868
+ 408 477
+ 415 792
= 870 871
spec 800 359 801
spec 872 713 873
subst 742 744 532 869 874
refl 738
law 876
subst 741 737 532 875 877
+ 408 470
+ 414 792
= 879 880
spec 800 357 801
spec 881 714 882
subst 736 738 533 878 883
refl 732
law 885
subst 735 731 533 884 886
+ 408 463
+ 367 792
= 888 889
spec 800 355 801
spec 890 715 891
subst 730 732 534 887 892
+ 372 405
+ 371 894
+ 409 435
+ 408 896
= 897 792
= 896 1
+ 372 404
+ 355 900
+ 409 434
+ 367 902
= 903 463
= 902 1
+ 372 403
+ 357 906
+ 409 433
+ 414 908
= 909 470
= 908 1
+ 372 402
+ 359 912
+ 409 432
+ 415 914
= 915 477
= 914 1
+ 372 401
+ 361 918
+ 409 431
+ 417 920
= 921 479
= 920 1
+ 372 400
+ 363 924
+ 409 430
+ 418 926
= 927 576
= 926 1
+ 372 399
+ 364 930
+ 409 429
+ 419 932
= 933 583
= 932 1
+ 372 398
+ 365 936
+ 409 428
+ 420 938
= 939 590
= 938 1
+ 372 397
+ 366 942
+ 409 427
+ 421 944
= 945 597
= 944 1
+ 372 396
+ 367 948
+ 409 426
+ 422 950
= 951 604
= 950 1
+ 372 395
+ 368 954
+ 409 425
+ 423 956
= 957 606
+ 409 790
+ 409 1
+ 373 960
= 959 961
* 158 165
+ 963 8
+ 963 1
+ 5 965
= 964 966
all 967
spec 34 372 204
spec 968 370 969
spec 962 373 970
refl 955
law 972
subst 958 954 706 971 973
+ 409 606
+ 423 960
= 975 976
spec 968 368 969
spec 977 395 978
subst 953 955 707 974 979
refl 949
law 981
subst 952 948 707 980 982
+ 409 604
+ 422 960
= 984 985
spec 968 367 969
spec 986 396 987
subst 947 949 708 983 988
refl 943
law 990
subst 946 942 708 989 991
+ 409 597
+ 421 960
= 993 994
spec 968 366 969
spec 995 397 996
subst 941 943 709 992 997
refl 937
law 999
subst 940 936 709 998 1000
+ 409 590
+ 420 960
= 1002 1003
spec 968 365 969
spec 1004 398 1005
subst 935 937 710 1001 1006
refl 931
law 1008
subst 934 930 710 1007 1009
+ 409 583
+ 419 960
= 1011 1012
spec 968 364 969
spec 1013 399 1014
subst 929 931 711 1010 1015
refl 925
law 1017
subst 928 924 711 1016 1018
+ 409 576
+ 418 960
= 1020 1021
spec 968 363 969
spec 1022 400 1023
subst 923 925 712 1019 1024
refl 919
law 1026
subst 922 918 712 1025 1027
+ 409 479
+ 417 960
= 1029 1030
spec 968 361 969
spec 1031 401 1032
subst 917 919 713 1028 1033
refl 913
law 1035
subst 916 912 713 1034 1036
+ 409 477
+ 415 960
= 1038 1039
spec 968 359 969
spec 1040 402 1041
subst 911 913 714 1037 1042
refl 907
law 1044
subst 910 906 714 1043 1045
+ 409 470
+ 414 960
= 1047 1048
spec 968 357 969
spec 1049 403 1050
subst 905 907 715 1046 1051
refl 901
law 1053
subst 904 900 715 1052 1054
+ 409 463
+ 367 960
= 1056 1057
spec 968 355 969
spec 1058 404 1059
subst 899 901 716 1055 1060
refl 895
law 1062
subst 898 894 716 1061 1063
+ 410 1
+ 408 960
= 1065 1066
+ 795 5
+ 1068 1
= 1069 796
all 1070
spec 23 371 204
spec 1071 372 1072
spec 1067 405 1073
subst 705 895 717 1064 1074
subst 705 717 534 893 1075
refl 701
law 1077
subst 704 700 534 1076 1078
+ 411 1
+ 407 1065
= 1080 1081
+ 610 5
+ 1083 1
= 1084 611
all 1085
spec 23 369 204
spec 1086 392 1087
spec 1082 405 1088
subst 524 701 535 1079 1089
subst 524 535 441 699 1090
refl 520
law 1092
subst 523 519 441 1091 1093
+ 412 1
+ 369 1080
= 1095 1096
+ 407 5
+ 1098 1
= 1099 484
all 1100
spec 23 362 204
spec 1101 393 1102
spec 1097 405 1103
subst 437 520 442 1094 1104
subst 437 442 388 518 1105
+ 394 275
+ 412 346
= 1108 1095
= 346 1
+ 367 368
+ 364 1111
+ 363 1112
+ 359 1113
+ 357 1114
+ 366 395
+ 365 1116
+ 361 1117
+ 355 1118
+ 1115 1119
+ 422 423
+ 419 1121
+ 418 1122
+ 415 1123
+ 414 1124
+ 421 425
+ 420 1126
+ 417 1127
+ 367 1128
+ 1125 1129
= 1130 1
+ 355 403
+ 357 1132
+ 414 463
+ 367 470
= 1134 1135
* 162 167
* 17 1137
+ 1138 8
+ 1138 1
+ 5 1140
= 1139 1141
all 1142
spec 34 357 204
spec 1143 355 1144
spec 1136 403 1145
+ 1114 1119
+ 357 1147
+ 1124 1129
+ 414 1149
= 1150 470
= 1149 1
+ 355 402
+ 359 1153
+ 415 463
+ 367 477
= 1155 1156
* 17 408
+ 1158 8
+ 1158 1
+ 5 1160
= 1159 1161
all 1162
spec 34 359 204
spec 1163 355 1164
spec 1157 402 1165
+ 1113 1119
+ 359 1167
+ 1123 1129
+ 415 1169
= 1170 477
= 1169 1
+ 361 400
+ 355 1173
+ 363 1174
+ 417 430
+ 367 1176
+ 418 1177
= 1178 1
+ 363 1173
+ 355 1180
+ 418 1176
+ 367 1182
= 1183 463
+ 418 479
+ 417 576
= 1185 1186
* 17 228
+ 1188 8
+ 1188 1
+ 5 1190
= 1189 1191
all 1192
spec 34 363 204
spec 1193 361 1194
spec 1187 400 1195
refl 1181
law 1197
subst 1184 1180 402 1196 1198
+ 418 463
+ 367 576
= 1200 1201
spec 1193 355 1194
spec 1202 1173 1203
subst 1179 1181 1153 1199 1204
+ 1112 1119
+ 363 1206
+ 1122 1129
+ 418 1208
= 1209 576
= 1208 1
+ 361 399
+ 355 1212
+ 364 1213
+ 417 429
+ 367 1215
+ 419 1216
= 1217 1
+ 364 1212
+ 355 1219
+ 419 1215
+ 367 1221
= 1222 463
+ 419 479
+ 417 583
= 1224 1225
* 125 416
+ 1227 8
+ 1227 1
+ 5 1229
= 1228 1230
all 1231
spec 34 364 204
spec 1232 361 1233
spec 1226 399 1234
refl 1220
law 1236
subst 1223 1219 1173 1235 1237
+ 419 463
+ 367 583
= 1239 1240
spec 1232 355 1233
spec 1241 1212 1242
subst 1218 1220 1174 1238 1243
+ 1111 1119
+ 364 1245
+ 1121 1129
+ 419 1247
= 1248 583
= 1247 1
+ 366 396
+ 365 1251
+ 361 1252
+ 355 1253
+ 367 1254
+ 421 426
+ 420 1256
+ 417 1257
+ 367 1258
+ 422 1259
= 1260 1
+ 367 1253
+ 355 1262
+ 422 1258
+ 367 1264
= 1265 463
= 1264 1
+ 367 1252
+ 361 1268
+ 422 1257
+ 417 1270
= 1271 479
= 1270 1
+ 367 1251
+ 365 1274
+ 422 1256
+ 420 1276
= 1277 590
+ 422 597
+ 421 604
= 1279 1280
* 159 167
* 125 1282
+ 1283 8
+ 1283 1
+ 5 1285
= 1284 1286
all 1287
spec 34 367 204
spec 1288 366 1289
spec 1281 396 1290
refl 1275
law 1292
subst 1278 1274 398 1291 1293
+ 422 590
+ 420 604
= 1295 1296
spec 1288 365 1289
spec 1297 1251 1298
subst 1273 1275 399 1294 1299
refl 1269
law 1301
subst 1272 1268 399 1300 1302
+ 422 479
+ 417 604
= 1304 1305
spec 1288 361 1289
spec 1306 1252 1307
subst 1267 1269 1212 1303 1308
refl 1263
law 1310
subst 1266 1262 1212 1309 1311
+ 422 463
+ 367 604
= 1313 1314
spec 1288 355 1289
spec 1315 1253 1316
subst 1261 1263 1213 1312 1317
+ 368 1119
+ 367 1319
+ 423 1129
+ 422 1321
= 1322 604
= 1321 1
+ 368 1118
+ 355 1325
+ 423 1128
+ 367 1327
= 1328 463
= 1327 1
+ 368 1117
+ 361 1331
+ 423 1127
+ 417 1333
= 1334 479
= 1333 1
+ 368 1116
+ 365 1337
+ 423 1126
+ 420 1339
= 1340 590
+ 423 597
+ 421 606
= 1342 1343
* 125 207
+ 1345 8
+ 1345 1
+ 5 1347
= 1346 1348
all 1349
spec 34 368 204
spec 1350 366 1351
spec 1344 395 1352
refl 1338
law 1354
subst 1341 1337 1251 1353 1355
+ 423 590
+ 420 606
= 1357 1358
spec 1350 365 1351
spec 1359 1116 1360
subst 1336 1338 1252 1356 1361
refl 1332
law 1363
subst 1335 1331 1252 1362 1364
+ 423 479
+ 417 606
= 1366 1367
spec 1350 361 1351
spec 1368 1117 1369
subst 1330 1332 1253 1365 1370
refl 1326
law 1372
subst 1329 1325 1253 1371 1373
+ 423 463
+ 367 606
= 1375 1376
spec 1350 355 1351
spec 1377 1118 1378
subst 1324 1326 1254 1374 1379
refl 1320
law 1381
subst 1323 1319 1254 1380 1382
+ 1121 1
+ 422 606
= 1384 1385
+ 1283 5
+ 1387 1
= 1388 1284
all 1389
spec 23 367 204
spec 1390 368 1391
spec 1386 1119 1392
subst 1250 1320 1255 1383 1393
subst 1250 1255 1213 1318 1394
refl 1246
law 1396
subst 1249 1245 1213 1395 1397
+ 1122 1
+ 419 1384
= 1399 1400
+ 1227 5
+ 1402 1
= 1403 1228
all 1404
spec 23 364 204
spec 1405 1111 1406
spec 1401 1119 1407
subst 1211 1246 1214 1398 1408
subst 1211 1214 1174 1244 1409
refl 1207
law 1411
subst 1210 1206 1174 1410 1412
+ 1123 1
+ 418 1399
= 1414 1415
+ 1188 5
+ 1417 1
= 1418 1189
all 1419
spec 23 363 204
spec 1420 1112 1421
spec 1416 1119 1422
subst 1172 1207 1175 1413 1423
subst 1172 1175 1153 1205 1424
refl 1168
law 1426
subst 1171 1167 1153 1425 1427
+ 1124 1
+ 415 1414
= 1429 1430
+ 1158 5
+ 1432 1
= 1433 1159
all 1434
spec 23 359 204
spec 1435 1113 1436
spec 1431 1119 1437
subst 1152 1168 1154 1428 1438
subst 1152 1154 1132 1166 1439
refl 1148
law 1441
subst 1151 1147 1132 1440 1442
+ 1125 1
+ 414 1429
= 1444 1445
+ 1138 5
+ 1447 1
= 1448 1139
all 1449
spec 23 357 204
spec 1450 1114 1451
spec 1446 1119 1452
subst 1131 1148 1133 1443 1453
subst 1131 1133 405 1146 1454
+ 1115 274
+ 1125 345
= 1457 1444
= 345 1
+ 365 373
+ 361 1460
+ 366 370
+ 355 1462
+ 1461 1463
+ 420 424
+ 417 1465
+ 421 373
+ 367 1467
+ 1466 1468
= 1469 1
+ 355 1117
+ 361 1471
+ 417 463
+ 367 479
= 1473 1474
* 17 1282
+ 1476 8
+ 1476 1
+ 5 1478
= 1477 1479
all 1480
spec 34 361 204
spec 1481 355 1482
spec 1475 1117 1483
+ 1460 1463
+ 361 1485
+ 1465 1468
+ 417 1487
= 1488 479
= 1487 1
+ 355 1116
+ 365 1491
+ 420 463
+ 367 590
= 1493 1494
* 125 1137
+ 1496 8
+ 1496 1
+ 5 1498
= 1497 1499
all 1500
spec 34 365 204
spec 1501 355 1502
spec 1495 1116 1503
+ 373 1463
+ 365 1505
+ 424 1468
+ 420 1507
= 1508 590
= 1507 1
+ 373 1462
+ 355 1511
+ 424 1467
+ 367 1513
= 1514 463
= 1513 1
+ 373 370
+ 366 1517
+ 424 373
+ 421 1519
= 1520 597
+ 424 1
+ 1 424
= 1522 1523
spec 15 373 204
spec 1524 370 1525
refl 1518
law 1527
subst 1521 1517 395 1526 1528
+ 424 597
+ 421 1522
= 1530 1531
* 158 167
+ 1533 8
+ 1533 1
+ 5 1535
= 1534 1536
all 1537
spec 34 373 204
spec 1538 366 1539
spec 1532 370 1540
subst 1516 1518 1116 1529 1541
refl 1512
law 1543
subst 1515 1511 1116 1542 1544
+ 424 463
+ 367 1522
= 1546 1547
spec 1538 355 1539
spec 1548 1462 1549
subst 1510 1512 1491 1545 1550
refl 1506
law 1552
subst 1509 1505 1491 1551 1553
+ 1465 1
+ 420 1522
= 1555 1556
+ 1496 5
+ 1558 1
= 1559 1497
all 1560
spec 23 365 204
spec 1561 373 1562
spec 1557 1463 1563
subst 1490 1506 1492 1554 1564
subst 1490 1492 1471 1504 1565
refl 1486
law 1567
subst 1489 1485 1471 1566 1568
+ 1466 1
+ 417 1555
= 1570 1571
+ 1476 5
+ 1573 1
= 1574 1477
all 1575
spec 23 361 204
spec 1576 1460 1577
spec 1572 1463 1578
subst 1470 1486 1472 1569 1579
subst 1470 1472 1119 1484 1580
+ 1461 273
+ 1466 344
= 1583 1570
= 344 1
+ 144 162
+ 145 1586
* 1587 161
* 17 162
+ 1589 159
+ 144 1590
* 1591 158
= 1592 1
* 145 161
* 1586 161
+ 1594 1595
* 144 158
* 1590 158
+ 1597 1598
= 1599 1
+ 355 1595
+ 367 1598
= 1602 463
= 1598 1
* 144 161
+ 1605 370
* 1589 158
+ 1607 373
+ 1 373
= 1608 1609
* 1589 1
* 162 1
* 17 1612
= 1611 1613
* 191 1
* 125 56
= 1615 1616
all 1617
spec 83 5 204
spec 1618 125 1619
spec 1614 161 1620
refl 1606
law 1622
subst 1610 1605 366 1621 1623
* 1590 1
* 159 1
+ 1611 1626
= 1625 1627
* 125 159
+ 1629 5
* 1630 1
* 1629 1
+ 1632 56
= 1631 1633
all 1634
spec 77 144 204
spec 1635 162 1636
spec 1628 161 1637
subst 1604 1606 1462 1624 1638
refl 1601
law 1640
subst 1603 1595 1462 1639 1641
+ 1 1598
= 1599 1643
* 144 1
* 5 187
= 1645 1646
spec 83 1 204
spec 82 17 1648
spec 1647 161 1649
refl 1596
law 1651
subst 1644 1594 355 1650 1652
subst 1600 1601 1463 1642 1653
* 1591 1
+ 1645 1625
= 1655 1656
+ 1589 5
* 1658 1
+ 1611 56
= 1659 1660
all 1661
spec 77 145 204
spec 1662 1586 1663
spec 1657 161 1664
subst 1593 1596 1463 1654 1665
* 1 158
= 344 1667
= 325 1
+ 145 144
+ 162 1670
+ 144 1589
+ 159 1672
= 1673 1
+ 162 144
+ 145 1675
+ 159 1589
+ 144 1677
+ 144 1
= 1678 1679
+ 159 1
+ 1 159
= 1681 1682
spec 15 162 204
spec 1683 144 1684
refl 1676
law 1686
subst 1680 1675 1586 1685 1687
+ 159 1679
+ 144 1681
= 1689 1690
+ 161 8
+ 161 1
+ 5 1693
= 1692 1694
all 1695
spec 34 162 204
spec 1696 145 1697
spec 1691 144 1698
subst 1674 1676 1587 1688 1699
= 325 1681
= 324 1
+ 0 1670
spec 3 1670 204
= 324 2
= 323 1
+ 1589 1
+ 1 1589
= 1707 1708
spec 15 144 204
spec 1709 145 1710
+ 144 67
+ 1589 191
= 1713 1707
= 187 147
spec 63 17 204
spec 1715 1 1716
refl 1712
law 1718
subst 1714 67 145 1717 1719
+ 1 191
= 323 1721
* 1 162
= 1612 1723
spec 63 125 204
spec 1724 5 1725
refl 192
law 1727
subst 1722 191 144 1726 1728
subst 1706 1712 146 1720 1729
subst 1706 146 1670 1711 1730
refl 193
law 1732
subst 1705 192 1670 1731 1733
subst 1702 1703 1670 1704 1734
refl 194
law 1736
subst 1701 193 1670 1735 1737
subst 1669 1671 1587 1700 1738
refl 273
law 1740
subst 1668 194 1587 1739 1741
subst 1585 1588 1463 1666 1742
refl 1582
law 1744
subst 1584 273 1463 1743 1745
+ 1 344
= 345 1747
= 343 1
+ 148 159
+ 147 1750
* 1751 158
* 5 162
* 17 125
+ 1754 161
+ 1753 1755
* 1756 165
= 1757 1
* 147 158
* 1750 158
+ 1759 1760
* 1753 165
* 1755 165
+ 1762 1763
= 1764 1
+ 361 1760
+ 417 1763
= 1767 479
= 1763 1
* 148 158
+ 1770 373
* 1754 165
+ 1772 424
= 1773 1523
* 1754 1
* 17 187
= 1775 1776
spec 1618 17 1619
spec 1777 158 1778
refl 1771
law 1780
subst 1774 1770 365 1779 1781
* 1755 1
* 161 1
+ 1775 1784
= 1783 1785
* 125 162
+ 1787 5
* 1788 1
* 1787 1
+ 1790 56
= 1789 1791
all 1792
spec 77 148 204
spec 1793 159 1794
spec 1786 158 1795
subst 1769 1771 1460 1782 1796
refl 1766
law 1798
subst 1768 1760 1460 1797 1799
+ 1 1763
= 1764 1801
* 1753 1
* 5 1612
= 1803 1804
spec 82 125 1648
spec 1805 158 1806
refl 1761
law 1808
subst 1802 1759 361 1807 1809
subst 1765 1766 1461 1800 1810
* 1756 1
+ 1803 1783
= 1812 1813
* 17 159
+ 1815 5
* 1816 1
* 1815 1
+ 1818 56
= 1817 1819
all 1820
spec 77 147 204
spec 1821 1750 1822
spec 1814 158 1823
subst 1758 1761 1461 1811 1824
= 343 362
= 331 1
+ 159 149
+ 1753 1754
+ 161 1829
= 1830 1
+ 159 148
+ 147 1832
+ 161 1754
+ 1753 1834
+ 1753 1
= 1835 1836
+ 1 161
= 1693 1838
spec 15 159 204
spec 1839 148 1840
refl 1833
law 1842
subst 1837 1832 1750 1841 1843
+ 161 1836
+ 1753 1693
= 1845 1846
+ 158 8
+ 158 1
+ 5 1849
= 1848 1850
all 1851
spec 34 159 204
spec 1852 147 1853
spec 1847 148 1854
subst 1831 1833 1751 1844 1855
= 331 1693
= 330 1
+ 0 149
spec 3 149 204
= 330 2
= 329 1
+ 148 147
+ 1754 1
+ 1 1754
= 1864 1865
spec 15 148 204
spec 1866 147 1867
+ 148 187
+ 1754 328
= 1870 1864
spec 1724 1 1725
refl 1869
law 1873
subst 1871 187 147 1872 1874
+ 1 328
= 329 1876
spec 1715 5 1716
refl 188
law 1879
subst 1877 66 148 1878 1880
subst 1862 1869 1863 1875 1881
subst 1862 1863 149 1868 1882
refl 189
law 1884
subst 1861 188 149 1883 1885
subst 1858 1859 149 1860 1886
refl 190
law 1888
subst 1857 189 149 1887 1889
subst 1827 1828 1751 1856 1890
refl 272
law 1892
subst 1826 190 1751 1891 1893
subst 1749 1752 1461 1825 1894
refl 274
law 1896
subst 1748 272 1461 1895 1897
subst 1459 1582 1464 1746 1898
subst 1459 1464 1119 1581 1899
refl 1456
law 1901
subst 1458 274 1119 1900 1902
+ 1 345
= 346 1904
= 342 1
+ 359 363
+ 357 1907
+ 1908 1112
+ 415 418
+ 414 1910
+ 1911 1122
= 1912 1
+ 1907 1112
+ 357 1914
+ 1910 1122
+ 414 1916
= 1917 470
+ 1910 1
+ 415 576
= 1919 1920
spec 1435 363 1436
spec 1921 1112 1922
refl 1915
law 1924
subst 1918 1914 1114 1923 1925
+ 1911 1
+ 414 1919
= 1927 1928
spec 1450 1907 1451
spec 1929 1112 1930
subst 1913 1915 1115 1926 1931
+ 1908 270
+ 1911 341
= 1934 1927
= 341 1
+ 360 165
+ 354 1937
* 1938 5
+ 416 167
+ 360 1940
* 1941 17
= 1942 1
* 354 5
* 1937 5
+ 1944 1945
* 360 17
* 1940 17
+ 1947 1948
= 1949 1
+ 364 1945
+ 419 1948
= 1952 583
= 1948 1
* 360 5
+ 1955 166
* 416 17
+ 1957 247
= 1958 1
+ 367 166
+ 422 247
= 1961 604
= 168 363
spec 63 165 204
spec 1963 5 1964
refl 1960
law 1966
subst 1962 166 368 1965 1967
+ 1 247
= 1958 1969
= 1957 1
* 5 158
* 125 1972
* 17 165
* 162 1974
= 1975 1
spec 1614 158 1620
* 191 158
* 322 165
= 1979 362
refl 1978
law 1981
subst 1980 191 144 1726 1982
= 1 1979
* 322 1
* 162 67
= 1985 1986
* 159 5
* 1988 1
* 159 56
= 1989 1990
all 1991
spec 83 125 204
spec 1992 5 1993
spec 1987 158 1994
subst 1984 1978 1973 1995 1982
subst 1976 1978 1597 1983 1996
subst 1976 1597 367 1977 1997
* 158 5
* 125 1999
* 165 17
* 162 2001
= 2002 1612
= 176 362
spec 63 158 204
spec 2004 5 2005
refl 2000
law 2007
subst 2003 1999 1972 2006 2008
* 416 1
* 162 176
= 2010 2011
spec 1992 158 1993
spec 2012 5 2013
subst 1971 2000 1973 2009 2014
subst 1971 1973 367 1998 2015
refl 1956
law 2017
subst 1970 1955 367 2016 2018
subst 1959 1960 1111 1968 2019
* 1940 1
+ 2010 168
= 2021 2022
+ 1282 5
* 2024 1
* 1282 1
+ 2026 56
= 2025 2027
all 2028
spec 77 360 204
spec 2029 165 2030
spec 2023 5 2031
subst 1954 1956 1111 2020 2032
refl 1951
law 2034
subst 1953 1945 1111 2033 2035
+ 1 1948
= 1949 2037
= 1947 1
* 5 161
* 17 2040
* 125 356
= 2042 1
* 148 161
spec 1777 161 1778
* 66 161
* 327 158
= 2047 1667
refl 2046
law 2049
subst 2048 66 148 1878 2050
= 1 2047
* 327 1
* 125 67
= 2053 2054
* 328 1
* 162 56
= 2056 2057
all 2058
spec 83 17 204
spec 2059 5 2060
spec 2055 161 2061
subst 2052 2046 2041 2062 2050
subst 2043 2046 2044 2051 2063
subst 2043 2044 364 2045 2064
* 161 5
* 17 2066
* 125 262
= 2068 187
* 158 1
= 2070 1667
spec 63 161 204
spec 2071 5 2072
refl 2067
law 2074
subst 2069 2066 2040 2073 2075
* 360 1
* 125 2070
= 2077 2078
spec 2059 161 2060
spec 2079 5 2080
subst 2039 2067 2041 2076 2081
subst 2039 2041 364 2065 2082
refl 1946
law 2084
subst 2038 1944 364 2083 2085
subst 1950 1951 1112 2036 2086
* 1941 1
+ 2077 2021
= 2088 2089
+ 416 5
* 2091 1
+ 2010 56
= 2092 2093
all 2094
spec 77 354 204
spec 2095 1937 2096
spec 2090 5 2097
subst 1943 1946 1112 2087 2098
= 341 145
= 315 1
+ 354 360
+ 165 2102
+ 360 416
+ 167 2104
= 2105 1
+ 165 360
+ 354 2107
+ 167 416
+ 360 2109
+ 360 1
= 2110 2111
+ 167 1
+ 1 167
= 2113 2114
spec 15 165 204
spec 2115 360 2116
refl 2108
law 2118
subst 2112 2107 1937 2117 2119
+ 167 2111
+ 360 2113
= 2121 2122
+ 207 8
+ 207 1
+ 5 2125
= 2124 2126
all 2127
spec 34 165 204
spec 2128 354 2129
spec 2123 360 2130
subst 2106 2108 1938 2120 2131
= 315 2113
= 314 1
+ 360 354
+ 416 1
+ 1 416
= 2136 2137
spec 15 360 204
spec 2138 354 2139
+ 360 267
+ 416 266
= 2142 2136
spec 2071 17 2072
refl 2141
law 2145
subst 2143 267 354 2144 2146
+ 1 266
= 314 2148
spec 2004 125 2005
refl 268
law 2151
subst 2149 266 360 2150 2152
subst 2134 2141 2135 2147 2153
subst 2134 2135 2102 2140 2154
refl 269
law 2156
subst 2133 268 2102 2155 2157
subst 2101 2103 1938 2132 2158
refl 270
law 2160
subst 2100 269 1938 2159 2161
subst 1936 1939 1112 2099 2162
refl 1933
law 2164
subst 1935 270 1112 2163 2165
+ 1 341
= 342 2167
= 340 1
+ 358 167
+ 356 2170
* 2171 1
+ 371 207
+ 413 2173
* 2174 5
= 2175 1
* 356 1
* 2170 1
+ 2177 2178
* 413 5
* 2173 5
+ 2180 2181
= 2182 1
+ 357 2178
+ 414 2181
= 2185 470
= 2181 1
* 358 1
+ 2188 168
* 371 5
+ 2190 215
= 2191 1
+ 359 168
+ 415 215
= 2194 477
* 1 207
= 208 2196
spec 63 167 204
spec 2197 1 2198
refl 2193
law 2200
subst 2195 168 363 2199 2201
+ 1 215
= 2191 2203
= 2190 1
* 1 161
* 125 2206
* 162 1972
= 2208 1
* 147 161
spec 1805 161 1806
* 187 161
* 328 158
= 2213 1667
refl 2212
law 2215
subst 2214 187 147 1872 2216
= 1 2213
spec 1992 1 1993
spec 2058 161 2219
subst 2218 2212 2207 2220 2216
subst 2209 2212 2210 2217 2221
subst 2209 2210 359 2211 2222
* 125 1784
* 162 1999
= 2225 1612
spec 2071 1 2072
refl 2224
law 2228
subst 2226 1784 2206 2227 2229
* 371 1
* 162 2070
= 2231 2232
spec 1992 161 1993
spec 2233 1 2234
subst 2205 2224 2207 2230 2235
subst 2205 2207 359 2223 2236
refl 2189
law 2238
subst 2204 2188 359 2237 2239
subst 2192 2193 1907 2202 2240
* 2173 1
+ 2231 208
= 2242 2243
+ 408 5
* 2245 1
* 408 1
+ 2247 56
= 2246 2248
all 2249
spec 77 358 204
spec 2250 167 2251
spec 2244 1 2252
subst 2187 2189 1907 2241 2253
refl 2184
law 2255
subst 2186 2178 1907 2254 2256
+ 1 2181
= 2182 2258
= 2180 1
* 17 1667
* 125 368
= 2262 1
* 145 158
spec 1647 158 1649
* 67 158
* 191 165
= 2267 362
refl 2266
law 2269
subst 2268 67 145 1717 2270
= 1 2267
spec 2059 1 2060
spec 1617 158 2273
subst 2272 2266 2261 2274 2270
subst 2263 2266 2264 2271 2275
subst 2263 2264 357 2265 2276
* 17 2070
* 125 166
= 2279 187
spec 2004 1 2005
refl 2278
law 2282
subst 2280 2070 1667 2281 2283
* 413 1
* 125 176
= 2285 2286
spec 2059 158 2060
spec 2287 1 2288
subst 2260 2278 2261 2284 2289
subst 2260 2261 357 2277 2290
refl 2179
law 2292
subst 2259 2177 357 2291 2293
subst 2183 2184 1908 2257 2294
* 2174 1
+ 2285 2242
= 2296 2297
+ 1137 5
* 2299 1
* 1137 1
+ 2301 56
= 2300 2302
all 2303
spec 77 356 204
spec 2304 2170 2305
spec 2298 1 2306
subst 2176 2179 1908 2295 2307
= 340 61
= 319 1
+ 356 358
+ 167 2311
+ 413 371
+ 207 2313
= 2314 1
+ 167 358
+ 356 2316
+ 207 371
+ 413 2318
+ 413 1
= 2319 2320
+ 1 207
= 2125 2322
spec 15 167 204
spec 2323 358 2324
refl 2317
law 2326
subst 2321 2316 2170 2325 2327
+ 207 2320
+ 413 2125
= 2329 2330
+ 228 8
+ 228 1
+ 5 2333
= 2332 2334
all 2335
spec 34 167 204
spec 2336 356 2337
spec 2331 358 2338
subst 2315 2317 2171 2328 2339
= 319 2125
= 318 1
+ 358 356
+ 371 1
+ 1 371
= 2344 2345
spec 15 358 204
spec 2346 356 2347
+ 358 262
+ 371 317
= 2350 2344
spec 2004 17 2005
refl 2349
law 2353
subst 2351 262 356 2352 2354
+ 1 317
= 318 2356
spec 2071 125 2072
refl 263
law 2359
subst 2357 261 358 2358 2360
subst 2342 2349 2343 2355 2361
subst 2342 2343 2311 2348 2362
refl 264
law 2364
subst 2341 263 2311 2363 2365
subst 2310 2312 2171 2340 2366
refl 265
law 2368
subst 2309 264 2171 2367 2369
subst 2169 2172 1908 2308 2370
refl 271
law 2372
subst 2168 265 1908 2371 2373
subst 1906 1933 1909 2166 2374
subst 1906 1909 1115 1932 2375
subst 1905 271 1115 2376 349
subst 1110 1456 1120 1903 2377
subst 1110 1120 405 1455 2378
refl 1107
law 2380
subst 1109 275 405 2379 2381
+ 1 346
= 389 2383
= 293 1
+ 362 369
+ 392 2386
+ 369 407
+ 410 2388
= 2389 1
+ 369 372
+ 362 2391
+ 371 2392
+ 407 409
+ 369 2394
+ 408 2395
= 2396 1
+ 371 2391
+ 362 2398
+ 408 2394
+ 369 2400
= 2401 481
+ 408 485
+ 407 792
= 2403 2404
spec 800 369 801
spec 2405 372 2406
refl 2399
law 2408
subst 2402 2398 393 2407 2409
+ 408 481
+ 369 792
= 2411 2412
spec 800 362 801
spec 2413 2391 2414
subst 2397 2399 394 2410 2415
+ 372 2386
+ 371 2417
+ 409 2388
+ 408 2419
= 2420 792
= 2419 1
+ 372 369
+ 362 2423
+ 409 407
+ 369 2425
= 2426 481
+ 1 409
= 960 2428
spec 15 372 204
spec 2429 369 2430
refl 2424
law 2432
subst 2427 2423 2391 2431 2433
+ 409 481
+ 369 960
= 2435 2436
spec 968 362 969
spec 2437 369 2438
subst 2422 2424 2392 2434 2439
refl 2418
law 2441
subst 2421 2417 2392 2440 2442
spec 1067 2386 1073
subst 2390 2418 2393 2443 2444
subst 2390 2393 394 2416 2445
+ 392 178
+ 410 292
= 2448 1065
= 292 1
+ 0 2386
spec 3 2386 204
= 292 2
= 291 1
+ 369 362
+ 1 407
= 485 2456
spec 15 369 204
spec 2457 362 2458
+ 369 176
+ 407 175
= 2461 485
spec 1963 1 1964
refl 2460
law 2464
subst 2462 176 362 2463 2465
+ 1 175
= 291 2467
spec 2197 5 2198
refl 177
law 2470
subst 2468 175 369 2469 2471
subst 2454 2460 2455 2466 2472
subst 2454 2455 2386 2459 2473
refl 178
law 2475
subst 2453 177 2386 2474 2476
subst 2450 2451 2386 2452 2477
refl 2447
law 2479
subst 2449 178 2386 2478 2480
+ 1 292
= 293 2482
= 214 1
+ 372 371
spec 2429 371 2430
+ 372 173
+ 409 213
= 2488 960
spec 2004 162 2005
refl 2487
law 2491
subst 2489 173 371 2490 2492
+ 1 213
= 214 2494
spec 2071 159 2072
refl 174
law 2497
subst 2495 172 372 2496 2498
subst 2484 2487 2485 2493 2499
subst 2484 2485 392 2486 2500
refl 179
law 2502
subst 2483 174 392 2501 2503
subst 2385 2447 2387 2481 2504
subst 2385 2387 394 2446 2505
refl 337
law 2507
subst 2384 179 394 2506 2508
subst 391 1107 406 2382 2509
subst 391 406 388 1106 2510
subst 390 337 388 2511 2508
+ 363 396
+ 367 393
+ 366 2514
+ 365 2515
+ 364 2516
+ 362 2517
+ 361 2518
+ 359 2519
+ 357 2520
+ 355 2521
+ 2513 2522
+ 418 426
+ 422 411
+ 421 2525
+ 420 2526
+ 419 2527
+ 369 2528
+ 417 2529
+ 415 2530
+ 414 2531
+ 367 2532
+ 2524 2533
= 2534 1
+ 362 382
+ 361 2536
+ 359 2537
+ 357 2538
+ 355 2539
+ 363 2540
+ 369 451
+ 417 2542
+ 415 2543
+ 414 2544
+ 367 2545
+ 418 2546
= 2547 1
+ 363 2539
+ 355 2549
+ 418 2545
+ 367 2551
= 2552 463
= 2551 1
+ 363 2538
+ 357 2555
+ 418 2544
+ 414 2557
= 2558 470
= 2557 1
+ 363 2537
+ 359 2561
+ 418 2543
+ 415 2563
= 2564 477
= 2563 1
+ 363 2536
+ 361 2567
+ 418 2542
+ 417 2569
= 2570 479
+ 418 481
+ 369 576
= 2572 2573
spec 1193 362 1194
spec 2574 382 2575
refl 2568
law 2577
subst 2571 2567 384 2576 2578
spec 1187 2536 1195
subst 2566 2568 385 2579 2580
refl 2562
law 2582
subst 2565 2561 385 2581 2583
+ 418 477
= 2585 1920
spec 1193 359 1194
spec 2586 2537 2587
subst 2560 2562 386 2584 2588
refl 2556
law 2590
subst 2559 2555 386 2589 2591
+ 418 470
+ 414 576
= 2593 2594
spec 1193 357 1194
spec 2595 2538 2596
subst 2554 2556 387 2592 2597
refl 2550
law 2599
subst 2553 2549 387 2598 2600
spec 1202 2539 1203
subst 2548 2550 388 2601 2602
+ 396 2522
+ 363 2604
+ 426 2533
+ 418 2606
= 2607 576
= 2606 1
+ 367 377
+ 366 2610
+ 365 2611
+ 364 2612
+ 362 2613
+ 361 2614
+ 359 2615
+ 357 2616
+ 355 2617
+ 368 2618
+ 422 446
+ 421 2620
+ 420 2621
+ 419 2622
+ 369 2623
+ 417 2624
+ 415 2625
+ 414 2626
+ 367 2627
+ 423 2628
= 2629 1
+ 368 2617
+ 355 2631
+ 423 2627
+ 367 2633
= 2634 463
= 2633 1
+ 368 2616
+ 357 2637
+ 423 2626
+ 414 2639
= 2640 470
= 2639 1
+ 368 2615
+ 359 2643
+ 423 2625
+ 415 2645
= 2646 477
= 2645 1
+ 368 2614
+ 361 2649
+ 423 2624
+ 417 2651
= 2652 479
= 2651 1
+ 368 2613
+ 362 2655
+ 423 2623
+ 369 2657
= 2658 481
= 2657 1
+ 368 2612
+ 364 2661
+ 423 2622
+ 419 2663
= 2664 583
= 2663 1
+ 368 2611
+ 365 2667
+ 423 2621
+ 420 2669
= 2670 590
= 2669 1
+ 368 2610
+ 366 2673
+ 423 2620
+ 421 2675
= 2676 597
+ 423 604
= 2678 1385
spec 1350 367 1351
spec 2679 377 2680
refl 2674
law 2682
subst 2677 2673 379 2681 2683
spec 1344 2610 1352
subst 2672 2674 380 2684 2685
refl 2668
law 2687
subst 2671 2667 380 2686 2688
spec 1359 2611 1360
subst 2666 2668 381 2689 2690
refl 2662
law 2692
subst 2665 2661 381 2691 2693
+ 423 583
+ 419 606
= 2695 2696
spec 1350 364 1351
spec 2697 2612 2698
subst 2660 2662 382 2694 2699
refl 2656
law 2701
subst 2659 2655 382 2700 2702
+ 423 481
+ 369 606
= 2704 2705
spec 1350 362 1351
spec 2706 2613 2707
subst 2654 2656 2536 2703 2708
refl 2650
law 2710
subst 2653 2649 2536 2709 2711
spec 1368 2614 1369
subst 2648 2650 2537 2712 2713
refl 2644
law 2715
subst 2647 2643 2537 2714 2716
+ 423 477
+ 415 606
= 2718 2719
spec 1350 359 1351
spec 2720 2615 2721
subst 2642 2644 2538 2717 2722
refl 2638
law 2724
subst 2641 2637 2538 2723 2725
+ 423 470
+ 414 606
= 2727 2728
spec 1350 357 1351
spec 2729 2616 2730
subst 2636 2638 2539 2726 2731
refl 2632
law 2733
subst 2635 2631 2539 2732 2734
spec 1377 2617 1378
subst 2630 2632 2540 2735 2736
+ 395 2522
+ 368 2738
+ 425 2533
+ 423 2740
= 2741 606
= 2740 1
+ 369 375
+ 367 2744
+ 366 2745
+ 365 2746
+ 364 2747
+ 362 2748
+ 361 2749
+ 359 2750
+ 357 2751
+ 355 2752
+ 370 2753
+ 407 444
+ 422 2755
+ 421 2756
+ 420 2757
+ 419 2758
+ 369 2759
+ 417 2760
+ 415 2761
+ 414 2762
+ 367 2763
+ 373 2764
= 2765 1
+ 370 2752
+ 355 2767
+ 373 2763
+ 367 2769
= 2770 463
= 2769 1
+ 370 2751
+ 357 2773
+ 373 2762
+ 414 2775
= 2776 470
= 2775 1
+ 370 2750
+ 359 2779
+ 373 2761
+ 415 2781
= 2782 477
= 2781 1
+ 370 2749
+ 361 2785
+ 373 2760
+ 417 2787
= 2788 479
= 2787 1
+ 370 2748
+ 362 2791
+ 373 2759
+ 369 2793
= 2794 481
= 2793 1
+ 370 2747
+ 364 2797
+ 373 2758
+ 419 2799
= 2800 583
= 2799 1
+ 370 2746
+ 365 2803
+ 373 2757
+ 420 2805
= 2806 590
= 2805 1
+ 370 2745
+ 366 2809
+ 373 2756
+ 421 2811
= 2812 597
= 2811 1
+ 370 2744
+ 367 2815
+ 373 2755
+ 422 2817
= 2818 604
+ 373 485
+ 407 790
= 2820 2821
+ 424 8
+ 5 1522
= 2823 2824
all 2825
spec 34 370 204
spec 2826 369 2827
spec 2822 375 2828
refl 2816
law 2830
subst 2819 2815 377 2829 2831
+ 373 604
+ 422 790
= 2833 2834
spec 2826 367 2827
spec 2835 2744 2836
subst 2814 2816 2610 2832 2837
refl 2810
law 2839
subst 2813 2809 2610 2838 2840
+ 373 597
+ 421 790
= 2842 2843
spec 2826 366 2827
spec 2844 2745 2845
subst 2808 2810 2611 2841 2846
refl 2804
law 2848
subst 2807 2803 2611 2847 2849
+ 373 590
+ 420 790
= 2851 2852
spec 2826 365 2827
spec 2853 2746 2854
subst 2802 2804 2612 2850 2855
refl 2798
law 2857
subst 2801 2797 2612 2856 2858
+ 373 583
+ 419 790
= 2860 2861
spec 2826 364 2827
spec 2862 2747 2863
subst 2796 2798 2613 2859 2864
refl 2792
law 2866
subst 2795 2791 2613 2865 2867
+ 373 481
+ 369 790
= 2869 2870
spec 2826 362 2827
spec 2871 2748 2872
subst 2790 2792 2614 2868 2873
refl 2786
law 2875
subst 2789 2785 2614 2874 2876
+ 373 479
+ 417 790
= 2878 2879
spec 2826 361 2827
spec 2880 2749 2881
subst 2784 2786 2615 2877 2882
refl 2780
law 2884
subst 2783 2779 2615 2883 2885
+ 373 477
+ 415 790
= 2887 2888
spec 2826 359 2827
spec 2889 2750 2890
subst 2778 2780 2616 2886 2891
refl 2774
law 2893
subst 2777 2773 2616 2892 2894
+ 373 470
+ 414 790
= 2896 2897
spec 2826 357 2827
spec 2898 2751 2899
subst 2772 2774 2617 2895 2900
refl 2768
law 2902
subst 2771 2767 2617 2901 2903
+ 373 463
+ 367 790
= 2905 2906
spec 2826 355 2827
spec 2907 2752 2908
subst 2766 2768 2618 2904 2909
+ 373 2522
+ 370 2911
+ 424 2533
+ 373 2913
= 2914 790
= 2913 1
+ 373 2521
+ 355 2917
+ 424 2532
+ 367 2919
= 2920 463
= 2919 1
+ 373 2520
+ 357 2923
+ 424 2531
+ 414 2925
= 2926 470
= 2925 1
+ 373 2519
+ 359 2929
+ 424 2530
+ 415 2931
= 2932 477
= 2931 1
+ 373 2518
+ 361 2935
+ 424 2529
+ 417 2937
= 2938 479
= 2937 1
+ 373 2517
+ 362 2941
+ 424 2528
+ 369 2943
= 2944 481
= 2943 1
+ 373 2516
+ 364 2947
+ 424 2527
+ 419 2949
= 2950 583
= 2949 1
+ 373 2515
+ 365 2953
+ 424 2526
+ 420 2955
= 2956 590
= 2955 1
+ 373 2514
+ 366 2959
+ 424 2525
+ 421 2961
= 2962 597
= 2961 1
+ 373 393
+ 367 2965
+ 424 411
+ 422 2967
= 2968 604
= 2967 1
+ 373 392
+ 369 2971
+ 424 410
+ 407 2973
= 2974 485
= 2973 1
+ 373 372
+ 371 2977
+ 424 409
+ 408 2979
= 2980 792
spec 1524 372 1525
refl 2978
law 2983
subst 2981 2977 374 2982 2984
+ 424 792
+ 408 1522
= 2986 2987
spec 1538 371 1539
spec 2988 372 2989
subst 2976 2978 375 2985 2990
refl 2972
law 2992
subst 2975 2971 375 2991 2993
+ 424 485
+ 407 1522
= 2995 2996
spec 1538 369 1539
spec 2997 392 2998
subst 2970 2972 2744 2994 2999
refl 2966
law 3001
subst 2969 2965 2744 3000 3002
+ 424 604
+ 422 1522
= 3004 3005
spec 1538 367 1539
spec 3006 393 3007
subst 2964 2966 2745 3003 3008
refl 2960
law 3010
subst 2963 2959 2745 3009 3011
spec 1532 2514 1540
subst 2958 2960 2746 3012 3013
refl 2954
law 3015
subst 2957 2953 2746 3014 3016
+ 424 590
= 3018 1556
spec 1538 365 1539
spec 3019 2515 3020
subst 2952 2954 2747 3017 3021
refl 2948
law 3023
subst 2951 2947 2747 3022 3024
+ 424 583
+ 419 1522
= 3026 3027
spec 1538 364 1539
spec 3028 2516 3029
subst 2946 2948 2748 3025 3030
refl 2942
law 3032
subst 2945 2941 2748 3031 3033
+ 424 481
+ 369 1522
= 3035 3036
spec 1538 362 1539
spec 3037 2517 3038
subst 2940 2942 2749 3034 3039
refl 2936
law 3041
subst 2939 2935 2749 3040 3042
+ 424 479
+ 417 1522
= 3044 3045
spec 1538 361 1539
spec 3046 2518 3047
subst 2934 2936 2750 3043 3048
refl 2930
law 3050
subst 2933 2929 2750 3049 3051
+ 424 477
+ 415 1522
= 3053 3054
spec 1538 359 1539
spec 3055 2519 3056
subst 2928 2930 2751 3052 3057
refl 2924
law 3059
subst 2927 2923 2751 3058 3060
+ 424 470
+ 414 1522
= 3062 3063
spec 1538 357 1539
spec 3064 2520 3065
subst 2922 2924 2752 3061 3066
refl 2918
law 3068
subst 2921 2917 2752 3067 3069
spec 1548 2521 1549
subst 2916 2918 2753 3070 3071
refl 2912
law 3073
subst 2915 2911 2753 3072 3074
+ 425 1
+ 373 1522
= 3076 3077
+ 424 5
+ 3079 1
= 3080 2823
all 3081
spec 23 370 204
spec 3082 373 3083
spec 3078 2522 3084
subst 2743 2912 2754 3075 3085
subst 2743 2754 2618 2910 3086
refl 2739
law 3088
subst 2742 2738 2618 3087 3089
+ 426 1
+ 423 3076
= 3091 3092
+ 1345 5
+ 3094 1
= 3095 1346
all 3096
spec 23 368 204
spec 3097 395 3098
spec 3093 2522 3099
subst 2609 2739 2619 3090 3100
subst 2609 2619 2540 2737 3101
refl 2605
law 3103
subst 2608 2604 2540 3102 3104
+ 2524 1
+ 418 3091
= 3106 3107
spec 1420 396 1421
spec 3108 2522 3109
subst 2535 2605 2541 3105 3110
subst 2535 2541 388 2603 3111
+ 2513 282
+ 2524 334
= 3114 3106
= 334 1
+ 366 369
+ 365 3117
+ 362 3118
+ 361 3119
+ 355 3120
+ 367 392
+ 364 3122
+ 359 3123
+ 357 3124
+ 3121 3125
+ 421 407
+ 420 3127
+ 369 3128
+ 417 3129
+ 367 3130
+ 422 410
+ 419 3132
+ 415 3133
+ 414 3134
+ 3131 3135
= 3136 1
+ 3120 3125
+ 355 3138
+ 3130 3135
+ 367 3140
= 3141 463
= 3140 1
+ 359 2518
+ 357 3144
+ 361 3145
+ 415 2529
+ 414 3147
+ 417 3148
= 3149 1
+ 361 3144
+ 357 3151
+ 417 3147
+ 414 3153
= 3154 470
+ 417 477
+ 415 479
= 3156 3157
spec 1481 359 1482
spec 3158 2518 3159
refl 3152
law 3161
subst 3155 3151 2520 3160 3162
+ 417 470
+ 414 479
= 3164 3165
spec 1481 357 1482
spec 3166 3144 3167
subst 3150 3152 2521 3163 3168
+ 3119 3125
+ 361 3170
+ 3129 3135
+ 417 3172
= 3173 479
= 3172 1
+ 359 2517
+ 357 3176
+ 362 3177
+ 415 2528
+ 414 3179
+ 369 3180
= 3181 1
+ 362 3176
+ 357 3183
+ 369 3179
+ 414 3185
= 3186 470
spec 497 2517 498
refl 3184
law 3189
subst 3187 3183 3144 3188 3190
spec 506 3176 507
subst 3182 3184 3145 3191 3192
+ 3118 3125
+ 362 3194
+ 3128 3135
+ 369 3196
= 3197 481
= 3196 1
+ 364 2515
+ 359 3200
+ 357 3201
+ 365 3202
+ 419 2526
+ 415 3204
+ 414 3205
+ 420 3206
= 3207 1
+ 365 3201
+ 357 3209
+ 420 3205
+ 414 3211
= 3212 470
= 3211 1
+ 365 3200
+ 359 3215
+ 420 3204
+ 415 3217
= 3218 477
+ 420 583
+ 419 590
= 3220 3221
spec 1501 364 1502
spec 3222 2515 3223
refl 3216
law 3225
subst 3219 3215 2517 3224 3226
+ 420 477
+ 415 590
= 3228 3229
spec 1501 359 1502
spec 3230 3200 3231
subst 3214 3216 3176 3227 3232
refl 3210
law 3234
subst 3213 3209 3176 3233 3235
+ 420 470
+ 414 590
= 3237 3238
spec 1501 357 1502
spec 3239 3201 3240
subst 3208 3210 3177 3236 3241
+ 3117 3125
+ 365 3243
+ 3127 3135
+ 420 3245
= 3246 590
= 3245 1
+ 364 2514
+ 359 3249
+ 357 3250
+ 366 3251
+ 419 2525
+ 415 3253
+ 414 3254
+ 421 3255
= 3256 1
+ 366 3250
+ 357 3258
+ 421 3254
+ 414 3260
= 3261 470
= 3260 1
+ 366 3249
+ 359 3264
+ 421 3253
+ 415 3266
= 3267 477
+ 421 583
+ 419 597
= 3269 3270
* 125 408
+ 3272 8
+ 3272 1
+ 5 3274
= 3273 3275
all 3276
spec 34 366 204
spec 3277 364 3278
spec 3271 2514 3279
refl 3265
law 3281
subst 3268 3264 3200 3280 3282
+ 421 477
+ 415 597
= 3284 3285
spec 3277 359 3278
spec 3286 3249 3287
subst 3263 3265 3201 3283 3288
refl 3259
law 3290
subst 3262 3258 3201 3289 3291
+ 421 470
+ 414 597
= 3293 3294
spec 3277 357 3278
spec 3295 3250 3296
subst 3257 3259 3202 3292 3297
+ 369 3125
+ 366 3299
+ 407 3135
+ 421 3301
= 3302 597
= 3301 1
+ 369 3124
+ 357 3305
+ 407 3134
+ 414 3307
= 3308 470
= 3307 1
+ 369 3123
+ 359 3311
+ 407 3133
+ 415 3313
= 3314 477
= 3313 1
+ 369 3122
+ 364 3317
+ 407 3132
+ 419 3319
= 3320 583
spec 624 392 625
refl 3318
law 3323
subst 3321 3317 2514 3322 3324
spec 651 3122 652
subst 3316 3318 3249 3325 3326
refl 3312
law 3328
subst 3315 3311 3249 3327 3329
spec 678 3123 679
subst 3310 3312 3250 3330 3331
refl 3306
law 3333
subst 3309 3305 3250 3332 3334
spec 687 3124 688
subst 3304 3306 3251 3335 3336
refl 3300
law 3338
subst 3303 3299 3251 3337 3339
+ 3127 1
= 3341 632
+ 3272 5
+ 3343 1
= 3344 3273
all 3345
spec 23 366 204
spec 3346 369 3347
spec 3342 3125 3348
subst 3248 3300 3252 3340 3349
subst 3248 3252 3202 3298 3350
refl 3244
law 3352
subst 3247 3243 3202 3351 3353
+ 3128 1
+ 420 3341
= 3355 3356
spec 1561 3117 1562
spec 3357 3125 3358
subst 3199 3244 3203 3354 3359
subst 3199 3203 3177 3242 3360
refl 3195
law 3362
subst 3198 3194 3177 3361 3363
+ 3129 1
+ 369 3355
= 3365 3366
spec 1101 3118 1102
spec 3367 3125 3368
subst 3175 3195 3178 3364 3369
subst 3175 3178 3145 3193 3370
refl 3171
law 3372
subst 3174 3170 3145 3371 3373
+ 3130 1
+ 417 3365
= 3375 3376
spec 1576 3119 1577
spec 3377 3125 3378
subst 3143 3171 3146 3374 3379
subst 3143 3146 2521 3169 3380
refl 3139
law 3382
subst 3142 3138 2521 3381 3383
+ 3131 1
+ 367 3375
= 3385 3386
+ 422 5
+ 3388 1
+ 422 8
= 3389 3390
all 3391
spec 23 355 204
spec 3392 3120 3393
spec 3387 3125 3394
subst 3137 3139 2522 3384 3395
+ 3121 281
+ 3131 333
= 3398 3385
= 333 1
+ 367 371
+ 357 3401
+ 364 372
+ 359 3403
+ 3402 3404
+ 422 408
+ 414 3406
+ 419 409
+ 415 3408
+ 3407 3409
= 3410 1
+ 3401 3404
+ 357 3412
+ 3406 3409
+ 414 3414
= 3415 470
= 3414 1
+ 364 392
+ 359 3418
+ 367 3419
+ 419 410
+ 415 3421
+ 422 3422
= 3423 1
+ 367 3418
+ 359 3425
+ 422 3421
+ 415 3427
= 3428 477
+ 422 583
+ 419 604
= 3430 3431
spec 1288 364 1289
spec 3432 392 3433
refl 3426
law 3435
subst 3429 3425 3123 3434 3436
+ 422 477
+ 415 604
= 3438 3439
spec 1288 359 1289
spec 3440 3418 3441
subst 3424 3426 3124 3437 3442
+ 371 3404
+ 367 3444
+ 408 3409
+ 422 3446
= 3447 604
= 3446 1
+ 371 3403
+ 359 3450
+ 408 3408
+ 415 3452
= 3453 477
spec 845 372 846
refl 3451
law 3456
subst 3454 3450 3418 3455 3457
spec 872 3403 873
subst 3449 3451 3419 3458 3459
refl 3445
law 3461
subst 3448 3444 3419 3460 3462
+ 3406 1
= 3464 817
spec 1390 371 1391
spec 3465 3404 3466
subst 3417 3445 3420 3463 3467
subst 3417 3420 3124 3443 3468
refl 3413
law 3470
subst 3416 3412 3124 3469 3471
+ 3407 1
+ 414 3464
= 3473 3474
spec 1450 3401 1451
spec 3475 3404 3476
subst 3411 3413 3125 3472 3477
+ 3402 280
+ 3407 332
= 3480 3473
= 332 1
* 1751 161
* 1756 158
= 3484 1
* 1750 161
+ 2210 3486
* 1753 158
* 1755 158
+ 3488 3489
= 3490 1
+ 359 3486
+ 415 3489
= 3493 477
= 3489 1
+ 2044 372
* 1754 158
+ 3497 409
= 3498 2428
refl 3496
law 3500
subst 3499 2044 364 2045 3501
spec 1786 161 1795
subst 3495 3496 3403 3502 3503
refl 3492
law 3505
subst 3494 3486 3403 3504 3506
+ 1 3489
= 3490 3508
refl 3487
law 3510
subst 3509 2210 359 2211 3511
subst 3491 3492 3404 3507 3512
spec 1814 161 1823
subst 3485 3487 3404 3513 3514
= 332 1667
refl 280
law 3517
subst 3516 190 1751 1891 3518
subst 3482 3483 3404 3515 3519
refl 3479
law 3521
subst 3481 280 3404 3520 3522
+ 1 332
= 333 3524
= 326 1
* 1587 158
* 1591 165
= 3528 1
* 1586 158
+ 2264 3530
* 144 165
* 1590 165
+ 3532 3533
= 3534 1
+ 357 3530
+ 414 3533
= 3537 470
= 3533 1
+ 1597 371
* 1589 165
+ 3541 408
+ 1 408
= 3542 3543
refl 3540
law 3545
subst 3544 1597 367 1977 3546
spec 1628 158 1637
subst 3539 3540 3401 3547 3548
refl 3536
law 3550
subst 3538 3530 3401 3549 3551
+ 1 3533
= 3534 3553
refl 3531
law 3555
subst 3554 2264 357 2265 3556
subst 3535 3536 3402 3552 3557
spec 1657 158 1664
subst 3529 3531 3402 3558 3559
= 326 362
refl 279
law 3562
subst 3561 194 1587 1739 3563
subst 3526 3527 3402 3560 3564
refl 281
law 3566
subst 3525 279 3402 3565 3567
subst 3400 3479 3405 3523 3568
subst 3400 3405 3125 3478 3569
refl 3397
law 3571
subst 3399 281 3125 3570 3572
+ 1 333
= 334 3574
= 321 1
+ 361 362
+ 355 3577
+ 3578 3118
+ 417 369
+ 367 3580
+ 3581 3128
= 3582 1
+ 3577 3118
+ 355 3584
+ 3580 3128
+ 367 3586
= 3587 463
+ 3580 1
= 3589 482
spec 1576 362 1577
spec 3590 3118 3591
refl 3585
law 3593
subst 3588 3584 3120 3592 3594
+ 3581 1
+ 367 3589
= 3596 3597
spec 3392 3577 3393
spec 3598 3118 3599
subst 3583 3585 3121 3595 3600
+ 3578 277
+ 3581 320
= 3603 3596
= 320 1
* 2171 5
* 2174 17
= 3607 1
* 356 5
* 2170 5
+ 3609 3610
* 413 17
* 2173 17
+ 3612 3613
= 3614 1
+ 365 3610
+ 420 3613
= 3617 590
= 3613 1
* 358 5
+ 3620 175
* 371 17
+ 3622 251
= 3623 1
+ 366 175
+ 421 251
= 3626 597
refl 3625
law 3628
subst 3627 175 369 2469 3629
+ 1 251
= 3623 3631
= 3622 1
* 125 2040
* 162 356
= 3635 1
* 191 161
* 322 158
= 3638 1667
refl 3637
law 3640
subst 3639 191 144 1726 3641
= 1 3638
spec 1987 161 1994
subst 3643 3637 3634 3644 3641
subst 3636 3637 1605 3642 3645
subst 3636 1605 366 1621 3646
* 125 2066
* 162 262
= 3649 1612
refl 3648
law 3651
subst 3650 2066 2040 2073 3652
spec 2233 5 2234
subst 3633 3648 3634 3653 3654
subst 3633 3634 366 3647 3655
refl 3621
law 3657
subst 3632 3620 366 3656 3658
subst 3624 3625 3117 3630 3659
spec 2244 5 2252
subst 3619 3621 3117 3660 3661
refl 3616
law 3663
subst 3618 3610 3117 3662 3664
+ 1 3613
= 3614 3666
= 3612 1
* 17 1972
* 125 1974
= 3670 1
* 66 158
* 327 165
= 3673 362
refl 3672
law 3675
subst 3674 66 148 1878 3676
= 1 3673
spec 2055 158 2061
subst 3678 3672 3669 3679 3676
subst 3671 3672 1770 3677 3680
subst 3671 1770 365 1779 3681
* 17 1999
* 125 2001
= 3684 187
refl 3683
law 3686
subst 3685 1999 1972 2006 3687
spec 2287 5 2288
subst 3668 3683 3669 3688 3689
subst 3668 3669 365 3682 3690
refl 3611
law 3692
subst 3667 3609 365 3691 3693
subst 3615 3616 3118 3665 3694
spec 2298 5 2306
subst 3608 3611 3118 3695 3696
= 320 145
refl 277
law 3699
subst 3698 264 2171 2367 3700
subst 3605 3606 3118 3697 3701
refl 3602
law 3703
subst 3604 277 3118 3702 3704
+ 1 320
= 321 3706
= 316 1
* 1938 1
* 1941 5
= 3710 1
* 354 1
* 1937 1
+ 3712 3713
* 1940 5
+ 1955 3715
= 3716 1
+ 355 3713
+ 367 3715
= 3719 463
= 3715 1
+ 2077 176
* 416 5
+ 3723 175
= 3724 1
+ 361 176
+ 417 175
= 3727 479
refl 3726
law 3729
subst 3728 176 362 2463 3730
= 3724 2467
= 3723 1
* 125 1667
* 162 368
= 3735 1
* 187 158
* 328 165
= 3738 362
refl 3737
law 3740
subst 3739 187 147 1872 3741
= 1 3738
spec 2058 158 2219
subst 3743 3737 3734 3744 3741
subst 3736 3737 1759 3742 3745
subst 3736 1759 361 1807 3746
* 162 166
= 3748 1612
refl 2078
law 3750
subst 3749 2070 1667 2281 3751
spec 2012 1 2013
subst 3733 2078 3734 3752 3753
subst 3733 3734 361 3747 3754
refl 3722
law 3756
subst 3732 2077 361 3755 3757
subst 3725 3726 3577 3731 3758
spec 2023 1 2031
subst 3721 3722 3577 3759 3760
refl 3718
law 3762
subst 3720 3713 3577 3761 3763
+ 1 3715
= 3716 3765
= 1955 1
* 17 2206
= 1973 1
* 67 161
= 1978 1667
refl 3770
law 3772
subst 3771 67 145 1717 3773
= 1 1978
spec 1617 161 2273
subst 3775 3770 3768 3776 3773
subst 3769 3770 1594 3774 3777
subst 3769 1594 355 1650 3778
* 17 1784
= 2000 187
refl 3780
law 3782
subst 3781 1784 2206 2227 3783
spec 2079 1 2080
subst 3767 3780 3768 3784 3785
subst 3767 3768 355 3779 3786
refl 3714
law 3788
subst 3766 3712 355 3787 3789
subst 3717 3718 3578 3764 3790
spec 2090 1 2097
subst 3711 3714 3578 3791 3792
= 316 61
refl 276
law 3795
subst 3794 269 1938 2159 3796
subst 3708 3709 3578 3793 3797
refl 278
law 3799
subst 3707 276 3578 3798 3800
subst 3576 3602 3579 3705 3801
subst 3576 3579 3121 3601 3802
refl 282
law 3804
subst 3575 278 3121 3803 3805
subst 3116 3397 3126 3573 3806
subst 3116 3126 2522 3396 3807
refl 3113
law 3809
subst 3115 282 2522 3808 3810
+ 1 334
= 335 3812
= 289 1
+ 363 368
+ 395 3815
+ 418 423
+ 425 3817
= 3818 1
+ 368 373
+ 363 3820
+ 370 3821
+ 423 424
+ 418 3823
+ 373 3824
= 3825 1
+ 370 3820
+ 363 3827
+ 373 3823
+ 418 3829
= 3830 576
+ 373 606
+ 423 790
= 3832 3833
spec 2826 368 2827
spec 3834 373 3835
refl 3828
law 3837
subst 3831 3827 396 3836 3838
+ 373 576
+ 418 790
= 3840 3841
spec 2826 363 2827
spec 3842 3820 3843
subst 3826 3828 2513 3839 3844
+ 373 3815
+ 370 3846
+ 424 3817
+ 373 3848
= 3849 790
= 3848 1
+ 373 368
+ 363 3852
+ 424 423
+ 418 3854
= 3855 576
spec 1524 368 1525
refl 3853
law 3858
subst 3856 3852 3820 3857 3859
+ 424 576
+ 418 1522
= 3861 3862
spec 1538 363 1539
spec 3863 368 3864
subst 3851 3853 3821 3860 3865
refl 3847
law 3867
subst 3850 3846 3821 3866 3868
spec 3078 3815 3084
subst 3819 3847 3822 3869 3870
subst 3819 3822 2513 3845 3871
+ 395 170
+ 425 288
= 3874 3076
= 288 1
+ 0 3815
spec 3 3815 204
= 288 2
= 287 1
+ 368 363
+ 1 423
= 606 3882
spec 15 368 204
spec 3883 363 3884
+ 368 168
+ 423 215
= 3887 606
refl 3886
law 3889
subst 3888 168 363 2199 3890
= 287 2203
refl 169
law 3893
subst 3892 166 368 1965 3894
subst 3880 3886 3881 3891 3895
subst 3880 3881 3815 3885 3896
refl 170
law 3898
subst 3879 169 3815 3897 3899
subst 3876 3877 3815 3878 3900
refl 3873
law 3902
subst 3875 170 3815 3901 3903
+ 1 288
= 289 3905
= 206 1
+ 373 163
+ 424 160
= 3909 1522
spec 2071 162 2072
refl 3908
law 3912
subst 3910 163 370 3911 3913
+ 1 160
= 206 3915
spec 2004 159 2005
refl 164
law 3918
subst 3916 160 373 3917 3919
subst 3907 3908 1517 3914 3920
subst 3907 1517 395 1526 3921
refl 171
law 3923
subst 3906 164 395 3922 3924
subst 3814 3873 3816 3904 3925
subst 3814 3816 2513 3872 3926
refl 284
law 3928
subst 3813 171 2513 3927 3929
subst 336 3113 2523 3811 3930
subst 336 2523 388 3112 3931
subst 336 388 337 2512 3932
subst 336 337 285 353 3933
mp 286 312 3934
intro 3935
+ 362 344
+ 342 3937
+ 326 1667
+ 321 3939
= 3938 3940
= 1 331
subst 3942 190 194 204 1889
+ 61 341
+ 326 344
+ 3944 3945
+ 316 145
+ 3947 3945
= 3946 3948
= 1 319
subst 3950 264 269 204 2365
+ 276 270
+ 279 273
+ 3952 3953
refl 3954
law 3955
subst 3949 269 264 3951 3956
subst 3941 194 190 3943 3957
mp 283 3936 3958
mp 180 260 3959
intro 3960
mp 258 259 3961
intro 3962
mp 246 204 3963
intro 3964
gen 3965
mp 197 204 3966
intro 3967
dne 3968
mp 225 204 3969
intro 3970
gen 3971
mp 200 204 3972
intro 3973
dne 3974
intro 3975
mp 203 204 3976
+ 191 1612
+ 0 3978
+ 161 3979
+ 328 187
+ 0 3981
+ 159 3982
= 3980 3983
imp 3984 86
all 3985
imp 3986 86
imp 3987 86
all 3988
imp 3989 86
+ 328 1626
+ 0 3991
+ 158 3992
+ 1988 1612
+ 0 3994
+ 161 3995
= 3993 3996
imp 3997 86
all 3998
imp 3999 86
imp 4000 86
all 4001
imp 4002 86
+ 327 1612
+ 0 4004
+ 161 4005
+ 322 187
+ 0 4007
+ 159 4008
= 4006 4009
imp 4010 86
all 4011
imp 4012 86
spec 4001 5 204
spec 4011 1 204
+ 158 0
* 190 4016
+ 161 0
* 194 4018
+ 4017 4019
* 194 4016
* 190 4018
+ 4021 4022
= 4020 4023
= 4016 4018
imp 4025 86
+ 165 0
= 4027 4016
imp 4028 86
* 331 4027
* 1 4016
+ 4030 4031
* 1 4027
* 331 4016
+ 4033 4034
= 4032 4035
imp 4036 1827
imp 4029 4037
+ 167 0
= 4039 4027
imp 4040 86
* 5 4039
+ 4042 4033
* 1 4039
* 5 4027
+ 4044 4045
= 4043 4046
imp 4047 151
imp 4041 4048
all 4049
+ 207 0
= 4051 17
imp 4052 86
* 5 4051
+ 4054 145
* 1 4051
+ 4056 148
= 4055 4057
imp 4058 151
imp 4053 4059
all 4060
all 4061
spec 156 4016 204
spec 4062 4018 4063
spec 4050 190 4064
spec 4038 194 4065
mp 4026 4066 204
+ 277 276
* 171 51
* 179 0
+ 4069 4070
+ 4068 4071
+ 270 265
* 179 51
* 171 0
+ 4074 4075
+ 4073 4076
= 4072 4077
+ 4020 4077
+ 4023 4077
= 4079 4080
* 325 4016
+ 4030 4082
+ 4083 1
* 325 4027
+ 4085 4034
+ 4086 1
= 4084 4087
= 4083 4086
imp 4088 4089
* 162 125
* 159 17
+ 4091 4092
+ 0 4093
+ 158 4094
* 4095 4039
* 159 125
+ 4097 322
+ 0 4098
+ 161 4099
* 4100 4027
+ 4096 4101
+ 4102 1
= 4103 8
= 4102 5
imp 4104 4105
all 4106
spec 40 4020 204
spec 4107 4023 4108
spec 4090 4077 4109
mp 4081 4110 204
intro 4111
+ 341 340
* 293 51
* 289 0
+ 4114 4115
+ 4113 4116
+ 4083 4117
= 4118 1
+ 4023 4072
+ 4086 4117
= 4087 4121
+ 320 316
* 289 51
* 293 0
+ 4124 4125
+ 4123 4126
= 1 4127
refl 4072
law 4129
subst 4128 4072 4077 204 4130
refl 4080
law 4132
subst 4122 4077 4072 4131 4133
+ 4086 4127
= 1 4135
= 4135 1
+ 369 395
+ 368 4138
+ 366 4139
+ 365 4140
+ 363 4141
+ 362 4142
+ 361 4143
+ 355 4144
+ 3125 4145
+ 407 425
+ 423 4147
+ 421 4148
+ 420 4149
+ 418 4150
+ 369 4151
+ 417 4152
+ 367 4153
+ 3135 4154
= 4155 1
+ 355 386
+ 357 4157
spec 1136 386 1145
+ 3124 4145
+ 357 4160
+ 3134 4154
+ 414 4162
= 4163 470
= 4162 1
+ 355 385
+ 359 4166
spec 1157 385 1165
+ 3123 4145
+ 359 4169
+ 3133 4154
+ 415 4171
= 4172 477
= 4171 1
+ 363 381
+ 362 4175
+ 361 4176
+ 355 4177
+ 364 4178
+ 418 450
+ 369 4180
+ 417 4181
+ 367 4182
+ 419 4183
= 4184 1
+ 364 4177
+ 355 4186
+ 419 4182
+ 367 4188
= 4189 463
= 4188 1
+ 364 4176
+ 361 4192
+ 419 4181
+ 417 4194
= 4195 479
= 4194 1
+ 364 4175
+ 362 4198
+ 419 4180
+ 369 4200
= 4201 481
+ 419 576
+ 418 583
= 4203 4204
spec 1232 363 1233
spec 4205 381 4206
refl 4199
law 4208
subst 4202 4198 383 4207 4209
+ 419 481
+ 369 583
= 4211 4212
spec 1232 362 1233
spec 4213 4175 4214
subst 4197 4199 384 4210 4215
refl 4193
law 4217
subst 4196 4192 384 4216 4218
spec 1226 4176 1234
subst 4191 4193 385 4219 4220
refl 4187
law 4222
subst 4190 4186 385 4221 4223
spec 1241 4177 1242
subst 4185 4187 4166 4224 4225
+ 3122 4145
+ 364 4227
+ 3132 4154
+ 419 4229
= 4230 583
= 4229 1
+ 366 378
+ 365 4233
+ 363 4234
+ 362 4235
+ 361 4236
+ 355 4237
+ 367 4238
+ 421 447
+ 420 4240
+ 418 4241
+ 369 4242
+ 417 4243
+ 367 4244
+ 422 4245
= 4246 1
+ 367 4237
+ 355 4248
+ 422 4244
+ 367 4250
= 4251 463
= 4250 1
+ 367 4236
+ 361 4254
+ 422 4243
+ 417 4256
= 4257 479
= 4256 1
+ 367 4235
+ 362 4260
+ 422 4242
+ 369 4262
= 4263 481
= 4262 1
+ 367 4234
+ 363 4266
+ 422 4241
+ 418 4268
= 4269 576
= 4268 1
+ 367 4233
+ 365 4272
+ 422 4240
+ 420 4274
= 4275 590
spec 1281 378 1290
refl 4273
law 4278
subst 4276 4272 380 4277 4279
spec 1297 4233 1298
subst 4271 4273 381 4280 4281
refl 4267
law 4283
subst 4270 4266 381 4282 4284
+ 422 576
+ 418 604
= 4286 4287
spec 1288 363 1289
spec 4288 4234 4289
subst 4265 4267 4175 4285 4290
refl 4261
law 4292
subst 4264 4260 4175 4291 4293
+ 422 481
+ 369 604
= 4295 4296
spec 1288 362 1289
spec 4297 4235 4298
subst 4259 4261 4176 4294 4299
refl 4255
law 4301
subst 4258 4254 4176 4300 4302
spec 1306 4236 1307
subst 4253 4255 4177 4303 4304
refl 4249
law 4306
subst 4252 4248 4177 4305 4307
spec 1315 4237 1316
subst 4247 4249 4178 4308 4309
+ 392 4145
+ 367 4311
+ 410 4154
+ 422 4313
= 4314 604
= 4313 1
+ 369 706
+ 368 4317
+ 366 4318
+ 365 4319
+ 363 4320
+ 362 4321
+ 361 4322
+ 355 4323
+ 371 4324
+ 407 718
+ 423 4326
+ 421 4327
+ 420 4328
+ 418 4329
+ 369 4330
+ 417 4331
+ 367 4332
+ 408 4333
= 4334 1
+ 371 4323
+ 355 4336
+ 408 4332
+ 367 4338
= 4339 463
= 4338 1
+ 371 4322
+ 361 4342
+ 408 4331
+ 417 4344
= 4345 479
= 4344 1
+ 371 4321
+ 362 4348
+ 408 4330
+ 369 4350
= 4351 481
= 4350 1
+ 371 4320
+ 363 4354
+ 408 4329
+ 418 4356
= 4357 576
= 4356 1
+ 371 4319
+ 365 4360
+ 408 4328
+ 420 4362
= 4363 590
= 4362 1
+ 371 4318
+ 366 4366
+ 408 4327
+ 421 4368
= 4369 597
= 4368 1
+ 371 4317
+ 368 4372
+ 408 4326
+ 423 4374
= 4375 606
= 4374 1
+ 369 785
+ 407 787
= 4379 485
refl 4378
law 4381
subst 4380 785 376 803 4382
spec 2405 706 2406
subst 4377 4378 377 4383 4384
refl 4373
law 4386
subst 4376 4372 377 4385 4387
spec 809 4317 810
subst 4371 4373 378 4388 4389
refl 4367
law 4391
subst 4370 4366 378 4390 4392
spec 827 4318 828
subst 4365 4367 4233 4393 4394
refl 4361
law 4396
subst 4364 4360 4233 4395 4397
spec 836 4319 837
subst 4359 4361 4234 4398 4399
refl 4355
law 4401
subst 4358 4354 4234 4400 4402
spec 854 4320 855
subst 4353 4355 4235 4403 4404
refl 4349
law 4406
subst 4352 4348 4235 4405 4407
spec 2413 4321 2414
subst 4347 4349 4236 4408 4409
refl 4343
law 4411
subst 4346 4342 4236 4410 4412
spec 863 4322 864
subst 4341 4343 4237 4413 4414
refl 4337
law 4416
subst 4340 4336 4237 4415 4417
spec 890 4323 891
subst 4335 4337 4238 4418 4419
+ 372 4145
+ 371 4421
+ 409 4154
+ 408 4423
= 4424 792
= 4423 1
+ 372 4144
+ 355 4427
+ 409 4153
+ 367 4429
= 4430 463
= 4429 1
+ 372 4143
+ 361 4433
+ 409 4152
+ 417 4435
= 4436 479
= 4435 1
+ 372 4142
+ 362 4439
+ 409 4151
+ 369 4441
= 4442 481
= 4441 1
+ 372 4141
+ 363 4445
+ 409 4150
+ 418 4447
= 4448 576
= 4447 1
+ 372 4140
+ 365 4451
+ 409 4149
+ 420 4453
= 4454 590
= 4453 1
+ 372 4139
+ 366 4457
+ 409 4148
+ 421 4459
= 4460 597
= 4459 1
+ 372 4138
+ 368 4463
+ 409 4147
+ 423 4465
= 4466 606
= 4465 1
+ 369 954
+ 407 956
= 4470 485
refl 4469
law 4472
subst 4471 954 706 971 4473
+ 409 485
+ 407 960
= 4475 4476
spec 968 369 969
spec 4477 395 4478
subst 4468 4469 4317 4474 4479
refl 4464
law 4481
subst 4467 4463 4317 4480 4482
spec 977 4138 978
subst 4462 4464 4318 4483 4484
refl 4458
law 4486
subst 4461 4457 4318 4485 4487
spec 995 4139 996
subst 4456 4458 4319 4488 4489
refl 4452
law 4491
subst 4455 4451 4319 4490 4492
spec 1004 4140 1005
subst 4450 4452 4320 4493 4494
refl 4446
law 4496
subst 4449 4445 4320 4495 4497
spec 1022 4141 1023
subst 4444 4446 4321 4498 4499
refl 4440
law 4501
subst 4443 4439 4321 4500 4502
spec 2437 4142 2438
subst 4438 4440 4322 4503 4504
refl 4434
law 4506
subst 4437 4433 4322 4505 4507
spec 1031 4143 1032
subst 4432 4434 4323 4508 4509
refl 4428
law 4511
subst 4431 4427 4323 4510 4512
spec 1058 4144 1059
subst 4426 4428 4324 4513 4514
refl 4422
law 4516
subst 4425 4421 4324 4515 4517
spec 1067 4145 1073
subst 4316 4422 4325 4518 4519
subst 4316 4325 4238 4420 4520
refl 4312
law 4522
subst 4315 4311 4238 4521 4523
+ 3132 1
+ 422 1065
= 4525 4526
spec 1390 392 1391
spec 4527 4145 4528
subst 4232 4312 4239 4524 4529
subst 4232 4239 4178 4310 4530
refl 4228
law 4532
subst 4231 4227 4178 4531 4533
+ 3133 1
+ 419 4525
= 4535 4536
spec 1405 3122 1406
spec 4537 4145 4538
subst 4174 4228 4179 4534 4539
subst 4174 4179 4166 4226 4540
refl 4170
law 4542
subst 4173 4169 4166 4541 4543
+ 3134 1
+ 415 4535
= 4545 4546
spec 1435 3123 1436
spec 4547 4145 4548
subst 4165 4170 4167 4544 4549
subst 4165 4167 4157 4168 4550
refl 4161
law 4552
subst 4164 4160 4157 4551 4553
+ 3135 1
+ 414 4545
= 4555 4556
spec 1450 3124 1451
spec 4557 4145 4558
subst 4156 4161 4158 4554 4559
subst 4156 4158 388 4159 4560
+ 3125 4072
+ 3135 4127
= 4563 4555
= 4127 1
+ 3121 2513
+ 3131 2524
= 4567 1
+ 3120 2513
+ 355 4569
+ 3130 2524
+ 367 4571
= 4572 463
= 4571 1
+ 3119 2513
+ 361 4575
+ 3129 2524
+ 417 4577
= 4578 479
= 4577 1
+ 3118 2513
+ 362 4581
+ 3128 2524
+ 369 4583
= 4584 481
= 4583 1
+ 363 4140
+ 365 4587
+ 420 576
+ 418 590
= 4589 4590
spec 1501 363 1502
spec 4591 4140 4592
+ 3117 2513
+ 365 4594
+ 3127 2524
+ 420 4596
= 4597 590
= 4596 1
+ 363 4139
+ 366 4600
+ 421 576
+ 418 597
= 4602 4603
spec 3277 363 3278
spec 4604 4139 4605
+ 369 2513
+ 366 4607
+ 407 2524
+ 421 4609
= 4610 597
= 4609 1
+ 369 396
+ 363 4613
+ 407 426
+ 418 4615
= 4616 576
spec 609 395 617
refl 4614
law 4619
subst 4617 4613 4139 4618 4620
spec 660 396 661
subst 4612 4614 4600 4621 4622
refl 4608
law 4624
subst 4611 4607 4600 4623 4625
spec 3342 2513 3348
subst 4599 4608 4601 4626 4627
subst 4599 4601 4587 4606 4628
refl 4595
law 4630
subst 4598 4594 4587 4629 4631
spec 3357 2513 3358
subst 4586 4595 4588 4632 4633
subst 4586 4588 4142 4593 4634
refl 4582
law 4636
subst 4585 4581 4142 4635 4637
spec 3367 2513 3368
subst 4580 4582 4143 4638 4639
refl 4576
law 4641
subst 4579 4575 4143 4640 4642
spec 3377 2513 3378
subst 4574 4576 4144 4643 4644
refl 4570
law 4646
subst 4573 4569 4144 4645 4647
spec 3387 2513 3394
subst 4568 4570 4145 4648 4649
+ 3121 4071
+ 3131 4126
= 4652 3385
= 4126 1
+ 2513 0
add0 2513
law 4656
+ 2513 4070
+ 2524 4125
= 4659 3106
= 4125 1
* 394 0
mul0 394
law 4663
* 1 0
= 4125 4665
refl 4070
law 4667
subst 4666 179 394 2506 4668
subst 4661 4662 0 4664 4669
refl 4658
law 4671
subst 4660 4070 0 4670 4672
+ 1 4125
= 4126 4674
= 4124 1
* 2513 51
* 2524 51
= 4678 1
* 363 51
* 396 51
+ 4680 4681
* 418 51
* 426 51
+ 4683 4684
= 4685 1
+ 363 4681
+ 418 4684
= 4688 576
= 4684 1
* 368 51
* 395 51
+ 4691 4692
* 423 51
* 425 51
+ 4694 4695
= 4696 1
+ 368 4692
+ 423 4695
= 4699 606
= 4695 1
* 370 51
* 373 51
+ 4702 4703
* 424 51
+ 4703 4705
= 4706 1
+ 370 4703
+ 373 4705
= 4709 790
spec 53 373 204
refl 4708
law 4712
subst 4710 4703 373 4711 4713
+ 1 4705
= 4706 4715
spec 53 370 204
refl 4704
law 4718
subst 4716 4702 370 4717 4719
subst 4707 4708 395 4714 4720
* 425 1
* 373 1
* 424 1
+ 4723 4724
= 4722 4725
* 3079 1
+ 4724 56
= 4727 4728
all 4729
spec 77 370 204
spec 4730 373 4731
spec 4726 51 4732
subst 4701 4704 395 4721 4733
refl 4698
law 4735
subst 4700 4692 395 4734 4736
+ 1 4695
= 4696 4738
spec 53 368 204
refl 4693
law 4741
subst 4739 4691 368 4740 4742
subst 4697 4698 396 4737 4743
* 426 1
* 423 1
+ 4746 4722
= 4745 4747
* 3094 1
* 1345 1
+ 4750 56
= 4749 4751
all 4752
spec 77 368 204
spec 4753 395 4754
spec 4748 51 4755
subst 4690 4693 396 4744 4756
refl 4687
law 4758
subst 4689 4681 396 4757 4759
+ 1 4684
= 4685 4761
spec 53 363 204
refl 4682
law 4764
subst 4762 4680 363 4763 4765
subst 4686 4687 2513 4760 4766
* 2524 1
* 418 1
+ 4769 4745
= 4768 4770
* 1417 1
* 1188 1
+ 4773 56
= 4772 4774
all 4775
spec 77 363 204
spec 4776 396 4777
spec 4771 51 4778
subst 4679 4682 2513 4767 4779
= 4124 52
refl 4069
law 4782
subst 4781 171 2513 3927 4783
subst 4676 4677 2513 4780 4784
refl 4071
law 4786
subst 4675 4069 2513 4785 4787
subst 4654 4658 4655 4673 4788
subst 4654 4655 2513 4657 4789
refl 4651
law 4791
subst 4653 4071 2513 4790 4792
+ 1 4126
= 4127 4794
= 4123 1
+ 3118 3578
+ 3128 3581
= 4798 1
+ 362 3117
+ 361 4800
+ 355 4801
+ 365 4802
+ 369 3127
+ 417 4804
+ 367 4805
+ 420 4806
= 4807 1
+ 365 4801
+ 355 4809
+ 420 4805
+ 367 4811
= 4812 463
= 4811 1
+ 365 4800
+ 361 4815
+ 420 4804
+ 417 4817
= 4818 479
+ 420 481
+ 369 590
= 4820 4821
spec 1501 362 1502
spec 4822 3117 4823
refl 4816
law 4825
subst 4819 4815 3119 4824 4826
+ 420 479
+ 417 590
= 4828 4829
spec 1501 361 1502
spec 4830 4800 4831
subst 4814 4816 3120 4827 4832
refl 4810
law 4834
subst 4813 4809 3120 4833 4835
spec 1495 4801 1503
subst 4808 4810 3121 4836 4837
+ 3117 3578
+ 365 4839
+ 3127 3581
+ 420 4841
= 4842 590
= 4841 1
+ 361 2386
+ 355 4845
+ 366 4846
+ 417 2388
+ 367 4848
+ 421 4849
= 4850 1
+ 366 4845
+ 355 4852
+ 421 4848
+ 367 4854
= 4855 463
= 4854 1
+ 366 2386
+ 361 4858
+ 421 2388
+ 417 4860
= 4861 479
+ 421 481
+ 369 597
= 4863 4864
spec 3277 362 3278
spec 4865 369 4866
refl 4859
law 4868
subst 4862 4858 4800 4867 4869
+ 421 479
+ 417 597
= 4871 4872
spec 3277 361 3278
spec 4873 2386 4874
subst 4857 4859 4801 4870 4875
refl 4853
law 4877
subst 4856 4852 4801 4876 4878
+ 421 463
+ 367 597
= 4880 4881
spec 3277 355 3278
spec 4882 4845 4883
subst 4851 4853 4802 4879 4884
+ 369 3578
+ 366 4886
+ 407 3581
+ 421 4888
= 4889 597
= 4888 1
+ 369 3577
+ 355 4892
+ 407 3580
+ 367 4894
= 4895 463
= 4894 1
+ 361 2455
+ 407 369
+ 417 4899
= 4900 479
refl 4898
law 4902
subst 4901 2455 2386 2459 4903
spec 669 362 670
subst 4897 4898 4845 4904 4905
refl 4893
law 4907
subst 4896 4892 4845 4906 4908
spec 696 3577 697
subst 4891 4893 4846 4909 4910
refl 4887
law 4912
subst 4890 4886 4846 4911 4913
spec 3342 3578 3348
subst 4844 4887 4847 4914 4915
subst 4844 4847 4802 4885 4916
refl 4840
law 4918
subst 4843 4839 4802 4917 4919
spec 3357 3578 3358
subst 4799 4840 4803 4920 4921
subst 4799 4803 3121 4838 4922
+ 3118 276
+ 3128 316
= 4925 3355
refl 4924
law 4927
subst 4926 276 3578 3798 4928
+ 1 316
= 4123 4930
refl 4068
law 4932
subst 4931 277 3118 3702 4933
subst 4796 4924 4797 4929 4934
subst 4796 4797 3121 4923 4935
subst 4795 4068 3121 4936 4130
subst 4565 4651 4566 4793 4937
subst 4565 4566 4145 4650 4938
refl 4562
law 4940
subst 4564 4072 4145 4939 4941
+ 1 4127
= 4135 4943
= 4086 1
+ 3402 4022
+ 3407 4034
= 4947 3473
= 4034 1
* 1751 4018
* 1756 4016
= 4951 1812
add0 161
law 4953
refl 4950
law 4955
subst 4952 4018 161 4954 4956
= 4034 4031
refl 4022
law 4959
subst 4958 190 1751 1891 4960
subst 4949 4950 3483 4957 4961
subst 4949 3483 3404 3515 4962
refl 4946
law 4964
subst 4948 4022 3404 4963 4965
+ 1 4034
= 4086 4967
= 4085 1
* 1587 4016
* 1591 4027
= 4971 1655
add0 158
law 4973
refl 4970
law 4975
subst 4972 4016 158 4974 4976
= 4085 4033
refl 4021
law 4979
subst 4978 194 1587 1739 4980
subst 4969 4970 3527 4977 4981
subst 4969 3527 3402 3560 4982
refl 4023
law 4984
subst 4968 4021 3402 4983 4985
subst 4945 4946 3405 4966 4986
subst 4945 3405 3125 3478 4987
refl 4120
law 4989
subst 4944 4023 3125 4988 4990
subst 4137 4562 4146 4942 4991
subst 4137 4146 388 4561 4992
subst 4136 4120 388 4993 4990
+ 368 393
+ 367 4995
+ 364 4996
+ 363 4997
+ 362 4998
+ 359 4999
+ 357 5000
+ 1119 5001
+ 423 411
+ 422 5003
+ 419 5004
+ 418 5005
+ 369 5006
+ 415 5007
+ 414 5008
+ 1129 5009
= 5010 1
+ 1118 5001
+ 355 5012
+ 1128 5009
+ 367 5014
= 5015 463
= 5014 1
+ 359 384
+ 357 5018
+ 361 5019
+ 369 452
+ 415 5021
+ 414 5022
+ 417 5023
= 5024 1
+ 361 5018
+ 357 5026
+ 417 5022
+ 414 5028
= 5029 470
spec 3158 384 3159
refl 5027
law 5032
subst 5030 5026 386 5031 5033
spec 3166 5018 3167
subst 5025 5027 387 5034 5035
+ 1117 5001
+ 361 5037
+ 1127 5009
+ 417 5039
= 5040 479
= 5039 1
+ 364 380
+ 363 5043
+ 362 5044
+ 359 5045
+ 357 5046
+ 365 5047
+ 419 449
+ 418 5049
+ 369 5050
+ 415 5051
+ 414 5052
+ 420 5053
= 5054 1
+ 365 5046
+ 357 5056
+ 420 5052
+ 414 5058
= 5059 470
= 5058 1
+ 365 5045
+ 359 5062
+ 420 5051
+ 415 5064
= 5065 477
= 5064 1
+ 365 5044
+ 362 5068
+ 420 5050
+ 369 5070
= 5071 481
= 5070 1
+ 365 5043
+ 363 5074
+ 420 5049
+ 418 5076
= 5077 576
spec 3222 380 3223
refl 5075
law 5080
subst 5078 5074 382 5079 5081
spec 4591 5043 4592
subst 5073 5075 383 5082 5083
refl 5069
law 5085
subst 5072 5068 383 5084 5086
spec 4822 5044 4823
subst 5067 5069 384 5087 5088
refl 5063
law 5090
subst 5066 5062 384 5089 5091
spec 3230 5045 3231
subst 5061 5063 5018 5092 5093
refl 5057
law 5095
subst 5060 5056 5018 5094 5096
spec 3239 5046 3240
subst 5055 5057 5019 5097 5098
+ 1116 5001
+ 365 5100
+ 1126 5009
+ 420 5102
= 5103 590
= 5102 1
+ 364 379
+ 363 5106
+ 362 5107
+ 359 5108
+ 357 5109
+ 366 5110
+ 419 448
+ 418 5112
+ 369 5113
+ 415 5114
+ 414 5115
+ 421 5116
= 5117 1
+ 366 5109
+ 357 5119
+ 421 5115
+ 414 5121
= 5122 470
= 5121 1
+ 366 5108
+ 359 5125
+ 421 5114
+ 415 5127
= 5128 477
= 5127 1
+ 366 5107
+ 362 5131
+ 421 5113
+ 369 5133
= 5134 481
= 5133 1
+ 366 5106
+ 363 5137
+ 421 5112
+ 418 5139
= 5140 576
spec 3271 379 3279
refl 5138
law 5143
subst 5141 5137 5043 5142 5144
spec 4604 5106 4605
subst 5136 5138 5044 5145 5146
refl 5132
law 5148
subst 5135 5131 5044 5147 5149
spec 4865 5107 4866
subst 5130 5132 5045 5150 5151
refl 5126
law 5153
subst 5129 5125 5045 5152 5154
spec 3286 5108 3287
subst 5124 5126 5046 5155 5156
refl 5120
law 5158
subst 5123 5119 5046 5157 5159
spec 3295 5109 3296
subst 5118 5120 5047 5160 5161
+ 395 5001
+ 366 5163
+ 425 5009
+ 421 5165
= 5166 597
= 5165 1
+ 368 2744
+ 367 5169
+ 364 5170
+ 363 5171
+ 362 5172
+ 359 5173
+ 357 5174
+ 370 5175
+ 423 2755
+ 422 5177
+ 419 5178
+ 418 5179
+ 369 5180
+ 415 5181
+ 414 5182
+ 373 5183
= 5184 1
+ 370 5174
+ 357 5186
+ 373 5182
+ 414 5188
= 5189 470
= 5188 1
+ 370 5173
+ 359 5192
+ 373 5181
+ 415 5194
= 5195 477
= 5194 1
+ 370 5172
+ 362 5198
+ 373 5180
+ 369 5200
= 5201 481
= 5200 1
+ 370 5171
+ 363 5204
+ 373 5179
+ 418 5206
= 5207 576
= 5206 1
+ 370 5170
+ 364 5210
+ 373 5178
+ 419 5212
= 5213 583
= 5212 1
+ 370 5169
+ 367 5216
+ 373 5177
+ 422 5218
= 5219 604
= 5218 1
+ 368 2815
+ 423 2817
= 5223 606
refl 5222
law 5225
subst 5224 2815 377 2829 5226
spec 3834 2744 3835
subst 5221 5222 378 5227 5228
refl 5217
law 5230
subst 5220 5216 378 5229 5231
spec 2835 5169 2836
subst 5215 5217 379 5232 5233
refl 5211
law 5235
subst 5214 5210 379 5234 5236
spec 2862 5170 2863
subst 5209 5211 5106 5237 5238
refl 5205
law 5240
subst 5208 5204 5106 5239 5241
spec 3842 5171 3843
subst 5203 5205 5107 5242 5243
refl 5199
law 5245
subst 5202 5198 5107 5244 5246
spec 2871 5172 2872
subst 5197 5199 5108 5247 5248
refl 5193
law 5250
subst 5196 5192 5108 5249 5251
spec 2889 5173 2890
subst 5191 5193 5109 5252 5253
refl 5187
law 5255
subst 5190 5186 5109 5254 5256
spec 2898 5174 2899
subst 5185 5187 5110 5257 5258
+ 373 5001
+ 370 5260
+ 424 5009
+ 373 5262
= 5263 790
= 5262 1
+ 373 5000
+ 357 5266
+ 424 5008
+ 414 5268
= 5269 470
= 5268 1
+ 373 4999
+ 359 5272
+ 424 5007
+ 415 5274
= 5275 477
= 5274 1
+ 373 4998
+ 362 5278
+ 424 5006
+ 369 5280
= 5281 481
= 5280 1
+ 373 4997
+ 363 5284
+ 424 5005
+ 418 5286
= 5287 576
= 5286 1
+ 373 4996
+ 364 5290
+ 424 5004
+ 419 5292
= 5293 583
= 5292 1
+ 373 4995
+ 367 5296
+ 424 5003
+ 422 5298
= 5299 604
= 5298 1
+ 368 2965
+ 423 2967
= 5303 606
refl 5302
law 5305
subst 5304 2965 2744 3000 5306
+ 424 606
+ 423 1522
= 5308 5309
spec 1538 368 1539
spec 5310 393 5311
subst 5301 5302 5169 5307 5312
refl 5297
law 5314
subst 5300 5296 5169 5313 5315
spec 3006 4995 3007
subst 5295 5297 5170 5316 5317
refl 5291
law 5319
subst 5294 5290 5170 5318 5320
spec 3028 4996 3029
subst 5289 5291 5171 5321 5322
refl 5285
law 5324
subst 5288 5284 5171 5323 5325
spec 3863 4997 3864
subst 5283 5285 5172 5326 5327
refl 5279
law 5329
subst 5282 5278 5172 5328 5330
spec 3037 4998 3038
subst 5277 5279 5173 5331 5332
refl 5273
law 5334
subst 5276 5272 5173 5333 5335
spec 3055 4999 3056
subst 5271 5273 5174 5336 5337
refl 5267
law 5339
subst 5270 5266 5174 5338 5340
spec 3064 5000 3065
subst 5265 5267 5175 5341 5342
refl 5261
law 5344
subst 5264 5260 5175 5343 5345
spec 3078 5001 3084
subst 5168 5261 5176 5346 5347
subst 5168 5176 5110 5259 5348
refl 5164
law 5350
subst 5167 5163 5110 5349 5351
+ 1126 1
+ 421 3076
= 5353 5354
spec 3346 395 3347
spec 5355 5001 5356
subst 5105 5164 5111 5352 5357
subst 5105 5111 5047 5162 5358
refl 5101
law 5360
subst 5104 5100 5047 5359 5361
+ 1127 1
+ 420 5353
= 5363 5364
spec 1561 1116 1562
spec 5365 5001 5366
subst 5042 5101 5048 5362 5367
subst 5042 5048 5019 5099 5368
refl 5038
law 5370
subst 5041 5037 5019 5369 5371
+ 1128 1
+ 417 5363
= 5373 5374
spec 1576 1117 1577
spec 5375 5001 5376
subst 5017 5038 5020 5372 5377
subst 5017 5020 387 5036 5378
refl 5013
law 5380
subst 5016 5012 387 5379 5381
+ 1129 1
+ 367 5373
= 5383 5384
spec 3392 1118 3393
spec 5385 5001 5386
subst 5011 5013 388 5382 5387
+ 1119 4077
+ 1129 4117
= 5390 5383
= 4117 1
+ 1115 394
+ 1125 412
= 5394 1
+ 1114 394
+ 357 5396
+ 1124 412
+ 414 5398
= 5399 470
= 5398 1
+ 1113 394
+ 359 5402
+ 1123 412
+ 415 5404
= 5405 477
= 5404 1
+ 362 4997
+ 363 5408
spec 2574 4997 2575
+ 1112 394
+ 363 5411
+ 1122 412
+ 418 5413
= 5414 576
= 5413 1
+ 362 4996
+ 364 5417
spec 4213 4996 4214
+ 1111 394
+ 364 5420
+ 1121 412
+ 419 5422
= 5423 583
= 5422 1
+ 362 4995
+ 367 5426
spec 4297 4995 4298
+ 368 394
+ 367 5429
+ 423 412
+ 422 5431
= 5432 604
spec 2706 393 2707
refl 5430
law 5435
subst 5433 5429 5426 5434 5436
spec 1386 394 1392
subst 5425 5430 5427 5437 5438
subst 5425 5427 5417 5428 5439
refl 5421
law 5441
subst 5424 5420 5417 5440 5442
spec 1401 394 1407
subst 5416 5421 5418 5443 5444
subst 5416 5418 5408 5419 5445
refl 5412
law 5447
subst 5415 5411 5408 5446 5448
spec 1416 394 1422
subst 5407 5412 5409 5449 5450
subst 5407 5409 4999 5410 5451
refl 5403
law 5453
subst 5406 5402 4999 5452 5454
spec 1431 394 1437
subst 5401 5403 5000 5455 5456
refl 5397
law 5458
subst 5400 5396 5000 5457 5459
spec 1446 394 1452
subst 5395 5397 5001 5460 5461
+ 1115 4076
+ 1125 4116
= 5464 1444
= 4116 1
+ 394 0
add0 394
law 5468
+ 394 4075
+ 412 4115
= 5471 1095
= 4115 1
* 2513 0
mul0 2513
law 5475
= 4115 4665
refl 4075
law 5478
subst 5477 171 2513 3927 5479
subst 5473 5474 0 5476 5480
refl 5470
law 5482
subst 5472 4075 0 5481 5483
+ 1 4115
= 4116 5485
= 4114 1
* 394 51
* 412 51
= 5489 1
* 362 51
* 393 51
+ 5491 5492
* 369 51
* 411 51
+ 5494 5495
= 5496 1
+ 362 5492
+ 369 5495
= 5499 481
= 5495 1
* 392 51
+ 5494 5502
* 407 51
* 410 51
+ 5504 5505
= 5506 1
+ 369 5502
+ 407 5505
= 5509 485
= 5505 1
* 371 51
* 372 51
+ 5512 5513
* 408 51
* 409 51
+ 5515 5516
= 5517 1
+ 371 5513
+ 408 5516
= 5520 792
spec 53 372 204
refl 5519
law 5523
subst 5521 5513 372 5522 5524
+ 1 5516
= 5517 5526
spec 53 371 204
refl 5514
law 5529
subst 5527 5512 371 5528 5530
subst 5518 5519 392 5525 5531
* 410 1
* 409 1
+ 2247 5534
= 5533 5535
* 1068 1
* 795 1
+ 5538 56
= 5537 5539
all 5540
spec 77 371 204
spec 5541 372 5542
spec 5536 51 5543
subst 5511 5514 392 5532 5544
refl 5508
law 5546
subst 5510 5502 392 5545 5547
+ 1 5505
= 5506 5549
spec 53 369 204
refl 5503
law 5552
subst 5550 5494 369 5551 5553
subst 5507 5508 393 5548 5554
* 411 1
* 407 1
+ 5557 5533
= 5556 5558
* 1083 1
* 610 1
+ 5561 56
= 5560 5562
all 5563
spec 77 369 204
spec 5564 392 5565
spec 5559 51 5566
subst 5501 5503 393 5555 5567
refl 5498
law 5569
subst 5500 5492 393 5568 5570
+ 1 5495
= 5496 5572
spec 53 362 204
refl 5493
law 5575
subst 5573 5491 362 5574 5576
subst 5497 5498 394 5571 5577
* 412 1
* 369 1
+ 5580 5556
= 5579 5581
* 1098 1
+ 5557 56
= 5583 5584
all 5585
spec 77 362 204
spec 5586 393 5587
spec 5582 51 5588
subst 5490 5493 394 5578 5589
= 4114 52
refl 4074
law 5592
subst 5591 179 394 2506 5593
subst 5487 5488 394 5590 5594
refl 4076
law 5596
subst 5486 4074 394 5595 5597
subst 5466 5470 5467 5484 5598
subst 5466 5467 394 5469 5599
refl 5463
law 5601
subst 5465 4076 394 5600 5602
+ 1 4116
= 4117 5604
= 4113 1
+ 1112 1908
+ 1122 1911
= 5608 1
+ 363 1111
+ 359 5610
+ 357 5611
+ 364 5612
+ 418 1121
+ 415 5614
+ 414 5615
+ 419 5616
= 5617 1
+ 364 5611
+ 357 5619
+ 419 5615
+ 414 5621
= 5622 470
= 5621 1
+ 364 5610
+ 359 5625
+ 419 5614
+ 415 5627
= 5628 477
spec 4205 1111 4206
refl 5626
law 5631
subst 5629 5625 1113 5630 5632
+ 419 477
+ 415 583
= 5634 5635
spec 1232 359 1233
spec 5636 5610 5637
subst 5624 5626 1114 5633 5638
refl 5620
law 5640
subst 5623 5619 1114 5639 5641
+ 419 470
+ 414 583
= 5643 5644
spec 1232 357 1233
spec 5645 5611 5646
subst 5618 5620 1115 5642 5647
+ 1111 1908
+ 364 5649
+ 1121 1911
+ 419 5651
= 5652 583
= 5651 1
+ 359 3815
+ 357 5655
+ 367 5656
+ 415 3817
+ 414 5658
+ 422 5659
= 5660 1
+ 367 5655
+ 357 5662
+ 422 5658
+ 414 5664
= 5665 470
= 5664 1
+ 367 3815
+ 359 5668
+ 422 3817
+ 415 5670
= 5671 477
spec 4288 368 4289
refl 5669
law 5674
subst 5672 5668 5610 5673 5675
spec 3440 3815 3441
subst 5667 5669 5611 5676 5677
refl 5663
law 5679
subst 5666 5662 5611 5678 5680
+ 422 470
+ 414 604
= 5682 5683
spec 1288 357 1289
spec 5684 5655 5685
subst 5661 5663 5612 5681 5686
+ 368 1908
+ 367 5688
+ 423 1911
+ 422 5690
= 5691 604
= 5690 1
+ 368 1907
+ 357 5694
+ 423 1910
+ 414 5696
= 5697 470
= 5696 1
+ 359 3881
+ 423 418
+ 415 5701
= 5702 477
refl 5700
law 5704
subst 5703 3881 3815 3885 5705
spec 2720 363 2721
subst 5699 5700 5655 5706 5707
refl 5695
law 5709
subst 5698 5694 5655 5708 5710
spec 2729 1907 2730
subst 5693 5695 5656 5711 5712
refl 5689
law 5714
subst 5692 5688 5656 5713 5715
spec 1386 1908 1392
subst 5654 5689 5657 5716 5717
subst 5654 5657 5612 5687 5718
refl 5650
law 5720
subst 5653 5649 5612 5719 5721
spec 1401 1908 1407
subst 5609 5650 5613 5722 5723
subst 5609 5613 1115 5648 5724
+ 1112 265
+ 1122 340
= 5727 1399
refl 5726
law 5729
subst 5728 265 1908 2371 5730
+ 1 340
= 4113 5732
refl 4073
law 5734
subst 5733 270 1112 2163 5735
subst 5606 5726 5607 5731 5736
subst 5606 5607 1115 5725 5737
refl 4077
law 5739
subst 5605 4073 1115 5738 5740
subst 5392 5463 5393 5603 5741
subst 5392 5393 5001 5462 5742
refl 5389
law 5744
subst 5391 4077 5001 5743 5745
+ 1 4117
= 4118 5747
= 4083 1
+ 1461 4019
+ 1466 4082
= 5751 1570
= 4082 1
* 1587 4018
* 1591 4016
= 5755 1655
refl 5754
law 5757
subst 5756 4018 161 4954 5758
= 4082 4031
refl 4019
law 5761
subst 5760 194 1587 1739 5762
subst 5753 5754 1588 5759 5763
subst 5753 1588 1463 1666 5764
refl 5750
law 5766
subst 5752 4019 1463 5765 5767
+ 1 4082
= 4083 5769
= 4030 1
* 1751 4016
* 1756 4027
= 5773 1812
refl 5772
law 5775
subst 5774 4016 158 4974 5776
= 4030 4033
refl 4017
law 5779
subst 5778 190 1751 1891 5780
subst 5771 5772 1752 5777 5781
subst 5771 1752 1461 1825 5782
refl 4020
law 5784
subst 5770 4017 1461 5783 5785
subst 5749 5750 1464 5768 5786
subst 5749 1464 1119 1581 5787
refl 4079
law 5789
subst 5748 4020 1119 5788 5790
subst 4119 5389 5002 5746 5791
subst 4119 5002 388 5388 5792
subst 4119 388 4120 4994 5793
subst 4119 4120 4080 4134 5794
mp 4081 4112 5795
intro 5796
+ 52 4125
+ 4123 5798
+ 4114 4665
+ 4113 5800
= 5799 5801
= 1 289
subst 5803 171 179 204 3924
+ 145 316
+ 4114 4125
+ 5805 5806
+ 341 61
+ 5808 5806
= 5807 5809
+ 270 276
+ 4074 4070
+ 5811 5812
refl 5813
law 5814
subst 5810 269 264 3951 5815
subst 5802 179 171 5804 5816
mp 4078 5797 5817
mp 4024 4067 5818
mp 195 4015 5819
intro 5820
mp 4013 4014 5821
intro 5822
mp 4003 204 5823
intro 5824
gen 5825
mp 182 204 5826
intro 5827
dne 5828
mp 3990 204 5829
intro 5830
gen 5831
mp 185 204 5832
intro 5833
dne 5834
intro 5835
mp 202 3977 5836
intro 5837
intro 5838
intro 5839
gen 5840
gen 5841
gen 5842
gen 5843
gen 5844
gen 5845
gen 5846
gen 5847
intro 5848
+ 162 1
= 5850 125
imp 5851 86
all 5852
imp 5853 86
imp 5854 86
= 126 162
imp 5856 86
all 5857
imp 5858 86
= 17 125
imp 5860 86
= 1670 1863
spec 111 1 204
mp 105 5863 204
+ 162 106
= 5865 159
* 125 106
+ 1589 1787
+ 5867 5868
+ 131 5868
= 5869 5870
= 5867 131
* 162 106
= 5873 5867
= 162 125
imp 5874 5875
* 159 106
= 5877 132
= 159 5
imp 5878 5879
all 5880
spec 140 125 204
spec 5881 17 5882
spec 5876 1 5883
* 162 6
+ 5885 1
* 125 6
+ 5887 1
= 5886 5888
= 5885 5887
imp 5889 5890
* 159 95
+ 5892 1
= 5893 8
= 5892 5
imp 5894 5895
all 5896
spec 40 5867 204
spec 5897 131 5898
spec 5891 5868 5899
mp 5871 5900 204
mp 5872 5884 5901
intro 5902
* 162 159
+ 1629 5904
+ 5885 5905
= 5906 1
* 125 5865
+ 1589 5908
+ 159 6
* 162 5910
+ 1629 5911
= 5912 1
* 17 5865
+ 1787 5914
* 125 5910
+ 5904 5916
= 5917 1
+ 17 5868
+ 145 5919
+ 5887 5905
= 1 5921
= 5921 1
+ 145 17
+ 5924 5868
+ 144 125
+ 5926 1
+ 144 126
= 5927 5928
+ 1658 1
+ 1589 8
= 5930 5931
all 5932
spec 23 145 204
spec 5933 17 5934
spec 5929 5868 5935
+ 1 5905
= 5921 5937
= 5887 1
+ 51 1
* 17 5940
+ 51 5
* 125 5942
= 5943 1
+ 17 145
+ 1 125
= 126 5946
spec 15 17 204
spec 5947 145 5948
* 17 51
+ 5950 67
* 125 51
+ 5952 191
= 5953 1
+ 17 67
+ 125 191
= 5956 126
refl 5955
law 5958
subst 5957 67 145 1717 5959
= 5953 1721
spec 53 17 204
refl 5951
law 5963
subst 5961 5950 17 5962 5964
subst 5954 5955 5945 5960 5965
* 125 5940
+ 5952 187
= 5967 5968
* 162 8
+ 328 1612
= 5970 5971
all 5972
spec 71 17 204
spec 5973 51 5974
spec 5969 1 5975
subst 5944 5951 5945 5966 5976
subst 5944 5945 5924 5949 5977
= 5887 187
= 6 1
+ 1 51
spec 15 1 204
spec 14 51 5982
+ 5 51
= 1 5984
= 5984 1
+ 1 0
s 5987
+ 5 0
s 5989
= 5990 106
add0 1
law 5992
refl 5988
law 5994
subst 5991 5987 1 5993 5995
addS 1 0
law 5997
subst 5986 5988 106 5996 5998
refl 5981
law 6000
subst 5985 5981 106 5999 6001
subst 5980 5981 5940 5983 6002
refl 131
law 6004
subst 5979 106 5940 6003 6005
subst 5939 5941 5924 5978 6006
refl 5870
law 6008
subst 5938 131 5924 6007 6009
subst 5923 5925 5920 5936 6010
subst 5922 5870 5920 6011 6009
+ 17 1589
+ 145 6013
+ 1787 6014
+ 125 1629
+ 144 6016
+ 5904 6017
= 6018 1
+ 1787 6013
+ 145 6020
+ 5904 6016
+ 144 6022
= 6023 1679
= 6022 1
+ 1787 1589
+ 17 6026
+ 5904 1629
+ 125 6028
= 6029 126
+ 5904 1
+ 1 5904
= 6031 6032
spec 15 1787 204
spec 6033 1589 6034
refl 6027
law 6036
subst 6030 6026 5868 6035 6037
+ 5904 126
+ 125 6031
= 6039 6040
+ 372 8
+ 372 1
+ 5 6043
= 6042 6044
all 6045
spec 34 1787 204
spec 6046 17 6047
spec 6041 1589 6048
subst 6025 6027 5919 6038 6049
refl 6021
law 6051
subst 6024 6020 5919 6050 6052
+ 5904 1679
+ 144 6031
= 6054 6055
spec 6046 145 6047
spec 6056 6013 6057
subst 6019 6021 5920 6053 6058
= 5917 6031
= 5916 1
+ 1 162
+ 51 6062
* 17 6063
+ 5 159
+ 51 6065
* 125 6066
= 6067 1
+ 145 1589
+ 17 6069
+ 125 1679
= 6071 5928
+ 162 8
+ 5 5850
= 6073 6074
all 6075
spec 34 17 204
spec 6076 145 6077
spec 6072 1589 6078
* 17 6062
+ 5950 6080
* 125 6065
+ 5952 6082
= 6083 1
+ 17 6080
+ 125 6082
= 6086 126
= 6082 1
+ 67 1589
+ 191 1629
+ 1 1629
= 6090 6091
refl 6089
law 6093
subst 6092 67 145 1717 6094
* 125 8
+ 191 187
= 6096 6097
spec 5973 1 5974
spec 6098 162 6099
subst 6088 6089 6069 6095 6100
refl 6085
law 6102
subst 6087 6080 6069 6101 6103
+ 1 6082
= 6083 6105
refl 6081
law 6107
subst 6106 5950 17 5962 6108
subst 6084 6085 6070 6104 6109
spec 5969 6062 5975
subst 6068 6081 6070 6110 6111
subst 6068 6070 6014 6079 6112
= 5916 187
= 5910 1
+ 162 5940
+ 159 5942
= 6117 1
+ 51 5850
+ 159 5
+ 51 6120
= 6121 5940
spec 1683 1 1684
refl 6119
law 6124
subst 6122 5850 6062 6123 6125
+ 159 5940
+ 51 1681
= 6127 6128
spec 1696 51 1697
spec 6129 1 6130
subst 6118 6119 6063 6126 6131
= 5910 1681
refl 5865
law 6134
subst 6133 106 5940 6003 6135
subst 6115 6116 6063 6132 6136
refl 5914
law 6138
subst 6114 5865 6063 6137 6139
subst 6061 6064 6014 6113 6140
refl 5915
law 6142
subst 6060 5914 6014 6141 6143
subst 5918 6015 5920 6059 6144
subst 5918 5920 5870 6012 6145
+ 1629 1612
+ 5904 187
= 6147 6148
= 1 5910
subst 6150 5865 159 204 6135
subst 6149 159 5865 6151 204
subst 5913 5915 5870 6146 6152
+ 125 1787
+ 1589 6154
+ 147 6155
= 1 5912
+ 147 6154
+ 1589 6158
+ 1629 1836
+ 1629 1
+ 1753 6161
= 6160 6162
+ 370 8
+ 370 1
+ 5 6165
= 6164 6166
all 6167
spec 34 1589 204
spec 6168 147 6169
spec 6163 6154 6170
= 5912 6161
= 5911 1
* 125 6063
* 162 6066
= 6175 1
+ 147 1787
+ 125 6177
+ 162 1836
+ 1753 5850
= 6179 6180
+ 159 8
+ 5 1681
= 6182 6183
all 6184
spec 34 125 204
spec 6185 147 6186
spec 6181 1787 6187
* 125 6062
+ 5952 6189
* 162 51
* 162 6065
+ 6191 6192
= 6193 1
+ 125 6189
+ 162 6192
= 6196 5850
= 6192 1
+ 187 1787
+ 328 5904
= 6200 6032
refl 6199
law 6202
subst 6201 187 147 1872 6203
* 159 8
+ 1988 1626
= 6205 6206
all 6207
spec 71 125 204
spec 6208 1 6209
spec 5972 162 6210
subst 6198 6199 6177 6204 6211
refl 6195
law 6213
subst 6197 6189 6177 6212 6214
+ 1 6192
= 6193 6216
spec 53 125 204
refl 6190
law 6219
subst 6217 5952 125 6218 6220
subst 6194 6195 6178 6215 6221
* 162 5940
+ 6191 1612
= 6223 6224
spec 6208 51 6209
spec 6225 6062 6226
subst 6176 6190 6178 6222 6227
subst 6176 6178 6158 6188 6228
= 5911 1612
refl 5908
law 6231
subst 6230 5865 6063 6137 6232
subst 6173 6174 6158 6229 6233
refl 5909
law 6235
subst 6172 5908 6158 6234 6236
subst 5913 6159 6156 6171 6237
subst 6157 5909 6156 6238 6236
+ 147 125
+ 6240 5868
+ 1753 162
+ 6242 5905
= 6243 1
+ 125 5868
+ 147 6245
+ 162 5905
+ 1753 6247
= 6248 1836
+ 162 6161
+ 1629 5850
= 6250 6251
spec 6185 1589 6186
spec 6252 1787 6253
refl 6246
law 6255
subst 6249 6245 6155 6254 6256
+ 6242 1
= 6258 6180
+ 1816 1
+ 1815 8
= 6260 6261
all 6262
spec 23 147 204
spec 6263 125 6264
spec 6259 5868 6265
subst 6244 6246 6156 6257 6266
= 5906 5937
= 5885 1
* 162 5942
= 6270 1
+ 125 147
= 5850 6062
spec 15 125 204
spec 6273 147 6274
+ 6191 328
= 6276 1
+ 125 187
+ 162 328
= 6279 5850
refl 6278
law 6281
subst 6280 187 147 1872 6282
= 6276 1876
refl 5968
law 6285
subst 6284 5952 125 6218 6286
subst 6277 6278 6272 6283 6287
spec 6225 1 6226
subst 6271 5968 6272 6288 6289
subst 6271 6272 6240 6275 6290
= 5885 1612
refl 5867
law 6293
subst 6292 106 5940 6003 6294
subst 6269 5967 6240 6291 6295
refl 5869
law 6297
subst 6268 5867 6240 6296 6298
subst 5907 6241 6156 6267 6299
subst 5907 6156 5909 6239 6300
subst 5907 5909 5870 6153 6301
mp 5871 5903 6302
intro 6303
= 1681 161
= 1 6
= 1 17
refl 5
law 6308
subst 6307 5 106 204 6309
refl 106
law 6311
subst 6306 106 5 6310 6312
subst 6305 5 106 6313 204
mp 5866 6304 6314
mp 142 204 6315
intro 6316
gen 6317
mp 109 5864 6318
intro 6319
dne 6320
intro 6321
= 125 162
= 162 1
= 162 5850
= 1 5
refl 1
law 6327
subst 6326 1 0 204 6328
+ 162 0
= 1 6330
+ 125 0
add0 125
law 6333
refl 6332
law 6335
subst 6331 6332 125 6334 6336
subst 6325 0 1 6329 6337
subst 6324 126 162 204 6338
mp 6323 204 6339
intro 6340
mp 105 6322 6341
mp 37 204 6342
intro 6343
gen 6344
mp 5858 204 6345
intro 6346
dne 6347
intro 6348
= 1672 1
+ 1589 144
= 6351 1
+ 1754 1753
= 1 6353
refl 1863
law 6355
subst 6354 1863 149 1868 6356
subst 6352 149 1863 6357 204
= 1 6351
refl 146
law 6360
subst 6359 146 1670 1711 6361
subst 6350 146 1863 6358 6362
mp 5862 6349 6363
intro 6364
= 1 125
refl 17
law 6367
subst 6366 17 125 204 6368
mp 142 204 6369
intro 6370
mp 5861 6365 6371
intro 6372
= 1681 5
imp 6374 86
all 6375
imp 6376 86
imp 6377 86
= 8 159
imp 6379 86
all 6380
imp 6381 86
imp 6378 6382
spec 119 125 204
spec 6383 17 6384
mp 5855 6385 204
mp 5859 6373 6386
mp 151 204 6387
intro 6388
+ 159 106
= 6390 162
+ 1629 1815
+ 131 6392
+ 5867 6392
= 6393 6394
= 131 5867
= 5867 5873
imp 6397 6323
= 5873 132
= 162 5
imp 6399 6400
all 6401
spec 140 17 204
spec 6402 125 6403
spec 6398 1 6404
= 5888 5886
= 5887 5885
imp 6406 6407
* 162 95
+ 6409 1
= 6410 8
= 6409 5
imp 6411 6412
all 6413
spec 40 131 204
spec 6414 5867 6415
spec 6408 6392 6416
mp 6395 6417 204
mp 6396 6405 6418
subst 6366 17 125 6419 6368
intro 6420
+ 370 358
+ 5887 6422
= 6423 1
* 17 6390
+ 1629 6425
+ 161 6
* 125 6427
+ 370 6428
= 6429 1
* 125 6390
+ 1815 6431
* 162 6427
+ 358 6433
= 6434 1
+ 1815 6016
+ 147 6436
+ 5885 6422
= 1 6438
= 6438 1
+ 1815 1629
+ 6240 6441
+ 358 370
+ 6242 6443
= 6444 1
+ 125 6441
+ 147 6446
+ 162 6443
+ 1753 6448
= 6449 1836
+ 358 1
+ 162 6451
+ 358 5850
= 6452 6453
spec 6185 1815 6186
spec 6454 1629 6455
refl 6447
law 6457
subst 6450 6446 6436 6456 6458
spec 6259 6441 6265
subst 6445 6447 6437 6459 6460
+ 6240 6392
+ 6242 6422
= 6463 6258
+ 1 370
= 6165 6465
spec 15 1629 204
spec 6466 1815 6467
refl 6462
law 6469
subst 6464 6392 6441 6468 6470
+ 1 6422
= 6438 6472
refl 6394
law 6474
subst 6473 5867 6240 6296 6475
subst 6440 6462 6442 6471 6476
subst 6440 6442 6437 6461 6477
subst 6439 6394 6437 6478 6475
+ 147 6016
+ 1815 6480
+ 358 1836
+ 1753 6451
= 6482 6483
+ 371 8
+ 5 2344
= 6485 6486
all 6487
spec 34 1815 204
spec 6488 147 6489
spec 6484 6016 6490
= 6434 6451
= 6433 1
+ 51 1682
* 125 6494
+ 5 161
+ 51 6496
* 162 6497
= 6498 1
+ 147 1629
+ 125 6500
spec 6181 1629 6187
* 125 1682
+ 5952 6503
* 162 6496
+ 6191 6505
= 6506 1
+ 125 6503
+ 162 6505
= 6509 5850
= 6505 1
+ 187 1629
+ 328 370
= 6513 6465
refl 6512
law 6515
subst 6514 187 147 1872 6516
spec 5972 159 6210
subst 6511 6512 6500 6517 6518
refl 6508
law 6520
subst 6510 6503 6500 6519 6521
+ 1 6505
= 6506 6523
refl 6504
law 6525
subst 6524 5952 125 6218 6526
subst 6507 6508 6501 6522 6527
spec 6225 1682 6226
subst 6499 6504 6501 6528 6529
subst 6499 6501 6480 6502 6530
= 6433 1612
= 6427 1
+ 161 5942
= 6534 1
+ 161 5
+ 51 6536
= 6537 5940
spec 1839 1 1840
refl 6128
law 6540
subst 6538 1681 1682 6539 6541
+ 161 5940
+ 51 1693
= 6543 6544
spec 1852 51 1853
spec 6545 1 6546
subst 6535 6128 6494 6542 6547
= 6427 1693
refl 6390
law 6550
subst 6549 106 5940 6003 6551
subst 6533 6127 6494 6548 6552
refl 6431
law 6554
subst 6532 6390 6494 6553 6555
subst 6493 6495 6480 6531 6556
refl 6432
law 6558
subst 6492 6431 6480 6557 6559
subst 6435 6481 6437 6491 6560
subst 6435 6437 6394 6479 6561
+ 370 187
+ 358 1612
= 6563 6564
= 1 6427
subst 6566 6390 162 204 6551
subst 6565 162 6390 6567 204
subst 6430 6432 6394 6562 6568
+ 17 6441
+ 145 6570
= 1 6429
+ 17 1815
+ 145 6573
+ 1629 6574
+ 125 358
+ 144 6576
+ 370 6577
= 6578 1
+ 1629 6573
+ 145 6580
+ 370 6576
+ 144 6582
= 6583 1679
= 6582 1
+ 17 6392
+ 125 6422
= 6587 126
refl 6586
law 6589
subst 6588 6392 6441 6468 6590
+ 370 126
+ 125 6165
= 6592 6593
+ 373 8
+ 5 790
= 6595 6596
all 6597
spec 34 1629 204
spec 6598 17 6599
spec 6594 1815 6600
subst 6585 6586 6570 6591 6601
refl 6581
law 6603
subst 6584 6580 6570 6602 6604
+ 370 1679
+ 144 6165
= 6606 6607
spec 6598 145 6599
spec 6608 6573 6609
subst 6579 6581 6571 6605 6610
= 6429 6165
= 6428 1
* 17 6494
* 125 6497
= 6615 1
+ 145 1815
+ 17 6617
spec 6072 1815 6078
* 17 1682
+ 5950 6620
* 125 6496
+ 5952 6622
= 6623 1
+ 17 6620
+ 125 6622
= 6626 126
= 6622 1
+ 67 1815
+ 191 358
+ 1 358
= 6630 6631
refl 6629
law 6633
subst 6632 67 145 1717 6634
spec 6098 159 6099
subst 6628 6629 6617 6635 6636
refl 6625
law 6638
subst 6627 6620 6617 6637 6639
+ 1 6622
= 6623 6641
refl 6621
law 6643
subst 6642 5950 17 5962 6644
subst 6624 6625 6618 6640 6645
spec 5969 1682 5975
subst 6616 6621 6618 6646 6647
subst 6616 6618 6574 6619 6648
= 6428 187
refl 6425
law 6651
subst 6650 6390 6494 6553 6652
subst 6613 6614 6574 6649 6653
refl 6426
law 6655
subst 6612 6425 6574 6654 6656
subst 6430 6575 6571 6611 6657
subst 6572 6426 6571 6658 6656
+ 5924 6441
spec 5929 6441 5935
+ 5924 6392
+ 5926 6422
= 6663 5927
refl 6662
law 6665
subst 6664 6392 6441 6468 6666
= 6423 6472
refl 6393
law 6669
subst 6668 131 5924 6007 6670
subst 6424 6662 6660 6667 6671
subst 6424 6660 6571 6661 6672
subst 6424 6571 6426 6659 6673
subst 6424 6426 6394 6569 6674
mp 6395 6421 6675
intro 6676
= 1693 159
subst 6678 5 106 6313 204
mp 6391 6677 6679
mp 142 204 6680
intro 6681
gen 6682
mp 109 5864 6683
intro 6684
dne 6685
intro 6686
= 159 1
= 159 1681
+ 159 0
= 1 6690
add0 162
law 6692
refl 6330
law 6694
subst 6691 6330 162 6693 6695
subst 6689 0 1 6329 6696
subst 6688 5850 125 204 6697
mp 5875 204 6698
intro 6699
mp 105 6687 6700
mp 37 204 6701
intro 6702
gen 6703
mp 5853 204 6704
intro 6705
dne 6706
mp 151 204 6707
intro 6708
mp 5855 6389 6709
intro 6710
dne 6711
intro 6712
intro 6713
gen 6714
gen 6715
gen 6716
gen 6717
mp 157 5849 6718
intro 6719
imp 130 86
= 132 131
= 25 125
imp 6723 86
all 6724
imp 6725 86
imp 6396 5860
imp 5859 6727
= 5850 17
imp 6729 86
all 6730
imp 6731 86
= 5867 132
= 125 5
imp 6733 6734
imp 6732 6735
all 6736
spec 137 5 204
spec 6737 17 6738
spec 6728 1 6739
= 5850 5
imp 6741 86
all 6742
imp 6743 86
imp 6744 86
= 8 162
imp 6746 86
all 6747
imp 6748 86
imp 6745 6749
spec 119 17 204
spec 6750 5 6751
mp 6721 6752 204
mp 6726 6740 6753
= 1 5887
subst 6755 131 132 204 6005
mp 6722 6754 6756
subst 6307 5 17 6757 6309
mp 37 204 6758
intro 6759
imp 5872 142
imp 5854 6761
= 1681 17
imp 6763 86
all 6764
imp 6765 86
imp 6766 6401
all 6767
spec 137 17 204
spec 6768 5 6769
spec 6762 1 6770
mp 130 6771 204
mp 133 6772 204
mp 37 204 6773
intro 6774
mp 6721 6760 6775
intro 6776
dne 6777
intro 6778
gen 6779
gen 6780
gen 6781
mp 141 6720 6782
intro 6783
* 1 6
= 6785 0
subst 6324 126 17 204 6338
intro 6787
+ 61 1
= 6789 0
+ 148 1
= 6791 0
imp 6792 104
spec 123 61 204
spec 6793 1 6794
+ 148 5
= 6796 1
* 5 95
= 1 6798
mulS 1 5
law 6800
refl 6785
law 6802
subst 6799 6785 6789 6801 6803
subst 6797 6785 0 204 6804
mp 6790 6795 6805
mp 104 6788 6806
intro 6807
+ 5887 6785
+ 5887 0
= 6809 6810
+ 1 6798
= 6812 5987
= 6798 0
imp 6813 6814
s 125
* 17 6816
+ 1 6817
= 6818 13
= 6817 5
imp 6819 6820
all 6821
spec 46 6785 204
spec 6822 0 6823
spec 6815 5887 6824
+ 6409 6798
= 6826 1
* 126 6
+ 162 5
* 6829 95
= 6830 1
* 17 6
* 125 95
= 6833 1
+ 6409 0
= 1 6835
add0 5887
law 6837
refl 6810
law 6839
subst 6836 6810 5887 6838 6840
= 1 6409
refl 5887
law 6843
subst 6842 5887 6832 204 6844
subst 6834 5887 6810 6841 6845
* 1 95
= 6830 6847
refl 6828
law 6849
subst 6848 126 17 204 6850
subst 6831 6832 6810 6846 6851
+ 61 5926
+ 1 6853
= 1 6830
* 5946 5942
+ 5 162
+ 51 17
* 6857 6858
= 6859 1
+ 1 61
+ 6861 5926
+ 5 148
+ 6863 1
+ 5 6791
= 6864 6865
spec 23 1 204
spec 22 61 6867
spec 6866 5926 6868
* 1 5942
+ 6870 5943
* 5 6858
* 162 6858
+ 6872 6873
= 6874 1
+ 6861 5943
+ 6863 6873
= 6877 6864
= 6873 1
+ 125 144
spec 6273 144 6274
+ 6191 322
= 6882 1
+ 162 322
= 6884 5850
refl 5956
law 6886
subst 6885 191 144 1726 6887
+ 1 322
= 6882 6889
refl 5953
law 6891
subst 6890 5952 125 6218 6892
subst 6883 5956 6880 6888 6893
spec 6225 5 6226
subst 6879 5953 6880 6894 6895
subst 6879 6880 5926 6881 6896
refl 6876
law 6898
subst 6878 5943 5926 6897 6899
+ 1 6873
= 6874 6901
= 6872 1
+ 52 61
* 5 51
+ 6905 148
+ 1 148
= 6906 6907
spec 53 1 204
refl 6904
law 6910
subst 6908 52 1 6909 6911
* 5 5940
+ 6905 56
= 6913 6914
spec 71 1 204
spec 70 51 6916
spec 6915 5 6917
subst 6903 6904 6861 6912 6918
refl 6871
law 6920
subst 6902 6870 6861 6919 6921
subst 6875 6876 6862 6900 6922
* 6857 1
+ 56 1612
= 6924 6925
spec 77 1 204
spec 76 125 6927
spec 6926 5942 6928
subst 6860 6871 6862 6923 6929
subst 6860 6862 6854 6869 6930
* 5946 6
* 6857 95
= 6933 6924
= 95 1
= 25 42
spec 15 5 204
spec 6936 51 6937
+ 17 51
= 1 6939
= 6939 1
+ 17 0
s 6942
= 6943 106
add0 5
law 6945
refl 5990
law 6947
subst 6944 5989 5 6946 6948
addS 5 0
law 6950
subst 6941 5990 6 6949 6951
refl 5984
law 6953
subst 6940 5984 6 6952 6954
subst 6935 5984 5942 6938 6955
refl 6932
law 6957
subst 6934 6 5942 6956 6958
spec 6273 1 6274
subst 6848 126 5946 6960 6850
subst 6831 6932 6856 6959 6961
subst 6831 6856 6854 6931 6962
subst 6855 6828 6854 6963 6850
+ 5926 6861
+ 1589 162
+ 6966 6863
= 6967 1
+ 61 125
+ 1 6969
+ 144 6970
+ 148 162
+ 5 6972
+ 1589 6973
= 6974 1
+ 144 6969
+ 1 6976
+ 1589 6972
+ 5 6978
= 6979 8
+ 1589 6791
+ 148 1707
= 6981 6982
+ 1629 8
+ 5 6161
= 6984 6985
all 6986
spec 34 144 204
spec 6987 61 6988
spec 6983 125 6989
refl 6977
law 6991
subst 6980 6976 6853 6990 6992
+ 5 1707
= 5931 6994
spec 6987 1 6988
spec 6995 6969 6996
subst 6975 6977 6854 6993 6997
+ 125 6861
+ 144 6999
+ 162 6863
+ 1589 7001
= 7002 1707
= 7001 1
+ 125 61
+ 1 7005
+ 162 148
+ 5 7007
= 7008 8
spec 6273 61 6274
refl 7006
law 7011
subst 7009 7005 6969 7010 7012
spec 6185 1 6186
spec 6075 61 7014
subst 7004 7006 6970 7013 7015
refl 7000
law 7017
subst 7003 6999 6970 7016 7018
+ 6966 1
+ 1589 5850
= 7020 7021
+ 1630 1
= 7023 6984
all 7024
spec 23 144 204
spec 7025 125 7026
spec 7022 6861 7027
subst 6968 7000 6971 7019 7028
subst 6968 6971 6854 6998 7029
+ 5926 6785
+ 6966 6798
= 7032 7020
= 6798 1
= 6798 56
subst 7035 6 5942 6956 6803
subst 7034 6870 6861 6919 7036
refl 7031
law 7038
subst 7033 6785 6861 7037 7039
= 6826 6812
= 6409 1
= 6409 1612
subst 7043 6 5942 6956 6844
subst 7042 5943 5926 6897 7044
refl 6809
law 7046
subst 7041 5887 5926 7045 7047
subst 6827 7031 6965 7040 7048
subst 6827 6965 6854 7030 7049
subst 6827 6854 6828 6964 7050
subst 6827 6828 6810 6852 7051
mp 6811 6825 7052
mp 6786 6808 7053
mp 142 204 7054
intro 7055
gen 7056
mp 129 204 7057
intro 7058
dne 7059
intro 7060
intro 7061
gen 7062
gen 7063
gen 7064
mp 138 6784 7065
intro 7066
+ 5 106
= 7068 0
= 106 0
imp 7069 7070
imp 122 7071
all 7072
= 5987 0
= 0 0
imp 7074 7075
ind 122
refl 0
law 7078
intro 7079
mp 7076 7077 7080
= 9 0
nz 8
law 7083
s 18
= 7085 1
+ 17 6
= 1 7087
addS 5 1
law 7089
refl 7068
law 7091
subst 7088 7068 9 7090 7092
subst 7086 7068 0 204 7093
mp 7082 7084 7094
intro 7095
dne 7096
intro 7097
intro 7098
gen 7099
mp 7073 7081 7100
gen 7101
mp 124 7067 7102
intro 7103
= 96 5
imp 7105 86
all 7106
imp 7107 86
imp 7108 86
= 8 95
imp 7110 86
all 7111
imp 7112 86
imp 7109 7113
all 7114
imp 119 7115
all 7116
imp 89 86
imp 121 86
all 7119
imp 7120 86
imp 7118 7121
all 7122
ind 119
spec 89 1 204
mp 89 204 7125
intro 7126
dne 7127
intro 7128
gen 7129
mp 7123 7124 7130
= 25 6816
imp 7132 86
all 7133
imp 7134 86
s 162
= 8 7136
imp 7137 86
all 7138
imp 7139 86
= 8 125
imp 7141 86
all 7142
imp 7143 86
spec 102 1 204
spec 101 17 7145
= 126 5
imp 7147 86
all 7148
imp 7149 86
imp 7150 86
spec 6750 1 204
+ 6816 1
= 7153 17
imp 7154 86
all 7155
imp 7156 86
+ 7136 1
= 7158 5
imp 7159 86
all 7160
imp 7161 86
= 7158 6
imp 7163 86
all 7164
imp 7165 86
imp 6744 7166
spec 102 17 204
spec 7167 1 7168
mp 7150 7169 204
subst 7162 106 5 6310 7170
mp 7157 204 7171
intro 7172
mp 7151 7152 7173
mp 7144 7146 7174
subst 7140 106 5 6310 7175
mp 7135 204 7176
intro 7177
gen 7178
mp 109 5864 7179
intro 7180
dne 7181
mp 7113 204 7182
intro 7183
= 8 6816
imp 7185 86
all 7186
imp 7187 86
spec 89 6 204
subst 7188 0 1 6329 7189
mp 7113 204 7190
intro 7191
mp 105 7184 7192
intro 7193
dne 7194
intro 7195
gen 7196
intro 7197
gen 7198
mp 7117 7131 7199
mp 120 7104 7200
intro 7201
imp 7070 86
= 6 106
imp 7204 86
all 7205
imp 7206 86
imp 7203 7207
imp 111 7208
all 7209
imp 7075 86
= 0 106
imp 7212 86
all 7213
imp 7214 86
imp 7211 7215
ind 111
mp 7075 204 7079
intro 7218
dne 7219
intro 7220
mp 7216 7217 7221
= 106 106
spec 7205 1 204
mp 7223 7224 6312
intro 7225
intro 7226
intro 7227
gen 7228
mp 7210 7222 7229
mp 112 7202 7230
intro 7231
= 7153 95
imp 7233 86
all 7234
imp 7235 86
spec 7234 1 204
+ 6816 5
= 7238 106
+ 125 5
= 1 7240
refl 25
law 7242
subst 7241 25 5 204 7243
subst 6307 5 25 7244 6309
= 7238 1
+ 51 42
s 25
s 7240
= 1 7249
= 7249 1
+ 42 51
+ 5 125
+ 7253 51
= 7254 1
+ 1 6858
+ 5 5940
+ 51 8
= 7257 7258
spec 34 1 204
spec 33 51 7260
spec 7259 17 7261
+ 1 6939
+ 125 51
+ 5 7264
= 7265 8
spec 5947 51 5948
refl 7263
law 7268
subst 7266 6939 6858 7267 7269
+ 7253 1
+ 5 126
= 7271 7272
spec 22 17 6867
spec 7273 51 7274
subst 7255 7263 7256 7270 7275
subst 7255 7256 7247 7262 7276
s 42
= 1 7254
+ 42 0
s 7280
+ 7253 0
s 7282
= 7283 106
add0 42
law 7285
refl 7281
law 7287
subst 7284 7280 42 7286 7288
addS 42 0
law 7290
subst 7255 7281 7278 7289 7291
refl 7252
law 7293
subst 7279 7252 7278 7292 7294
= 7249 106
spec 5947 1 5948
refl 7248
law 7298
subst 7296 25 42 7297 7299
subst 7251 7278 7252 7295 7300
subst 7251 7252 7247 7277 7301
subst 7250 7248 7247 7302 7299
+ 6858 1
+ 51 125
+ 7305 5
= 7306 1
+ 51 25
+ 51 7240
= 7309 5940
refl 7308
law 7311
subst 7310 25 42 7297 7312
+ 7305 1
+ 51 126
= 7314 7315
+ 5942 1
= 7317 7258
all 7318
spec 23 51 204
spec 7319 17 7320
spec 7316 1 7321
subst 7307 7308 7247 7313 7322
= 7238 13
= 6816 1
= 1 7264
= 7264 1
s 6332
= 7328 106
add0 17
law 7330
refl 6943
law 7332
subst 7329 6942 17 7331 7333
addS 17 0
law 7335
subst 7327 6943 95 7334 7336
refl 6939
law 7338
subst 7326 6939 95 7337 7339
subst 7325 6939 6858 7267 7340
refl 96
law 7342
subst 7324 95 6858 7341 7343
subst 7246 7304 7247 7323 7344
subst 7246 7247 7248 7303 7345
subst 7239 25 5 7245 7346
mp 97 7237 7347
intro 7348
mp 7236 204 7349
intro 7350
gen 7351
mp 93 204 7352
intro 7353
dne 7354
intro 7355
gen 7356
gen 7357
mp 103 7232 7358
intro 7359
spec 87 1 204
spec 3 1 204
mp 3 7361 7362
intro 7363
gen 7364
mp 90 7360 7365
intro 7366
* 66 106
* 17 132
= 7368 7369
imp 81 7370
all 7371
* 56 0
* 5 4665
= 7373 7374
ind 81
* 66 0
= 7377 1
= 0 1
* 5 0
* 17 0
= 7381 67
= 1 7380
mul0 1
law 7384
refl 4665
law 7386
subst 7383 4665 0 7385 7387
refl 7380
law 7389
subst 7382 0 4665 7388 7390
= 1 7381
mul0 5
law 7393
subst 7392 7380 0 7394 7390
subst 7379 7380 7374 7391 7395
mul0 56
law 7397
subst 7378 0 7374 7396 7398
mp 7375 7376 7399
* 327 6
= 7401 1
+ 79 66
* 327 5
+ 7404 327
= 7405 1
+ 80 66
* 125 66
+ 7408 327
= 7409 1
+ 56 5
* 17 7411
+ 66 17
* 125 7413
= 7414 187
= 1 6832
mulS 5 1
law 7417
refl 132
law 7419
subst 7416 132 7411 7418 7420
refl 7412
law 7422
subst 7415 7411 132 7421 7423
= 1 7414
+ 66 1
* 125 7426
+ 7408 187
= 7427 7428
spec 5973 56 5974
spec 7429 5 7430
subst 7425 7412 7407 7431 7423
subst 7410 7412 7369 7424 7432
+ 1 327
= 7405 7434
refl 7403
law 7436
subst 7435 79 80 204 7437
subst 7406 7407 7369 7433 7438
mulS 66 1
law 7440
subst 7402 7403 7369 7439 7441
intro 7442
gen 7443
mp 7372 7400 7444
gen 7445
gen 7446
mp 84 7367 7447
intro 7448
+ 125 17
* 7450 5
= 7451 1
* 1 18
* 5 7450
= 7454 1
+ 145 61
+ 144 148
= 7457 1
+ 67 61
+ 191 148
+ 191 1
= 7460 7461
spec 63 1 204
spec 62 5 7463
refl 7459
law 7465
subst 7462 61 56 7464 7466
= 7457 6907
spec 62 17 7463
refl 7456
law 7470
subst 7468 145 67 7469 7471
subst 7458 7459 74 7467 7472
* 5 126
+ 144 56
= 7474 7475
spec 70 17 6916
spec 7476 5 7477
subst 7455 7456 74 7473 7478
* 7450 1
* 1 7450
= 7480 7481
spec 63 18 204
spec 7482 1 7483
subst 7452 7453 74 7479 7484
gen 7485
gen 7486
gen 7487
mp 78 7449 7488
intro 7489
* 17 7068
+ 66 131
= 7491 7492
imp 69 7493
all 7494
* 5 5987
+ 56 7380
= 7496 7497
ind 69
* 17 5989
= 7500 1
= 66 1
+ 56 0
+ 66 0
= 7504 7426
refl 7503
law 7506
subst 7505 0 7380 7395 7507
= 1 7504
add0 56
law 7510
subst 7509 7503 56 7511 7507
subst 7502 7503 7497 7508 7512
= 7500 67
refl 7496
law 7515
subst 7514 5987 1 5993 7516
subst 7501 56 7497 7513 7517
mp 7498 7499 7518
* 125 7087
= 7520 1
* 17 9
* 125 7085
= 7523 1
+ 65 17
* 125 18
+ 7526 125
= 7527 1
+ 68 17
+ 327 191
+ 7530 125
= 7531 1
+ 67 17
+ 66 7533
+ 191 125
+ 327 7535
+ 327 1
= 7536 7537
mulS 17 1
law 7539
subst 6755 131 7533 7540 6005
refl 7534
law 7542
subst 7538 7533 131 7541 7543
+ 7530 1
+ 327 7461
= 7545 7546
+ 4091 5
+ 7548 1
+ 4091 8
= 7549 7550
all 7551
spec 23 66 204
spec 7552 67 7553
spec 7547 17 7554
subst 7532 7534 7492 7544 7555
= 7527 5946
refl 7525
law 7558
subst 7557 65 68 204 7559
subst 7528 7529 7492 7556 7560
mulS 17 8
law 7562
subst 7524 7525 7492 7561 7563
= 7520 187
refl 7491
law 7566
subst 7565 7068 9 7090 7567
subst 7521 7522 7492 7564 7568
intro 7569
gen 7570
mp 7495 7519 7571
gen 7572
gen 7573
mp 72 7490 7574
intro 7575
* 106 5
= 132 7577
imp 62 7578
all 7579
= 4665 48
ind 62
= 7380 1
* 0 5
= 1 7584
spec 49 1 204
refl 48
law 7587
subst 7585 48 0 7586 7588
subst 7583 0 48 7589 7385
mp 7581 7582 7590
= 6832 1
= 7413 1
+ 61 5
* 6 17
= 1 7595
spec 59 1 204
spec 58 5 7597
refl 7577
law 7599
subst 7596 7577 7594 7598 7600
= 7413 42
refl 7411
law 7603
subst 7602 56 61 204 7604
subst 7593 7594 7577 7601 7605
subst 7592 7411 7577 7606 7418
intro 7607
gen 7608
mp 7580 7591 7609
gen 7610
mp 64 7576 7611
intro 7612
* 6 106
+ 132 106
= 7614 7615
imp 58 7616
all 7617
* 106 0
+ 4665 0
= 7619 7620
ind 58
* 6 0
= 7623 1
+ 7380 0
= 1 7625
add0 4665
law 7627
refl 7620
law 7629
subst 7626 7620 4665 7628 7630
subst 7379 4665 7620 7631 7388
mul0 106
law 7633
subst 7624 0 7620 7632 7634
mp 7621 7622 7635
* 95 6
= 7637 1
+ 55 6
* 95 5
+ 7640 95
= 7641 1
+ 57 6
+ 66 5
+ 7644 95
= 7645 1
+ 57 5
s 7647
+ 7644 17
s 7649
= 7650 1
+ 7411 1
s 7652
+ 7413 5
s 7654
= 7655 1
+ 7411 106
+ 7413 6
+ 1 6
= 7658 7659
refl 7657
law 7661
subst 7660 7411 132 7421 7662
= 1 7658
addS 7411 1
law 7665
subst 7664 7657 7653 7666 7662
subst 7656 7657 7615 7663 7667
= 7650 106
+ 7644 1
+ 7426 5
= 7670 7671
+ 327 5
+ 7673 1
+ 7537 5
= 7674 7675
all 7676
spec 29 56 204
spec 7677 1 7678
spec 7672 5 7679
refl 7648
law 7681
subst 7669 7647 7652 7680 7682
subst 7651 7653 7615 7668 7683
addS 57 5
law 7685
subst 7646 7648 7615 7684 7686
+ 1 95
= 7641 7688
refl 7639
law 7690
subst 7689 55 57 204 7691
subst 7642 7643 7615 7687 7692
mulS 6 1
law 7694
subst 7638 7639 7615 7693 7695
intro 7696
gen 7697
mp 7618 7636 7698
gen 7699
mp 60 7613 7700
intro 7701
= 6905 1
+ 4665 1
+ 7380 5
= 7705 1
= 7705 13
refl 7704
law 7708
subst 7707 4665 0 7385 7709
subst 7706 2 1 7362 7710
mulS 1 0
law 7712
subst 7703 7704 1 7711 7713
gen 7714
mp 54 7702 7715
intro 7716
* 0 106
= 7718 0
imp 49 7719
all 7720
* 0 0
= 7722 0
ind 49
mul0 0
law 7725
mp 7723 7724 7726
* 0 6
= 7728 1
+ 48 0
+ 7584 0
= 7731 1
add0 48
law 7733
subst 7732 48 0 204 7734
mulS 0 1
law 7736
subst 7729 7730 0 7735 7737
intro 7738
gen 7739
mp 7721 7727 7740
mp 50 7717 7741
intro 7742
= 126 25
imp 7744 142
= 5850 8
imp 7746 6400
all 7747
spec 40 17 204
spec 7748 5 7749
spec 7745 1 7750
= 7240 1
= 7253 1
spec 14 5 5982
subst 7753 13 8 7754 204
subst 7752 42 8 7755 7297
mp 36 7751 7756
intro 7757
gen 7758
gen 7759
gen 7760
mp 47 7743 7761
intro 7762
+ 17 106
= 7764 7068
imp 7765 37
imp 38 7766
all 7767
= 5989 5987
imp 7769 151
ind 38
= 17 1
= 6942 1
subst 7773 5987 1 5993 204
= 1 6942
refl 5989
law 7776
subst 7775 5989 5 6946 7777
subst 7772 5989 1 7774 7778
intro 7779
mp 7770 7771 7780
= 7248 9
inj 25 8
law 7783
+ 125 6
= 7785 1
subst 7786 7068 9 7090 204
= 1 7785
addS 17 1
law 7789
refl 7764
law 7791
subst 7788 7764 7248 7790 7792
subst 7251 7764 9 7787 7793
mp 7782 7784 7794
mp 36 204 7795
intro 7796
intro 7797
gen 7798
mp 7768 7781 7799
gen 7800
gen 7801
mp 41 7763 7802
intro 7803
+ 125 18
= 7805 1
+ 7450 5
= 7807 1
+ 5 17
+ 7809 1
+ 17 125
+ 7811 1
+ 17 126
= 7812 7813
+ 7240 1
+ 125 8
= 7815 7816
all 7817
spec 23 5 204
spec 7818 17 7819
spec 7814 1 7820
= 7807 13
spec 5947 5 5948
refl 19
law 7824
subst 7822 18 7809 7823 7825
subst 7808 7810 31 7821 7826
= 1 7807
+ 7450 1
+ 125 25
= 7829 7830
+ 6829 1
= 7832 6073
all 7833
spec 23 17 204
spec 7834 5 7835
spec 7831 1 7836
subst 7828 19 20 7837 7825
subst 7806 19 31 7827 7838
gen 7839
gen 7840
gen 7841
mp 35 7804 7842
intro 7843
+ 17 13
+ 7240 17
= 1 7846
spec 7834 1 7835
spec 7817 5 7848
refl 26
law 7850
subst 7847 26 7845 7849 7851
= 7805 126
spec 6936 1 6937
refl 20
law 7855
subst 7853 8 13 7854 7856
subst 7806 7845 26 7852 7857
subst 7808 20 26 7858 7837
gen 7859
gen 7860
gen 7861
mp 30 7844 7862
intro 7863
+ 18 106
+ 17 7068
= 7865 7866
imp 21 7867
all 7868
+ 8 0
+ 5 5987
= 7870 7871
ind 21
+ 18 0
= 7874 1
= 18 25
= 1 5989
refl 5987
law 7878
subst 7877 5987 1 5993 7879
refl 8
law 7881
subst 7876 1 5987 7880 7882
add0 8
law 7884
subst 7875 8 7871 7883 7885
mp 7872 7873 7886
+ 7450 6
= 7888 1
s 19
s 7807
= 7891 1
s 20
s 7805
= 7894 1
+ 17 9
+ 125 7085
= 7897 126
refl 7896
law 7899
subst 7898 9 7068 7093 7900
= 1 7897
addS 17 8
law 7903
subst 7902 7896 7893 7904 7900
subst 7895 7896 7866 7901 7905
= 7891 106
refl 7890
law 7908
subst 7907 19 20 204 7909
subst 7892 7893 7866 7906 7910
addS 18 1
law 7912
subst 7889 7890 7866 7911 7913
intro 7914
gen 7915
mp 7869 7887 7916
gen 7917
gen 7918
mp 24 7864 7919
intro 7920
+ 106 5
= 7068 7922
imp 14 7923
all 7924
= 5987 2
ind 14
= 5989 1
+ 0 5
= 1 7929
refl 2
law 7931
subst 7930 2 1 7362 7932
subst 7928 1 2 7933 5993
mp 7926 7927 7934
= 7087 1
s 13
+ 6 17
= 1 7938
spec 11 1 204
spec 10 5 7940
refl 7922
law 7942
subst 7939 7922 7937 7941 7943
= 7085 106
refl 9
law 7946
subst 7945 8 13 204 7947
subst 7086 7937 7922 7944 7948
subst 7936 9 7922 7949 7090
intro 7950
gen 7951
mp 7925 7935 7952
gen 7953
mp 16 7921 7954
intro 7955
+ 6 106
s 7068
= 7957 7958
imp 10 7959
all 7960
+ 106 0
= 7962 5988
ind 10
+ 6 0
= 7965 1
subst 7204 1 5987 7880 6312
add0 106
law 7968
subst 7966 106 5988 7967 7969
mp 7963 7964 7970
+ 95 6
= 7972 1
s 7
+ 95 5
s 7975
= 7976 1
s 9
s 7085
= 7979 106
refl 7978
law 7981
subst 7980 9 7068 7093 7982
= 7976 106
refl 7974
law 7985
subst 7984 7 9 204 7986
subst 7977 7978 7958 7983 7987
addS 6 1
law 7989
subst 7973 7974 7958 7988 7990
intro 7991
gen 7992
mp 7961 7971 7993
gen 7994
mp 12 7956 7995
intro 7996
+ 0 106
= 7998 106
imp 3 7999
all 8000
+ 0 0
= 8002 0
ind 3
add0 0
law 8005
mp 8003 8004 8006
+ 0 6
= 8008 1
s 2
s 7929
= 8011 106
refl 8010
law 8013
subst 8012 2 1 204 8014
addS 0 1
law 8016
subst 8009 8010 106 8015 8017
intro 8018
gen 8019
mp 8001 8007 8020
mp 4 7997 8021"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 + ((n3 * n6) + (n2 * n7))) = (n1 + ((n2 * n6) + (n3 * n7)))) → ((((n2 + 0) = (n3 + 0)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((n4 + (0 + ((n7 * n8) + (n6 * n9)))) = (n5 + (0 + ((n6 * n8) + (n7 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((n2 * n4) + (n3 * n5)) + (0 + ((n1 * n8) + (n0 * n9)))) = (((n3 * n4) + (n2 * n5)) + (0 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((((n2 * n4) + (n3 * n5)) + (0 + ((n1 * n8) + (n0 * n9)))) = (((n3 * n4) + (n2 * n5)) + (0 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n4 + (0 + ((n7 * n8) + (n6 * n9)))) = (n5 + (0 + ((n6 * n8) + (n7 * n9))))) → False)) → False) → False)) → False)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 + ((n3 * n6) + (n2 * n7))) = (n1 + ((n2 * n6) + (n3 * n7)))) → ((((n2 + 0) = (n3 + 0)) → False) → (((∃ n8 : Nat, (∃ n9 : Nat, ((n4 + (0 + ((n7 * n8) + (n6 * n9)))) = (n5 + (0 + ((n6 * n8) + (n7 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((((n2 * n4) + (n3 * n5)) + (0 + ((n1 * n8) + (n0 * n9)))) = (((n3 * n4) + (n2 * n5)) + (0 + ((n0 * n8) + (n1 * n9)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((((n2 * n4) + (n3 * n5)) + (0 + ((n1 * n8) + (n0 * n9)))) = (((n3 * n4) + (n2 * n5)) + (0 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n4 + (0 + ((n7 * n8) + (n6 * n9)))) = (n5 + (0 + ((n6 * n8) + (n7 * n9))))))))))))))))))) :=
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
