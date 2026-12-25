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
v n2
* 16 2
v n3
* 18 5
+ 17 19
+ 15 20
+ 4 21
* 18 2
* 16 5
+ 23 24
+ 15 25
+ 1 26
= 22 27
bot
imp 28 29
all 30
imp 31 29
imp 32 29
all 33
imp 34 29
* 0 4
* 9 1
+ 36 37
v n8
* 39 2
v n9
* 41 5
+ 40 42
+ 15 43
+ 38 44
* 9 4
* 0 1
+ 46 47
* 41 2
* 39 5
+ 49 50
+ 15 51
+ 48 52
= 45 53
imp 54 29
all 55
imp 56 29
imp 57 29
all 58
imp 59 29
imp 35 60
imp 14 61
all 62
all 63
all 64
all 65
all 66
all 67
all 68
all 69"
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
v n5
* 125 1
+ 66 159
+ 0 160
+ 158 161
v n4
* 125 5
+ 164 67
+ 0 165
+ 163 166
= 162 167
imp 168 86
all 169
imp 170 86
imp 171 86
all 172
hyp
v n8
v n6
* 175 176
v n7
* 178 158
+ 177 179
v n9
* 181 5
v n10
* 183 1
+ 182 184
+ 0 185
+ 180 186
* 178 176
* 175 158
+ 188 189
* 183 5
* 181 1
+ 191 192
+ 0 193
+ 190 194
= 187 195
imp 196 86
all 197
imp 198 86
imp 199 86
all 200
imp 201 86
* 181 178
+ 203 177
v n11
* 205 1
+ 191 206
+ 0 207
+ 204 208
* 175 178
* 181 176
+ 210 211
* 205 5
+ 213 184
+ 0 214
+ 212 215
= 209 216
imp 217 86
all 218
imp 219 86
imp 220 86
all 221
imp 222 86
* 181 17
+ 224 184
+ 0 225
+ 180 226
* 183 17
+ 228 192
+ 0 229
+ 190 230
= 227 231
imp 232 86
all 233
imp 234 86
spec 221 5 174
* 176 163
+ 179 237
* 175 5
+ 239 192
+ 0 240
+ 238 241
* 176 158
* 178 163
+ 243 244
* 175 1
+ 182 246
+ 0 247
+ 245 248
= 242 249
spec 233 1 174
* 176 125
* 178 17
+ 252 253
+ 181 254
* 255 1
* 178 125
* 176 17
+ 257 258
+ 175 259
* 260 5
+ 256 261
* 162 178
* 167 176
+ 263 264
+ 262 265
* 260 1
* 255 5
+ 267 268
* 167 178
* 162 176
+ 270 271
+ 269 272
= 266 273
+ 242 273
+ 249 273
= 275 276
+ 224 191
+ 0 278
+ 180 279
+ 280 1
+ 228 182
+ 0 282
+ 190 283
+ 284 1
= 281 285
= 280 284
imp 286 287
* 183 125
* 205 17
+ 289 290
+ 0 291
+ 204 292
+ 293 1
= 294 8
= 293 5
imp 295 296
all 297
spec 40 242 174
spec 298 249 299
spec 288 273 300
mp 277 301 174
intro 302
* 175 163
+ 304 257
+ 181 305
* 306 5
* 175 125
+ 244 308
+ 183 309
* 310 17
+ 307 311
* 163 17
+ 313 164
+ 0 314
+ 158 315
* 316 175
* 125 17
* 163 5
+ 318 319
+ 0 320
+ 176 321
* 322 178
+ 317 323
+ 312 324
+ 280 325
= 326 1
+ 249 266
+ 284 325
= 285 329
* 310 5
* 306 17
+ 331 332
* 322 175
* 316 178
+ 334 335
+ 333 336
= 1 337
refl 266
law 339
subst 338 266 273 174 340
refl 276
law 342
subst 330 273 266 341 343
* 17 176
* 1 345
* 17 178
* 1 347
* 125 176
* 1 349
* 125 178
* 1 351
* 1 175
* 1 181
* 5 345
* 5 347
* 5 349
* 5 351
* 5 175
* 5 181
* 163 176
* 163 178
* 158 176
* 158 178
+ 363 364
+ 362 365
+ 361 366
+ 360 367
+ 359 368
+ 358 369
+ 357 370
+ 356 371
+ 355 372
+ 354 373
+ 353 374
+ 352 375
+ 350 376
+ 348 377
+ 346 378
+ 284 337
= 1 380
= 380 1
+ 362 363
+ 360 383
+ 353 384
+ 361 364
+ 359 386
+ 358 387
+ 357 388
+ 356 389
+ 355 390
+ 354 391
+ 352 392
+ 350 393
+ 348 394
+ 346 395
+ 385 396
* 17 183
* 158 175
* 176 178
+ 399 400
+ 398 401
+ 360 402
* 125 175
* 5 404
* 5 362
* 163 175
* 5 407
* 5 183
* 17 351
* 17 404
* 17 362
* 17 407
* 17 181
* 176 175
+ 364 415
+ 414 416
+ 413 417
+ 412 418
+ 411 419
+ 410 420
+ 409 421
+ 408 422
+ 406 423
+ 405 424
+ 358 425
+ 403 426
= 427 1
+ 352 374
+ 350 429
+ 348 430
+ 346 431
+ 353 432
+ 400 415
+ 399 434
+ 364 435
+ 398 436
+ 414 437
+ 413 438
+ 412 439
+ 411 440
+ 410 441
+ 409 442
+ 408 443
+ 406 444
+ 405 445
+ 358 446
+ 360 447
= 448 1
+ 353 431
+ 346 450
+ 360 446
+ 358 452
+ 358 1
= 453 454
= 452 1
+ 353 430
+ 348 457
+ 360 445
+ 405 459
+ 405 1
= 460 461
= 459 1
+ 353 429
+ 350 464
+ 360 444
+ 406 466
+ 406 1
= 467 468
+ 408 1
+ 360 470
+ 360 1
+ 408 472
= 471 473
+ 398 8
+ 398 1
+ 5 476
= 475 477
all 478
spec 34 353 174
spec 479 352 480
spec 474 374 481
refl 465
law 483
subst 469 464 376 482 484
+ 360 468
+ 406 472
= 486 487
spec 479 350 480
spec 488 429 489
subst 463 465 377 485 490
refl 458
law 492
subst 462 457 377 491 493
+ 360 461
+ 405 472
= 495 496
spec 479 348 480
spec 497 430 498
subst 456 458 378 494 499
refl 451
law 501
subst 455 450 378 500 502
+ 360 454
+ 358 472
= 504 505
spec 479 346 480
spec 506 431 507
subst 449 451 379 503 508
+ 384 396
+ 353 510
+ 402 426
+ 360 512
= 513 472
= 512 1
+ 359 367
+ 358 516
+ 357 517
+ 356 518
+ 355 519
+ 354 520
+ 352 521
+ 350 522
+ 348 523
+ 346 524
+ 360 525
+ 414 436
+ 413 527
+ 412 528
+ 411 529
+ 410 530
+ 409 531
+ 408 532
+ 406 533
+ 405 534
+ 358 535
+ 398 536
= 537 1
+ 360 524
+ 346 539
+ 398 535
+ 358 541
= 542 454
= 541 1
+ 360 523
+ 348 545
+ 398 534
+ 405 547
= 548 461
= 547 1
+ 360 522
+ 350 551
+ 398 533
+ 406 553
= 554 468
= 553 1
+ 360 521
+ 352 557
+ 398 532
+ 408 559
= 560 470
= 559 1
+ 360 520
+ 354 563
+ 398 531
+ 409 565
+ 409 1
= 566 567
= 565 1
+ 360 519
+ 355 570
+ 398 530
+ 410 572
+ 410 1
= 573 574
= 572 1
+ 360 518
+ 356 577
+ 398 529
+ 411 579
+ 411 1
= 580 581
= 579 1
+ 360 517
+ 357 584
+ 398 528
+ 412 586
+ 412 1
= 587 588
= 586 1
+ 360 516
+ 358 591
+ 398 527
+ 413 593
+ 413 1
= 594 595
+ 414 1
+ 398 597
+ 414 476
= 598 599
* 125 205
+ 601 8
+ 601 1
+ 5 603
= 602 604
all 605
spec 34 360 174
spec 606 359 607
spec 600 367 608
refl 592
law 610
subst 596 591 369 609 611
+ 398 595
+ 413 476
= 613 614
spec 606 358 607
spec 615 516 616
subst 590 592 370 612 617
refl 585
law 619
subst 589 584 370 618 620
+ 398 588
+ 412 476
= 622 623
spec 606 357 607
spec 624 517 625
subst 583 585 371 621 626
refl 578
law 628
subst 582 577 371 627 629
+ 398 581
+ 411 476
= 631 632
spec 606 356 607
spec 633 518 634
subst 576 578 372 630 635
refl 571
law 637
subst 575 570 372 636 638
+ 398 574
+ 410 476
= 640 641
spec 606 355 607
spec 642 519 643
subst 569 571 373 639 644
refl 564
law 646
subst 568 563 373 645 647
+ 398 567
+ 409 476
= 649 650
spec 606 354 607
spec 651 520 652
subst 562 564 374 648 653
refl 558
law 655
subst 561 557 374 654 656
+ 398 470
+ 408 476
= 658 659
spec 606 352 607
spec 660 521 661
subst 556 558 429 657 662
refl 552
law 664
subst 555 551 429 663 665
+ 398 468
+ 406 476
= 667 668
spec 606 350 607
spec 669 522 670
subst 550 552 430 666 671
refl 546
law 673
subst 549 545 430 672 674
+ 398 461
+ 405 476
= 676 677
spec 606 348 607
spec 678 523 679
subst 544 546 431 675 680
refl 540
law 682
subst 543 539 431 681 683
+ 398 454
+ 358 476
= 685 686
spec 606 346 607
spec 687 524 688
subst 538 540 432 684 689
+ 383 396
+ 360 691
+ 401 426
+ 398 693
= 694 476
= 693 1
+ 361 365
+ 359 697
+ 358 698
+ 357 699
+ 356 700
+ 355 701
+ 354 702
+ 352 703
+ 350 704
+ 348 705
+ 346 706
+ 362 707
+ 364 434
+ 414 709
+ 413 710
+ 412 711
+ 411 712
+ 410 713
+ 409 714
+ 408 715
+ 406 716
+ 405 717
+ 358 718
+ 399 719
= 720 1
+ 362 706
+ 346 722
+ 399 718
+ 358 724
= 725 454
= 724 1
+ 362 705
+ 348 728
+ 399 717
+ 405 730
= 731 461
= 730 1
+ 362 704
+ 350 734
+ 399 716
+ 406 736
= 737 468
= 736 1
+ 362 703
+ 352 740
+ 399 715
+ 408 742
= 743 470
= 742 1
+ 362 702
+ 354 746
+ 399 714
+ 409 748
= 749 567
= 748 1
+ 362 701
+ 355 752
+ 399 713
+ 410 754
= 755 574
= 754 1
+ 362 700
+ 356 758
+ 399 712
+ 411 760
= 761 581
= 760 1
+ 362 699
+ 357 764
+ 399 711
+ 412 766
= 767 588
= 766 1
+ 362 698
+ 358 770
+ 399 710
+ 413 772
= 773 595
= 772 1
+ 362 697
+ 359 776
+ 399 709
+ 414 778
= 779 597
+ 364 1
+ 399 781
+ 399 1
+ 364 783
= 782 784
* 176 181
+ 786 8
+ 786 1
+ 5 788
= 787 789
all 790
spec 34 362 174
spec 791 361 792
spec 785 365 793
refl 777
law 795
subst 780 776 367 794 796
+ 399 597
+ 414 783
= 798 799
spec 791 359 792
spec 800 697 801
subst 775 777 516 797 802
refl 771
law 804
subst 774 770 516 803 805
+ 399 595
+ 413 783
= 807 808
spec 791 358 792
spec 809 698 810
subst 769 771 517 806 811
refl 765
law 813
subst 768 764 517 812 814
+ 399 588
+ 412 783
= 816 817
spec 791 357 792
spec 818 699 819
subst 763 765 518 815 820
refl 759
law 822
subst 762 758 518 821 823
+ 399 581
+ 411 783
= 825 826
spec 791 356 792
spec 827 700 828
subst 757 759 519 824 829
refl 753
law 831
subst 756 752 519 830 832
+ 399 574
+ 410 783
= 834 835
spec 791 355 792
spec 836 701 837
subst 751 753 520 833 838
refl 747
law 840
subst 750 746 520 839 841
+ 399 567
+ 409 783
= 843 844
spec 791 354 792
spec 845 702 846
subst 745 747 521 842 847
refl 741
law 849
subst 744 740 521 848 850
+ 399 470
+ 408 783
= 852 853
spec 791 352 792
spec 854 703 855
subst 739 741 522 851 856
refl 735
law 858
subst 738 734 522 857 859
+ 399 468
+ 406 783
= 861 862
spec 791 350 792
spec 863 704 864
subst 733 735 523 860 865
refl 729
law 867
subst 732 728 523 866 868
+ 399 461
+ 405 783
= 870 871
spec 791 348 792
spec 872 705 873
subst 727 729 524 869 874
refl 723
law 876
subst 726 722 524 875 877
+ 399 454
+ 358 783
= 879 880
spec 791 346 792
spec 881 706 882
subst 721 723 525 878 883
+ 363 396
+ 362 885
+ 400 426
+ 399 887
= 888 783
= 887 1
+ 363 395
+ 346 891
+ 400 425
+ 358 893
= 894 454
= 893 1
+ 363 394
+ 348 897
+ 400 424
+ 405 899
= 900 461
= 899 1
+ 363 393
+ 350 903
+ 400 423
+ 406 905
= 906 468
= 905 1
+ 363 392
+ 352 909
+ 400 422
+ 408 911
= 912 470
= 911 1
+ 363 391
+ 354 915
+ 400 421
+ 409 917
= 918 567
= 917 1
+ 363 390
+ 355 921
+ 400 420
+ 410 923
= 924 574
= 923 1
+ 363 389
+ 356 927
+ 400 419
+ 411 929
= 930 581
= 929 1
+ 363 388
+ 357 933
+ 400 418
+ 412 935
= 936 588
= 935 1
+ 363 387
+ 358 939
+ 400 417
+ 413 941
= 942 595
= 941 1
+ 363 386
+ 359 945
+ 400 416
+ 414 947
= 948 597
+ 400 781
+ 400 1
+ 364 951
= 950 952
* 178 175
+ 954 8
+ 954 1
+ 5 956
= 955 957
all 958
spec 34 363 174
spec 959 361 960
spec 953 364 961
refl 946
law 963
subst 949 945 697 962 964
+ 400 597
+ 414 951
= 966 967
spec 959 359 960
spec 968 386 969
subst 944 946 698 965 970
refl 940
law 972
subst 943 939 698 971 973
+ 400 595
+ 413 951
= 975 976
spec 959 358 960
spec 977 387 978
subst 938 940 699 974 979
refl 934
law 981
subst 937 933 699 980 982
+ 400 588
+ 412 951
= 984 985
spec 959 357 960
spec 986 388 987
subst 932 934 700 983 988
refl 928
law 990
subst 931 927 700 989 991
+ 400 581
+ 411 951
= 993 994
spec 959 356 960
spec 995 389 996
subst 926 928 701 992 997
refl 922
law 999
subst 925 921 701 998 1000
+ 400 574
+ 410 951
= 1002 1003
spec 959 355 960
spec 1004 390 1005
subst 920 922 702 1001 1006
refl 916
law 1008
subst 919 915 702 1007 1009
+ 400 567
+ 409 951
= 1011 1012
spec 959 354 960
spec 1013 391 1014
subst 914 916 703 1010 1015
refl 910
law 1017
subst 913 909 703 1016 1018
+ 400 470
+ 408 951
= 1020 1021
spec 959 352 960
spec 1022 392 1023
subst 908 910 704 1019 1024
refl 904
law 1026
subst 907 903 704 1025 1027
+ 400 468
+ 406 951
= 1029 1030
spec 959 350 960
spec 1031 393 1032
subst 902 904 705 1028 1033
refl 898
law 1035
subst 901 897 705 1034 1036
+ 400 461
+ 405 951
= 1038 1039
spec 959 348 960
spec 1040 394 1041
subst 896 898 706 1037 1042
refl 892
law 1044
subst 895 891 706 1043 1045
+ 400 454
+ 358 951
= 1047 1048
spec 959 346 960
spec 1049 395 1050
subst 890 892 707 1046 1051
refl 886
law 1053
subst 889 885 707 1052 1054
+ 401 1
+ 399 951
= 1056 1057
+ 786 5
+ 1059 1
= 1060 787
all 1061
spec 23 362 174
spec 1062 363 1063
spec 1058 396 1064
subst 696 886 708 1055 1065
subst 696 708 525 884 1066
refl 692
law 1068
subst 695 691 525 1067 1069
+ 402 1
+ 398 1056
= 1071 1072
+ 601 5
+ 1074 1
= 1075 602
all 1076
spec 23 360 174
spec 1077 383 1078
spec 1073 396 1079
subst 515 692 526 1070 1080
subst 515 526 432 690 1081
refl 511
law 1083
subst 514 510 432 1082 1084
+ 403 1
+ 360 1071
= 1086 1087
+ 398 5
+ 1089 1
= 1090 475
all 1091
spec 23 353 174
spec 1092 384 1093
spec 1088 396 1094
subst 428 511 433 1085 1095
subst 428 433 379 509 1096
+ 385 266
+ 403 337
= 1099 1086
= 337 1
+ 358 359
+ 355 1102
+ 354 1103
+ 350 1104
+ 348 1105
+ 357 386
+ 356 1107
+ 352 1108
+ 346 1109
+ 1106 1110
+ 413 414
+ 410 1112
+ 409 1113
+ 406 1114
+ 405 1115
+ 412 416
+ 411 1117
+ 408 1118
+ 358 1119
+ 1116 1120
= 1121 1
+ 346 394
+ 348 1123
+ 405 454
+ 358 461
= 1125 1126
* 163 181
* 17 1128
+ 1129 8
+ 1129 1
+ 5 1131
= 1130 1132
all 1133
spec 34 348 174
spec 1134 346 1135
spec 1127 394 1136
+ 1105 1110
+ 348 1138
+ 1115 1120
+ 405 1140
= 1141 461
= 1140 1
+ 346 393
+ 350 1144
+ 406 454
+ 358 468
= 1146 1147
* 17 399
+ 1149 8
+ 1149 1
+ 5 1151
= 1150 1152
all 1153
spec 34 350 174
spec 1154 346 1155
spec 1148 393 1156
+ 1104 1110
+ 350 1158
+ 1114 1120
+ 406 1160
= 1161 468
= 1160 1
+ 352 391
+ 346 1164
+ 354 1165
+ 408 421
+ 358 1167
+ 409 1168
= 1169 1
+ 354 1164
+ 346 1171
+ 409 1167
+ 358 1173
= 1174 454
+ 409 470
+ 408 567
= 1176 1177
* 17 205
+ 1179 8
+ 1179 1
+ 5 1181
= 1180 1182
all 1183
spec 34 354 174
spec 1184 352 1185
spec 1178 391 1186
refl 1172
law 1188
subst 1175 1171 393 1187 1189
+ 409 454
+ 358 567
= 1191 1192
spec 1184 346 1185
spec 1193 1164 1194
subst 1170 1172 1144 1190 1195
+ 1103 1110
+ 354 1197
+ 1113 1120
+ 409 1199
= 1200 567
= 1199 1
+ 352 390
+ 346 1203
+ 355 1204
+ 408 420
+ 358 1206
+ 410 1207
= 1208 1
+ 355 1203
+ 346 1210
+ 410 1206
+ 358 1212
= 1213 454
+ 410 470
+ 408 574
= 1215 1216
* 125 407
+ 1218 8
+ 1218 1
+ 5 1220
= 1219 1221
all 1222
spec 34 355 174
spec 1223 352 1224
spec 1217 390 1225
refl 1211
law 1227
subst 1214 1210 1164 1226 1228
+ 410 454
+ 358 574
= 1230 1231
spec 1223 346 1224
spec 1232 1203 1233
subst 1209 1211 1165 1229 1234
+ 1102 1110
+ 355 1236
+ 1112 1120
+ 410 1238
= 1239 574
= 1238 1
+ 357 387
+ 356 1242
+ 352 1243
+ 346 1244
+ 358 1245
+ 412 417
+ 411 1247
+ 408 1248
+ 358 1249
+ 413 1250
= 1251 1
+ 358 1244
+ 346 1253
+ 413 1249
+ 358 1255
= 1256 454
= 1255 1
+ 358 1243
+ 352 1259
+ 413 1248
+ 408 1261
= 1262 470
= 1261 1
+ 358 1242
+ 356 1265
+ 413 1247
+ 411 1267
= 1268 581
+ 413 588
+ 412 595
= 1270 1271
* 158 181
* 125 1273
+ 1274 8
+ 1274 1
+ 5 1276
= 1275 1277
all 1278
spec 34 358 174
spec 1279 357 1280
spec 1272 387 1281
refl 1266
law 1283
subst 1269 1265 389 1282 1284
+ 413 581
+ 411 595
= 1286 1287
spec 1279 356 1280
spec 1288 1242 1289
subst 1264 1266 390 1285 1290
refl 1260
law 1292
subst 1263 1259 390 1291 1293
+ 413 470
+ 408 595
= 1295 1296
spec 1279 352 1280
spec 1297 1243 1298
subst 1258 1260 1203 1294 1299
refl 1254
law 1301
subst 1257 1253 1203 1300 1302
+ 413 454
+ 358 595
= 1304 1305
spec 1279 346 1280
spec 1306 1244 1307
subst 1252 1254 1204 1303 1308
+ 359 1110
+ 358 1310
+ 414 1120
+ 413 1312
= 1313 595
= 1312 1
+ 359 1109
+ 346 1316
+ 414 1119
+ 358 1318
= 1319 454
= 1318 1
+ 359 1108
+ 352 1322
+ 414 1118
+ 408 1324
= 1325 470
= 1324 1
+ 359 1107
+ 356 1328
+ 414 1117
+ 411 1330
= 1331 581
+ 414 588
+ 412 597
= 1333 1334
* 125 183
+ 1336 8
+ 1336 1
+ 5 1338
= 1337 1339
all 1340
spec 34 359 174
spec 1341 357 1342
spec 1335 386 1343
refl 1329
law 1345
subst 1332 1328 1242 1344 1346
+ 414 581
+ 411 597
= 1348 1349
spec 1341 356 1342
spec 1350 1107 1351
subst 1327 1329 1243 1347 1352
refl 1323
law 1354
subst 1326 1322 1243 1353 1355
+ 414 470
+ 408 597
= 1357 1358
spec 1341 352 1342
spec 1359 1108 1360
subst 1321 1323 1244 1356 1361
refl 1317
law 1363
subst 1320 1316 1244 1362 1364
+ 414 454
+ 358 597
= 1366 1367
spec 1341 346 1342
spec 1368 1109 1369
subst 1315 1317 1245 1365 1370
refl 1311
law 1372
subst 1314 1310 1245 1371 1373
+ 1112 1
+ 413 597
= 1375 1376
+ 1274 5
+ 1378 1
= 1379 1275
all 1380
spec 23 358 174
spec 1381 359 1382
spec 1377 1110 1383
subst 1241 1311 1246 1374 1384
subst 1241 1246 1204 1309 1385
refl 1237
law 1387
subst 1240 1236 1204 1386 1388
+ 1113 1
+ 410 1375
= 1390 1391
+ 1218 5
+ 1393 1
= 1394 1219
all 1395
spec 23 355 174
spec 1396 1102 1397
spec 1392 1110 1398
subst 1202 1237 1205 1389 1399
subst 1202 1205 1165 1235 1400
refl 1198
law 1402
subst 1201 1197 1165 1401 1403
+ 1114 1
+ 409 1390
= 1405 1406
+ 1179 5
+ 1408 1
= 1409 1180
all 1410
spec 23 354 174
spec 1411 1103 1412
spec 1407 1110 1413
subst 1163 1198 1166 1404 1414
subst 1163 1166 1144 1196 1415
refl 1159
law 1417
subst 1162 1158 1144 1416 1418
+ 1115 1
+ 406 1405
= 1420 1421
+ 1149 5
+ 1423 1
= 1424 1150
all 1425
spec 23 350 174
spec 1426 1104 1427
spec 1422 1110 1428
subst 1143 1159 1145 1419 1429
subst 1143 1145 1123 1157 1430
refl 1139
law 1432
subst 1142 1138 1123 1431 1433
+ 1116 1
+ 405 1420
= 1435 1436
+ 1129 5
+ 1438 1
= 1439 1130
all 1440
spec 23 348 174
spec 1441 1105 1442
spec 1437 1110 1443
subst 1122 1139 1124 1434 1444
subst 1122 1124 396 1137 1445
+ 1106 265
+ 1116 336
= 1448 1435
= 336 1
+ 356 364
+ 352 1451
+ 357 361
+ 346 1453
+ 1452 1454
+ 411 415
+ 408 1456
+ 412 364
+ 358 1458
+ 1457 1459
= 1460 1
+ 346 1108
+ 352 1462
+ 408 454
+ 358 470
= 1464 1465
* 17 1273
+ 1467 8
+ 1467 1
+ 5 1469
= 1468 1470
all 1471
spec 34 352 174
spec 1472 346 1473
spec 1466 1108 1474
+ 1451 1454
+ 352 1476
+ 1456 1459
+ 408 1478
= 1479 470
= 1478 1
+ 346 1107
+ 356 1482
+ 411 454
+ 358 581
= 1484 1485
* 125 1128
+ 1487 8
+ 1487 1
+ 5 1489
= 1488 1490
all 1491
spec 34 356 174
spec 1492 346 1493
spec 1486 1107 1494
+ 364 1454
+ 356 1496
+ 415 1459
+ 411 1498
= 1499 581
= 1498 1
+ 364 1453
+ 346 1502
+ 415 1458
+ 358 1504
= 1505 454
= 1504 1
+ 364 361
+ 357 1508
+ 415 364
+ 412 1510
= 1511 588
+ 415 1
+ 1 415
= 1513 1514
spec 15 364 174
spec 1515 361 1516
refl 1509
law 1518
subst 1512 1508 386 1517 1519
+ 415 588
+ 412 1513
= 1521 1522
* 178 181
+ 1524 8
+ 1524 1
+ 5 1526
= 1525 1527
all 1528
spec 34 364 174
spec 1529 357 1530
spec 1523 361 1531
subst 1507 1509 1107 1520 1532
refl 1503
law 1534
subst 1506 1502 1107 1533 1535
+ 415 454
+ 358 1513
= 1537 1538
spec 1529 346 1530
spec 1539 1453 1540
subst 1501 1503 1482 1536 1541
refl 1497
law 1543
subst 1500 1496 1482 1542 1544
+ 1456 1
+ 411 1513
= 1546 1547
+ 1487 5
+ 1549 1
= 1550 1488
all 1551
spec 23 356 174
spec 1552 364 1553
spec 1548 1454 1554
subst 1481 1497 1483 1545 1555
subst 1481 1483 1462 1495 1556
refl 1477
law 1558
subst 1480 1476 1462 1557 1559
+ 1457 1
+ 408 1546
= 1561 1562
+ 1467 5
+ 1564 1
= 1565 1468
all 1566
spec 23 352 174
spec 1567 1451 1568
spec 1563 1454 1569
subst 1461 1477 1463 1560 1570
subst 1461 1463 1110 1475 1571
+ 1452 264
+ 1457 335
= 1574 1561
= 335 1
+ 144 163
+ 145 1577
* 1578 176
* 17 163
+ 1580 158
+ 144 1581
* 1582 178
= 1583 1
* 145 176
* 1577 176
+ 1585 1586
* 144 178
* 1581 178
+ 1588 1589
= 1590 1
+ 346 1586
+ 358 1589
= 1593 454
= 1589 1
* 144 176
+ 1596 361
* 1580 178
+ 1598 364
+ 1 364
= 1599 1600
* 1580 1
* 163 1
* 17 1603
= 1602 1604
* 164 1
* 125 56
= 1606 1607
all 1608
spec 83 5 174
spec 1609 125 1610
spec 1605 176 1611
refl 1597
law 1613
subst 1601 1596 357 1612 1614
* 1581 1
* 158 1
+ 1602 1617
= 1616 1618
* 125 158
+ 1620 5
* 1621 1
* 1620 1
+ 1623 56
= 1622 1624
all 1625
spec 77 144 174
spec 1626 163 1627
spec 1619 176 1628
subst 1595 1597 1453 1615 1629
refl 1592
law 1631
subst 1594 1586 1453 1630 1632
+ 1 1589
= 1590 1634
* 144 1
* 5 159
= 1636 1637
spec 83 1 174
spec 82 17 1639
spec 1638 176 1640
refl 1587
law 1642
subst 1635 1585 346 1641 1643
subst 1591 1592 1454 1633 1644
* 1582 1
+ 1636 1616
= 1646 1647
+ 1580 5
* 1649 1
+ 1602 56
= 1650 1651
all 1652
spec 77 145 174
spec 1653 1577 1654
spec 1648 176 1655
subst 1584 1587 1454 1645 1656
* 1 178
= 335 1658
= 316 1
+ 145 144
+ 163 1661
+ 144 1580
+ 158 1663
= 1664 1
+ 163 144
+ 145 1666
+ 158 1580
+ 144 1668
+ 144 1
= 1669 1670
+ 158 1
+ 1 158
= 1672 1673
spec 15 163 174
spec 1674 144 1675
refl 1667
law 1677
subst 1671 1666 1577 1676 1678
+ 158 1670
+ 144 1672
= 1680 1681
+ 176 8
+ 176 1
+ 5 1684
= 1683 1685
all 1686
spec 34 163 174
spec 1687 145 1688
spec 1682 144 1689
subst 1665 1667 1578 1679 1690
= 316 1672
= 315 1
+ 0 1661
spec 3 1661 174
= 315 2
= 314 1
+ 1580 1
+ 1 1580
= 1698 1699
spec 15 144 174
spec 1700 145 1701
+ 144 67
+ 1580 164
= 1704 1698
= 159 147
spec 63 17 174
spec 1706 1 1707
refl 1703
law 1709
subst 1705 67 145 1708 1710
+ 1 164
= 314 1712
* 1 163
= 1603 1714
spec 63 125 174
spec 1715 5 1716
refl 165
law 1718
subst 1713 164 144 1717 1719
subst 1697 1703 146 1711 1720
subst 1697 146 1661 1702 1721
refl 166
law 1723
subst 1696 165 1661 1722 1724
subst 1693 1694 1661 1695 1725
refl 167
law 1727
subst 1692 166 1661 1726 1728
subst 1660 1662 1578 1691 1729
refl 264
law 1731
subst 1659 167 1578 1730 1732
subst 1576 1579 1454 1657 1733
refl 1573
law 1735
subst 1575 264 1454 1734 1736
+ 1 335
= 336 1738
= 334 1
+ 148 158
+ 147 1741
* 1742 178
* 5 163
* 17 125
+ 1745 176
+ 1744 1746
* 1747 175
= 1748 1
* 147 178
* 1741 178
+ 1750 1751
* 1744 175
* 1746 175
+ 1753 1754
= 1755 1
+ 352 1751
+ 408 1754
= 1758 470
= 1754 1
* 148 178
+ 1761 364
* 1745 175
+ 1763 415
= 1764 1514
* 1745 1
* 17 159
= 1766 1767
spec 1609 17 1610
spec 1768 178 1769
refl 1762
law 1771
subst 1765 1761 356 1770 1772
* 1746 1
* 176 1
+ 1766 1775
= 1774 1776
* 125 163
+ 1778 5
* 1779 1
* 1778 1
+ 1781 56
= 1780 1782
all 1783
spec 77 148 174
spec 1784 158 1785
spec 1777 178 1786
subst 1760 1762 1451 1773 1787
refl 1757
law 1789
subst 1759 1751 1451 1788 1790
+ 1 1754
= 1755 1792
* 1744 1
* 5 1603
= 1794 1795
spec 82 125 1639
spec 1796 178 1797
refl 1752
law 1799
subst 1793 1750 352 1798 1800
subst 1756 1757 1452 1791 1801
* 1747 1
+ 1794 1774
= 1803 1804
* 17 158
+ 1806 5
* 1807 1
* 1806 1
+ 1809 56
= 1808 1810
all 1811
spec 77 147 174
spec 1812 1741 1813
spec 1805 178 1814
subst 1749 1752 1452 1802 1815
= 334 353
= 322 1
+ 158 149
+ 1744 1745
+ 176 1820
= 1821 1
+ 158 148
+ 147 1823
+ 176 1745
+ 1744 1825
+ 1744 1
= 1826 1827
+ 1 176
= 1684 1829
spec 15 158 174
spec 1830 148 1831
refl 1824
law 1833
subst 1828 1823 1741 1832 1834
+ 176 1827
+ 1744 1684
= 1836 1837
+ 178 8
+ 178 1
+ 5 1840
= 1839 1841
all 1842
spec 34 158 174
spec 1843 147 1844
spec 1838 148 1845
subst 1822 1824 1742 1835 1846
= 322 1684
= 321 1
+ 0 149
spec 3 149 174
= 321 2
= 320 1
+ 148 147
+ 1745 1
+ 1 1745
= 1855 1856
spec 15 148 174
spec 1857 147 1858
+ 148 159
+ 1745 319
= 1861 1855
spec 1715 1 1716
refl 1860
law 1864
subst 1862 159 147 1863 1865
+ 1 319
= 320 1867
spec 1706 5 1707
refl 160
law 1870
subst 1868 66 148 1869 1871
subst 1853 1860 1854 1866 1872
subst 1853 1854 149 1859 1873
refl 161
law 1875
subst 1852 160 149 1874 1876
subst 1849 1850 149 1851 1877
refl 162
law 1879
subst 1848 161 149 1878 1880
subst 1818 1819 1742 1847 1881
refl 263
law 1883
subst 1817 162 1742 1882 1884
subst 1740 1743 1452 1816 1885
refl 265
law 1887
subst 1739 263 1452 1886 1888
subst 1450 1573 1455 1737 1889
subst 1450 1455 1110 1572 1890
refl 1447
law 1892
subst 1449 265 1110 1891 1893
+ 1 336
= 337 1895
= 333 1
+ 350 354
+ 348 1898
+ 1899 1103
+ 406 409
+ 405 1901
+ 1902 1113
= 1903 1
+ 1898 1103
+ 348 1905
+ 1901 1113
+ 405 1907
= 1908 461
+ 1901 1
+ 406 567
= 1910 1911
spec 1426 354 1427
spec 1912 1103 1913
refl 1906
law 1915
subst 1909 1905 1105 1914 1916
+ 1902 1
+ 405 1910
= 1918 1919
spec 1441 1898 1442
spec 1920 1103 1921
subst 1904 1906 1106 1917 1922
+ 1899 261
+ 1902 332
= 1925 1918
= 332 1
+ 351 175
+ 345 1928
* 1929 5
+ 407 181
+ 351 1931
* 1932 17
= 1933 1
* 345 5
* 1928 5
+ 1935 1936
* 351 17
* 1931 17
+ 1938 1939
= 1940 1
+ 355 1936
+ 410 1939
= 1943 574
= 1939 1
* 351 5
+ 1946 239
* 407 17
+ 1948 224
= 1949 1
+ 358 239
+ 413 224
= 1952 595
= 192 354
spec 63 175 174
spec 1954 5 1955
refl 1951
law 1957
subst 1953 239 359 1956 1958
+ 1 224
= 1949 1960
= 1948 1
* 5 178
* 125 1963
* 17 175
* 163 1965
= 1966 1
spec 1605 178 1611
* 164 178
* 313 175
= 1970 353
refl 1969
law 1972
subst 1971 164 144 1717 1973
= 1 1970
* 313 1
* 163 67
= 1976 1977
* 158 5
* 1979 1
* 158 56
= 1980 1981
all 1982
spec 83 125 174
spec 1983 5 1984
spec 1978 178 1985
subst 1975 1969 1964 1986 1973
subst 1967 1969 1588 1974 1987
subst 1967 1588 358 1968 1988
* 178 5
* 125 1990
* 175 17
* 163 1992
= 1993 1603
= 246 353
spec 63 178 174
spec 1995 5 1996
refl 1991
law 1998
subst 1994 1990 1963 1997 1999
* 407 1
* 163 246
= 2001 2002
spec 1983 178 1984
spec 2003 5 2004
subst 1962 1991 1964 2000 2005
subst 1962 1964 358 1989 2006
refl 1947
law 2008
subst 1961 1946 358 2007 2009
subst 1950 1951 1102 1959 2010
* 1931 1
+ 2001 192
= 2012 2013
+ 1273 5
* 2015 1
* 1273 1
+ 2017 56
= 2016 2018
all 2019
spec 77 351 174
spec 2020 175 2021
spec 2014 5 2022
subst 1945 1947 1102 2011 2023
refl 1942
law 2025
subst 1944 1936 1102 2024 2026
+ 1 1939
= 1940 2028
= 1938 1
* 5 176
* 17 2031
* 125 347
= 2033 1
* 148 176
spec 1768 176 1769
* 66 176
* 318 178
= 2038 1658
refl 2037
law 2040
subst 2039 66 148 1869 2041
= 1 2038
* 318 1
* 125 67
= 2044 2045
* 319 1
* 163 56
= 2047 2048
all 2049
spec 83 17 174
spec 2050 5 2051
spec 2046 176 2052
subst 2043 2037 2032 2053 2041
subst 2034 2037 2035 2042 2054
subst 2034 2035 355 2036 2055
* 176 5
* 17 2057
* 125 253
= 2059 159
* 178 1
= 2061 1658
spec 63 176 174
spec 2062 5 2063
refl 2058
law 2065
subst 2060 2057 2031 2064 2066
* 351 1
* 125 2061
= 2068 2069
spec 2050 176 2051
spec 2070 5 2071
subst 2030 2058 2032 2067 2072
subst 2030 2032 355 2056 2073
refl 1937
law 2075
subst 2029 1935 355 2074 2076
subst 1941 1942 1103 2027 2077
* 1932 1
+ 2068 2012
= 2079 2080
+ 407 5
* 2082 1
+ 2001 56
= 2083 2084
all 2085
spec 77 345 174
spec 2086 1928 2087
spec 2081 5 2088
subst 1934 1937 1103 2078 2089
= 332 145
= 306 1
+ 345 351
+ 175 2093
+ 351 407
+ 181 2095
= 2096 1
+ 175 351
+ 345 2098
+ 181 407
+ 351 2100
+ 351 1
= 2101 2102
+ 181 1
+ 1 181
= 2104 2105
spec 15 175 174
spec 2106 351 2107
refl 2099
law 2109
subst 2103 2098 1928 2108 2110
+ 181 2102
+ 351 2104
= 2112 2113
+ 183 8
+ 183 1
+ 5 2116
= 2115 2117
all 2118
spec 34 175 174
spec 2119 345 2120
spec 2114 351 2121
subst 2097 2099 1929 2111 2122
= 306 2104
= 305 1
+ 351 345
+ 407 1
+ 1 407
= 2127 2128
spec 15 351 174
spec 2129 345 2130
+ 351 258
+ 407 257
= 2133 2127
spec 2062 17 2063
refl 2132
law 2136
subst 2134 258 345 2135 2137
+ 1 257
= 305 2139
spec 1995 125 1996
refl 259
law 2142
subst 2140 257 351 2141 2143
subst 2125 2132 2126 2138 2144
subst 2125 2126 2093 2131 2145
refl 260
law 2147
subst 2124 259 2093 2146 2148
subst 2092 2094 1929 2123 2149
refl 261
law 2151
subst 2091 260 1929 2150 2152
subst 1927 1930 1103 2090 2153
refl 1924
law 2155
subst 1926 261 1103 2154 2156
+ 1 332
= 333 2158
= 331 1
+ 349 181
+ 347 2161
* 2162 1
+ 362 183
+ 404 2164
* 2165 5
= 2166 1
* 347 1
* 2161 1
+ 2168 2169
* 404 5
* 2164 5
+ 2171 2172
= 2173 1
+ 348 2169
+ 405 2172
= 2176 461
= 2172 1
* 349 1
+ 2179 192
* 362 5
+ 2181 191
= 2182 1
+ 350 192
+ 406 191
= 2185 468
* 1 183
= 184 2187
spec 63 181 174
spec 2188 1 2189
refl 2184
law 2191
subst 2186 192 354 2190 2192
+ 1 191
= 2182 2194
= 2181 1
* 1 176
* 125 2197
* 163 1963
= 2199 1
* 147 176
spec 1796 176 1797
* 159 176
* 319 178
= 2204 1658
refl 2203
law 2206
subst 2205 159 147 1863 2207
= 1 2204
spec 1983 1 1984
spec 2049 176 2210
subst 2209 2203 2198 2211 2207
subst 2200 2203 2201 2208 2212
subst 2200 2201 350 2202 2213
* 125 1775
* 163 1990
= 2216 1603
spec 2062 1 2063
refl 2215
law 2219
subst 2217 1775 2197 2218 2220
* 362 1
* 163 2061
= 2222 2223
spec 1983 176 1984
spec 2224 1 2225
subst 2196 2215 2198 2221 2226
subst 2196 2198 350 2214 2227
refl 2180
law 2229
subst 2195 2179 350 2228 2230
subst 2183 2184 1898 2193 2231
* 2164 1
+ 2222 184
= 2233 2234
+ 399 5
* 2236 1
* 399 1
+ 2238 56
= 2237 2239
all 2240
spec 77 349 174
spec 2241 181 2242
spec 2235 1 2243
subst 2178 2180 1898 2232 2244
refl 2175
law 2246
subst 2177 2169 1898 2245 2247
+ 1 2172
= 2173 2249
= 2171 1
* 17 1658
* 125 359
= 2253 1
* 145 178
spec 1638 178 1640
* 67 178
* 164 175
= 2258 353
refl 2257
law 2260
subst 2259 67 145 1708 2261
= 1 2258
spec 2050 1 2051
spec 1608 178 2264
subst 2263 2257 2252 2265 2261
subst 2254 2257 2255 2262 2266
subst 2254 2255 348 2256 2267
* 17 2061
* 125 239
= 2270 159
spec 1995 1 1996
refl 2269
law 2273
subst 2271 2061 1658 2272 2274
* 404 1
* 125 246
= 2276 2277
spec 2050 178 2051
spec 2278 1 2279
subst 2251 2269 2252 2275 2280
subst 2251 2252 348 2268 2281
refl 2170
law 2283
subst 2250 2168 348 2282 2284
subst 2174 2175 1899 2248 2285
* 2165 1
+ 2276 2233
= 2287 2288
+ 1128 5
* 2290 1
* 1128 1
+ 2292 56
= 2291 2293
all 2294
spec 77 347 174
spec 2295 2161 2296
spec 2289 1 2297
subst 2167 2170 1899 2286 2298
= 331 61
= 310 1
+ 347 349
+ 181 2302
+ 404 362
+ 183 2304
= 2305 1
+ 181 349
+ 347 2307
+ 183 362
+ 404 2309
+ 404 1
= 2310 2311
+ 1 183
= 2116 2313
spec 15 181 174
spec 2314 349 2315
refl 2308
law 2317
subst 2312 2307 2161 2316 2318
+ 183 2311
+ 404 2116
= 2320 2321
+ 205 8
+ 205 1
+ 5 2324
= 2323 2325
all 2326
spec 34 181 174
spec 2327 347 2328
spec 2322 349 2329
subst 2306 2308 2162 2319 2330
= 310 2116
= 309 1
+ 349 347
+ 362 1
+ 1 362
= 2335 2336
spec 15 349 174
spec 2337 347 2338
+ 349 253
+ 362 308
= 2341 2335
spec 1995 17 1996
refl 2340
law 2344
subst 2342 253 347 2343 2345
+ 1 308
= 309 2347
spec 2062 125 2063
refl 254
law 2350
subst 2348 252 349 2349 2351
subst 2333 2340 2334 2346 2352
subst 2333 2334 2302 2339 2353
refl 255
law 2355
subst 2332 254 2302 2354 2356
subst 2301 2303 2162 2331 2357
refl 256
law 2359
subst 2300 255 2162 2358 2360
subst 2160 2163 1899 2299 2361
refl 262
law 2363
subst 2159 256 1899 2362 2364
subst 1897 1924 1900 2157 2365
subst 1897 1900 1106 1923 2366
subst 1896 262 1106 2367 340
subst 1101 1447 1111 1894 2368
subst 1101 1111 396 1446 2369
refl 1098
law 2371
subst 1100 266 396 2370 2372
+ 1 337
= 380 2374
= 284 1
+ 353 360
+ 383 2377
+ 360 398
+ 401 2379
= 2380 1
+ 360 363
+ 353 2382
+ 362 2383
+ 398 400
+ 360 2385
+ 399 2386
= 2387 1
+ 362 2382
+ 353 2389
+ 399 2385
+ 360 2391
= 2392 472
+ 399 476
+ 398 783
= 2394 2395
spec 791 360 792
spec 2396 363 2397
refl 2390
law 2399
subst 2393 2389 384 2398 2400
+ 399 472
+ 360 783
= 2402 2403
spec 791 353 792
spec 2404 2382 2405
subst 2388 2390 385 2401 2406
+ 363 2377
+ 362 2408
+ 400 2379
+ 399 2410
= 2411 783
= 2410 1
+ 363 360
+ 353 2414
+ 400 398
+ 360 2416
= 2417 472
+ 1 400
= 951 2419
spec 15 363 174
spec 2420 360 2421
refl 2415
law 2423
subst 2418 2414 2382 2422 2424
+ 400 472
+ 360 951
= 2426 2427
spec 959 353 960
spec 2428 360 2429
subst 2413 2415 2383 2425 2430
refl 2409
law 2432
subst 2412 2408 2383 2431 2433
spec 1058 2377 1064
subst 2381 2409 2384 2434 2435
subst 2381 2384 385 2407 2436
+ 383 248
+ 401 283
= 2439 1056
= 283 1
+ 0 2377
spec 3 2377 174
= 283 2
= 282 1
+ 360 353
+ 1 398
= 476 2447
spec 15 360 174
spec 2448 353 2449
+ 360 246
+ 398 182
= 2452 476
spec 1954 1 1955
refl 2451
law 2455
subst 2453 246 353 2454 2456
+ 1 182
= 282 2458
spec 2188 5 2189
refl 247
law 2461
subst 2459 182 360 2460 2462
subst 2445 2451 2446 2457 2463
subst 2445 2446 2377 2450 2464
refl 248
law 2466
subst 2444 247 2377 2465 2467
subst 2441 2442 2377 2443 2468
refl 2438
law 2470
subst 2440 248 2377 2469 2471
+ 1 283
= 284 2473
= 190 1
+ 363 362
spec 2420 362 2421
+ 363 244
+ 400 189
= 2479 951
spec 1995 163 1996
refl 2478
law 2482
subst 2480 244 362 2481 2483
+ 1 189
= 190 2485
spec 2062 158 2063
refl 245
law 2488
subst 2486 243 363 2487 2489
subst 2475 2478 2476 2484 2490
subst 2475 2476 383 2477 2491
refl 249
law 2493
subst 2474 245 383 2492 2494
subst 2376 2438 2378 2472 2495
subst 2376 2378 385 2437 2496
refl 328
law 2498
subst 2375 249 385 2497 2499
subst 382 1098 397 2373 2500
subst 382 397 379 1097 2501
subst 381 328 379 2502 2499
+ 354 387
+ 358 384
+ 357 2505
+ 356 2506
+ 355 2507
+ 353 2508
+ 352 2509
+ 350 2510
+ 348 2511
+ 346 2512
+ 2504 2513
+ 409 417
+ 413 402
+ 412 2516
+ 411 2517
+ 410 2518
+ 360 2519
+ 408 2520
+ 406 2521
+ 405 2522
+ 358 2523
+ 2515 2524
= 2525 1
+ 353 373
+ 352 2527
+ 350 2528
+ 348 2529
+ 346 2530
+ 354 2531
+ 360 442
+ 408 2533
+ 406 2534
+ 405 2535
+ 358 2536
+ 409 2537
= 2538 1
+ 354 2530
+ 346 2540
+ 409 2536
+ 358 2542
= 2543 454
= 2542 1
+ 354 2529
+ 348 2546
+ 409 2535
+ 405 2548
= 2549 461
= 2548 1
+ 354 2528
+ 350 2552
+ 409 2534
+ 406 2554
= 2555 468
= 2554 1
+ 354 2527
+ 352 2558
+ 409 2533
+ 408 2560
= 2561 470
+ 409 472
+ 360 567
= 2563 2564
spec 1184 353 1185
spec 2565 373 2566
refl 2559
law 2568
subst 2562 2558 375 2567 2569
spec 1178 2527 1186
subst 2557 2559 376 2570 2571
refl 2553
law 2573
subst 2556 2552 376 2572 2574
+ 409 468
= 2576 1911
spec 1184 350 1185
spec 2577 2528 2578
subst 2551 2553 377 2575 2579
refl 2547
law 2581
subst 2550 2546 377 2580 2582
+ 409 461
+ 405 567
= 2584 2585
spec 1184 348 1185
spec 2586 2529 2587
subst 2545 2547 378 2583 2588
refl 2541
law 2590
subst 2544 2540 378 2589 2591
spec 1193 2530 1194
subst 2539 2541 379 2592 2593
+ 387 2513
+ 354 2595
+ 417 2524
+ 409 2597
= 2598 567
= 2597 1
+ 358 368
+ 357 2601
+ 356 2602
+ 355 2603
+ 353 2604
+ 352 2605
+ 350 2606
+ 348 2607
+ 346 2608
+ 359 2609
+ 413 437
+ 412 2611
+ 411 2612
+ 410 2613
+ 360 2614
+ 408 2615
+ 406 2616
+ 405 2617
+ 358 2618
+ 414 2619
= 2620 1
+ 359 2608
+ 346 2622
+ 414 2618
+ 358 2624
= 2625 454
= 2624 1
+ 359 2607
+ 348 2628
+ 414 2617
+ 405 2630
= 2631 461
= 2630 1
+ 359 2606
+ 350 2634
+ 414 2616
+ 406 2636
= 2637 468
= 2636 1
+ 359 2605
+ 352 2640
+ 414 2615
+ 408 2642
= 2643 470
= 2642 1
+ 359 2604
+ 353 2646
+ 414 2614
+ 360 2648
= 2649 472
= 2648 1
+ 359 2603
+ 355 2652
+ 414 2613
+ 410 2654
= 2655 574
= 2654 1
+ 359 2602
+ 356 2658
+ 414 2612
+ 411 2660
= 2661 581
= 2660 1
+ 359 2601
+ 357 2664
+ 414 2611
+ 412 2666
= 2667 588
+ 414 595
= 2669 1376
spec 1341 358 1342
spec 2670 368 2671
refl 2665
law 2673
subst 2668 2664 370 2672 2674
spec 1335 2601 1343
subst 2663 2665 371 2675 2676
refl 2659
law 2678
subst 2662 2658 371 2677 2679
spec 1350 2602 1351
subst 2657 2659 372 2680 2681
refl 2653
law 2683
subst 2656 2652 372 2682 2684
+ 414 574
+ 410 597
= 2686 2687
spec 1341 355 1342
spec 2688 2603 2689
subst 2651 2653 373 2685 2690
refl 2647
law 2692
subst 2650 2646 373 2691 2693
+ 414 472
+ 360 597
= 2695 2696
spec 1341 353 1342
spec 2697 2604 2698
subst 2645 2647 2527 2694 2699
refl 2641
law 2701
subst 2644 2640 2527 2700 2702
spec 1359 2605 1360
subst 2639 2641 2528 2703 2704
refl 2635
law 2706
subst 2638 2634 2528 2705 2707
+ 414 468
+ 406 597
= 2709 2710
spec 1341 350 1342
spec 2711 2606 2712
subst 2633 2635 2529 2708 2713
refl 2629
law 2715
subst 2632 2628 2529 2714 2716
+ 414 461
+ 405 597
= 2718 2719
spec 1341 348 1342
spec 2720 2607 2721
subst 2627 2629 2530 2717 2722
refl 2623
law 2724
subst 2626 2622 2530 2723 2725
spec 1368 2608 1369
subst 2621 2623 2531 2726 2727
+ 386 2513
+ 359 2729
+ 416 2524
+ 414 2731
= 2732 597
= 2731 1
+ 360 366
+ 358 2735
+ 357 2736
+ 356 2737
+ 355 2738
+ 353 2739
+ 352 2740
+ 350 2741
+ 348 2742
+ 346 2743
+ 361 2744
+ 398 435
+ 413 2746
+ 412 2747
+ 411 2748
+ 410 2749
+ 360 2750
+ 408 2751
+ 406 2752
+ 405 2753
+ 358 2754
+ 364 2755
= 2756 1
+ 361 2743
+ 346 2758
+ 364 2754
+ 358 2760
= 2761 454
= 2760 1
+ 361 2742
+ 348 2764
+ 364 2753
+ 405 2766
= 2767 461
= 2766 1
+ 361 2741
+ 350 2770
+ 364 2752
+ 406 2772
= 2773 468
= 2772 1
+ 361 2740
+ 352 2776
+ 364 2751
+ 408 2778
= 2779 470
= 2778 1
+ 361 2739
+ 353 2782
+ 364 2750
+ 360 2784
= 2785 472
= 2784 1
+ 361 2738
+ 355 2788
+ 364 2749
+ 410 2790
= 2791 574
= 2790 1
+ 361 2737
+ 356 2794
+ 364 2748
+ 411 2796
= 2797 581
= 2796 1
+ 361 2736
+ 357 2800
+ 364 2747
+ 412 2802
= 2803 588
= 2802 1
+ 361 2735
+ 358 2806
+ 364 2746
+ 413 2808
= 2809 595
+ 364 476
+ 398 781
= 2811 2812
+ 415 8
+ 5 1513
= 2814 2815
all 2816
spec 34 361 174
spec 2817 360 2818
spec 2813 366 2819
refl 2807
law 2821
subst 2810 2806 368 2820 2822
+ 364 595
+ 413 781
= 2824 2825
spec 2817 358 2818
spec 2826 2735 2827
subst 2805 2807 2601 2823 2828
refl 2801
law 2830
subst 2804 2800 2601 2829 2831
+ 364 588
+ 412 781
= 2833 2834
spec 2817 357 2818
spec 2835 2736 2836
subst 2799 2801 2602 2832 2837
refl 2795
law 2839
subst 2798 2794 2602 2838 2840
+ 364 581
+ 411 781
= 2842 2843
spec 2817 356 2818
spec 2844 2737 2845
subst 2793 2795 2603 2841 2846
refl 2789
law 2848
subst 2792 2788 2603 2847 2849
+ 364 574
+ 410 781
= 2851 2852
spec 2817 355 2818
spec 2853 2738 2854
subst 2787 2789 2604 2850 2855
refl 2783
law 2857
subst 2786 2782 2604 2856 2858
+ 364 472
+ 360 781
= 2860 2861
spec 2817 353 2818
spec 2862 2739 2863
subst 2781 2783 2605 2859 2864
refl 2777
law 2866
subst 2780 2776 2605 2865 2867
+ 364 470
+ 408 781
= 2869 2870
spec 2817 352 2818
spec 2871 2740 2872
subst 2775 2777 2606 2868 2873
refl 2771
law 2875
subst 2774 2770 2606 2874 2876
+ 364 468
+ 406 781
= 2878 2879
spec 2817 350 2818
spec 2880 2741 2881
subst 2769 2771 2607 2877 2882
refl 2765
law 2884
subst 2768 2764 2607 2883 2885
+ 364 461
+ 405 781
= 2887 2888
spec 2817 348 2818
spec 2889 2742 2890
subst 2763 2765 2608 2886 2891
refl 2759
law 2893
subst 2762 2758 2608 2892 2894
+ 364 454
+ 358 781
= 2896 2897
spec 2817 346 2818
spec 2898 2743 2899
subst 2757 2759 2609 2895 2900
+ 364 2513
+ 361 2902
+ 415 2524
+ 364 2904
= 2905 781
= 2904 1
+ 364 2512
+ 346 2908
+ 415 2523
+ 358 2910
= 2911 454
= 2910 1
+ 364 2511
+ 348 2914
+ 415 2522
+ 405 2916
= 2917 461
= 2916 1
+ 364 2510
+ 350 2920
+ 415 2521
+ 406 2922
= 2923 468
= 2922 1
+ 364 2509
+ 352 2926
+ 415 2520
+ 408 2928
= 2929 470
= 2928 1
+ 364 2508
+ 353 2932
+ 415 2519
+ 360 2934
= 2935 472
= 2934 1
+ 364 2507
+ 355 2938
+ 415 2518
+ 410 2940
= 2941 574
= 2940 1
+ 364 2506
+ 356 2944
+ 415 2517
+ 411 2946
= 2947 581
= 2946 1
+ 364 2505
+ 357 2950
+ 415 2516
+ 412 2952
= 2953 588
= 2952 1
+ 364 384
+ 358 2956
+ 415 402
+ 413 2958
= 2959 595
= 2958 1
+ 364 383
+ 360 2962
+ 415 401
+ 398 2964
= 2965 476
= 2964 1
+ 364 363
+ 362 2968
+ 415 400
+ 399 2970
= 2971 783
spec 1515 363 1516
refl 2969
law 2974
subst 2972 2968 365 2973 2975
+ 415 783
+ 399 1513
= 2977 2978
spec 1529 362 1530
spec 2979 363 2980
subst 2967 2969 366 2976 2981
refl 2963
law 2983
subst 2966 2962 366 2982 2984
+ 415 476
+ 398 1513
= 2986 2987
spec 1529 360 1530
spec 2988 383 2989
subst 2961 2963 2735 2985 2990
refl 2957
law 2992
subst 2960 2956 2735 2991 2993
+ 415 595
+ 413 1513
= 2995 2996
spec 1529 358 1530
spec 2997 384 2998
subst 2955 2957 2736 2994 2999
refl 2951
law 3001
subst 2954 2950 2736 3000 3002
spec 1523 2505 1531
subst 2949 2951 2737 3003 3004
refl 2945
law 3006
subst 2948 2944 2737 3005 3007
+ 415 581
= 3009 1547
spec 1529 356 1530
spec 3010 2506 3011
subst 2943 2945 2738 3008 3012
refl 2939
law 3014
subst 2942 2938 2738 3013 3015
+ 415 574
+ 410 1513
= 3017 3018
spec 1529 355 1530
spec 3019 2507 3020
subst 2937 2939 2739 3016 3021
refl 2933
law 3023
subst 2936 2932 2739 3022 3024
+ 415 472
+ 360 1513
= 3026 3027
spec 1529 353 1530
spec 3028 2508 3029
subst 2931 2933 2740 3025 3030
refl 2927
law 3032
subst 2930 2926 2740 3031 3033
+ 415 470
+ 408 1513
= 3035 3036
spec 1529 352 1530
spec 3037 2509 3038
subst 2925 2927 2741 3034 3039
refl 2921
law 3041
subst 2924 2920 2741 3040 3042
+ 415 468
+ 406 1513
= 3044 3045
spec 1529 350 1530
spec 3046 2510 3047
subst 2919 2921 2742 3043 3048
refl 2915
law 3050
subst 2918 2914 2742 3049 3051
+ 415 461
+ 405 1513
= 3053 3054
spec 1529 348 1530
spec 3055 2511 3056
subst 2913 2915 2743 3052 3057
refl 2909
law 3059
subst 2912 2908 2743 3058 3060
spec 1539 2512 1540
subst 2907 2909 2744 3061 3062
refl 2903
law 3064
subst 2906 2902 2744 3063 3065
+ 416 1
+ 364 1513
= 3067 3068
+ 415 5
+ 3070 1
= 3071 2814
all 3072
spec 23 361 174
spec 3073 364 3074
spec 3069 2513 3075
subst 2734 2903 2745 3066 3076
subst 2734 2745 2609 2901 3077
refl 2730
law 3079
subst 2733 2729 2609 3078 3080
+ 417 1
+ 414 3067
= 3082 3083
+ 1336 5
+ 3085 1
= 3086 1337
all 3087
spec 23 359 174
spec 3088 386 3089
spec 3084 2513 3090
subst 2600 2730 2610 3081 3091
subst 2600 2610 2531 2728 3092
refl 2596
law 3094
subst 2599 2595 2531 3093 3095
+ 2515 1
+ 409 3082
= 3097 3098
spec 1411 387 1412
spec 3099 2513 3100
subst 2526 2596 2532 3096 3101
subst 2526 2532 379 2594 3102
+ 2504 273
+ 2515 325
= 3105 3097
= 325 1
+ 357 360
+ 356 3108
+ 353 3109
+ 352 3110
+ 346 3111
+ 358 383
+ 355 3113
+ 350 3114
+ 348 3115
+ 3112 3116
+ 412 398
+ 411 3118
+ 360 3119
+ 408 3120
+ 358 3121
+ 413 401
+ 410 3123
+ 406 3124
+ 405 3125
+ 3122 3126
= 3127 1
+ 3111 3116
+ 346 3129
+ 3121 3126
+ 358 3131
= 3132 454
= 3131 1
+ 350 2509
+ 348 3135
+ 352 3136
+ 406 2520
+ 405 3138
+ 408 3139
= 3140 1
+ 352 3135
+ 348 3142
+ 408 3138
+ 405 3144
= 3145 461
+ 408 468
+ 406 470
= 3147 3148
spec 1472 350 1473
spec 3149 2509 3150
refl 3143
law 3152
subst 3146 3142 2511 3151 3153
+ 408 461
+ 405 470
= 3155 3156
spec 1472 348 1473
spec 3157 3135 3158
subst 3141 3143 2512 3154 3159
+ 3110 3116
+ 352 3161
+ 3120 3126
+ 408 3163
= 3164 470
= 3163 1
+ 350 2508
+ 348 3167
+ 353 3168
+ 406 2519
+ 405 3170
+ 360 3171
= 3172 1
+ 353 3167
+ 348 3174
+ 360 3170
+ 405 3176
= 3177 461
spec 488 2508 489
refl 3175
law 3180
subst 3178 3174 3135 3179 3181
spec 497 3167 498
subst 3173 3175 3136 3182 3183
+ 3109 3116
+ 353 3185
+ 3119 3126
+ 360 3187
= 3188 472
= 3187 1
+ 355 2506
+ 350 3191
+ 348 3192
+ 356 3193
+ 410 2517
+ 406 3195
+ 405 3196
+ 411 3197
= 3198 1
+ 356 3192
+ 348 3200
+ 411 3196
+ 405 3202
= 3203 461
= 3202 1
+ 356 3191
+ 350 3206
+ 411 3195
+ 406 3208
= 3209 468
+ 411 574
+ 410 581
= 3211 3212
spec 1492 355 1493
spec 3213 2506 3214
refl 3207
law 3216
subst 3210 3206 2508 3215 3217
+ 411 468
+ 406 581
= 3219 3220
spec 1492 350 1493
spec 3221 3191 3222
subst 3205 3207 3167 3218 3223
refl 3201
law 3225
subst 3204 3200 3167 3224 3226
+ 411 461
+ 405 581
= 3228 3229
spec 1492 348 1493
spec 3230 3192 3231
subst 3199 3201 3168 3227 3232
+ 3108 3116
+ 356 3234
+ 3118 3126
+ 411 3236
= 3237 581
= 3236 1
+ 355 2505
+ 350 3240
+ 348 3241
+ 357 3242
+ 410 2516
+ 406 3244
+ 405 3245
+ 412 3246
= 3247 1
+ 357 3241
+ 348 3249
+ 412 3245
+ 405 3251
= 3252 461
= 3251 1
+ 357 3240
+ 350 3255
+ 412 3244
+ 406 3257
= 3258 468
+ 412 574
+ 410 588
= 3260 3261
* 125 399
+ 3263 8
+ 3263 1
+ 5 3265
= 3264 3266
all 3267
spec 34 357 174
spec 3268 355 3269
spec 3262 2505 3270
refl 3256
law 3272
subst 3259 3255 3191 3271 3273
+ 412 468
+ 406 588
= 3275 3276
spec 3268 350 3269
spec 3277 3240 3278
subst 3254 3256 3192 3274 3279
refl 3250
law 3281
subst 3253 3249 3192 3280 3282
+ 412 461
+ 405 588
= 3284 3285
spec 3268 348 3269
spec 3286 3241 3287
subst 3248 3250 3193 3283 3288
+ 360 3116
+ 357 3290
+ 398 3126
+ 412 3292
= 3293 588
= 3292 1
+ 360 3115
+ 348 3296
+ 398 3125
+ 405 3298
= 3299 461
= 3298 1
+ 360 3114
+ 350 3302
+ 398 3124
+ 406 3304
= 3305 468
= 3304 1
+ 360 3113
+ 355 3308
+ 398 3123
+ 410 3310
= 3311 574
spec 615 383 616
refl 3309
law 3314
subst 3312 3308 2505 3313 3315
spec 642 3113 643
subst 3307 3309 3240 3316 3317
refl 3303
law 3319
subst 3306 3302 3240 3318 3320
spec 669 3114 670
subst 3301 3303 3241 3321 3322
refl 3297
law 3324
subst 3300 3296 3241 3323 3325
spec 678 3115 679
subst 3295 3297 3242 3326 3327
refl 3291
law 3329
subst 3294 3290 3242 3328 3330
+ 3118 1
= 3332 623
+ 3263 5
+ 3334 1
= 3335 3264
all 3336
spec 23 357 174
spec 3337 360 3338
spec 3333 3116 3339
subst 3239 3291 3243 3331 3340
subst 3239 3243 3193 3289 3341
refl 3235
law 3343
subst 3238 3234 3193 3342 3344
+ 3119 1
+ 411 3332
= 3346 3347
spec 1552 3108 1553
spec 3348 3116 3349
subst 3190 3235 3194 3345 3350
subst 3190 3194 3168 3233 3351
refl 3186
law 3353
subst 3189 3185 3168 3352 3354
+ 3120 1
+ 360 3346
= 3356 3357
spec 1092 3109 1093
spec 3358 3116 3359
subst 3166 3186 3169 3355 3360
subst 3166 3169 3136 3184 3361
refl 3162
law 3363
subst 3165 3161 3136 3362 3364
+ 3121 1
+ 408 3356
= 3366 3367
spec 1567 3110 1568
spec 3368 3116 3369
subst 3134 3162 3137 3365 3370
subst 3134 3137 2512 3160 3371
refl 3130
law 3373
subst 3133 3129 2512 3372 3374
+ 3122 1
+ 358 3366
= 3376 3377
+ 413 5
+ 3379 1
+ 413 8
= 3380 3381
all 3382
spec 23 346 174
spec 3383 3111 3384
spec 3378 3116 3385
subst 3128 3130 2513 3375 3386
+ 3112 272
+ 3122 324
= 3389 3376
= 324 1
+ 358 362
+ 348 3392
+ 355 363
+ 350 3394
+ 3393 3395
+ 413 399
+ 405 3397
+ 410 400
+ 406 3399
+ 3398 3400
= 3401 1
+ 3392 3395
+ 348 3403
+ 3397 3400
+ 405 3405
= 3406 461
= 3405 1
+ 355 383
+ 350 3409
+ 358 3410
+ 410 401
+ 406 3412
+ 413 3413
= 3414 1
+ 358 3409
+ 350 3416
+ 413 3412
+ 406 3418
= 3419 468
+ 413 574
+ 410 595
= 3421 3422
spec 1279 355 1280
spec 3423 383 3424
refl 3417
law 3426
subst 3420 3416 3114 3425 3427
+ 413 468
+ 406 595
= 3429 3430
spec 1279 350 1280
spec 3431 3409 3432
subst 3415 3417 3115 3428 3433
+ 362 3395
+ 358 3435
+ 399 3400
+ 413 3437
= 3438 595
= 3437 1
+ 362 3394
+ 350 3441
+ 399 3399
+ 406 3443
= 3444 468
spec 836 363 837
refl 3442
law 3447
subst 3445 3441 3409 3446 3448
spec 863 3394 864
subst 3440 3442 3410 3449 3450
refl 3436
law 3452
subst 3439 3435 3410 3451 3453
+ 3397 1
= 3455 808
spec 1381 362 1382
spec 3456 3395 3457
subst 3408 3436 3411 3454 3458
subst 3408 3411 3115 3434 3459
refl 3404
law 3461
subst 3407 3403 3115 3460 3462
+ 3398 1
+ 405 3455
= 3464 3465
spec 1441 3392 1442
spec 3466 3395 3467
subst 3402 3404 3116 3463 3468
+ 3393 271
+ 3398 323
= 3471 3464
= 323 1
* 1742 176
* 1747 178
= 3475 1
* 1741 176
+ 2201 3477
* 1744 178
* 1746 178
+ 3479 3480
= 3481 1
+ 350 3477
+ 406 3480
= 3484 468
= 3480 1
+ 2035 363
* 1745 178
+ 3488 400
= 3489 2419
refl 3487
law 3491
subst 3490 2035 355 2036 3492
spec 1777 176 1786
subst 3486 3487 3394 3493 3494
refl 3483
law 3496
subst 3485 3477 3394 3495 3497
+ 1 3480
= 3481 3499
refl 3478
law 3501
subst 3500 2201 350 2202 3502
subst 3482 3483 3395 3498 3503
spec 1805 176 1814
subst 3476 3478 3395 3504 3505
= 323 1658
refl 271
law 3508
subst 3507 162 1742 1882 3509
subst 3473 3474 3395 3506 3510
refl 3470
law 3512
subst 3472 271 3395 3511 3513
+ 1 323
= 324 3515
= 317 1
* 1578 178
* 1582 175
= 3519 1
* 1577 178
+ 2255 3521
* 144 175
* 1581 175
+ 3523 3524
= 3525 1
+ 348 3521
+ 405 3524
= 3528 461
= 3524 1
+ 1588 362
* 1580 175
+ 3532 399
+ 1 399
= 3533 3534
refl 3531
law 3536
subst 3535 1588 358 1968 3537
spec 1619 178 1628
subst 3530 3531 3392 3538 3539
refl 3527
law 3541
subst 3529 3521 3392 3540 3542
+ 1 3524
= 3525 3544
refl 3522
law 3546
subst 3545 2255 348 2256 3547
subst 3526 3527 3393 3543 3548
spec 1648 178 1655
subst 3520 3522 3393 3549 3550
= 317 353
refl 270
law 3553
subst 3552 167 1578 1730 3554
subst 3517 3518 3393 3551 3555
refl 272
law 3557
subst 3516 270 3393 3556 3558
subst 3391 3470 3396 3514 3559
subst 3391 3396 3116 3469 3560
refl 3388
law 3562
subst 3390 272 3116 3561 3563
+ 1 324
= 325 3565
= 312 1
+ 352 353
+ 346 3568
+ 3569 3109
+ 408 360
+ 358 3571
+ 3572 3119
= 3573 1
+ 3568 3109
+ 346 3575
+ 3571 3119
+ 358 3577
= 3578 454
+ 3571 1
= 3580 473
spec 1567 353 1568
spec 3581 3109 3582
refl 3576
law 3584
subst 3579 3575 3111 3583 3585
+ 3572 1
+ 358 3580
= 3587 3588
spec 3383 3568 3384
spec 3589 3109 3590
subst 3574 3576 3112 3586 3591
+ 3569 268
+ 3572 311
= 3594 3587
= 311 1
* 2162 5
* 2165 17
= 3598 1
* 347 5
* 2161 5
+ 3600 3601
* 404 17
* 2164 17
+ 3603 3604
= 3605 1
+ 356 3601
+ 411 3604
= 3608 581
= 3604 1
* 349 5
+ 3611 182
* 362 17
+ 3613 228
= 3614 1
+ 357 182
+ 412 228
= 3617 588
refl 3616
law 3619
subst 3618 182 360 2460 3620
+ 1 228
= 3614 3622
= 3613 1
* 125 2031
* 163 347
= 3626 1
* 164 176
* 313 178
= 3629 1658
refl 3628
law 3631
subst 3630 164 144 1717 3632
= 1 3629
spec 1978 176 1985
subst 3634 3628 3625 3635 3632
subst 3627 3628 1596 3633 3636
subst 3627 1596 357 1612 3637
* 125 2057
* 163 253
= 3640 1603
refl 3639
law 3642
subst 3641 2057 2031 2064 3643
spec 2224 5 2225
subst 3624 3639 3625 3644 3645
subst 3624 3625 357 3638 3646
refl 3612
law 3648
subst 3623 3611 357 3647 3649
subst 3615 3616 3108 3621 3650
spec 2235 5 2243
subst 3610 3612 3108 3651 3652
refl 3607
law 3654
subst 3609 3601 3108 3653 3655
+ 1 3604
= 3605 3657
= 3603 1
* 17 1963
* 125 1965
= 3661 1
* 66 178
* 318 175
= 3664 353
refl 3663
law 3666
subst 3665 66 148 1869 3667
= 1 3664
spec 2046 178 2052
subst 3669 3663 3660 3670 3667
subst 3662 3663 1761 3668 3671
subst 3662 1761 356 1770 3672
* 17 1990
* 125 1992
= 3675 159
refl 3674
law 3677
subst 3676 1990 1963 1997 3678
spec 2278 5 2279
subst 3659 3674 3660 3679 3680
subst 3659 3660 356 3673 3681
refl 3602
law 3683
subst 3658 3600 356 3682 3684
subst 3606 3607 3109 3656 3685
spec 2289 5 2297
subst 3599 3602 3109 3686 3687
= 311 145
refl 268
law 3690
subst 3689 255 2162 2358 3691
subst 3596 3597 3109 3688 3692
refl 3593
law 3694
subst 3595 268 3109 3693 3695
+ 1 311
= 312 3697
= 307 1
* 1929 1
* 1932 5
= 3701 1
* 345 1
* 1928 1
+ 3703 3704
* 1931 5
+ 1946 3706
= 3707 1
+ 346 3704
+ 358 3706
= 3710 454
= 3706 1
+ 2068 246
* 407 5
+ 3714 182
= 3715 1
+ 352 246
+ 408 182
= 3718 470
refl 3717
law 3720
subst 3719 246 353 2454 3721
= 3715 2458
= 3714 1
* 125 1658
* 163 359
= 3726 1
* 159 178
* 319 175
= 3729 353
refl 3728
law 3731
subst 3730 159 147 1863 3732
= 1 3729
spec 2049 178 2210
subst 3734 3728 3725 3735 3732
subst 3727 3728 1750 3733 3736
subst 3727 1750 352 1798 3737
* 163 239
= 3739 1603
refl 2069
law 3741
subst 3740 2061 1658 2272 3742
spec 2003 1 2004
subst 3724 2069 3725 3743 3744
subst 3724 3725 352 3738 3745
refl 3713
law 3747
subst 3723 2068 352 3746 3748
subst 3716 3717 3568 3722 3749
spec 2014 1 2022
subst 3712 3713 3568 3750 3751
refl 3709
law 3753
subst 3711 3704 3568 3752 3754
+ 1 3706
= 3707 3756
= 1946 1
* 17 2197
= 1964 1
* 67 176
= 1969 1658
refl 3761
law 3763
subst 3762 67 145 1708 3764
= 1 1969
spec 1608 176 2264
subst 3766 3761 3759 3767 3764
subst 3760 3761 1585 3765 3768
subst 3760 1585 346 1641 3769
* 17 1775
= 1991 159
refl 3771
law 3773
subst 3772 1775 2197 2218 3774
spec 2070 1 2071
subst 3758 3771 3759 3775 3776
subst 3758 3759 346 3770 3777
refl 3705
law 3779
subst 3757 3703 346 3778 3780
subst 3708 3709 3569 3755 3781
spec 2081 1 2088
subst 3702 3705 3569 3782 3783
= 307 61
refl 267
law 3786
subst 3785 260 1929 2150 3787
subst 3699 3700 3569 3784 3788
refl 269
law 3790
subst 3698 267 3569 3789 3791
subst 3567 3593 3570 3696 3792
subst 3567 3570 3112 3592 3793
refl 273
law 3795
subst 3566 269 3112 3794 3796
subst 3107 3388 3117 3564 3797
subst 3107 3117 2513 3387 3798
refl 3104
law 3800
subst 3106 273 2513 3799 3801
+ 1 325
= 326 3803
= 280 1
+ 354 359
+ 386 3806
+ 409 414
+ 416 3808
= 3809 1
+ 359 364
+ 354 3811
+ 361 3812
+ 414 415
+ 409 3814
+ 364 3815
= 3816 1
+ 361 3811
+ 354 3818
+ 364 3814
+ 409 3820
= 3821 567
+ 364 597
+ 414 781
= 3823 3824
spec 2817 359 2818
spec 3825 364 3826
refl 3819
law 3828
subst 3822 3818 387 3827 3829
+ 364 567
+ 409 781
= 3831 3832
spec 2817 354 2818
spec 3833 3811 3834
subst 3817 3819 2504 3830 3835
+ 364 3806
+ 361 3837
+ 415 3808
+ 364 3839
= 3840 781
= 3839 1
+ 364 359
+ 354 3843
+ 415 414
+ 409 3845
= 3846 567
spec 1515 359 1516
refl 3844
law 3849
subst 3847 3843 3811 3848 3850
+ 415 567
+ 409 1513
= 3852 3853
spec 1529 354 1530
spec 3854 359 3855
subst 3842 3844 3812 3851 3856
refl 3838
law 3858
subst 3841 3837 3812 3857 3859
spec 3069 3806 3075
subst 3810 3838 3813 3860 3861
subst 3810 3813 2504 3836 3862
+ 386 241
+ 416 279
= 3865 3067
= 279 1
+ 0 3806
spec 3 3806 174
= 279 2
= 278 1
+ 359 354
+ 1 414
= 597 3873
spec 15 359 174
spec 3874 354 3875
+ 359 192
+ 414 191
= 3878 597
refl 3877
law 3880
subst 3879 192 354 2190 3881
= 278 2194
refl 240
law 3884
subst 3883 239 359 1956 3885
subst 3871 3877 3872 3882 3886
subst 3871 3872 3806 3876 3887
refl 241
law 3889
subst 3870 240 3806 3888 3890
subst 3867 3868 3806 3869 3891
refl 3864
law 3893
subst 3866 241 3806 3892 3894
+ 1 279
= 280 3896
= 180 1
+ 364 237
+ 415 179
= 3900 1513
spec 2062 163 2063
refl 3899
law 3903
subst 3901 237 361 3902 3904
+ 1 179
= 180 3906
spec 1995 158 1996
refl 238
law 3909
subst 3907 179 364 3908 3910
subst 3898 3899 1508 3905 3911
subst 3898 1508 386 1517 3912
refl 242
law 3914
subst 3897 238 386 3913 3915
subst 3805 3864 3807 3895 3916
subst 3805 3807 2504 3863 3917
refl 275
law 3919
subst 3804 242 2504 3918 3920
subst 327 3104 2514 3802 3921
subst 327 2514 379 3103 3922
subst 327 379 328 2503 3923
subst 327 328 276 344 3924
mp 277 303 3925
intro 3926
+ 353 335
+ 333 3928
+ 317 1658
+ 312 3930
= 3929 3931
= 1 322
subst 3933 162 167 174 1880
+ 61 332
+ 317 335
+ 3935 3936
+ 307 145
+ 3938 3936
= 3937 3939
= 1 310
subst 3941 255 260 174 2356
+ 267 261
+ 270 264
+ 3943 3944
refl 3945
law 3946
subst 3940 260 255 3942 3947
subst 3932 167 162 3934 3948
mp 274 3927 3949
mp 250 251 3950
intro 3951
mp 235 236 3952
intro 3953
mp 223 174 3954
intro 3955
gen 3956
mp 170 174 3957
intro 3958
dne 3959
mp 202 174 3960
intro 3961
gen 3962
mp 173 174 3963
intro 3964
dne 3965
intro 3966
intro 3967
gen 3968
gen 3969
gen 3970
gen 3971
gen 3972
gen 3973
gen 3974
gen 3975
intro 3976
+ 163 1
= 3978 125
imp 3979 86
all 3980
imp 3981 86
imp 3982 86
= 126 163
imp 3984 86
all 3985
imp 3986 86
= 17 125
imp 3988 86
= 1661 1854
spec 111 1 174
mp 105 3991 174
+ 163 106
= 3993 158
* 125 106
+ 1580 1778
+ 3995 3996
+ 131 3996
= 3997 3998
= 3995 131
* 163 106
= 4001 3995
= 163 125
imp 4002 4003
* 158 106
= 4005 132
= 158 5
imp 4006 4007
all 4008
spec 140 125 174
spec 4009 17 4010
spec 4004 1 4011
* 163 6
+ 4013 1
* 125 6
+ 4015 1
= 4014 4016
= 4013 4015
imp 4017 4018
* 158 95
+ 4020 1
= 4021 8
= 4020 5
imp 4022 4023
all 4024
spec 40 3995 174
spec 4025 131 4026
spec 4019 3996 4027
mp 3999 4028 174
mp 4000 4012 4029
intro 4030
* 163 158
+ 1620 4032
+ 4013 4033
= 4034 1
* 125 3993
+ 1580 4036
+ 158 6
* 163 4038
+ 1620 4039
= 4040 1
* 17 3993
+ 1778 4042
* 125 4038
+ 4032 4044
= 4045 1
+ 17 3996
+ 145 4047
+ 4015 4033
= 1 4049
= 4049 1
+ 145 17
+ 4052 3996
+ 144 125
+ 4054 1
+ 144 126
= 4055 4056
+ 1649 1
+ 1580 8
= 4058 4059
all 4060
spec 23 145 174
spec 4061 17 4062
spec 4057 3996 4063
+ 1 4033
= 4049 4065
= 4015 1
+ 51 1
* 17 4068
+ 51 5
* 125 4070
= 4071 1
+ 17 145
+ 1 125
= 126 4074
spec 15 17 174
spec 4075 145 4076
* 17 51
+ 4078 67
* 125 51
+ 4080 164
= 4081 1
+ 17 67
+ 125 164
= 4084 126
refl 4083
law 4086
subst 4085 67 145 1708 4087
= 4081 1712
spec 53 17 174
refl 4079
law 4091
subst 4089 4078 17 4090 4092
subst 4082 4083 4073 4088 4093
* 125 4068
+ 4080 159
= 4095 4096
* 163 8
+ 319 1603
= 4098 4099
all 4100
spec 71 17 174
spec 4101 51 4102
spec 4097 1 4103
subst 4072 4079 4073 4094 4104
subst 4072 4073 4052 4077 4105
= 4015 159
= 6 1
+ 1 51
spec 15 1 174
spec 14 51 4110
+ 5 51
= 1 4112
= 4112 1
+ 1 0
s 4115
+ 5 0
s 4117
= 4118 106
add0 1
law 4120
refl 4116
law 4122
subst 4119 4115 1 4121 4123
addS 1 0
law 4125
subst 4114 4116 106 4124 4126
refl 4109
law 4128
subst 4113 4109 106 4127 4129
subst 4108 4109 4068 4111 4130
refl 131
law 4132
subst 4107 106 4068 4131 4133
subst 4067 4069 4052 4106 4134
refl 3998
law 4136
subst 4066 131 4052 4135 4137
subst 4051 4053 4048 4064 4138
subst 4050 3998 4048 4139 4137
+ 17 1580
+ 145 4141
+ 1778 4142
+ 125 1620
+ 144 4144
+ 4032 4145
= 4146 1
+ 1778 4141
+ 145 4148
+ 4032 4144
+ 144 4150
= 4151 1670
= 4150 1
+ 1778 1580
+ 17 4154
+ 4032 1620
+ 125 4156
= 4157 126
+ 4032 1
+ 1 4032
= 4159 4160
spec 15 1778 174
spec 4161 1580 4162
refl 4155
law 4164
subst 4158 4154 3996 4163 4165
+ 4032 126
+ 125 4159
= 4167 4168
+ 363 8
+ 363 1
+ 5 4171
= 4170 4172
all 4173
spec 34 1778 174
spec 4174 17 4175
spec 4169 1580 4176
subst 4153 4155 4047 4166 4177
refl 4149
law 4179
subst 4152 4148 4047 4178 4180
+ 4032 1670
+ 144 4159
= 4182 4183
spec 4174 145 4175
spec 4184 4141 4185
subst 4147 4149 4048 4181 4186
= 4045 4159
= 4044 1
+ 1 163
+ 51 4190
* 17 4191
+ 5 158
+ 51 4193
* 125 4194
= 4195 1
+ 145 1580
+ 17 4197
+ 125 1670
= 4199 4056
+ 163 8
+ 5 3978
= 4201 4202
all 4203
spec 34 17 174
spec 4204 145 4205
spec 4200 1580 4206
* 17 4190
+ 4078 4208
* 125 4193
+ 4080 4210
= 4211 1
+ 17 4208
+ 125 4210
= 4214 126
= 4210 1
+ 67 1580
+ 164 1620
+ 1 1620
= 4218 4219
refl 4217
law 4221
subst 4220 67 145 1708 4222
* 125 8
+ 164 159
= 4224 4225
spec 4101 1 4102
spec 4226 163 4227
subst 4216 4217 4197 4223 4228
refl 4213
law 4230
subst 4215 4208 4197 4229 4231
+ 1 4210
= 4211 4233
refl 4209
law 4235
subst 4234 4078 17 4090 4236
subst 4212 4213 4198 4232 4237
spec 4097 4190 4103
subst 4196 4209 4198 4238 4239
subst 4196 4198 4142 4207 4240
= 4044 159
= 4038 1
+ 163 4068
+ 158 4070
= 4245 1
+ 51 3978
+ 158 5
+ 51 4248
= 4249 4068
spec 1674 1 1675
refl 4247
law 4252
subst 4250 3978 4190 4251 4253
+ 158 4068
+ 51 1672
= 4255 4256
spec 1687 51 1688
spec 4257 1 4258
subst 4246 4247 4191 4254 4259
= 4038 1672
refl 3993
law 4262
subst 4261 106 4068 4131 4263
subst 4243 4244 4191 4260 4264
refl 4042
law 4266
subst 4242 3993 4191 4265 4267
subst 4189 4192 4142 4241 4268
refl 4043
law 4270
subst 4188 4042 4142 4269 4271
subst 4046 4143 4048 4187 4272
subst 4046 4048 3998 4140 4273
+ 1620 1603
+ 4032 159
= 4275 4276
= 1 4038
subst 4278 3993 158 174 4263
subst 4277 158 3993 4279 174
subst 4041 4043 3998 4274 4280
+ 125 1778
+ 1580 4282
+ 147 4283
= 1 4040
+ 147 4282
+ 1580 4286
+ 1620 1827
+ 1620 1
+ 1744 4289
= 4288 4290
+ 361 8
+ 361 1
+ 5 4293
= 4292 4294
all 4295
spec 34 1580 174
spec 4296 147 4297
spec 4291 4282 4298
= 4040 4289
= 4039 1
* 125 4191
* 163 4194
= 4303 1
+ 147 1778
+ 125 4305
+ 163 1827
+ 1744 3978
= 4307 4308
+ 158 8
+ 5 1672
= 4310 4311
all 4312
spec 34 125 174
spec 4313 147 4314
spec 4309 1778 4315
* 125 4190
+ 4080 4317
* 163 51
* 163 4193
+ 4319 4320
= 4321 1
+ 125 4317
+ 163 4320
= 4324 3978
= 4320 1
+ 159 1778
+ 319 4032
= 4328 4160
refl 4327
law 4330
subst 4329 159 147 1863 4331
* 158 8
+ 1979 1617
= 4333 4334
all 4335
spec 71 125 174
spec 4336 1 4337
spec 4100 163 4338
subst 4326 4327 4305 4332 4339
refl 4323
law 4341
subst 4325 4317 4305 4340 4342
+ 1 4320
= 4321 4344
spec 53 125 174
refl 4318
law 4347
subst 4345 4080 125 4346 4348
subst 4322 4323 4306 4343 4349
* 163 4068
+ 4319 1603
= 4351 4352
spec 4336 51 4337
spec 4353 4190 4354
subst 4304 4318 4306 4350 4355
subst 4304 4306 4286 4316 4356
= 4039 1603
refl 4036
law 4359
subst 4358 3993 4191 4265 4360
subst 4301 4302 4286 4357 4361
refl 4037
law 4363
subst 4300 4036 4286 4362 4364
subst 4041 4287 4284 4299 4365
subst 4285 4037 4284 4366 4364
+ 147 125
+ 4368 3996
+ 1744 163
+ 4370 4033
= 4371 1
+ 125 3996
+ 147 4373
+ 163 4033
+ 1744 4375
= 4376 1827
+ 163 4289
+ 1620 3978
= 4378 4379
spec 4313 1580 4314
spec 4380 1778 4381
refl 4374
law 4383
subst 4377 4373 4283 4382 4384
+ 4370 1
= 4386 4308
+ 1807 1
+ 1806 8
= 4388 4389
all 4390
spec 23 147 174
spec 4391 125 4392
spec 4387 3996 4393
subst 4372 4374 4284 4385 4394
= 4034 4065
= 4013 1
* 163 4070
= 4398 1
+ 125 147
= 3978 4190
spec 15 125 174
spec 4401 147 4402
+ 4319 319
= 4404 1
+ 125 159
+ 163 319
= 4407 3978
refl 4406
law 4409
subst 4408 159 147 1863 4410
= 4404 1867
refl 4096
law 4413
subst 4412 4080 125 4346 4414
subst 4405 4406 4400 4411 4415
spec 4353 1 4354
subst 4399 4096 4400 4416 4417
subst 4399 4400 4368 4403 4418
= 4013 1603
refl 3995
law 4421
subst 4420 106 4068 4131 4422
subst 4397 4095 4368 4419 4423
refl 3997
law 4425
subst 4396 3995 4368 4424 4426
subst 4035 4369 4284 4395 4427
subst 4035 4284 4037 4367 4428
subst 4035 4037 3998 4281 4429
mp 3999 4031 4430
intro 4431
= 1672 176
= 1 6
= 1 17
refl 5
law 4436
subst 4435 5 106 174 4437
refl 106
law 4439
subst 4434 106 5 4438 4440
subst 4433 5 106 4441 174
mp 3994 4432 4442
mp 142 174 4443
intro 4444
gen 4445
mp 109 3992 4446
intro 4447
dne 4448
intro 4449
= 125 163
= 163 1
= 163 3978
= 1 5
refl 1
law 4455
subst 4454 1 0 174 4456
+ 163 0
= 1 4458
+ 125 0
add0 125
law 4461
refl 4460
law 4463
subst 4459 4460 125 4462 4464
subst 4453 0 1 4457 4465
subst 4452 126 163 174 4466
mp 4451 174 4467
intro 4468
mp 105 4450 4469
mp 37 174 4470
intro 4471
gen 4472
mp 3986 174 4473
intro 4474
dne 4475
intro 4476
= 1663 1
+ 1580 144
= 4479 1
+ 1745 1744
= 1 4481
refl 1854
law 4483
subst 4482 1854 149 1859 4484
subst 4480 149 1854 4485 174
= 1 4479
refl 146
law 4488
subst 4487 146 1661 1702 4489
subst 4478 146 1854 4486 4490
mp 3990 4477 4491
intro 4492
= 1 125
refl 17
law 4495
subst 4494 17 125 174 4496
mp 142 174 4497
intro 4498
mp 3989 4493 4499
intro 4500
= 1672 5
imp 4502 86
all 4503
imp 4504 86
imp 4505 86
= 8 158
imp 4507 86
all 4508
imp 4509 86
imp 4506 4510
spec 119 125 174
spec 4511 17 4512
mp 3983 4513 174
mp 3987 4501 4514
mp 151 174 4515
intro 4516
+ 158 106
= 4518 163
+ 1620 1806
+ 131 4520
+ 3995 4520
= 4521 4522
= 131 3995
= 3995 4001
imp 4525 4451
= 4001 132
= 163 5
imp 4527 4528
all 4529
spec 140 17 174
spec 4530 125 4531
spec 4526 1 4532
= 4016 4014
= 4015 4013
imp 4534 4535
* 163 95
+ 4537 1
= 4538 8
= 4537 5
imp 4539 4540
all 4541
spec 40 131 174
spec 4542 3995 4543
spec 4536 4520 4544
mp 4523 4545 174
mp 4524 4533 4546
subst 4494 17 125 4547 4496
intro 4548
+ 361 349
+ 4015 4550
= 4551 1
* 17 4518
+ 1620 4553
+ 176 6
* 125 4555
+ 361 4556
= 4557 1
* 125 4518
+ 1806 4559
* 163 4555
+ 349 4561
= 4562 1
+ 1806 4144
+ 147 4564
+ 4013 4550
= 1 4566
= 4566 1
+ 1806 1620
+ 4368 4569
+ 349 361
+ 4370 4571
= 4572 1
+ 125 4569
+ 147 4574
+ 163 4571
+ 1744 4576
= 4577 1827
+ 349 1
+ 163 4579
+ 349 3978
= 4580 4581
spec 4313 1806 4314
spec 4582 1620 4583
refl 4575
law 4585
subst 4578 4574 4564 4584 4586
spec 4387 4569 4393
subst 4573 4575 4565 4587 4588
+ 4368 4520
+ 4370 4550
= 4591 4386
+ 1 361
= 4293 4593
spec 15 1620 174
spec 4594 1806 4595
refl 4590
law 4597
subst 4592 4520 4569 4596 4598
+ 1 4550
= 4566 4600
refl 4522
law 4602
subst 4601 3995 4368 4424 4603
subst 4568 4590 4570 4599 4604
subst 4568 4570 4565 4589 4605
subst 4567 4522 4565 4606 4603
+ 147 4144
+ 1806 4608
+ 349 1827
+ 1744 4579
= 4610 4611
+ 362 8
+ 5 2335
= 4613 4614
all 4615
spec 34 1806 174
spec 4616 147 4617
spec 4612 4144 4618
= 4562 4579
= 4561 1
+ 51 1673
* 125 4622
+ 5 176
+ 51 4624
* 163 4625
= 4626 1
+ 147 1620
+ 125 4628
spec 4309 1620 4315
* 125 1673
+ 4080 4631
* 163 4624
+ 4319 4633
= 4634 1
+ 125 4631
+ 163 4633
= 4637 3978
= 4633 1
+ 159 1620
+ 319 361
= 4641 4593
refl 4640
law 4643
subst 4642 159 147 1863 4644
spec 4100 158 4338
subst 4639 4640 4628 4645 4646
refl 4636
law 4648
subst 4638 4631 4628 4647 4649
+ 1 4633
= 4634 4651
refl 4632
law 4653
subst 4652 4080 125 4346 4654
subst 4635 4636 4629 4650 4655
spec 4353 1673 4354
subst 4627 4632 4629 4656 4657
subst 4627 4629 4608 4630 4658
= 4561 1603
= 4555 1
+ 176 4070
= 4662 1
+ 176 5
+ 51 4664
= 4665 4068
spec 1830 1 1831
refl 4256
law 4668
subst 4666 1672 1673 4667 4669
+ 176 4068
+ 51 1684
= 4671 4672
spec 1843 51 1844
spec 4673 1 4674
subst 4663 4256 4622 4670 4675
= 4555 1684
refl 4518
law 4678
subst 4677 106 4068 4131 4679
subst 4661 4255 4622 4676 4680
refl 4559
law 4682
subst 4660 4518 4622 4681 4683
subst 4621 4623 4608 4659 4684
refl 4560
law 4686
subst 4620 4559 4608 4685 4687
subst 4563 4609 4565 4619 4688
subst 4563 4565 4522 4607 4689
+ 361 159
+ 349 1603
= 4691 4692
= 1 4555
subst 4694 4518 163 174 4679
subst 4693 163 4518 4695 174
subst 4558 4560 4522 4690 4696
+ 17 4569
+ 145 4698
= 1 4557
+ 17 1806
+ 145 4701
+ 1620 4702
+ 125 349
+ 144 4704
+ 361 4705
= 4706 1
+ 1620 4701
+ 145 4708
+ 361 4704
+ 144 4710
= 4711 1670
= 4710 1
+ 17 4520
+ 125 4550
= 4715 126
refl 4714
law 4717
subst 4716 4520 4569 4596 4718
+ 361 126
+ 125 4293
= 4720 4721
+ 364 8
+ 5 781
= 4723 4724
all 4725
spec 34 1620 174
spec 4726 17 4727
spec 4722 1806 4728
subst 4713 4714 4698 4719 4729
refl 4709
law 4731
subst 4712 4708 4698 4730 4732
+ 361 1670
+ 144 4293
= 4734 4735
spec 4726 145 4727
spec 4736 4701 4737
subst 4707 4709 4699 4733 4738
= 4557 4293
= 4556 1
* 17 4622
* 125 4625
= 4743 1
+ 145 1806
+ 17 4745
spec 4200 1806 4206
* 17 1673
+ 4078 4748
* 125 4624
+ 4080 4750
= 4751 1
+ 17 4748
+ 125 4750
= 4754 126
= 4750 1
+ 67 1806
+ 164 349
+ 1 349
= 4758 4759
refl 4757
law 4761
subst 4760 67 145 1708 4762
spec 4226 158 4227
subst 4756 4757 4745 4763 4764
refl 4753
law 4766
subst 4755 4748 4745 4765 4767
+ 1 4750
= 4751 4769
refl 4749
law 4771
subst 4770 4078 17 4090 4772
subst 4752 4753 4746 4768 4773
spec 4097 1673 4103
subst 4744 4749 4746 4774 4775
subst 4744 4746 4702 4747 4776
= 4556 159
refl 4553
law 4779
subst 4778 4518 4622 4681 4780
subst 4741 4742 4702 4777 4781
refl 4554
law 4783
subst 4740 4553 4702 4782 4784
subst 4558 4703 4699 4739 4785
subst 4700 4554 4699 4786 4784
+ 4052 4569
spec 4057 4569 4063
+ 4052 4520
+ 4054 4550
= 4791 4055
refl 4790
law 4793
subst 4792 4520 4569 4596 4794
= 4551 4600
refl 4521
law 4797
subst 4796 131 4052 4135 4798
subst 4552 4790 4788 4795 4799
subst 4552 4788 4699 4789 4800
subst 4552 4699 4554 4787 4801
subst 4552 4554 4522 4697 4802
mp 4523 4549 4803
intro 4804
= 1684 158
subst 4806 5 106 4441 174
mp 4519 4805 4807
mp 142 174 4808
intro 4809
gen 4810
mp 109 3992 4811
intro 4812
dne 4813
intro 4814
= 158 1
= 158 1672
+ 158 0
= 1 4818
add0 163
law 4820
refl 4458
law 4822
subst 4819 4458 163 4821 4823
subst 4817 0 1 4457 4824
subst 4816 3978 125 174 4825
mp 4003 174 4826
intro 4827
mp 105 4815 4828
mp 37 174 4829
intro 4830
gen 4831
mp 3981 174 4832
intro 4833
dne 4834
mp 151 174 4835
intro 4836
mp 3983 4517 4837
intro 4838
dne 4839
intro 4840
intro 4841
gen 4842
gen 4843
gen 4844
gen 4845
mp 157 3977 4846
intro 4847
imp 130 86
= 132 131
= 25 125
imp 4851 86
all 4852
imp 4853 86
imp 4524 3988
imp 3987 4855
= 3978 17
imp 4857 86
all 4858
imp 4859 86
= 3995 132
= 125 5
imp 4861 4862
imp 4860 4863
all 4864
spec 137 5 174
spec 4865 17 4866
spec 4856 1 4867
= 3978 5
imp 4869 86
all 4870
imp 4871 86
imp 4872 86
= 8 163
imp 4874 86
all 4875
imp 4876 86
imp 4873 4877
spec 119 17 174
spec 4878 5 4879
mp 4849 4880 174
mp 4854 4868 4881
= 1 4015
subst 4883 131 132 174 4133
mp 4850 4882 4884
subst 4435 5 17 4885 4437
mp 37 174 4886
intro 4887
imp 4000 142
imp 3982 4889
= 1672 17
imp 4891 86
all 4892
imp 4893 86
imp 4894 4529
all 4895
spec 137 17 174
spec 4896 5 4897
spec 4890 1 4898
mp 130 4899 174
mp 133 4900 174
mp 37 174 4901
intro 4902
mp 4849 4888 4903
intro 4904
dne 4905
intro 4906
gen 4907
gen 4908
gen 4909
mp 141 4848 4910
intro 4911
* 1 6
= 4913 0
subst 4452 126 17 174 4466
intro 4915
+ 61 1
= 4917 0
+ 148 1
= 4919 0
imp 4920 104
spec 123 61 174
spec 4921 1 4922
+ 148 5
= 4924 1
* 5 95
= 1 4926
mulS 1 5
law 4928
refl 4913
law 4930
subst 4927 4913 4917 4929 4931
subst 4925 4913 0 174 4932
mp 4918 4923 4933
mp 104 4916 4934
intro 4935
+ 4015 4913
+ 4015 0
= 4937 4938
+ 1 4926
= 4940 4115
= 4926 0
imp 4941 4942
s 125
* 17 4944
+ 1 4945
= 4946 13
= 4945 5
imp 4947 4948
all 4949
spec 46 4913 174
spec 4950 0 4951
spec 4943 4015 4952
+ 4537 4926
= 4954 1
* 126 6
+ 163 5
* 4957 95
= 4958 1
* 17 6
* 125 95
= 4961 1
+ 4537 0
= 1 4963
add0 4015
law 4965
refl 4938
law 4967
subst 4964 4938 4015 4966 4968
= 1 4537
refl 4015
law 4971
subst 4970 4015 4960 174 4972
subst 4962 4015 4938 4969 4973
* 1 95
= 4958 4975
refl 4956
law 4977
subst 4976 126 17 174 4978
subst 4959 4960 4938 4974 4979
+ 61 4054
+ 1 4981
= 1 4958
* 4074 4070
+ 5 163
+ 51 17
* 4985 4986
= 4987 1
+ 1 61
+ 4989 4054
+ 5 148
+ 4991 1
+ 5 4919
= 4992 4993
spec 23 1 174
spec 22 61 4995
spec 4994 4054 4996
* 1 4070
+ 4998 4071
* 5 4986
* 163 4986
+ 5000 5001
= 5002 1
+ 4989 4071
+ 4991 5001
= 5005 4992
= 5001 1
+ 125 144
spec 4401 144 4402
+ 4319 313
= 5010 1
+ 163 313
= 5012 3978
refl 4084
law 5014
subst 5013 164 144 1717 5015
+ 1 313
= 5010 5017
refl 4081
law 5019
subst 5018 4080 125 4346 5020
subst 5011 4084 5008 5016 5021
spec 4353 5 4354
subst 5007 4081 5008 5022 5023
subst 5007 5008 4054 5009 5024
refl 5004
law 5026
subst 5006 4071 4054 5025 5027
+ 1 5001
= 5002 5029
= 5000 1
+ 52 61
* 5 51
+ 5033 148
+ 1 148
= 5034 5035
spec 53 1 174
refl 5032
law 5038
subst 5036 52 1 5037 5039
* 5 4068
+ 5033 56
= 5041 5042
spec 71 1 174
spec 70 51 5044
spec 5043 5 5045
subst 5031 5032 4989 5040 5046
refl 4999
law 5048
subst 5030 4998 4989 5047 5049
subst 5003 5004 4990 5028 5050
* 4985 1
+ 56 1603
= 5052 5053
spec 77 1 174
spec 76 125 5055
spec 5054 4070 5056
subst 4988 4999 4990 5051 5057
subst 4988 4990 4982 4997 5058
* 4074 6
* 4985 95
= 5061 5052
= 95 1
= 25 42
spec 15 5 174
spec 5064 51 5065
+ 17 51
= 1 5067
= 5067 1
+ 17 0
s 5070
= 5071 106
add0 5
law 5073
refl 4118
law 5075
subst 5072 4117 5 5074 5076
addS 5 0
law 5078
subst 5069 4118 6 5077 5079
refl 4112
law 5081
subst 5068 4112 6 5080 5082
subst 5063 4112 4070 5066 5083
refl 5060
law 5085
subst 5062 6 4070 5084 5086
spec 4401 1 4402
subst 4976 126 4074 5088 4978
subst 4959 5060 4984 5087 5089
subst 4959 4984 4982 5059 5090
subst 4983 4956 4982 5091 4978
+ 4054 4989
+ 1580 163
+ 5094 4991
= 5095 1
+ 61 125
+ 1 5097
+ 144 5098
+ 148 163
+ 5 5100
+ 1580 5101
= 5102 1
+ 144 5097
+ 1 5104
+ 1580 5100
+ 5 5106
= 5107 8
+ 1580 4919
+ 148 1698
= 5109 5110
+ 1620 8
+ 5 4289
= 5112 5113
all 5114
spec 34 144 174
spec 5115 61 5116
spec 5111 125 5117
refl 5105
law 5119
subst 5108 5104 4981 5118 5120
+ 5 1698
= 4059 5122
spec 5115 1 5116
spec 5123 5097 5124
subst 5103 5105 4982 5121 5125
+ 125 4989
+ 144 5127
+ 163 4991
+ 1580 5129
= 5130 1698
= 5129 1
+ 125 61
+ 1 5133
+ 163 148
+ 5 5135
= 5136 8
spec 4401 61 4402
refl 5134
law 5139
subst 5137 5133 5097 5138 5140
spec 4313 1 4314
spec 4203 61 5142
subst 5132 5134 5098 5141 5143
refl 5128
law 5145
subst 5131 5127 5098 5144 5146
+ 5094 1
+ 1580 3978
= 5148 5149
+ 1621 1
= 5151 5112
all 5152
spec 23 144 174
spec 5153 125 5154
spec 5150 4989 5155
subst 5096 5128 5099 5147 5156
subst 5096 5099 4982 5126 5157
+ 4054 4913
+ 5094 4926
= 5160 5148
= 4926 1
= 4926 56
subst 5163 6 4070 5084 4931
subst 5162 4998 4989 5047 5164
refl 5159
law 5166
subst 5161 4913 4989 5165 5167
= 4954 4940
= 4537 1
= 4537 1603
subst 5171 6 4070 5084 4972
subst 5170 4071 4054 5025 5172
refl 4937
law 5174
subst 5169 4015 4054 5173 5175
subst 4955 5159 5093 5168 5176
subst 4955 5093 4982 5158 5177
subst 4955 4982 4956 5092 5178
subst 4955 4956 4938 4980 5179
mp 4939 4953 5180
mp 4914 4936 5181
mp 142 174 5182
intro 5183
gen 5184
mp 129 174 5185
intro 5186
dne 5187
intro 5188
intro 5189
gen 5190
gen 5191
gen 5192
mp 138 4912 5193
intro 5194
+ 5 106
= 5196 0
= 106 0
imp 5197 5198
imp 122 5199
all 5200
= 4115 0
= 0 0
imp 5202 5203
ind 122
refl 0
law 5206
intro 5207
mp 5204 5205 5208
= 9 0
nz 8
law 5211
s 18
= 5213 1
+ 17 6
= 1 5215
addS 5 1
law 5217
refl 5196
law 5219
subst 5216 5196 9 5218 5220
subst 5214 5196 0 174 5221
mp 5210 5212 5222
intro 5223
dne 5224
intro 5225
intro 5226
gen 5227
mp 5201 5209 5228
gen 5229
mp 124 5195 5230
intro 5231
= 96 5
imp 5233 86
all 5234
imp 5235 86
imp 5236 86
= 8 95
imp 5238 86
all 5239
imp 5240 86
imp 5237 5241
all 5242
imp 119 5243
all 5244
imp 89 86
imp 121 86
all 5247
imp 5248 86
imp 5246 5249
all 5250
ind 119
spec 89 1 174
mp 89 174 5253
intro 5254
dne 5255
intro 5256
gen 5257
mp 5251 5252 5258
= 25 4944
imp 5260 86
all 5261
imp 5262 86
s 163
= 8 5264
imp 5265 86
all 5266
imp 5267 86
= 8 125
imp 5269 86
all 5270
imp 5271 86
spec 102 1 174
spec 101 17 5273
= 126 5
imp 5275 86
all 5276
imp 5277 86
imp 5278 86
spec 4878 1 174
+ 4944 1
= 5281 17
imp 5282 86
all 5283
imp 5284 86
+ 5264 1
= 5286 5
imp 5287 86
all 5288
imp 5289 86
= 5286 6
imp 5291 86
all 5292
imp 5293 86
imp 4872 5294
spec 102 17 174
spec 5295 1 5296
mp 5278 5297 174
subst 5290 106 5 4438 5298
mp 5285 174 5299
intro 5300
mp 5279 5280 5301
mp 5272 5274 5302
subst 5268 106 5 4438 5303
mp 5263 174 5304
intro 5305
gen 5306
mp 109 3992 5307
intro 5308
dne 5309
mp 5241 174 5310
intro 5311
= 8 4944
imp 5313 86
all 5314
imp 5315 86
spec 89 6 174
subst 5316 0 1 4457 5317
mp 5241 174 5318
intro 5319
mp 105 5312 5320
intro 5321
dne 5322
intro 5323
gen 5324
intro 5325
gen 5326
mp 5245 5259 5327
mp 120 5232 5328
intro 5329
imp 5198 86
= 6 106
imp 5332 86
all 5333
imp 5334 86
imp 5331 5335
imp 111 5336
all 5337
imp 5203 86
= 0 106
imp 5340 86
all 5341
imp 5342 86
imp 5339 5343
ind 111
mp 5203 174 5207
intro 5346
dne 5347
intro 5348
mp 5344 5345 5349
= 106 106
spec 5333 1 174
mp 5351 5352 4440
intro 5353
intro 5354
intro 5355
gen 5356
mp 5338 5350 5357
mp 112 5330 5358
intro 5359
= 5281 95
imp 5361 86
all 5362
imp 5363 86
spec 5362 1 174
+ 4944 5
= 5366 106
+ 125 5
= 1 5368
refl 25
law 5370
subst 5369 25 5 174 5371
subst 4435 5 25 5372 4437
= 5366 1
+ 51 42
s 25
s 5368
= 1 5377
= 5377 1
+ 42 51
+ 5 125
+ 5381 51
= 5382 1
+ 1 4986
+ 5 4068
+ 51 8
= 5385 5386
spec 34 1 174
spec 33 51 5388
spec 5387 17 5389
+ 1 5067
+ 125 51
+ 5 5392
= 5393 8
spec 4075 51 4076
refl 5391
law 5396
subst 5394 5067 4986 5395 5397
+ 5381 1
+ 5 126
= 5399 5400
spec 22 17 4995
spec 5401 51 5402
subst 5383 5391 5384 5398 5403
subst 5383 5384 5375 5390 5404
s 42
= 1 5382
+ 42 0
s 5408
+ 5381 0
s 5410
= 5411 106
add0 42
law 5413
refl 5409
law 5415
subst 5412 5408 42 5414 5416
addS 42 0
law 5418
subst 5383 5409 5406 5417 5419
refl 5380
law 5421
subst 5407 5380 5406 5420 5422
= 5377 106
spec 4075 1 4076
refl 5376
law 5426
subst 5424 25 42 5425 5427
subst 5379 5406 5380 5423 5428
subst 5379 5380 5375 5405 5429
subst 5378 5376 5375 5430 5427
+ 4986 1
+ 51 125
+ 5433 5
= 5434 1
+ 51 25
+ 51 5368
= 5437 4068
refl 5436
law 5439
subst 5438 25 42 5425 5440
+ 5433 1
+ 51 126
= 5442 5443
+ 4070 1
= 5445 5386
all 5446
spec 23 51 174
spec 5447 17 5448
spec 5444 1 5449
subst 5435 5436 5375 5441 5450
= 5366 13
= 4944 1
= 1 5392
= 5392 1
s 4460
= 5456 106
add0 17
law 5458
refl 5071
law 5460
subst 5457 5070 17 5459 5461
addS 17 0
law 5463
subst 5455 5071 95 5462 5464
refl 5067
law 5466
subst 5454 5067 95 5465 5467
subst 5453 5067 4986 5395 5468
refl 96
law 5470
subst 5452 95 4986 5469 5471
subst 5374 5432 5375 5451 5472
subst 5374 5375 5376 5431 5473
subst 5367 25 5 5373 5474
mp 97 5365 5475
intro 5476
mp 5364 174 5477
intro 5478
gen 5479
mp 93 174 5480
intro 5481
dne 5482
intro 5483
gen 5484
gen 5485
mp 103 5360 5486
intro 5487
spec 87 1 174
spec 3 1 174
mp 3 5489 5490
intro 5491
gen 5492
mp 90 5488 5493
intro 5494
* 66 106
* 17 132
= 5496 5497
imp 81 5498
all 5499
* 56 0
* 1 0
* 5 5502
= 5501 5503
ind 81
* 66 0
= 5506 1
= 0 1
* 5 0
* 17 0
= 5510 67
= 1 5509
mul0 1
law 5513
refl 5502
law 5515
subst 5512 5502 0 5514 5516
refl 5509
law 5518
subst 5511 0 5502 5517 5519
= 1 5510
mul0 5
law 5522
subst 5521 5509 0 5523 5519
subst 5508 5509 5503 5520 5524
mul0 56
law 5526
subst 5507 0 5503 5525 5527
mp 5504 5505 5528
* 318 6
= 5530 1
+ 79 66
* 318 5
+ 5533 318
= 5534 1
+ 80 66
* 125 66
+ 5537 318
= 5538 1
+ 56 5
* 17 5540
+ 66 17
* 125 5542
= 5543 159
= 1 4960
mulS 5 1
law 5546
refl 132
law 5548
subst 5545 132 5540 5547 5549
refl 5541
law 5551
subst 5544 5540 132 5550 5552
= 1 5543
+ 66 1
* 125 5555
+ 5537 159
= 5556 5557
spec 4101 56 4102
spec 5558 5 5559
subst 5554 5541 5536 5560 5552
subst 5539 5541 5497 5553 5561
+ 1 318
= 5534 5563
refl 5532
law 5565
subst 5564 79 80 174 5566
subst 5535 5536 5497 5562 5567
mulS 66 1
law 5569
subst 5531 5532 5497 5568 5570
intro 5571
gen 5572
mp 5500 5529 5573
gen 5574
gen 5575
mp 84 5495 5576
intro 5577
+ 125 17
* 5579 5
= 5580 1
* 1 18
* 5 5579
= 5583 1
+ 145 61
+ 144 148
= 5586 1
+ 67 61
+ 164 148
+ 164 1
= 5589 5590
spec 63 1 174
spec 62 5 5592
refl 5588
law 5594
subst 5591 61 56 5593 5595
= 5586 5035
spec 62 17 5592
refl 5585
law 5599
subst 5597 145 67 5598 5600
subst 5587 5588 74 5596 5601
* 5 126
+ 144 56
= 5603 5604
spec 70 17 5044
spec 5605 5 5606
subst 5584 5585 74 5602 5607
* 5579 1
* 1 5579
= 5609 5610
spec 63 18 174
spec 5611 1 5612
subst 5581 5582 74 5608 5613
gen 5614
gen 5615
gen 5616
mp 78 5578 5617
intro 5618
* 17 5196
+ 66 131
= 5620 5621
imp 69 5622
all 5623
* 5 4115
+ 56 5509
= 5625 5626
ind 69
* 17 4117
= 5629 1
= 66 1
+ 56 0
+ 66 0
= 5633 5555
refl 5632
law 5635
subst 5634 0 5509 5524 5636
= 1 5633
add0 56
law 5639
subst 5638 5632 56 5640 5636
subst 5631 5632 5626 5637 5641
= 5629 67
refl 5625
law 5644
subst 5643 4115 1 4121 5645
subst 5630 56 5626 5642 5646
mp 5627 5628 5647
* 125 5215
= 5649 1
* 17 9
* 125 5213
= 5652 1
+ 65 17
* 125 18
+ 5655 125
= 5656 1
+ 68 17
+ 318 164
+ 5659 125
= 5660 1
+ 67 17
+ 66 5662
+ 164 125
+ 318 5664
+ 318 1
= 5665 5666
mulS 17 1
law 5668
subst 4883 131 5662 5669 4133
refl 5663
law 5671
subst 5667 5662 131 5670 5672
+ 5659 1
+ 318 5590
= 5674 5675
* 163 125
+ 5677 5
+ 5678 1
+ 5677 8
= 5679 5680
all 5681
spec 23 66 174
spec 5682 67 5683
spec 5676 17 5684
subst 5661 5663 5621 5673 5685
= 5656 4074
refl 5654
law 5688
subst 5687 65 68 174 5689
subst 5657 5658 5621 5686 5690
mulS 17 8
law 5692
subst 5653 5654 5621 5691 5693
= 5649 159
refl 5620
law 5696
subst 5695 5196 9 5218 5697
subst 5650 5651 5621 5694 5698
intro 5699
gen 5700
mp 5624 5648 5701
gen 5702
gen 5703
mp 72 5619 5704
intro 5705
* 106 5
= 132 5707
imp 62 5708
all 5709
= 5502 48
ind 62
= 5509 1
* 0 5
= 1 5714
spec 49 1 174
refl 48
law 5717
subst 5715 48 0 5716 5718
subst 5713 0 48 5719 5514
mp 5711 5712 5720
= 4960 1
= 5542 1
+ 61 5
* 6 17
= 1 5725
spec 59 1 174
spec 58 5 5727
refl 5707
law 5729
subst 5726 5707 5724 5728 5730
= 5542 42
refl 5540
law 5733
subst 5732 56 61 174 5734
subst 5723 5724 5707 5731 5735
subst 5722 5540 5707 5736 5547
intro 5737
gen 5738
mp 5710 5721 5739
gen 5740
mp 64 5706 5741
intro 5742
* 6 106
+ 132 106
= 5744 5745
imp 58 5746
all 5747
* 106 0
+ 5502 0
= 5749 5750
ind 58
* 6 0
= 5753 1
+ 5509 0
= 1 5755
add0 5502
law 5757
refl 5750
law 5759
subst 5756 5750 5502 5758 5760
subst 5508 5502 5750 5761 5517
mul0 106
law 5763
subst 5754 0 5750 5762 5764
mp 5751 5752 5765
* 95 6
= 5767 1
+ 55 6
* 95 5
+ 5770 95
= 5771 1
+ 57 6
+ 66 5
+ 5774 95
= 5775 1
+ 57 5
s 5777
+ 5774 17
s 5779
= 5780 1
+ 5540 1
s 5782
+ 5542 5
s 5784
= 5785 1
+ 5540 106
+ 5542 6
+ 1 6
= 5788 5789
refl 5787
law 5791
subst 5790 5540 132 5550 5792
= 1 5788
addS 5540 1
law 5795
subst 5794 5787 5783 5796 5792
subst 5786 5787 5745 5793 5797
= 5780 106
+ 5774 1
+ 5555 5
= 5800 5801
+ 318 5
+ 5803 1
+ 5666 5
= 5804 5805
all 5806
spec 29 56 174
spec 5807 1 5808
spec 5802 5 5809
refl 5778
law 5811
subst 5799 5777 5782 5810 5812
subst 5781 5783 5745 5798 5813
addS 57 5
law 5815
subst 5776 5778 5745 5814 5816
+ 1 95
= 5771 5818
refl 5769
law 5820
subst 5819 55 57 174 5821
subst 5772 5773 5745 5817 5822
mulS 6 1
law 5824
subst 5768 5769 5745 5823 5825
intro 5826
gen 5827
mp 5748 5766 5828
gen 5829
mp 60 5743 5830
intro 5831
= 5033 1
+ 5502 1
+ 5509 5
= 5835 1
= 5835 13
refl 5834
law 5838
subst 5837 5502 0 5514 5839
subst 5836 2 1 5490 5840
mulS 1 0
law 5842
subst 5833 5834 1 5841 5843
gen 5844
mp 54 5832 5845
intro 5846
* 0 106
= 5848 0
imp 49 5849
all 5850
* 0 0
= 5852 0
ind 49
mul0 0
law 5855
mp 5853 5854 5856
* 0 6
= 5858 1
+ 48 0
+ 5714 0
= 5861 1
add0 48
law 5863
subst 5862 48 0 174 5864
mulS 0 1
law 5866
subst 5859 5860 0 5865 5867
intro 5868
gen 5869
mp 5851 5857 5870
mp 50 5847 5871
intro 5872
= 126 25
imp 5874 142
= 3978 8
imp 5876 4528
all 5877
spec 40 17 174
spec 5878 5 5879
spec 5875 1 5880
= 5368 1
= 5381 1
spec 14 5 4110
subst 5883 13 8 5884 174
subst 5882 42 8 5885 5425
mp 36 5881 5886
intro 5887
gen 5888
gen 5889
gen 5890
mp 47 5873 5891
intro 5892
+ 17 106
= 5894 5196
imp 5895 37
imp 38 5896
all 5897
= 4117 4115
imp 5899 151
ind 38
= 17 1
= 5070 1
subst 5903 4115 1 4121 174
= 1 5070
refl 4117
law 5906
subst 5905 4117 5 5074 5907
subst 5902 4117 1 5904 5908
intro 5909
mp 5900 5901 5910
= 5376 9
inj 25 8
law 5913
+ 125 6
= 5915 1
subst 5916 5196 9 5218 174
= 1 5915
addS 17 1
law 5919
refl 5894
law 5921
subst 5918 5894 5376 5920 5922
subst 5379 5894 9 5917 5923
mp 5912 5914 5924
mp 36 174 5925
intro 5926
intro 5927
gen 5928
mp 5898 5911 5929
gen 5930
gen 5931
mp 41 5893 5932
intro 5933
+ 125 18
= 5935 1
+ 5579 5
= 5937 1
+ 5 17
+ 5939 1
+ 17 125
+ 5941 1
+ 17 126
= 5942 5943
+ 5368 1
+ 125 8
= 5945 5946
all 5947
spec 23 5 174
spec 5948 17 5949
spec 5944 1 5950
= 5937 13
spec 4075 5 4076
refl 19
law 5954
subst 5952 18 5939 5953 5955
subst 5938 5940 31 5951 5956
= 1 5937
+ 5579 1
+ 125 25
= 5959 5960
+ 4957 1
= 5962 4201
all 5963
spec 23 17 174
spec 5964 5 5965
spec 5961 1 5966
subst 5958 19 20 5967 5955
subst 5936 19 31 5957 5968
gen 5969
gen 5970
gen 5971
mp 35 5934 5972
intro 5973
+ 17 13
+ 5368 17
= 1 5976
spec 5964 1 5965
spec 5947 5 5978
refl 26
law 5980
subst 5977 26 5975 5979 5981
= 5935 126
spec 5064 1 5065
refl 20
law 5985
subst 5983 8 13 5984 5986
subst 5936 5975 26 5982 5987
subst 5938 20 26 5988 5967
gen 5989
gen 5990
gen 5991
mp 30 5974 5992
intro 5993
+ 18 106
+ 17 5196
= 5995 5996
imp 21 5997
all 5998
+ 8 0
+ 5 4115
= 6000 6001
ind 21
+ 18 0
= 6004 1
= 18 25
= 1 4117
refl 4115
law 6008
subst 6007 4115 1 4121 6009
refl 8
law 6011
subst 6006 1 4115 6010 6012
add0 8
law 6014
subst 6005 8 6001 6013 6015
mp 6002 6003 6016
+ 5579 6
= 6018 1
s 19
s 5937
= 6021 1
s 20
s 5935
= 6024 1
+ 17 9
+ 125 5213
= 6027 126
refl 6026
law 6029
subst 6028 9 5196 5221 6030
= 1 6027
addS 17 8
law 6033
subst 6032 6026 6023 6034 6030
subst 6025 6026 5996 6031 6035
= 6021 106
refl 6020
law 6038
subst 6037 19 20 174 6039
subst 6022 6023 5996 6036 6040
addS 18 1
law 6042
subst 6019 6020 5996 6041 6043
intro 6044
gen 6045
mp 5999 6017 6046
gen 6047
gen 6048
mp 24 5994 6049
intro 6050
+ 106 5
= 5196 6052
imp 14 6053
all 6054
= 4115 2
ind 14
= 4117 1
+ 0 5
= 1 6059
refl 2
law 6061
subst 6060 2 1 5490 6062
subst 6058 1 2 6063 4121
mp 6056 6057 6064
= 5215 1
s 13
+ 6 17
= 1 6068
spec 11 1 174
spec 10 5 6070
refl 6052
law 6072
subst 6069 6052 6067 6071 6073
= 5213 106
refl 9
law 6076
subst 6075 8 13 174 6077
subst 5214 6067 6052 6074 6078
subst 6066 9 6052 6079 5218
intro 6080
gen 6081
mp 6055 6065 6082
gen 6083
mp 16 6051 6084
intro 6085
+ 6 106
s 5196
= 6087 6088
imp 10 6089
all 6090
+ 106 0
= 6092 4116
ind 10
+ 6 0
= 6095 1
subst 5332 1 4115 6010 4440
add0 106
law 6098
subst 6096 106 4116 6097 6099
mp 6093 6094 6100
+ 95 6
= 6102 1
s 7
+ 95 5
s 6105
= 6106 1
s 9
s 5213
= 6109 106
refl 6108
law 6111
subst 6110 9 5196 5221 6112
= 6106 106
refl 6104
law 6115
subst 6114 7 9 174 6116
subst 6107 6108 6088 6113 6117
addS 6 1
law 6119
subst 6103 6104 6088 6118 6120
intro 6121
gen 6122
mp 6091 6101 6123
gen 6124
mp 12 6086 6125
intro 6126
+ 0 106
= 6128 106
imp 3 6129
all 6130
+ 0 0
= 6132 0
ind 3
add0 0
law 6135
mp 6133 6134 6136
+ 0 6
= 6138 1
s 2
s 6059
= 6141 106
refl 6140
law 6143
subst 6142 2 1 174 6144
addS 0 1
law 6146
subst 6139 6140 106 6145 6147
intro 6148
gen 6149
mp 6131 6137 6150
mp 4 6127 6151"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 + ((n3 * n6) + (n2 * n7))) = (n1 + ((n2 * n6) + (n3 * n7)))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n4 + (0 + ((n7 * n8) + (n6 * n9)))) = (n5 + (0 + ((n6 * n8) + (n7 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((n2 * n4) + (n3 * n5)) + (0 + ((n1 * n8) + (n0 * n9)))) = (((n3 * n4) + (n2 * n5)) + (0 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((n0 + ((n3 * n6) + (n2 * n7))) = (n1 + ((n2 * n6) + (n3 * n7)))) → ((∃ n8 : Nat, (∃ n9 : Nat, ((n4 + (0 + ((n7 * n8) + (n6 * n9)))) = (n5 + (0 + ((n6 * n8) + (n7 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((((n2 * n4) + (n3 * n5)) + (0 + ((n1 * n8) + (n0 * n9)))) = (((n3 * n4) + (n2 * n5)) + (0 + ((n0 * n8) + (n1 * n9))))))))))))))))) :=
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
