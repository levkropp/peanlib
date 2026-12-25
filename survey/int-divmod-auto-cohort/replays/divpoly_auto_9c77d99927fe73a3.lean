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
  peanis_table% "v n5
v n6
v n1
* 1 2
v n7
v n0
* 4 5
+ 3 6
+ 0 7
v n4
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
v n9
* 4 21
v n8
* 1 23
+ 22 24
v n3
* 9 26
v n2
* 0 28
+ 27 29
+ 25 30
* 1 21
* 4 23
+ 32 33
* 0 26
* 9 28
+ 35 36
+ 34 37
= 31 38
* 5 26
* 2 28
+ 40 41
+ 21 42
* 2 26
* 5 28
+ 44 45
+ 23 46
= 43 47
imp 39 48
imp 20 49
imp 14 50
all 51
all 52
all 53
all 54
all 55
all 56
all 57
all 58
all 59
all 60"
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
v n9
+ 158 149
v n7
+ 160 0
* 159 161
v n8
+ 163 146
v n6
+ 165 0
* 164 166
+ 162 167
* 164 161
* 159 166
+ 169 170
= 168 171
= 161 166
imp 173 86
+ 163 0
= 175 161
imp 176 86
v n10
v n4
* 5 179
* 17 125
+ 180 181
+ 178 182
* 183 175
* 1 161
+ 184 185
* 1 175
* 183 161
+ 187 188
= 186 189
= 183 1
imp 190 191
imp 177 192
+ 158 0
= 194 175
imp 195 86
* 5 194
+ 197 187
* 1 194
* 5 175
+ 199 200
= 198 201
imp 202 151
imp 196 203
all 204
+ 178 0
= 206 17
imp 207 86
* 5 206
+ 209 145
* 1 206
+ 211 148
= 210 212
imp 213 151
imp 208 214
all 215
all 216
hyp
spec 156 161 218
spec 217 166 219
spec 205 159 220
spec 193 164 221
mp 174 222 218
v n5
* 165 5
* 160 1
+ 225 226
+ 224 227
* 228 125
* 160 5
* 165 1
+ 230 231
+ 179 232
* 233 17
+ 229 234
* 160 158
* 165 163
+ 236 237
* 179 125
* 224 17
+ 239 240
+ 238 241
* 242 51
* 165 158
* 160 163
+ 244 245
* 224 125
* 179 17
+ 247 248
+ 246 249
* 250 0
+ 243 251
+ 235 252
* 233 125
* 228 17
+ 254 255
* 250 51
* 242 0
+ 257 258
+ 256 259
= 253 260
+ 168 260
+ 171 260
= 262 263
* 17 179
+ 265 144
+ 158 266
* 267 161
+ 184 268
+ 269 1
* 267 175
+ 271 188
+ 272 1
= 270 273
= 269 272
imp 274 275
v n11
* 17 224
* 125 179
+ 278 279
+ 277 280
* 281 194
* 125 224
+ 283 265
+ 178 284
* 285 175
+ 282 286
+ 287 1
= 288 8
= 287 5
imp 289 290
all 291
spec 40 168 218
spec 292 171 293
spec 276 260 294
mp 264 295 218
intro 296
* 163 17
+ 298 230
+ 224 299
* 300 179
* 160 17
* 163 5
+ 302 303
+ 165 304
* 305 125
+ 301 306
* 160 178
* 163 158
+ 308 309
* 165 179
+ 311 247
+ 310 312
* 313 51
* 163 178
+ 315 236
* 224 179
* 165 125
+ 317 318
+ 316 319
* 320 0
+ 314 321
+ 307 322
+ 269 323
= 324 1
+ 171 253
+ 272 323
= 273 327
* 305 179
* 300 125
+ 329 330
* 320 51
* 313 0
+ 332 333
+ 331 334
= 1 335
refl 253
law 337
subst 336 253 260 218 338
refl 263
law 340
subst 328 260 253 339 341
* 17 165
* 1 343
* 17 160
* 1 345
* 125 165
* 1 347
* 125 160
* 1 349
* 5 343
* 5 345
* 5 347
* 5 349
+ 245 236
+ 244 355
+ 237 356
+ 283 357
+ 279 358
+ 278 359
+ 265 360
+ 354 361
+ 353 362
+ 352 363
+ 351 364
+ 350 365
+ 348 366
+ 346 367
+ 344 368
+ 272 335
= 1 370
= 370 1
+ 354 246
+ 351 373
+ 348 374
+ 346 375
+ 237 236
+ 283 377
+ 279 378
+ 278 379
+ 265 380
+ 353 381
+ 352 382
+ 350 383
+ 344 384
+ 376 385
* 125 163
* 5 387
* 179 160
* 5 389
* 17 349
* 179 163
* 17 392
+ 393 310
+ 391 394
+ 390 395
+ 388 396
* 5 392
* 17 387
* 17 389
* 179 224
* 179 165
+ 236 315
+ 402 403
+ 401 404
+ 347 405
+ 283 406
+ 400 407
+ 399 408
+ 398 409
+ 354 410
+ 397 411
= 412 1
+ 344 367
+ 346 414
+ 354 1
+ 388 416
+ 388 1
+ 354 418
= 417 419
* 179 158
* 17 421
+ 422 8
+ 422 1
+ 5 424
= 423 425
all 426
spec 34 346 218
spec 427 344 428
spec 420 367 429
+ 375 385
+ 346 431
+ 396 411
+ 388 433
= 434 418
= 433 1
+ 344 366
+ 348 437
+ 390 416
+ 390 1
+ 354 440
= 439 441
* 224 163
* 17 443
+ 444 8
+ 444 1
+ 5 446
= 445 447
all 448
spec 34 348 218
spec 449 344 450
spec 442 366 451
+ 374 385
+ 348 453
+ 395 411
+ 390 455
= 456 440
= 455 1
+ 350 364
+ 344 459
+ 351 460
+ 309 315
+ 308 462
+ 236 463
+ 402 464
+ 401 465
+ 347 466
+ 283 467
+ 393 468
+ 400 469
+ 399 470
+ 398 471
+ 354 472
+ 391 473
= 474 1
+ 351 459
+ 344 476
+ 391 472
+ 354 478
= 479 416
+ 398 1
+ 391 481
+ 391 1
+ 398 483
= 482 484
* 125 392
+ 486 8
+ 486 1
+ 5 488
= 487 489
all 490
spec 34 351 218
spec 491 350 492
spec 485 364 493
refl 477
law 495
subst 480 476 366 494 496
+ 391 416
+ 354 483
= 498 499
spec 491 344 492
spec 500 459 501
subst 475 477 437 497 502
+ 373 385
+ 351 504
+ 394 411
+ 391 506
= 507 483
= 506 1
+ 353 361
+ 352 510
+ 350 511
+ 344 512
+ 354 513
+ 400 468
+ 399 515
+ 398 516
+ 354 517
+ 393 518
= 519 1
+ 354 512
+ 344 521
+ 393 517
+ 354 523
= 524 416
= 523 1
+ 354 511
+ 350 527
+ 393 516
+ 398 529
= 530 481
= 529 1
+ 354 510
+ 352 533
+ 393 515
+ 399 535
+ 399 1
= 536 537
+ 400 1
+ 393 539
+ 393 1
+ 400 541
= 540 542
* 224 158
* 125 544
+ 545 8
+ 545 1
+ 5 547
= 546 548
all 549
spec 34 354 218
spec 550 353 551
spec 543 361 552
refl 534
law 554
subst 538 533 363 553 555
+ 393 537
+ 399 541
= 557 558
spec 550 352 551
spec 559 510 560
subst 532 534 364 556 561
refl 528
law 563
subst 531 527 364 562 564
+ 393 481
+ 398 541
= 566 567
spec 550 350 551
spec 568 511 569
subst 526 528 459 565 570
refl 522
law 572
subst 525 521 459 571 573
+ 393 416
+ 354 541
= 575 576
spec 550 344 551
spec 577 512 578
subst 520 522 460 574 579
+ 246 385
+ 354 581
+ 310 411
+ 393 583
= 584 541
= 583 1
+ 237 355
+ 283 587
+ 279 588
+ 278 589
+ 265 590
+ 353 591
+ 352 592
+ 350 593
+ 344 594
+ 244 595
+ 236 462
+ 402 597
+ 401 598
+ 347 599
+ 283 600
+ 400 601
+ 399 602
+ 398 603
+ 354 604
+ 308 605
= 606 1
+ 244 594
+ 344 608
+ 308 604
+ 354 610
= 611 416
= 610 1
+ 244 593
+ 350 614
+ 308 603
+ 398 616
= 617 481
= 616 1
+ 244 592
+ 352 620
+ 308 602
+ 399 622
= 623 537
= 622 1
+ 244 591
+ 353 626
+ 308 601
+ 400 628
= 629 539
= 628 1
+ 244 590
+ 265 632
+ 308 600
+ 283 634
+ 283 1
= 635 636
= 634 1
+ 244 589
+ 278 639
+ 308 599
+ 347 641
+ 347 1
= 642 643
= 641 1
+ 244 588
+ 279 646
+ 308 598
+ 401 648
+ 401 1
= 649 650
= 648 1
+ 244 587
+ 283 653
+ 308 597
+ 402 655
+ 402 1
= 656 657
+ 236 1
+ 308 659
+ 308 1
+ 236 661
= 660 662
* 163 277
+ 664 8
+ 664 1
+ 5 666
= 665 667
all 668
spec 34 244 218
spec 669 237 670
spec 663 355 671
refl 654
law 673
subst 658 653 357 672 674
+ 308 657
+ 402 661
= 676 677
spec 669 283 670
spec 678 587 679
subst 652 654 358 675 680
refl 647
law 682
subst 651 646 358 681 683
+ 308 650
+ 401 661
= 685 686
spec 669 279 670
spec 687 588 688
subst 645 647 359 684 689
refl 640
law 691
subst 644 639 359 690 692
+ 308 643
+ 347 661
= 694 695
spec 669 278 670
spec 696 589 697
subst 638 640 360 693 698
refl 633
law 700
subst 637 632 360 699 701
+ 308 636
+ 283 661
= 703 704
spec 669 265 670
spec 705 590 706
subst 631 633 361 702 707
refl 627
law 709
subst 630 626 361 708 710
+ 308 539
+ 400 661
= 712 713
spec 669 353 670
spec 714 591 715
subst 625 627 510 711 716
refl 621
law 718
subst 624 620 510 717 719
+ 308 537
+ 399 661
= 721 722
spec 669 352 670
spec 723 592 724
subst 619 621 511 720 725
refl 615
law 727
subst 618 614 511 726 728
+ 308 481
+ 398 661
= 730 731
spec 669 350 670
spec 732 593 733
subst 613 615 512 729 734
refl 609
law 736
subst 612 608 512 735 737
+ 308 416
+ 354 661
= 739 740
spec 669 344 670
spec 741 594 742
subst 607 609 513 738 743
+ 245 385
+ 244 745
+ 309 411
+ 308 747
= 748 661
= 747 1
+ 245 384
+ 344 751
+ 309 410
+ 354 753
= 754 416
= 753 1
+ 245 383
+ 350 757
+ 309 409
+ 398 759
= 760 481
= 759 1
+ 245 382
+ 352 763
+ 309 408
+ 399 765
= 766 537
= 765 1
+ 245 381
+ 353 769
+ 309 407
+ 400 771
= 772 539
= 771 1
+ 245 380
+ 265 775
+ 309 406
+ 283 777
= 778 636
= 777 1
+ 245 379
+ 278 781
+ 309 405
+ 347 783
= 784 643
= 783 1
+ 245 378
+ 279 787
+ 309 404
+ 401 789
= 790 650
= 789 1
+ 245 377
+ 283 793
+ 309 403
+ 402 795
= 796 657
+ 309 659
+ 309 1
+ 236 799
= 798 800
* 158 178
+ 802 8
+ 802 1
+ 5 804
= 803 805
all 806
spec 34 245 218
spec 807 237 808
spec 801 236 809
refl 794
law 811
subst 797 793 587 810 812
+ 309 657
+ 402 799
= 814 815
spec 807 283 808
spec 816 377 817
subst 792 794 588 813 818
refl 788
law 820
subst 791 787 588 819 821
+ 309 650
+ 401 799
= 823 824
spec 807 279 808
spec 825 378 826
subst 786 788 589 822 827
refl 782
law 829
subst 785 781 589 828 830
+ 309 643
+ 347 799
= 832 833
spec 807 278 808
spec 834 379 835
subst 780 782 590 831 836
refl 776
law 838
subst 779 775 590 837 839
+ 309 636
+ 283 799
= 841 842
spec 807 265 808
spec 843 380 844
subst 774 776 591 840 845
refl 770
law 847
subst 773 769 591 846 848
+ 309 539
+ 400 799
= 850 851
spec 807 353 808
spec 852 381 853
subst 768 770 592 849 854
refl 764
law 856
subst 767 763 592 855 857
+ 309 537
+ 399 799
= 859 860
spec 807 352 808
spec 861 382 862
subst 762 764 593 858 863
refl 758
law 865
subst 761 757 593 864 866
+ 309 481
+ 398 799
= 868 869
spec 807 350 808
spec 870 383 871
subst 756 758 594 867 872
refl 752
law 874
subst 755 751 594 873 875
+ 309 416
+ 354 799
= 877 878
spec 807 344 808
spec 879 384 880
subst 750 752 595 876 881
refl 746
law 883
subst 749 745 595 882 884
+ 310 1
+ 308 799
= 886 887
+ 664 5
+ 889 1
= 890 665
all 891
spec 23 244 218
spec 892 245 893
spec 888 385 894
subst 586 746 596 885 895
subst 586 596 513 744 896
refl 582
law 898
subst 585 581 513 897 899
+ 394 1
+ 393 886
= 901 902
+ 545 5
+ 904 1
= 905 546
all 906
spec 23 354 218
spec 907 246 908
spec 903 385 909
subst 509 582 514 900 910
subst 509 514 460 580 911
refl 505
law 913
subst 508 504 460 912 914
+ 395 1
+ 391 901
= 916 917
+ 486 5
+ 919 1
= 920 487
all 921
spec 23 351 218
spec 922 373 923
spec 918 385 924
subst 458 505 461 915 925
subst 458 461 437 503 926
refl 454
law 928
subst 457 453 437 927 929
+ 396 1
+ 390 916
= 931 932
+ 444 5
+ 934 1
= 935 445
all 936
spec 23 348 218
spec 937 374 938
spec 933 385 939
subst 436 454 438 930 940
subst 436 438 414 452 941
refl 432
law 943
subst 435 431 414 942 944
+ 397 1
+ 388 931
= 946 947
+ 422 5
+ 949 1
= 950 423
all 951
spec 23 346 218
spec 952 375 953
spec 948 385 954
subst 413 432 415 945 955
subst 413 415 369 430 956
+ 376 253
+ 397 335
= 959 946
= 335 1
+ 265 283
+ 353 962
+ 352 963
+ 350 964
+ 344 965
+ 279 377
+ 278 967
+ 966 968
+ 283 402
+ 400 970
+ 399 971
+ 398 972
+ 354 973
+ 401 403
+ 347 975
+ 974 976
= 977 1
+ 965 968
+ 344 979
+ 973 976
+ 354 981
= 982 416
= 981 1
+ 964 968
+ 350 985
+ 972 976
+ 398 987
= 988 481
= 987 1
+ 963 968
+ 352 991
+ 971 976
+ 399 993
= 994 537
= 993 1
+ 962 968
+ 353 997
+ 970 976
+ 400 999
= 1000 539
= 999 1
+ 283 968
+ 265 1003
+ 402 976
+ 283 1005
= 1006 636
= 1005 1
+ 283 967
+ 278 1009
+ 402 975
+ 347 1011
= 1012 643
+ 402 650
+ 401 657
= 1014 1015
* 224 160
+ 1017 8
+ 1017 1
+ 5 1019
= 1018 1020
all 1021
spec 34 283 218
spec 1022 279 1023
spec 1016 377 1024
refl 1010
law 1026
subst 1013 1009 379 1025 1027
+ 402 643
+ 347 657
= 1029 1030
spec 1022 278 1023
spec 1031 967 1032
subst 1008 1010 380 1028 1033
refl 1004
law 1035
subst 1007 1003 380 1034 1036
+ 970 1
+ 283 657
= 1038 1039
+ 402 5
+ 1041 1
+ 402 8
= 1042 1043
all 1044
spec 23 265 218
spec 1045 283 1046
spec 1040 968 1047
subst 1002 1004 381 1037 1048
refl 998
law 1050
subst 1001 997 381 1049 1051
+ 971 1
+ 400 1038
= 1053 1054
* 125 443
+ 1056 5
+ 1057 1
+ 1056 8
= 1058 1059
all 1060
spec 23 353 218
spec 1061 962 1062
spec 1055 968 1063
subst 996 998 382 1052 1064
refl 992
law 1066
subst 995 991 382 1065 1067
+ 972 1
+ 399 1053
= 1069 1070
* 125 421
+ 1072 5
+ 1073 1
+ 1072 8
= 1074 1075
all 1076
spec 23 352 218
spec 1077 963 1078
spec 1071 968 1079
subst 990 992 383 1068 1080
refl 986
law 1082
subst 989 985 383 1081 1083
+ 973 1
+ 398 1069
= 1085 1086
* 17 544
+ 1088 5
+ 1089 1
+ 1088 8
= 1090 1091
all 1092
spec 23 350 218
spec 1093 964 1094
spec 1087 968 1095
subst 984 986 384 1084 1096
refl 980
law 1098
subst 983 979 384 1097 1099
+ 974 1
+ 354 1085
= 1101 1102
+ 393 5
+ 1104 1
+ 393 8
= 1105 1106
all 1107
spec 23 344 218
spec 1108 965 1109
spec 1103 968 1110
subst 978 980 385 1100 1111
+ 966 252
+ 974 334
= 1114 1101
= 334 1
+ 968 0
add0 968
law 1118
+ 968 251
+ 976 333
+ 976 1
= 1121 1122
= 333 1
+ 283 246
+ 265 1125
* 1126 0
mul0 1126
law 1128
* 1 0
= 333 1130
= 313 1
+ 246 962
+ 310 970
= 1134 1
+ 283 245
+ 265 1136
+ 244 1137
+ 402 309
+ 283 1139
+ 308 1140
= 1141 1
+ 244 1136
+ 265 1143
+ 308 1139
+ 283 1145
= 1146 636
spec 678 245 679
refl 1144
law 1149
subst 1147 1143 1125 1148 1150
spec 705 1136 706
subst 1142 1144 1126 1151 1152
+ 245 962
+ 244 1154
+ 309 970
+ 308 1156
= 1157 661
= 1156 1
+ 245 283
+ 265 1160
+ 309 402
+ 283 1162
= 1163 636
+ 1 309
= 799 1165
spec 15 245 218
spec 1166 283 1167
refl 1161
law 1169
subst 1164 1160 1136 1168 1170
spec 843 283 844
subst 1159 1161 1137 1171 1172
refl 1155
law 1174
subst 1158 1154 1137 1173 1175
spec 888 962 894
subst 1135 1155 1138 1176 1177
subst 1135 1138 1126 1153 1178
= 313 886
= 312 1
+ 1 402
= 657 1182
spec 15 283 218
spec 1183 265 1184
+ 283 248
+ 402 247
= 1187 657
* 224 1
* 1 224
= 1189 1190
spec 63 179 218
spec 1191 17 1192
refl 1186
law 1194
subst 1188 248 265 1193 1195
+ 1 247
= 312 1197
* 1 165
= 231 1199
spec 63 224 218
spec 1200 125 1201
refl 249
law 1203
subst 1198 247 283 1202 1204
subst 1181 1186 284 1196 1205
subst 1181 284 962 1185 1206
refl 250
law 1208
subst 1180 249 962 1207 1209
subst 1132 1133 1126 1179 1210
refl 251
law 1212
subst 1131 250 1126 1211 1213
subst 1124 1127 0 1129 1214
refl 1120
law 1216
subst 1123 251 0 1215 1217
+ 1 333
= 334 1219
= 332 1
* 968 51
* 976 51
= 1223 1
* 278 51
* 967 51
+ 1225 1226
* 347 51
* 975 51
+ 1228 1229
= 1230 1
+ 278 1226
+ 347 1229
= 1233 643
= 1229 1
* 279 51
* 377 51
+ 1236 1237
* 401 51
* 403 51
+ 1239 1240
= 1241 1
+ 279 1237
+ 401 1240
= 1244 650
= 1240 1
* 237 51
* 236 51
+ 1247 1248
* 315 51
+ 1248 1250
= 1251 1
+ 237 1248
+ 236 1250
= 1254 659
spec 53 236 218
refl 1253
law 1257
subst 1255 1248 236 1256 1258
+ 1 1250
= 1251 1260
spec 53 237 218
refl 1249
law 1263
subst 1261 1247 237 1262 1264
subst 1252 1253 377 1259 1265
* 403 1
* 236 1
* 315 1
+ 1268 1269
= 1267 1270
+ 315 5
* 1272 1
+ 1269 56
= 1273 1274
all 1275
spec 77 237 218
spec 1276 236 1277
spec 1271 51 1278
subst 1246 1249 377 1266 1279
refl 1243
law 1281
subst 1245 1237 377 1280 1282
+ 1 1240
= 1241 1284
spec 53 279 218
refl 1238
law 1287
subst 1285 1236 279 1286 1288
subst 1242 1243 967 1283 1289
* 975 1
* 401 1
+ 1292 1267
= 1291 1293
* 224 165
+ 1295 5
* 1296 1
* 1295 1
+ 1298 56
= 1297 1299
all 1300
spec 77 279 218
spec 1301 377 1302
spec 1294 51 1303
subst 1235 1238 967 1290 1304
refl 1232
law 1306
subst 1234 1226 967 1305 1307
+ 1 1229
= 1230 1309
spec 53 278 218
refl 1227
law 1312
subst 1310 1225 278 1311 1313
subst 1231 1232 968 1308 1314
* 976 1
* 347 1
+ 1317 1291
= 1316 1318
+ 389 5
* 1320 1
* 389 1
+ 1322 56
= 1321 1323
all 1324
spec 77 278 218
spec 1325 967 1326
spec 1319 51 1327
subst 1224 1227 968 1315 1328
= 332 52
= 320 1
+ 377 280
+ 347 401
+ 403 1333
= 1334 1
+ 279 236
+ 278 1336
+ 237 1337
+ 401 315
+ 347 1339
+ 236 1340
= 1341 1
+ 237 1336
+ 278 1343
+ 236 1339
+ 347 1345
= 1346 643
+ 236 650
+ 401 659
= 1348 1349
+ 315 8
+ 315 1
+ 5 1352
= 1351 1353
all 1354
spec 34 237 218
spec 1355 279 1356
spec 1350 236 1357
refl 1344
law 1359
subst 1347 1343 967 1358 1360
+ 236 643
+ 347 659
= 1362 1363
spec 1355 278 1356
spec 1364 1336 1365
subst 1342 1344 968 1361 1366
+ 236 280
+ 237 1368
+ 315 1333
+ 236 1370
= 1371 659
= 1370 1
+ 236 279
+ 278 1374
+ 315 401
+ 347 1376
= 1377 643
+ 1 315
= 1352 1379
spec 15 236 218
spec 1380 279 1381
refl 1375
law 1383
subst 1378 1374 1336 1382 1384
+ 315 643
+ 347 1352
= 1386 1387
* 158 277
+ 1389 8
+ 1389 1
+ 5 1391
= 1390 1392
all 1393
spec 34 236 218
spec 1394 278 1395
spec 1388 279 1396
subst 1373 1375 1337 1385 1397
refl 1369
law 1399
subst 1372 1368 1337 1398 1400
+ 403 1
+ 236 1352
= 1402 1403
+ 1272 1
= 1405 1351
all 1406
spec 23 237 218
spec 1407 236 1408
spec 1404 280 1409
subst 1335 1369 1338 1401 1410
subst 1335 1338 968 1367 1411
+ 377 241
+ 403 319
= 1414 1402
= 319 1
+ 279 278
+ 1 401
= 650 1418
spec 15 279 218
spec 1419 278 1420
+ 279 240
+ 401 318
= 1423 650
spec 1200 17 1201
refl 1422
law 1426
subst 1424 240 278 1425 1427
+ 1 318
= 319 1429
spec 1191 125 1192
refl 241
law 1432
subst 1430 239 279 1431 1433
subst 1416 1422 1417 1428 1434
subst 1416 1417 280 1421 1435
refl 1413
law 1437
subst 1415 241 280 1436 1438
+ 1 319
= 320 1440
spec 1380 237 1381
refl 242
law 1443
subst 1441 238 377 1442 1444
subst 1331 1413 1332 1439 1445
subst 1331 1332 968 1412 1446
refl 243
law 1448
subst 1330 242 968 1447 1449
subst 1221 1222 968 1329 1450
refl 252
law 1452
subst 1220 243 968 1451 1453
subst 1116 1120 1117 1218 1454
subst 1116 1117 968 1119 1455
refl 1113
law 1457
subst 1115 252 968 1456 1458
+ 1 334
= 335 1460
= 331 1
+ 353 283
+ 350 1463
+ 352 265
+ 344 1465
+ 1464 1466
+ 400 402
+ 398 1468
+ 399 283
+ 354 1470
+ 1469 1471
= 1472 1
+ 344 964
+ 350 1474
+ 398 416
+ 354 481
= 1476 1477
+ 1088 1
+ 5 1479
= 1091 1480
all 1481
spec 34 350 218
spec 1482 344 1483
spec 1478 964 1484
+ 1463 1466
+ 350 1486
+ 1468 1471
+ 398 1488
= 1489 481
= 1488 1
+ 352 962
+ 344 1492
+ 353 1493
+ 399 970
+ 354 1495
+ 400 1496
= 1497 1
+ 353 1492
+ 344 1499
+ 400 1495
+ 354 1501
= 1502 416
+ 400 537
+ 399 539
= 1504 1505
+ 1056 1
+ 5 1507
= 1059 1508
all 1509
spec 34 353 218
spec 1510 352 1511
spec 1506 962 1512
refl 1500
law 1514
subst 1503 1499 964 1513 1515
+ 400 416
+ 354 539
= 1517 1518
spec 1510 344 1511
spec 1519 1492 1520
subst 1498 1500 1474 1516 1521
+ 283 1466
+ 353 1523
+ 402 1471
+ 400 1525
= 1526 539
= 1525 1
+ 283 1465
+ 344 1529
+ 402 1470
+ 354 1531
= 1532 416
= 1531 1
+ 352 284
+ 402 283
+ 399 1536
= 1537 537
refl 1535
law 1539
subst 1538 284 962 1185 1540
+ 402 537
+ 399 657
= 1542 1543
spec 1022 352 1023
spec 1544 265 1545
subst 1534 1535 1492 1541 1546
refl 1530
law 1548
subst 1533 1529 1492 1547 1549
+ 402 416
+ 354 657
= 1551 1552
spec 1022 344 1023
spec 1553 1465 1554
subst 1528 1530 1493 1550 1555
refl 1524
law 1557
subst 1527 1523 1493 1556 1558
+ 1468 1
+ 400 657
= 1560 1561
spec 1061 283 1062
spec 1562 1466 1563
subst 1491 1524 1494 1559 1564
subst 1491 1494 1474 1522 1565
refl 1487
law 1567
subst 1490 1486 1474 1566 1568
+ 1469 1
+ 398 1560
= 1570 1571
spec 1093 1463 1094
spec 1572 1466 1573
subst 1473 1487 1475 1569 1574
subst 1473 1475 966 1485 1575
+ 1464 234
+ 1469 330
= 1578 1570
= 330 1
* 5 160
+ 1581 179
+ 1199 1582
* 1583 17
* 17 163
+ 1585 224
+ 1581 1586
* 1587 125
= 1588 1
* 1199 17
* 1582 17
+ 1590 1591
* 1581 125
* 1586 125
+ 1593 1594
= 1595 1
+ 344 1591
+ 354 1594
= 1598 416
= 1594 1
* 1581 17
+ 1601 248
* 1585 125
+ 1603 247
= 1604 1
+ 352 248
+ 399 247
= 1607 537
refl 1606
law 1609
subst 1608 248 265 1193 1610
= 1604 1197
= 1603 1
* 5 302
* 163 125
* 17 1615
= 1616 67
* 163 1
* 1 163
= 1618 1619
spec 63 160 218
spec 1620 17 1621
refl 1614
law 1623
subst 1617 302 345 1622 1624
* 1585 1
* 17 1618
= 1626 1627
* 125 5
* 1629 1
* 125 56
= 1630 1631
all 1632
spec 83 5 218
spec 1633 160 1634
spec 1628 17 1635
subst 1613 1614 352 1625 1636
refl 1602
law 1638
subst 1612 1601 352 1637 1639
subst 1605 1606 1465 1611 1640
* 1586 1
+ 1626 1189
= 1642 1643
* 125 158
+ 1645 5
* 1646 1
* 1645 1
+ 1648 56
= 1647 1649
all 1650
spec 77 1581 218
spec 1651 179 1652
spec 1644 17 1653
subst 1600 1602 1465 1641 1654
refl 1597
law 1656
subst 1599 1591 1465 1655 1657
+ 1 1594
= 1595 1659
= 1593 1
* 165 17
* 1 1662
* 160 125
* 5 1664
= 1665 56
* 1 160
= 226 1667
spec 63 165 218
spec 1668 17 1669
refl 1663
law 1671
subst 1666 1662 343 1670 1672
* 1581 1
* 5 226
= 1674 1675
spec 83 1 218
spec 82 165 1677
spec 1676 17 1678
subst 1661 1663 344 1673 1679
refl 1592
law 1681
subst 1660 1590 344 1680 1682
subst 1596 1597 1466 1658 1683
* 1587 1
+ 1674 1642
= 1685 1686
+ 1585 5
* 1688 1
+ 1626 56
= 1689 1690
all 1691
spec 77 1199 218
spec 1692 1582 1693
spec 1687 17 1694
subst 1589 1592 1466 1684 1695
= 330 147
= 300 1
+ 1199 1581
+ 179 1699
+ 1581 1585
+ 224 1701
= 1702 1
+ 179 1581
+ 1199 1704
+ 224 1585
+ 1581 1706
+ 1581 1
= 1707 1708
+ 224 1
+ 1 224
= 1710 1711
spec 15 179 218
spec 1712 1581 1713
refl 1705
law 1715
subst 1709 1704 1582 1714 1716
+ 224 1708
+ 1581 1710
= 1718 1719
+ 165 8
+ 165 1
+ 5 1722
= 1721 1723
all 1724
spec 34 179 218
spec 1725 1199 1726
spec 1720 1581 1727
subst 1703 1705 1583 1717 1728
= 300 1710
= 299 1
+ 1581 1199
+ 1585 1
+ 1 1585
= 1733 1734
spec 15 1581 218
spec 1735 1199 1736
+ 1581 231
+ 1585 230
= 1739 1733
spec 1668 1 1669
refl 1738
law 1742
subst 1740 231 1199 1741 1743
+ 1 230
= 299 1745
spec 1620 5 1621
refl 232
law 1748
subst 1746 230 1581 1747 1749
subst 1731 1738 1732 1744 1750
subst 1731 1732 1699 1737 1751
refl 233
law 1753
subst 1730 232 1699 1752 1754
subst 1698 1700 1583 1729 1755
refl 234
law 1757
subst 1697 233 1583 1756 1758
subst 1580 1584 1466 1696 1759
refl 1577
law 1761
subst 1579 234 1466 1760 1762
+ 1 330
= 331 1764
= 329 1
* 5 165
+ 1767 224
+ 1667 1768
* 1769 125
* 5 163
+ 345 165
+ 1771 1772
* 1773 179
= 1774 1
* 1667 125
* 1768 125
+ 1776 1777
* 1771 179
* 1772 179
+ 1779 1780
= 1781 1
+ 350 1777
+ 398 1780
= 1784 481
= 1780 1
* 1767 125
+ 1787 247
* 345 179
+ 1789 311
= 1790 1
+ 353 247
+ 400 311
= 1793 539
refl 1792
law 1795
subst 1794 247 283 1202 1796
+ 1 311
= 1790 1798
= 1789 1
* 5 318
* 160 179
* 17 1802
= 1803 67
spec 1668 125 1669
refl 1801
law 1806
subst 1804 318 347 1805 1807
* 345 1
* 17 226
= 1809 1810
spec 1633 165 1634
spec 1811 125 1812
subst 1800 1801 353 1808 1813
refl 1788
law 1815
subst 1799 1787 353 1814 1816
subst 1791 1792 1463 1797 1817
* 1772 1
+ 1809 231
= 1819 1820
+ 387 5
* 1822 1
* 387 1
+ 1824 56
= 1823 1825
all 1826
spec 77 1767 218
spec 1827 224 1828
spec 1821 125 1829
subst 1786 1788 1463 1818 1830
refl 1783
law 1832
subst 1785 1777 1463 1831 1833
+ 1 1780
= 1781 1835
= 1779 1
* 1 1664
* 163 179
* 5 1839
= 1840 56
spec 1620 125 1621
refl 1838
law 1843
subst 1841 1664 349 1842 1844
* 1771 1
* 5 1618
= 1846 1847
spec 82 160 1677
spec 1848 125 1849
subst 1837 1838 350 1845 1850
refl 1778
law 1852
subst 1836 1776 350 1851 1853
subst 1782 1783 1464 1834 1854
* 1773 1
+ 1846 1819
= 1856 1857
* 17 158
+ 1859 5
* 1860 1
* 1859 1
+ 1862 56
= 1861 1863
all 1864
spec 77 1667 218
spec 1865 1768 1866
spec 1858 125 1867
subst 1775 1778 1464 1855 1868
* 1 179
= 329 1870
= 305 1
+ 1667 1767
+ 224 1873
+ 1771 345
+ 165 1875
= 1876 1
+ 224 1767
+ 1667 1878
+ 165 345
+ 1771 1880
+ 1771 1
= 1881 1882
+ 1 165
= 1722 1884
spec 15 224 218
spec 1885 1767 1886
refl 1879
law 1888
subst 1883 1878 1768 1887 1889
+ 165 1882
+ 1771 1722
= 1891 1892
+ 160 8
+ 160 1
+ 5 1895
= 1894 1896
all 1897
spec 34 224 218
spec 1898 1667 1899
spec 1893 1767 1900
subst 1877 1879 1769 1890 1901
= 305 1722
= 304 1
+ 1767 1667
+ 345 1
+ 1 345
= 1906 1907
spec 15 1767 218
spec 1908 1667 1909
+ 1767 226
+ 345 303
= 1912 1906
spec 1620 1 1621
refl 1911
law 1915
subst 1913 226 1667 1914 1916
+ 1 303
= 304 1918
spec 1668 5 1669
refl 227
law 1921
subst 1919 225 1767 1920 1922
subst 1904 1911 1905 1917 1923
subst 1904 1905 1873 1910 1924
refl 228
law 1926
subst 1903 227 1873 1925 1927
subst 1872 1874 1769 1902 1928
refl 229
law 1930
subst 1871 228 1769 1929 1931
subst 1766 1770 1464 1869 1932
refl 235
law 1934
subst 1765 229 1464 1933 1935
subst 1462 1577 1467 1763 1936
subst 1462 1467 966 1576 1937
subst 1461 235 966 1938 338
subst 961 1113 969 1459 1939
subst 961 969 385 1112 1940
refl 958
law 1942
subst 960 253 385 1941 1943
+ 1 335
= 370 1945
= 272 1
+ 354 245
+ 346 1948
+ 351 244
+ 348 1950
+ 1949 1951
+ 393 309
+ 388 1953
+ 391 308
+ 390 1955
+ 1954 1956
= 1957 1
+ 1948 1951
+ 346 1959
+ 1953 1956
+ 388 1961
= 1962 418
= 1961 1
+ 351 246
+ 348 1965
+ 354 1966
+ 391 310
+ 390 1968
+ 393 1969
= 1970 1
+ 354 1965
+ 348 1972
+ 393 1968
+ 390 1974
= 1975 440
+ 393 483
+ 391 541
= 1977 1978
spec 550 351 551
spec 1979 246 1980
refl 1973
law 1982
subst 1976 1972 374 1981 1983
+ 393 440
+ 390 541
= 1985 1986
spec 550 348 551
spec 1987 1965 1988
subst 1971 1973 375 1984 1989
+ 245 1951
+ 354 1991
+ 309 1956
+ 393 1993
= 1994 541
= 1993 1
+ 245 1950
+ 348 1997
+ 309 1955
+ 390 1999
= 2000 440
= 1999 1
+ 245 244
+ 351 2003
+ 309 308
+ 391 2005
= 2006 483
spec 1166 244 1167
refl 2004
law 2009
subst 2007 2003 246 2008 2010
+ 309 483
+ 391 799
= 2012 2013
spec 807 351 808
spec 2014 244 2015
subst 2002 2004 1965 2011 2016
refl 1998
law 2018
subst 2001 1997 1965 2017 2019
+ 309 440
+ 390 799
= 2021 2022
spec 807 348 808
spec 2023 1950 2024
subst 1996 1998 1966 2020 2025
refl 1992
law 2027
subst 1995 1991 1966 2026 2028
+ 1953 1
+ 393 799
= 2030 2031
spec 907 245 908
spec 2032 1951 2033
subst 1964 1992 1967 2029 2034
subst 1964 1967 375 1990 2035
refl 1960
law 2037
subst 1963 1959 375 2036 2038
+ 1954 1
+ 388 2030
= 2040 2041
spec 952 1948 953
spec 2042 1951 2043
subst 1958 1960 376 2039 2044
+ 1949 170
+ 1954 188
= 2047 2040
= 188 1
+ 148 158
+ 147 2050
* 2051 165
+ 181 178
+ 180 2053
* 2054 160
= 2055 1
* 147 165
* 2050 165
+ 2057 2058
* 180 160
* 2053 160
+ 2060 2061
= 2062 1
+ 348 2058
+ 390 2061
= 2065 440
= 2061 1
* 148 165
* 158 165
+ 2068 2069
* 181 160
* 178 160
+ 2071 2072
= 2073 1
+ 351 2069
+ 391 2072
= 2076 483
* 178 1
* 1 178
= 2078 2079
spec 63 158 218
spec 2080 165 2081
refl 2075
law 2083
subst 2077 2069 244 2082 2084
+ 1 2072
= 2073 2086
* 181 1
* 125 1
* 17 2089
= 2088 2090
spec 1633 17 1634
spec 2091 165 2092
refl 2070
law 2094
subst 2087 2068 351 2093 2095
subst 2074 2075 1950 2085 2096
* 2053 1
+ 2088 2078
= 2098 2099
+ 279 5
* 2101 1
* 279 1
+ 2103 56
= 2102 2104
all 2105
spec 77 148 218
spec 2106 158 2107
spec 2100 165 2108
subst 2067 2070 1950 2097 2109
refl 2064
law 2111
subst 2066 2058 1950 2110 2112
+ 1 2061
= 2062 2114
* 180 1
* 179 1
* 5 2117
= 2116 2118
spec 82 125 1677
spec 2119 165 2120
refl 2059
law 2122
subst 2115 2057 348 2121 2123
subst 2063 2064 1951 2113 2124
* 2054 1
+ 2116 2098
= 2126 2127
+ 278 5
* 2129 1
* 278 1
+ 2131 56
= 2130 2132
all 2133
spec 77 147 218
spec 2134 2050 2135
spec 2128 165 2136
subst 2056 2059 1951 2125 2137
* 2051 166
* 2054 161
= 2140 2126
add0 165
law 2142
refl 2139
law 2144
subst 2141 166 165 2143 2145
= 188 185
+ 158 148
+ 147 2148
+ 178 181
+ 180 2150
+ 180 1
= 2151 2152
+ 178 1
+ 1 178
= 2154 2155
spec 15 158 218
spec 2156 148 2157
refl 2149
law 2159
subst 2153 2148 2050 2158 2160
+ 178 2152
+ 180 2154
= 2162 2163
+ 277 8
+ 277 1
+ 5 2166
= 2165 2167
all 2168
spec 34 158 218
spec 2169 147 2170
spec 2164 148 2171
subst 191 2149 2051 2161 2172
refl 170
law 2174
subst 2147 159 2051 2173 2175
subst 2049 2139 2052 2146 2176
subst 2049 2052 1951 2138 2177
refl 2046
law 2179
subst 2048 170 1951 2178 2180
+ 1 188
= 272 2182
= 271 1
+ 144 163
+ 145 2185
* 2186 160
+ 265 158
+ 144 2188
* 2189 163
= 2190 1
* 145 160
* 2185 160
+ 2192 2193
* 144 163
* 2188 163
+ 2195 2196
= 2197 1
+ 346 2193
+ 388 2196
= 2200 418
= 2196 1
* 144 160
* 163 160
+ 2203 2204
* 265 163
* 158 163
+ 2206 2207
= 2208 1
+ 354 2204
+ 393 2207
= 2211 541
* 158 1
* 1 158
= 2213 2214
spec 63 163 218
spec 2215 160 2216
refl 2210
law 2218
subst 2212 2204 245 2217 2219
+ 1 2207
= 2208 2221
* 265 1
* 17 2117
= 2223 2224
spec 1633 125 1634
spec 2225 160 2226
refl 2205
law 2228
subst 2222 2203 354 2227 2229
subst 2209 2210 1948 2220 2230
* 2188 1
+ 2223 2213
= 2232 2233
+ 283 5
* 2235 1
* 283 1
+ 2237 56
= 2236 2238
all 2239
spec 77 144 218
spec 2240 163 2241
spec 2234 160 2242
subst 2202 2205 1948 2231 2243
refl 2199
law 2245
subst 2201 2193 1948 2244 2246
+ 1 2196
= 2197 2248
* 144 1
* 5 2089
= 2250 2251
spec 82 17 1677
spec 2252 160 2253
refl 2194
law 2255
subst 2249 2192 346 2254 2256
subst 2198 2199 1949 2247 2257
* 2189 1
+ 2250 2232
= 2259 2260
+ 265 5
* 2262 1
+ 2223 56
= 2263 2264
all 2265
spec 77 145 218
spec 2266 2185 2267
spec 2261 160 2268
subst 2191 2194 1949 2258 2269
* 2186 161
* 2189 175
= 2272 2259
add0 160
law 2274
refl 2271
law 2276
subst 2273 161 160 2275 2277
= 271 187
= 267 1
+ 145 144
+ 163 2281
+ 144 265
+ 158 2283
= 2284 1
+ 163 144
+ 145 2286
+ 158 265
+ 144 2288
+ 144 1
= 2289 2290
+ 158 1
+ 1 158
= 2292 2293
spec 15 163 218
spec 2294 144 2295
refl 2287
law 2297
subst 2291 2286 2185 2296 2298
+ 158 2290
+ 144 2292
= 2300 2301
+ 178 8
+ 5 2154
= 2303 2304
all 2305
spec 34 163 218
spec 2306 145 2307
spec 2302 144 2308
subst 2285 2287 2186 2299 2309
= 267 2292
+ 265 1
+ 1 265
= 2312 2313
spec 15 144 218
spec 2314 145 2315
refl 164
law 2317
subst 2311 146 2281 2316 2318
subst 2280 2282 2186 2310 2319
refl 169
law 2321
subst 2279 164 2186 2320 2322
subst 2184 2271 2187 2278 2323
subst 2184 2187 1949 2270 2324
refl 171
law 2326
subst 2183 169 1949 2325 2327
subst 1947 2046 1952 2181 2328
subst 1947 1952 376 2045 2329
refl 326
law 2331
subst 1946 171 376 2330 2332
subst 372 958 386 1944 2333
subst 372 386 369 957 2334
subst 371 326 369 2335 2332
+ 353 377
+ 352 2337
+ 350 2338
+ 344 2339
+ 279 1125
+ 278 2341
+ 265 2342
+ 354 2343
+ 351 2344
+ 348 2345
+ 346 2346
+ 2340 2347
+ 400 403
+ 399 2349
+ 398 2350
+ 354 2351
+ 402 310
+ 401 2353
+ 347 2354
+ 283 2355
+ 393 2356
+ 391 2357
+ 390 2358
+ 388 2359
+ 2352 2360
= 2361 1
+ 2339 2347
+ 344 2363
+ 2351 2360
+ 354 2365
= 2366 416
= 2365 1
+ 348 365
+ 346 2369
+ 350 2370
+ 391 471
+ 390 2372
+ 388 2373
+ 398 2374
= 2375 1
+ 350 2369
+ 346 2377
+ 398 2373
+ 388 2379
= 2380 418
+ 398 440
+ 390 481
= 2382 2383
spec 1482 348 1483
spec 2384 365 2385
refl 2378
law 2387
subst 2381 2377 367 2386 2388
+ 398 418
+ 388 481
= 2390 2391
spec 1482 346 1483
spec 2392 2369 2393
subst 2376 2378 368 2389 2394
+ 2338 2347
+ 350 2396
+ 2350 2360
+ 398 2398
= 2399 481
= 2398 1
+ 351 363
+ 348 2402
+ 346 2403
+ 352 2404
+ 391 470
+ 390 2406
+ 388 2407
+ 399 2408
= 2409 1
+ 352 2403
+ 346 2411
+ 399 2407
+ 388 2413
= 2414 418
= 2413 1
+ 352 2402
+ 348 2417
+ 399 2406
+ 390 2419
= 2420 440
+ 399 483
+ 391 537
= 2422 2423
+ 1072 1
+ 5 2425
= 1075 2426
all 2427
spec 34 352 218
spec 2428 351 2429
spec 2424 363 2430
refl 2418
law 2432
subst 2421 2417 365 2431 2433
+ 399 440
+ 390 537
= 2435 2436
spec 2428 348 2429
spec 2437 2402 2438
subst 2416 2418 2369 2434 2439
refl 2412
law 2441
subst 2415 2411 2369 2440 2442
+ 399 418
+ 388 537
= 2444 2445
spec 2428 346 2429
spec 2446 2403 2447
subst 2410 2412 2370 2443 2448
+ 2337 2347
+ 352 2450
+ 2349 2360
+ 399 2452
= 2453 537
= 2452 1
+ 351 362
+ 348 2456
+ 346 2457
+ 353 2458
+ 391 469
+ 390 2460
+ 388 2461
+ 400 2462
= 2463 1
+ 353 2457
+ 346 2465
+ 400 2461
+ 388 2467
= 2468 418
= 2467 1
+ 353 2456
+ 348 2471
+ 400 2460
+ 390 2473
= 2474 440
+ 400 483
+ 391 539
= 2476 2477
spec 1510 351 1511
spec 2478 362 2479
refl 2472
law 2481
subst 2475 2471 2402 2480 2482
+ 400 440
+ 390 539
= 2484 2485
spec 1510 348 1511
spec 2486 2456 2487
subst 2470 2472 2403 2483 2488
refl 2466
law 2490
subst 2469 2465 2403 2489 2491
+ 400 418
+ 388 539
= 2493 2494
spec 1510 346 1511
spec 2495 2457 2496
subst 2464 2466 2404 2492 2497
+ 377 2347
+ 353 2499
+ 403 2360
+ 400 2501
= 2502 539
= 2501 1
+ 283 356
+ 279 2505
+ 278 2506
+ 265 2507
+ 354 2508
+ 351 2509
+ 348 2510
+ 346 2511
+ 237 2512
+ 402 463
+ 401 2514
+ 347 2515
+ 283 2516
+ 393 2517
+ 391 2518
+ 390 2519
+ 388 2520
+ 236 2521
= 2522 1
+ 237 2511
+ 346 2524
+ 236 2520
+ 388 2526
= 2527 418
= 2526 1
+ 237 2510
+ 348 2530
+ 236 2519
+ 390 2532
= 2533 440
= 2532 1
+ 237 2509
+ 351 2536
+ 236 2518
+ 391 2538
= 2539 483
= 2538 1
+ 237 2508
+ 354 2542
+ 236 2517
+ 393 2544
= 2545 541
= 2544 1
+ 237 2507
+ 265 2548
+ 236 2516
+ 283 2550
= 2551 636
= 2550 1
+ 237 2506
+ 278 2554
+ 236 2515
+ 347 2556
= 2557 643
= 2556 1
+ 237 2505
+ 279 2560
+ 236 2514
+ 401 2562
= 2563 650
+ 236 657
+ 402 659
= 2565 2566
spec 1355 283 1356
spec 2567 356 2568
refl 2561
law 2570
subst 2564 2560 358 2569 2571
spec 1350 2505 1357
subst 2559 2561 359 2572 2573
refl 2555
law 2575
subst 2558 2554 359 2574 2576
spec 1364 2506 1365
subst 2553 2555 360 2577 2578
refl 2549
law 2580
subst 2552 2548 360 2579 2581
+ 236 636
+ 283 659
= 2583 2584
spec 1355 265 1356
spec 2585 2507 2586
subst 2547 2549 361 2582 2587
refl 2543
law 2589
subst 2546 2542 361 2588 2590
+ 236 541
+ 393 659
= 2592 2593
spec 1355 354 1356
spec 2594 2508 2595
subst 2541 2543 362 2591 2596
refl 2537
law 2598
subst 2540 2536 362 2597 2599
+ 236 483
+ 391 659
= 2601 2602
spec 1355 351 1356
spec 2603 2509 2604
subst 2535 2537 2456 2600 2605
refl 2531
law 2607
subst 2534 2530 2456 2606 2608
+ 236 440
+ 390 659
= 2610 2611
spec 1355 348 1356
spec 2612 2510 2613
subst 2529 2531 2457 2609 2614
refl 2525
law 2616
subst 2528 2524 2457 2615 2617
+ 236 418
+ 388 659
= 2619 2620
spec 1355 346 1356
spec 2621 2511 2622
subst 2523 2525 2458 2618 2623
+ 236 2347
+ 237 2625
+ 315 2360
+ 236 2627
= 2628 659
= 2627 1
+ 236 2346
+ 346 2631
+ 315 2359
+ 388 2633
= 2634 418
= 2633 1
+ 236 2345
+ 348 2637
+ 315 2358
+ 390 2639
= 2640 440
= 2639 1
+ 236 2344
+ 351 2643
+ 315 2357
+ 391 2645
= 2646 483
= 2645 1
+ 236 2343
+ 354 2649
+ 315 2356
+ 393 2651
= 2652 541
= 2651 1
+ 236 2342
+ 265 2655
+ 315 2355
+ 283 2657
= 2658 636
= 2657 1
+ 236 2341
+ 278 2661
+ 315 2354
+ 347 2663
= 2664 643
= 2663 1
+ 236 1125
+ 279 2667
+ 315 2353
+ 401 2669
= 2670 650
= 2669 1
+ 236 246
+ 283 2673
+ 315 310
+ 402 2675
= 2676 657
= 2675 1
+ 236 245
+ 244 2679
+ 315 309
+ 308 2681
= 2682 661
spec 1380 245 1381
refl 2680
law 2685
subst 2683 2679 355 2684 2686
+ 315 661
+ 308 1352
= 2688 2689
spec 1394 244 1395
spec 2690 245 2691
subst 2678 2680 356 2687 2692
refl 2674
law 2694
subst 2677 2673 356 2693 2695
+ 315 657
+ 402 1352
= 2697 2698
spec 1394 283 1395
spec 2699 246 2700
subst 2672 2674 2505 2696 2701
refl 2668
law 2703
subst 2671 2667 2505 2702 2704
+ 315 650
+ 401 1352
= 2706 2707
spec 1394 279 1395
spec 2708 1125 2709
subst 2666 2668 2506 2705 2710
refl 2662
law 2712
subst 2665 2661 2506 2711 2713
spec 1388 2341 1396
subst 2660 2662 2507 2714 2715
refl 2656
law 2717
subst 2659 2655 2507 2716 2718
+ 315 636
+ 283 1352
= 2720 2721
spec 1394 265 1395
spec 2722 2342 2723
subst 2654 2656 2508 2719 2724
refl 2650
law 2726
subst 2653 2649 2508 2725 2727
+ 315 541
+ 393 1352
= 2729 2730
spec 1394 354 1395
spec 2731 2343 2732
subst 2648 2650 2509 2728 2733
refl 2644
law 2735
subst 2647 2643 2509 2734 2736
+ 315 483
+ 391 1352
= 2738 2739
spec 1394 351 1395
spec 2740 2344 2741
subst 2642 2644 2510 2737 2742
refl 2638
law 2744
subst 2641 2637 2510 2743 2745
+ 315 440
+ 390 1352
= 2747 2748
spec 1394 348 1395
spec 2749 2345 2750
subst 2636 2638 2511 2746 2751
refl 2632
law 2753
subst 2635 2631 2511 2752 2754
+ 315 418
+ 388 1352
= 2756 2757
spec 1394 346 1395
spec 2758 2346 2759
subst 2630 2632 2512 2755 2760
refl 2626
law 2762
subst 2629 2625 2512 2761 2763
spec 1404 2347 1409
subst 2504 2626 2513 2764 2765
subst 2504 2513 2458 2624 2766
refl 2500
law 2768
subst 2503 2499 2458 2767 2769
+ 2349 1
+ 400 1402
= 2771 2772
spec 1061 377 1062
spec 2773 2347 2774
subst 2455 2500 2459 2770 2775
subst 2455 2459 2404 2498 2776
refl 2451
law 2778
subst 2454 2450 2404 2777 2779
+ 2350 1
+ 399 2771
= 2781 2782
spec 1077 2337 1078
spec 2783 2347 2784
subst 2401 2451 2405 2780 2785
subst 2401 2405 2370 2449 2786
refl 2397
law 2788
subst 2400 2396 2370 2787 2789
+ 2351 1
+ 398 2781
= 2791 2792
spec 1093 2338 1094
spec 2793 2347 2794
subst 2368 2397 2371 2790 2795
subst 2368 2371 368 2395 2796
refl 2364
law 2798
subst 2367 2363 368 2797 2799
+ 2352 1
+ 354 2791
= 2801 2802
spec 1108 2339 1109
spec 2803 2347 2804
subst 2362 2364 369 2800 2805
+ 2340 260
+ 2352 323
= 2808 2801
= 323 1
+ 354 280
+ 351 2811
+ 348 2812
+ 346 2813
+ 2814 1126
+ 393 1333
+ 391 2816
+ 390 2817
+ 388 2818
+ 283 2353
+ 2819 2820
= 2821 1
+ 2813 1126
+ 346 2823
+ 2818 2820
+ 388 2825
= 2826 418
= 2825 1
+ 2812 1126
+ 348 2829
+ 2817 2820
+ 390 2831
= 2832 440
= 2831 1
+ 2811 1126
+ 351 2835
+ 2816 2820
+ 391 2837
= 2838 483
= 2837 1
+ 280 1126
+ 354 2841
+ 1333 2820
+ 393 2843
= 2844 541
= 2843 1
+ 265 2341
+ 278 2847
+ 347 636
+ 283 643
= 2849 2850
+ 389 8
+ 389 1
+ 5 2853
= 2852 2854
all 2855
spec 34 278 218
spec 2856 265 2857
spec 2851 2341 2858
+ 279 1126
+ 278 2860
+ 401 2820
+ 347 2862
= 2863 643
+ 401 636
+ 283 650
= 2865 2866
+ 1295 8
+ 1295 1
+ 5 2869
= 2868 2870
all 2871
spec 34 279 218
spec 2872 265 2873
spec 2867 1125 2874
refl 2861
law 2876
subst 2864 2860 2847 2875 2877
+ 1333 1
+ 347 650
= 2879 2880
+ 1320 1
= 2882 2852
all 2883
spec 23 278 218
spec 2884 279 2885
spec 2881 1126 2886
subst 2846 2861 2848 2878 2887
subst 2846 2848 2343 2859 2888
refl 2842
law 2890
subst 2845 2841 2343 2889 2891
+ 2816 1
+ 393 2879
= 2893 2894
spec 907 280 908
spec 2895 1126 2896
subst 2840 2842 2344 2892 2897
refl 2836
law 2899
subst 2839 2835 2344 2898 2900
+ 2817 1
+ 391 2893
= 2902 2903
spec 922 2811 923
spec 2904 1126 2905
subst 2834 2836 2345 2901 2906
refl 2830
law 2908
subst 2833 2829 2345 2907 2909
+ 2818 1
+ 390 2902
= 2911 2912
spec 937 2812 938
spec 2913 1126 2914
subst 2828 2830 2346 2910 2915
refl 2824
law 2917
subst 2827 2823 2346 2916 2918
+ 2819 1
+ 388 2911
= 2920 2921
spec 952 2813 953
spec 2922 1126 2923
subst 2822 2824 2347 2919 2924
+ 2814 259
+ 2819 322
= 2927 2920
= 322 1
+ 1126 0
add0 1126
law 2931
+ 1126 258
+ 2820 321
+ 2820 1
= 2934 2935
= 321 1
* 968 0
mul0 968
law 2939
= 321 1130
refl 258
law 2942
subst 2941 242 968 1447 2943
subst 2937 2938 0 2940 2944
refl 2933
law 2946
subst 2936 258 0 2945 2947
+ 1 321
= 322 2949
= 314 1
* 1126 51
* 2820 51
= 2953 1
* 265 51
* 1125 51
+ 2955 2956
* 283 51
* 2353 51
+ 2958 2959
= 2960 1
+ 265 2956
+ 283 2959
= 2963 636
= 2959 1
* 246 51
+ 2958 2966
* 402 51
* 310 51
+ 2968 2969
= 2970 1
+ 283 2966
+ 402 2969
= 2973 657
= 2969 1
* 244 51
* 245 51
+ 2976 2977
* 308 51
* 309 51
+ 2979 2980
= 2981 1
+ 244 2977
+ 308 2980
= 2984 661
spec 53 245 218
refl 2983
law 2987
subst 2985 2977 245 2986 2988
+ 1 2980
= 2981 2990
spec 53 244 218
refl 2978
law 2993
subst 2991 2976 244 2992 2994
subst 2982 2983 246 2989 2995
* 310 1
* 308 1
* 309 1
+ 2998 2999
= 2997 3000
* 889 1
* 664 1
+ 3003 56
= 3002 3004
all 3005
spec 77 244 218
spec 3006 245 3007
spec 3001 51 3008
subst 2975 2978 246 2996 3009
refl 2972
law 3011
subst 2974 2966 246 3010 3012
+ 1 2969
= 2970 3014
spec 53 283 218
refl 2967
law 3017
subst 3015 2958 283 3016 3018
subst 2971 2972 1125 3013 3019
* 2353 1
* 402 1
+ 3022 2997
= 3021 3023
+ 1017 5
* 3025 1
* 1017 1
+ 3027 56
= 3026 3028
all 3029
spec 77 283 218
spec 3030 246 3031
spec 3024 51 3032
subst 2965 2967 1125 3020 3033
refl 2962
law 3035
subst 2964 2956 1125 3034 3036
+ 1 2959
= 2960 3038
spec 53 265 218
refl 2957
law 3041
subst 3039 2955 265 3040 3042
subst 2961 2962 1126 3037 3043
* 2820 1
+ 2237 3021
= 3045 3046
* 1041 1
+ 3022 56
= 3048 3049
all 3050
spec 77 265 218
spec 3051 1125 3052
spec 3047 51 3053
subst 2954 2957 1126 3044 3054
= 314 52
refl 257
law 3057
subst 3056 250 1126 1211 3058
subst 2951 2952 1126 3055 3059
refl 259
law 3061
subst 2950 257 1126 3060 3062
subst 2929 2933 2930 2948 3063
subst 2929 2930 1126 2932 3064
refl 2926
law 3066
subst 2928 259 1126 3065 3067
+ 1 322
= 323 3069
= 307 1
+ 354 279
+ 348 3072
+ 351 278
+ 346 3074
+ 3073 3075
+ 393 401
+ 390 3077
+ 391 347
+ 388 3079
+ 3078 3080
= 3081 1
+ 346 2812
+ 348 3083
+ 390 418
+ 388 440
= 3085 3086
spec 449 346 450
spec 3087 2812 3088
+ 3072 3075
+ 348 3090
+ 3077 3080
+ 390 3092
= 3093 440
= 3092 1
+ 351 280
+ 346 3096
+ 354 3097
+ 391 1333
+ 388 3099
+ 393 3100
= 3101 1
+ 354 3096
+ 346 3103
+ 393 3099
+ 388 3105
= 3106 418
spec 1979 280 1980
refl 3104
law 3109
subst 3107 3103 2812 3108 3110
+ 393 418
+ 388 541
= 3112 3113
spec 550 346 551
spec 3114 3096 3115
subst 3102 3104 3083 3111 3116
+ 279 3075
+ 354 3118
+ 401 3080
+ 393 3120
= 3121 541
= 3120 1
+ 279 3074
+ 346 3124
+ 401 3079
+ 388 3126
= 3127 418
= 3126 1
+ 351 1417
+ 401 347
+ 391 3131
= 3132 483
refl 3130
law 3134
subst 3133 1417 280 1421 3135
+ 401 483
+ 391 650
= 3137 3138
spec 2872 351 2873
spec 3139 278 3140
subst 3129 3130 3096 3136 3141
refl 3125
law 3143
subst 3128 3124 3096 3142 3144
+ 401 418
+ 388 650
= 3146 3147
spec 2872 346 2873
spec 3148 3074 3149
subst 3123 3125 3097 3145 3150
refl 3119
law 3152
subst 3122 3118 3097 3151 3153
+ 3077 1
+ 393 650
= 3155 3156
spec 907 279 908
spec 3157 3075 3158
subst 3095 3119 3098 3154 3159
subst 3095 3098 3083 3117 3160
refl 3091
law 3162
subst 3094 3090 3083 3161 3163
+ 3078 1
+ 390 3155
= 3165 3166
spec 937 3072 938
spec 3167 3075 3168
subst 3082 3091 3084 3164 3169
subst 3082 3084 2814 3089 3170
+ 3073 255
+ 3078 306
= 3173 3165
= 306 1
* 1769 17
* 1773 125
= 3177 1
* 1667 17
* 1768 17
+ 3179 3180
* 1771 125
* 1772 125
+ 3182 3183
= 3184 1
+ 346 3180
+ 388 3183
= 3187 418
= 3183 1
* 1767 17
+ 3190 240
* 345 125
+ 3192 318
= 3193 1
+ 351 240
+ 391 318
= 3196 483
refl 3195
law 3198
subst 3197 240 278 1425 3199
= 3193 1429
= 3192 1
* 5 1662
* 17 1664
= 3204 67
refl 3203
law 3206
subst 3205 1662 343 1670 3207
spec 1811 17 1812
subst 3202 3203 351 3208 3209
refl 3191
law 3211
subst 3201 3190 351 3210 3212
subst 3194 3195 3074 3200 3213
spec 1821 17 1829
subst 3189 3191 3074 3214 3215
refl 3186
law 3217
subst 3188 3180 3074 3216 3218
+ 1 3183
= 3184 3220
= 3182 1
* 1 302
* 5 1615
= 3224 56
refl 3223
law 3226
subst 3225 302 345 1622 3227
spec 1848 17 1849
subst 3222 3223 346 3228 3229
refl 3181
law 3231
subst 3221 3179 346 3230 3232
subst 3185 3186 3075 3219 3233
spec 1858 17 1867
subst 3178 3181 3075 3234 3235
= 306 147
refl 255
law 3238
subst 3237 228 1769 1929 3239
subst 3175 3176 3075 3236 3240
refl 3172
law 3242
subst 3174 255 3075 3241 3243
+ 1 306
= 307 3245
= 301 1
* 1583 125
* 1587 179
= 3249 1
* 1199 125
* 1582 125
+ 3251 3252
* 1581 179
* 1586 179
+ 3254 3255
= 3256 1
+ 348 3252
+ 390 3255
= 3259 440
= 3255 1
+ 1593 239
* 1585 179
+ 3263 317
= 3264 1
+ 354 239
+ 393 317
= 3267 541
refl 3266
law 3269
subst 3268 239 279 1431 3270
+ 1 317
= 3264 3272
= 3263 1
* 17 1839
= 3275 67
refl 1665
law 3277
subst 3276 1664 349 1842 3278
spec 1628 125 1635
subst 3274 1665 354 3279 3280
refl 3262
law 3282
subst 3273 1593 354 3281 3283
subst 3265 3266 3072 3271 3284
spec 1644 125 1653
subst 3261 3262 3072 3285 3286
refl 3258
law 3288
subst 3260 3252 3072 3287 3289
+ 1 3255
= 3256 3291
= 3254 1
* 1 318
* 5 1802
= 3295 56
refl 3294
law 3297
subst 3296 318 347 1805 3298
spec 1676 125 1678
subst 3293 3294 348 3299 3300
refl 3253
law 3302
subst 3292 3251 348 3301 3303
subst 3257 3258 3073 3290 3304
spec 1687 125 1694
subst 3250 3253 3073 3305 3306
= 301 1870
refl 254
law 3309
subst 3308 233 1583 1756 3310
subst 3247 3248 3073 3307 3311
refl 256
law 3313
subst 3246 254 3073 3312 3314
subst 3071 3172 3076 3244 3315
subst 3071 3076 2814 3171 3316
refl 260
law 3318
subst 3070 256 2814 3317 3319
subst 2810 2926 2815 3068 3320
subst 2810 2815 2347 2925 3321
refl 2807
law 3323
subst 2809 260 2347 3322 3324
+ 1 323
= 324 3326
= 269 1
+ 352 236
+ 350 3329
+ 353 237
+ 344 3331
+ 3330 3332
+ 399 315
+ 398 3334
+ 400 236
+ 354 3336
+ 3335 3337
= 3338 1
+ 344 2338
+ 350 3340
spec 1478 2338 1484
+ 3329 3332
+ 350 3343
+ 3334 3337
+ 398 3345
= 3346 481
= 3345 1
+ 344 2337
+ 352 3349
+ 399 416
+ 354 537
= 3351 3352
spec 2428 344 2429
spec 3353 2337 3354
+ 236 3332
+ 352 3356
+ 315 3337
+ 399 3358
= 3359 537
= 3358 1
+ 236 3331
+ 344 3362
+ 315 3336
+ 354 3364
= 3365 416
= 3364 1
+ 353 238
+ 400 316
= 3369 539
refl 3368
law 3371
subst 3370 238 377 1442 3372
+ 315 539
+ 400 1352
= 3374 3375
spec 1394 353 1395
spec 3376 237 3377
subst 3367 3368 2337 3373 3378
refl 3363
law 3380
subst 3366 3362 2337 3379 3381
+ 315 416
+ 354 1352
= 3383 3384
spec 1394 344 1395
spec 3385 3331 3386
subst 3361 3363 3349 3382 3387
refl 3357
law 3389
subst 3360 3356 3349 3388 3390
+ 3334 1
+ 399 1352
= 3392 3393
spec 1077 236 1078
spec 3394 3332 3395
subst 3348 3357 3350 3391 3396
subst 3348 3350 3340 3355 3397
refl 3344
law 3399
subst 3347 3343 3340 3398 3400
+ 3335 1
+ 398 3392
= 3402 3403
spec 1093 3329 1094
spec 3404 3332 3405
subst 3339 3344 3341 3401 3406
subst 3339 3341 2340 3342 3407
+ 3330 167
+ 3335 268
= 3410 3402
= 268 1
* 2186 165
* 2189 160
= 3414 1
* 145 165
* 2185 165
+ 3416 3417
* 2188 160
+ 2203 3419
= 3420 1
+ 344 3417
+ 354 3419
= 3423 416
= 3419 1
* 144 165
* 163 165
+ 3426 3427
* 265 160
* 158 160
+ 3429 3430
= 3431 1
+ 353 3427
+ 400 3430
= 3434 539
spec 2215 165 2216
refl 3433
law 3437
subst 3435 3427 237 3436 3438
+ 1 3430
= 3431 3440
spec 2225 165 2226
refl 3428
law 3443
subst 3441 3426 353 3442 3444
subst 3432 3433 3331 3439 3445
spec 2234 165 2242
subst 3425 3428 3331 3446 3447
refl 3422
law 3449
subst 3424 3417 3331 3448 3450
+ 1 3419
= 3420 3452
spec 2252 165 2253
refl 3418
law 3455
subst 3453 3416 344 3454 3456
subst 3421 3422 3332 3451 3457
spec 2261 165 2268
subst 3415 3418 3332 3458 3459
* 2186 166
* 2189 161
= 3462 2259
refl 3461
law 3464
subst 3463 166 165 2143 3465
= 268 185
refl 167
law 3468
subst 3467 164 2186 2320 3469
subst 3412 3461 3413 3466 3470
subst 3412 3413 3332 3460 3471
refl 3409
law 3473
subst 3411 167 3332 3472 3474
+ 1 268
= 269 3476
= 184 1
* 2051 160
* 2054 163
= 3480 1
* 147 160
* 2050 160
+ 3482 3483
* 180 163
* 2053 163
+ 3485 3486
= 3487 1
+ 350 3483
+ 398 3486
= 3490 481
= 3486 1
* 148 160
+ 3493 3430
* 181 163
* 178 163
+ 3495 3496
= 3497 1
+ 352 3430
+ 399 3496
= 3500 537
spec 2080 160 2081
refl 3499
law 3503
subst 3501 3430 236 3502 3504
+ 1 3496
= 3497 3506
spec 2091 160 2092
refl 3494
law 3509
subst 3507 3493 352 3508 3510
subst 3498 3499 3329 3505 3511
spec 2100 160 2108
subst 3492 3494 3329 3512 3513
refl 3489
law 3515
subst 3491 3483 3329 3514 3516
+ 1 3486
= 3487 3518
spec 2119 160 2120
refl 3484
law 3521
subst 3519 3482 350 3520 3522
subst 3488 3489 3330 3517 3523
spec 2128 160 2136
subst 3481 3484 3330 3524 3525
* 2051 161
* 2054 175
= 3528 2126
refl 3527
law 3530
subst 3529 161 160 2275 3531
= 184 187
refl 162
law 3534
subst 3533 159 2051 2173 3535
subst 3478 3527 3479 3532 3536
subst 3478 3479 3330 3526 3537
refl 168
law 3539
subst 3477 162 3330 3538 3540
subst 3328 3409 3333 3475 3541
subst 3328 3333 2340 3408 3542
refl 262
law 3544
subst 3327 168 2340 3543 3545
subst 325 2807 2348 3325 3546
subst 325 2348 369 2806 3547
subst 325 369 326 2336 3548
subst 325 326 263 342 3549
mp 264 297 3550
intro 3551
+ 52 333
+ 331 3553
+ 314 1130
+ 307 3555
= 3554 3556
= 1 320
subst 3558 242 250 218 1444
+ 1870 330
+ 314 333
+ 3560 3561
+ 301 147
+ 3563 3561
= 3562 3564
= 1 305
subst 3566 228 233 218 1927
+ 254 234
+ 257 251
+ 3568 3569
refl 3570
law 3571
subst 3565 233 228 3567 3572
subst 3557 250 242 3559 3573
mp 261 3552 3574
mp 172 223 3575
intro 3576
intro 3577
intro 3578
gen 3579
gen 3580
gen 3581
gen 3582
gen 3583
gen 3584
gen 3585
gen 3586
gen 3587
gen 3588
intro 3589
+ 179 1
= 3591 125
imp 3592 86
all 3593
imp 3594 86
imp 3595 86
= 126 179
imp 3597 86
all 3598
imp 3599 86
= 17 125
imp 3601 86
+ 148 147
= 2281 3603
spec 111 1 218
mp 105 3605 218
+ 179 106
= 3607 224
* 125 106
+ 265 279
+ 3609 3610
+ 131 3610
= 3611 3612
= 3609 131
* 179 106
= 3615 3609
= 179 125
imp 3616 3617
* 224 106
= 3619 132
= 224 5
imp 3620 3621
all 3622
spec 140 125 218
spec 3623 17 3624
spec 3618 1 3625
* 179 6
+ 3627 1
* 125 6
+ 3629 1
= 3628 3630
= 3627 3629
imp 3631 3632
* 224 95
+ 3634 1
= 3635 8
= 3634 5
imp 3636 3637
all 3638
spec 40 3609 218
spec 3639 131 3640
spec 3633 3610 3641
mp 3613 3642 218
mp 3614 3626 3643
intro 3644
+ 283 401
+ 3627 3646
= 3647 1
* 125 3607
+ 265 3649
+ 224 6
* 179 3651
+ 283 3652
= 3653 1
* 17 3607
+ 279 3655
* 125 3651
+ 401 3657
= 3658 1
+ 17 3610
+ 145 3660
+ 3629 3646
= 1 3662
= 3662 1
+ 145 17
+ 3665 3610
+ 144 125
+ 3667 1
+ 144 126
= 3668 3669
+ 2262 1
+ 265 8
= 3671 3672
all 3673
spec 23 145 218
spec 3674 17 3675
spec 3670 3610 3676
+ 1 3646
= 3662 3678
= 3629 1
+ 51 1
* 17 3681
+ 51 5
* 125 3683
= 3684 1
+ 17 145
+ 1 125
= 126 3687
spec 15 17 218
spec 3688 145 3689
* 17 51
+ 3691 67
* 125 51
+ 3693 1629
= 3694 1
+ 17 67
+ 125 1629
= 3697 126
= 2089 147
spec 63 17 218
spec 3699 1 3700
refl 3696
law 3702
subst 3698 67 145 3701 3703
+ 1 1629
= 3694 3705
spec 53 17 218
refl 3692
law 3708
subst 3706 3691 17 3707 3709
subst 3695 3696 3686 3704 3710
* 125 3681
+ 3693 2089
= 3712 3713
* 179 8
* 179 5
+ 3716 2117
= 3715 3717
all 3718
spec 71 17 218
spec 3719 51 3720
spec 3714 1 3721
subst 3685 3692 3686 3711 3722
subst 3685 3686 3665 3690 3723
= 3629 2089
= 6 1
+ 1 51
spec 15 1 218
spec 14 51 3728
+ 5 51
= 1 3730
= 3730 1
+ 1 0
s 3733
+ 5 0
s 3735
= 3736 106
add0 1
law 3738
refl 3734
law 3740
subst 3737 3733 1 3739 3741
addS 1 0
law 3743
subst 3732 3734 106 3742 3744
refl 3727
law 3746
subst 3731 3727 106 3745 3747
subst 3726 3727 3681 3729 3748
refl 131
law 3750
subst 3725 106 3681 3749 3751
subst 3680 3682 3665 3724 3752
refl 3612
law 3754
subst 3679 131 3665 3753 3755
subst 3664 3666 3661 3677 3756
subst 3663 3612 3661 3757 3755
+ 17 265
+ 145 3759
+ 279 3760
+ 125 283
+ 144 3762
+ 401 3763
= 3764 1
+ 279 3759
+ 145 3766
+ 401 3762
+ 144 3768
= 3769 2290
= 3768 1
+ 279 265
+ 17 3772
+ 401 283
+ 125 3774
= 3775 126
spec 1419 265 1420
refl 3773
law 3778
subst 3776 3772 3610 3777 3779
+ 401 126
+ 125 650
= 3781 3782
spec 2872 17 2873
spec 3783 265 3784
subst 3771 3773 3660 3780 3785
refl 3767
law 3787
subst 3770 3766 3660 3786 3788
+ 401 2290
+ 144 650
= 3790 3791
spec 2872 145 2873
spec 3792 3759 3793
subst 3765 3767 3661 3789 3794
= 3658 650
= 3657 1
+ 1 179
+ 51 3798
* 17 3799
+ 5 224
+ 51 3801
* 125 3802
= 3803 1
+ 145 265
+ 17 3805
+ 125 2290
= 3807 3669
+ 179 8
+ 5 3591
= 3809 3810
all 3811
spec 34 17 218
spec 3812 145 3813
spec 3808 265 3814
* 17 3798
+ 3691 3816
* 125 3801
+ 3693 3818
= 3819 1
+ 17 3816
+ 125 3818
= 3822 126
= 3818 1
+ 67 265
+ 1629 283
+ 1 283
= 3826 3827
refl 3825
law 3829
subst 3828 67 145 3701 3830
* 125 8
+ 1629 2089
= 3832 3833
spec 3719 1 3720
spec 3834 179 3835
subst 3824 3825 3805 3831 3836
refl 3821
law 3838
subst 3823 3816 3805 3837 3839
+ 1 3818
= 3819 3841
refl 3817
law 3843
subst 3842 3691 17 3707 3844
subst 3820 3821 3806 3840 3845
spec 3714 3798 3721
subst 3804 3817 3806 3846 3847
subst 3804 3806 3760 3815 3848
= 3657 2089
= 3651 1
+ 179 3681
+ 224 3683
= 3853 1
+ 51 3591
+ 224 5
+ 51 3856
= 3857 3681
spec 1712 1 1713
refl 3855
law 3860
subst 3858 3591 3798 3859 3861
+ 224 3681
+ 51 1710
= 3863 3864
spec 1725 51 1726
spec 3865 1 3866
subst 3854 3855 3799 3862 3867
= 3651 1710
refl 3607
law 3870
subst 3869 106 3681 3749 3871
subst 3851 3852 3799 3868 3872
refl 3655
law 3874
subst 3850 3607 3799 3873 3875
subst 3797 3800 3760 3849 3876
refl 3656
law 3878
subst 3796 3655 3760 3877 3879
subst 3659 3761 3661 3795 3880
subst 3659 3661 3612 3758 3881
+ 283 2117
+ 401 2089
= 3883 3884
= 1 3651
subst 3886 3607 224 218 3871
subst 3885 224 3607 3887 218
subst 3654 3656 3612 3882 3888
+ 125 279
+ 265 3890
+ 147 3891
= 1 3653
+ 147 3890
+ 265 3894
+ 283 2152
+ 180 636
= 3896 3897
+ 5 657
= 1043 3899
all 3900
spec 34 265 218
spec 3901 147 3902
spec 3898 3890 3903
= 3653 636
= 3652 1
* 125 3799
* 179 3802
= 3908 1
+ 147 279
+ 125 3910
+ 179 2152
+ 180 3591
= 3912 3913
+ 224 8
+ 5 1710
= 3915 3916
all 3917
spec 34 125 218
spec 3918 147 3919
spec 3914 279 3920
* 125 3798
+ 3693 3922
* 179 51
* 179 3801
+ 3924 3925
= 3926 1
+ 125 3922
+ 179 3925
= 3929 3591
= 3925 1
+ 2089 279
+ 3716 401
= 3933 1418
= 2117 1870
spec 63 125 218
spec 3935 1 3936
refl 3932
law 3938
subst 3934 2089 147 3937 3939
* 224 8
* 224 5
+ 3942 1189
= 3941 3943
all 3944
spec 71 125 218
spec 3945 1 3946
spec 3718 179 3947
subst 3931 3932 3910 3940 3948
refl 3928
law 3950
subst 3930 3922 3910 3949 3951
+ 1 3925
= 3926 3953
spec 53 125 218
refl 3923
law 3956
subst 3954 3693 125 3955 3957
subst 3927 3928 3911 3952 3958
* 179 3681
+ 3924 2117
= 3960 3961
spec 3945 51 3946
spec 3962 3798 3963
subst 3909 3923 3911 3959 3964
subst 3909 3911 3894 3921 3965
= 3652 2117
refl 3649
law 3968
subst 3967 3607 3799 3873 3969
subst 3906 3907 3894 3966 3970
refl 3650
law 3972
subst 3905 3649 3894 3971 3973
subst 3654 3895 3892 3904 3974
subst 3893 3650 3892 3975 3973
+ 147 125
+ 3977 3610
+ 180 179
+ 3979 3646
= 3980 1
+ 125 3610
+ 147 3982
+ 179 3646
+ 180 3984
= 3985 2152
+ 179 636
+ 283 3591
= 3987 3988
spec 3918 265 3919
spec 3989 279 3990
refl 3983
law 3992
subst 3986 3982 3891 3991 3993
+ 3979 1
= 3995 3913
+ 2129 1
+ 278 8
= 3997 3998
all 3999
spec 23 147 218
spec 4000 125 4001
spec 3996 3610 4002
subst 3981 3983 3892 3994 4003
= 3647 3678
= 3627 1
* 179 3683
= 4007 1
+ 125 147
= 3591 3798
spec 15 125 218
spec 4010 147 4011
+ 3924 3716
= 4013 1
+ 125 2089
+ 179 3716
= 4016 3591
refl 4015
law 4018
subst 4017 2089 147 3937 4019
+ 1 3716
= 4013 4021
refl 3713
law 4023
subst 4022 3693 125 3955 4024
subst 4014 4015 4009 4020 4025
spec 3962 1 3963
subst 4008 3713 4009 4026 4027
subst 4008 4009 3977 4012 4028
= 3627 2117
refl 3609
law 4031
subst 4030 106 3681 3749 4032
subst 4006 3712 3977 4029 4033
refl 3611
law 4035
subst 4005 3609 3977 4034 4036
subst 3648 3978 3892 4004 4037
subst 3648 3892 3650 3976 4038
subst 3648 3650 3612 3889 4039
mp 3613 3645 4040
intro 4041
= 1710 165
= 1 6
= 1 17
refl 5
law 4046
subst 4045 5 106 218 4047
refl 106
law 4049
subst 4044 106 5 4048 4050
subst 4043 5 106 4051 218
mp 3608 4042 4052
mp 142 218 4053
intro 4054
gen 4055
mp 109 3606 4056
intro 4057
dne 4058
intro 4059
= 125 179
= 179 1
= 179 3591
= 1 5
refl 1
law 4065
subst 4064 1 0 218 4066
+ 179 0
= 1 4068
+ 125 0
add0 125
law 4071
refl 4070
law 4073
subst 4069 4070 125 4072 4074
subst 4063 0 1 4067 4075
subst 4062 126 179 218 4076
mp 4061 218 4077
intro 4078
mp 105 4060 4079
mp 37 218 4080
intro 4081
gen 4082
mp 3599 218 4083
intro 4084
dne 4085
intro 4086
= 2283 1
= 266 1
+ 181 180
= 1 4090
+ 181 1
+ 1 181
= 4092 4093
spec 15 148 218
spec 4094 147 4095
refl 3603
law 4097
subst 4091 3603 149 4096 4098
subst 4089 149 3603 4099 218
= 1 266
refl 146
law 4102
subst 4101 146 2281 2316 4103
subst 4088 146 3603 4100 4104
mp 3604 4087 4105
intro 4106
= 1 125
refl 17
law 4109
subst 4108 17 125 218 4110
mp 142 218 4111
intro 4112
mp 3602 4107 4113
intro 4114
= 1710 5
imp 4116 86
all 4117
imp 4118 86
imp 4119 86
= 8 224
imp 4121 86
all 4122
imp 4123 86
imp 4120 4124
spec 119 125 218
spec 4125 17 4126
mp 3596 4127 218
mp 3600 4115 4128
mp 151 218 4129
intro 4130
+ 224 106
= 4132 179
+ 283 278
+ 131 4134
+ 3609 4134
= 4135 4136
= 131 3609
= 3609 3615
imp 4139 4061
= 3615 132
= 179 5
imp 4141 4142
all 4143
spec 140 17 218
spec 4144 125 4145
spec 4140 1 4146
= 3630 3628
= 3629 3627
imp 4148 4149
* 179 95
+ 4151 1
= 4152 8
= 4151 5
imp 4153 4154
all 4155
spec 40 131 218
spec 4156 3609 4157
spec 4150 4134 4158
mp 4137 4159 218
mp 4138 4147 4160
subst 4108 17 125 4161 4110
intro 4162
+ 402 347
+ 3629 4164
= 4165 1
* 17 4132
+ 283 4167
+ 165 6
* 125 4169
+ 402 4170
= 4171 1
* 125 4132
+ 278 4173
* 179 4169
+ 347 4175
= 4176 1
+ 278 3762
+ 147 4178
+ 3627 4164
= 1 4180
= 4180 1
+ 278 283
+ 3977 4183
+ 347 402
+ 3979 4185
= 4186 1
+ 125 4183
+ 147 4188
+ 179 4185
+ 180 4190
= 4191 2152
+ 179 643
+ 347 3591
= 4193 4194
spec 3918 278 3919
spec 4195 283 4196
refl 4189
law 4198
subst 4192 4188 4178 4197 4199
spec 3996 4183 4002
subst 4187 4189 4179 4200 4201
+ 3977 4134
+ 3979 4164
= 4204 3995
spec 1183 278 1184
refl 4203
law 4207
subst 4205 4134 4183 4206 4208
+ 1 4164
= 4180 4210
refl 4136
law 4212
subst 4211 3609 3977 4034 4213
subst 4182 4203 4184 4209 4214
subst 4182 4184 4179 4202 4215
subst 4181 4136 4179 4216 4213
+ 147 3762
+ 278 4218
+ 347 2152
+ 180 643
= 4220 4221
spec 2856 147 2857
spec 4222 3762 4223
= 4176 643
= 4175 1
+ 51 1711
* 125 4227
+ 5 165
+ 51 4229
* 179 4230
= 4231 1
+ 147 283
+ 125 4233
spec 3914 283 3920
* 125 1711
+ 3693 4236
* 179 4229
+ 3924 4238
= 4239 1
+ 125 4236
+ 179 4238
= 4242 3591
= 4238 1
+ 2089 283
+ 3716 402
= 4246 1182
refl 4245
law 4248
subst 4247 2089 147 3937 4249
spec 3718 224 3947
subst 4244 4245 4233 4250 4251
refl 4241
law 4253
subst 4243 4236 4233 4252 4254
+ 1 4238
= 4239 4256
refl 4237
law 4258
subst 4257 3693 125 3955 4259
subst 4240 4241 4234 4255 4260
spec 3962 1711 3963
subst 4232 4237 4234 4261 4262
subst 4232 4234 4218 4235 4263
= 4175 2117
= 4169 1
+ 165 3683
= 4267 1
+ 165 5
+ 51 4269
= 4270 3681
spec 1885 1 1886
refl 3864
law 4273
subst 4271 1710 1711 4272 4274
+ 165 3681
+ 51 1722
= 4276 4277
spec 1898 51 1899
spec 4278 1 4279
subst 4268 3864 4227 4275 4280
= 4169 1722
refl 4132
law 4283
subst 4282 106 3681 3749 4284
subst 4266 3863 4227 4281 4285
refl 4173
law 4287
subst 4265 4132 4227 4286 4288
subst 4226 4228 4218 4264 4289
refl 4174
law 4291
subst 4225 4173 4218 4290 4292
subst 4177 4219 4179 4224 4293
subst 4177 4179 4136 4217 4294
+ 402 2089
+ 347 2117
= 4296 4297
= 1 4169
subst 4299 4132 179 218 4284
subst 4298 179 4132 4300 218
subst 4172 4174 4136 4295 4301
+ 17 4183
+ 145 4303
= 1 4171
+ 17 278
+ 145 4306
+ 283 4307
+ 125 347
+ 144 4309
+ 402 4310
= 4311 1
+ 283 4306
+ 145 4313
+ 402 4309
+ 144 4315
= 4316 2290
= 4315 1
+ 17 4134
+ 125 4164
= 4320 126
refl 4319
law 4322
subst 4321 4134 4183 4206 4323
+ 402 126
+ 125 657
= 4325 4326
spec 1022 17 1023
spec 4327 278 4328
subst 4318 4319 4303 4324 4329
refl 4314
law 4331
subst 4317 4313 4303 4330 4332
+ 402 2290
+ 144 657
= 4334 4335
spec 1022 145 1023
spec 4336 4306 4337
subst 4312 4314 4304 4333 4338
= 4171 657
= 4170 1
* 17 4227
* 125 4230
= 4343 1
+ 145 278
+ 17 4345
spec 3808 278 3814
* 17 1711
+ 3691 4348
* 125 4229
+ 3693 4350
= 4351 1
+ 17 4348
+ 125 4350
= 4354 126
= 4350 1
+ 67 278
+ 1629 347
+ 1 347
= 4358 4359
refl 4357
law 4361
subst 4360 67 145 3701 4362
spec 3834 224 3835
subst 4356 4357 4345 4363 4364
refl 4353
law 4366
subst 4355 4348 4345 4365 4367
+ 1 4350
= 4351 4369
refl 4349
law 4371
subst 4370 3691 17 3707 4372
subst 4352 4353 4346 4368 4373
spec 3714 1711 3721
subst 4344 4349 4346 4374 4375
subst 4344 4346 4307 4347 4376
= 4170 2089
refl 4167
law 4379
subst 4378 4132 4227 4286 4380
subst 4341 4342 4307 4377 4381
refl 4168
law 4383
subst 4340 4167 4307 4382 4384
subst 4172 4308 4304 4339 4385
subst 4305 4168 4304 4386 4384
+ 3665 4183
spec 3670 4183 3676
+ 3665 4134
+ 3667 4164
= 4391 3668
refl 4390
law 4393
subst 4392 4134 4183 4206 4394
= 4165 4210
refl 4135
law 4397
subst 4396 131 3665 3753 4398
subst 4166 4390 4388 4395 4399
subst 4166 4388 4304 4389 4400
subst 4166 4304 4168 4387 4401
subst 4166 4168 4136 4302 4402
mp 4137 4163 4403
intro 4404
= 1722 224
subst 4406 5 106 4051 218
mp 4133 4405 4407
mp 142 218 4408
intro 4409
gen 4410
mp 109 3606 4411
intro 4412
dne 4413
intro 4414
= 224 1
= 224 1710
+ 224 0
= 1 4418
add0 179
law 4420
refl 4068
law 4422
subst 4419 4068 179 4421 4423
subst 4417 0 1 4067 4424
subst 4416 3591 125 218 4425
mp 3617 218 4426
intro 4427
mp 105 4415 4428
mp 37 218 4429
intro 4430
gen 4431
mp 3594 218 4432
intro 4433
dne 4434
mp 151 218 4435
intro 4436
mp 3596 4131 4437
intro 4438
dne 4439
intro 4440
intro 4441
gen 4442
gen 4443
gen 4444
gen 4445
mp 157 3590 4446
intro 4447
imp 130 86
= 132 131
= 25 125
imp 4451 86
all 4452
imp 4453 86
imp 4138 3601
imp 3600 4455
= 3591 17
imp 4457 86
all 4458
imp 4459 86
= 3609 132
= 125 5
imp 4461 4462
imp 4460 4463
all 4464
spec 137 5 218
spec 4465 17 4466
spec 4456 1 4467
= 3591 5
imp 4469 86
all 4470
imp 4471 86
imp 4472 86
= 8 179
imp 4474 86
all 4475
imp 4476 86
imp 4473 4477
spec 119 17 218
spec 4478 5 4479
mp 4449 4480 218
mp 4454 4468 4481
= 1 3629
subst 4483 131 132 218 3751
mp 4450 4482 4484
subst 4045 5 17 4485 4047
mp 37 218 4486
intro 4487
imp 3614 142
imp 3595 4489
= 1710 17
imp 4491 86
all 4492
imp 4493 86
imp 4494 4143
all 4495
spec 137 17 218
spec 4496 5 4497
spec 4490 1 4498
mp 130 4499 218
mp 133 4500 218
mp 37 218 4501
intro 4502
mp 4449 4488 4503
intro 4504
dne 4505
intro 4506
gen 4507
gen 4508
gen 4509
mp 141 4448 4510
intro 4511
* 1 6
= 4513 0
subst 4062 126 17 218 4076
intro 4515
+ 61 1
= 4517 0
+ 148 1
= 4519 0
imp 4520 104
spec 123 61 218
spec 4521 1 4522
+ 148 5
= 4524 1
* 5 95
= 1 4526
mulS 1 5
law 4528
refl 4513
law 4530
subst 4527 4513 4517 4529 4531
subst 4525 4513 0 218 4532
mp 4518 4523 4533
mp 104 4516 4534
intro 4535
+ 3629 4513
+ 3629 0
= 4537 4538
+ 1 4526
= 4540 3733
= 4526 0
imp 4541 4542
s 125
* 17 4544
+ 1 4545
= 4546 13
= 4545 5
imp 4547 4548
all 4549
spec 46 4513 218
spec 4550 0 4551
spec 4543 3629 4552
+ 4151 4526
= 4554 1
* 126 6
+ 179 5
* 4557 95
= 4558 1
* 17 6
* 125 95
= 4561 1
+ 4151 0
= 1 4563
add0 3629
law 4565
refl 4538
law 4567
subst 4564 4538 3629 4566 4568
= 1 4151
refl 3629
law 4571
subst 4570 3629 4560 218 4572
subst 4562 3629 4538 4569 4573
* 1 95
= 4558 4575
refl 4556
law 4577
subst 4576 126 17 218 4578
subst 4559 4560 4538 4574 4579
+ 61 3667
+ 1 4581
= 1 4558
* 3687 3683
+ 5 179
+ 51 17
* 4585 4586
= 4587 1
+ 1 61
+ 4589 3667
+ 5 148
+ 4591 1
+ 5 4519
= 4592 4593
spec 23 1 218
spec 22 61 4595
spec 4594 3667 4596
* 1 3683
+ 4598 3684
* 5 4586
* 179 4586
+ 4600 4601
= 4602 1
+ 4589 3684
+ 4591 4601
= 4605 4592
= 4601 1
+ 125 144
spec 4010 144 4011
+ 3924 248
= 4610 1
+ 179 248
= 4612 3591
spec 3935 5 3936
refl 3697
law 4615
subst 4613 1629 144 4614 4616
+ 1 248
= 4610 4618
refl 3694
law 4620
subst 4619 3693 125 3955 4621
subst 4611 3697 4608 4617 4622
spec 3962 5 3963
subst 4607 3694 4608 4623 4624
subst 4607 4608 3667 4609 4625
refl 4604
law 4627
subst 4606 3684 3667 4626 4628
+ 1 4601
= 4602 4630
= 4600 1
+ 52 61
* 5 51
+ 4634 148
+ 1 148
= 4635 4636
spec 53 1 218
refl 4633
law 4639
subst 4637 52 1 4638 4640
* 5 3681
+ 4634 56
= 4642 4643
spec 71 1 218
spec 70 51 4645
spec 4644 5 4646
subst 4632 4633 4589 4641 4647
refl 4599
law 4649
subst 4631 4598 4589 4648 4650
subst 4603 4604 4590 4629 4651
* 4585 1
+ 56 2117
= 4653 4654
spec 77 1 218
spec 76 125 4656
spec 4655 3683 4657
subst 4588 4599 4590 4652 4658
subst 4588 4590 4582 4597 4659
* 3687 6
* 4585 95
= 4662 4653
= 95 1
= 25 42
spec 15 5 218
spec 4665 51 4666
+ 17 51
= 1 4668
= 4668 1
+ 17 0
s 4671
= 4672 106
add0 5
law 4674
refl 3736
law 4676
subst 4673 3735 5 4675 4677
addS 5 0
law 4679
subst 4670 3736 6 4678 4680
refl 3730
law 4682
subst 4669 3730 6 4681 4683
subst 4664 3730 3683 4667 4684
refl 4661
law 4686
subst 4663 6 3683 4685 4687
spec 4010 1 4011
subst 4576 126 3687 4689 4578
subst 4559 4661 4584 4688 4690
subst 4559 4584 4582 4660 4691
subst 4583 4556 4582 4692 4578
+ 3667 4589
+ 265 179
+ 4695 4591
= 4696 1
+ 61 125
+ 1 4698
+ 144 4699
+ 148 179
+ 5 4701
+ 265 4702
= 4703 1
+ 144 4698
+ 1 4705
+ 265 4701
+ 5 4707
= 4708 8
+ 265 4519
+ 148 2312
= 4710 4711
+ 283 8
+ 5 636
= 4713 4714
all 4715
spec 34 144 218
spec 4716 61 4717
spec 4712 125 4718
refl 4706
law 4720
subst 4709 4705 4581 4719 4721
+ 5 2312
= 3672 4723
spec 4716 1 4717
spec 4724 4698 4725
subst 4704 4706 4582 4722 4726
+ 125 4589
+ 144 4728
+ 179 4591
+ 265 4730
= 4731 2312
= 4730 1
+ 125 61
+ 1 4734
+ 179 148
+ 5 4736
= 4737 8
spec 4010 61 4011
refl 4735
law 4740
subst 4738 4734 4698 4739 4741
spec 3918 1 3919
spec 3811 61 4743
subst 4733 4735 4699 4742 4744
refl 4729
law 4746
subst 4732 4728 4699 4745 4747
+ 4695 1
+ 265 3591
= 4749 4750
+ 2235 1
= 4752 4713
all 4753
spec 23 144 218
spec 4754 125 4755
spec 4751 4589 4756
subst 4697 4729 4700 4748 4757
subst 4697 4700 4582 4727 4758
+ 3667 4513
+ 4695 4526
= 4761 4749
= 4526 1
= 4526 56
subst 4764 6 3683 4685 4531
subst 4763 4598 4589 4648 4765
refl 4760
law 4767
subst 4762 4513 4589 4766 4768
= 4554 4540
= 4151 1
= 4151 2117
subst 4772 6 3683 4685 4572
subst 4771 3684 3667 4626 4773
refl 4537
law 4775
subst 4770 3629 3667 4774 4776
subst 4555 4760 4694 4769 4777
subst 4555 4694 4582 4759 4778
subst 4555 4582 4556 4693 4779
subst 4555 4556 4538 4580 4780
mp 4539 4553 4781
mp 4514 4536 4782
mp 142 218 4783
intro 4784
gen 4785
mp 129 218 4786
intro 4787
dne 4788
intro 4789
intro 4790
gen 4791
gen 4792
gen 4793
mp 138 4512 4794
intro 4795
+ 5 106
= 4797 0
= 106 0
imp 4798 4799
imp 122 4800
all 4801
= 3733 0
= 0 0
imp 4803 4804
ind 122
refl 0
law 4807
intro 4808
mp 4805 4806 4809
= 9 0
nz 8
law 4812
s 18
= 4814 1
+ 17 6
= 1 4816
addS 5 1
law 4818
refl 4797
law 4820
subst 4817 4797 9 4819 4821
subst 4815 4797 0 218 4822
mp 4811 4813 4823
intro 4824
dne 4825
intro 4826
intro 4827
gen 4828
mp 4802 4810 4829
gen 4830
mp 124 4796 4831
intro 4832
= 96 5
imp 4834 86
all 4835
imp 4836 86
imp 4837 86
= 8 95
imp 4839 86
all 4840
imp 4841 86
imp 4838 4842
all 4843
imp 119 4844
all 4845
imp 89 86
imp 121 86
all 4848
imp 4849 86
imp 4847 4850
all 4851
ind 119
spec 89 1 218
mp 89 218 4854
intro 4855
dne 4856
intro 4857
gen 4858
mp 4852 4853 4859
= 25 4544
imp 4861 86
all 4862
imp 4863 86
s 179
= 8 4865
imp 4866 86
all 4867
imp 4868 86
= 8 125
imp 4870 86
all 4871
imp 4872 86
spec 102 1 218
spec 101 17 4874
= 126 5
imp 4876 86
all 4877
imp 4878 86
imp 4879 86
spec 4478 1 218
+ 4544 1
= 4882 17
imp 4883 86
all 4884
imp 4885 86
+ 4865 1
= 4887 5
imp 4888 86
all 4889
imp 4890 86
= 4887 6
imp 4892 86
all 4893
imp 4894 86
imp 4472 4895
spec 102 17 218
spec 4896 1 4897
mp 4879 4898 218
subst 4891 106 5 4048 4899
mp 4886 218 4900
intro 4901
mp 4880 4881 4902
mp 4873 4875 4903
subst 4869 106 5 4048 4904
mp 4864 218 4905
intro 4906
gen 4907
mp 109 3606 4908
intro 4909
dne 4910
mp 4842 218 4911
intro 4912
= 8 4544
imp 4914 86
all 4915
imp 4916 86
spec 89 6 218
subst 4917 0 1 4067 4918
mp 4842 218 4919
intro 4920
mp 105 4913 4921
intro 4922
dne 4923
intro 4924
gen 4925
intro 4926
gen 4927
mp 4846 4860 4928
mp 120 4833 4929
intro 4930
imp 4799 86
= 6 106
imp 4933 86
all 4934
imp 4935 86
imp 4932 4936
imp 111 4937
all 4938
imp 4804 86
= 0 106
imp 4941 86
all 4942
imp 4943 86
imp 4940 4944
ind 111
mp 4804 218 4808
intro 4947
dne 4948
intro 4949
mp 4945 4946 4950
= 106 106
spec 4934 1 218
mp 4952 4953 4050
intro 4954
intro 4955
intro 4956
gen 4957
mp 4939 4951 4958
mp 112 4931 4959
intro 4960
= 4882 95
imp 4962 86
all 4963
imp 4964 86
spec 4963 1 218
+ 4544 5
= 4967 106
+ 125 5
= 1 4969
refl 25
law 4971
subst 4970 25 5 218 4972
subst 4045 5 25 4973 4047
= 4967 1
+ 51 42
s 25
s 4969
= 1 4978
= 4978 1
+ 42 51
+ 5 125
+ 4982 51
= 4983 1
+ 1 4586
+ 5 3681
+ 51 8
= 4986 4987
spec 34 1 218
spec 33 51 4989
spec 4988 17 4990
+ 1 4668
+ 125 51
+ 5 4993
= 4994 8
spec 3688 51 3689
refl 4992
law 4997
subst 4995 4668 4586 4996 4998
+ 4982 1
+ 5 126
= 5000 5001
spec 22 17 4595
spec 5002 51 5003
subst 4984 4992 4985 4999 5004
subst 4984 4985 4976 4991 5005
s 42
= 1 4983
+ 42 0
s 5009
+ 4982 0
s 5011
= 5012 106
add0 42
law 5014
refl 5010
law 5016
subst 5013 5009 42 5015 5017
addS 42 0
law 5019
subst 4984 5010 5007 5018 5020
refl 4981
law 5022
subst 5008 4981 5007 5021 5023
= 4978 106
spec 3688 1 3689
refl 4977
law 5027
subst 5025 25 42 5026 5028
subst 4980 5007 4981 5024 5029
subst 4980 4981 4976 5006 5030
subst 4979 4977 4976 5031 5028
+ 4586 1
+ 51 125
+ 5034 5
= 5035 1
+ 51 25
+ 51 4969
= 5038 3681
refl 5037
law 5040
subst 5039 25 42 5026 5041
+ 5034 1
+ 51 126
= 5043 5044
+ 3683 1
= 5046 4987
all 5047
spec 23 51 218
spec 5048 17 5049
spec 5045 1 5050
subst 5036 5037 4976 5042 5051
= 4967 13
= 4544 1
= 1 4993
= 4993 1
s 4070
= 5057 106
add0 17
law 5059
refl 4672
law 5061
subst 5058 4671 17 5060 5062
addS 17 0
law 5064
subst 5056 4672 95 5063 5065
refl 4668
law 5067
subst 5055 4668 95 5066 5068
subst 5054 4668 4586 4996 5069
refl 96
law 5071
subst 5053 95 4586 5070 5072
subst 4975 5033 4976 5052 5073
subst 4975 4976 4977 5032 5074
subst 4968 25 5 4974 5075
mp 97 4966 5076
intro 5077
mp 4965 218 5078
intro 5079
gen 5080
mp 93 218 5081
intro 5082
dne 5083
intro 5084
gen 5085
gen 5086
mp 103 4961 5087
intro 5088
spec 87 1 218
spec 3 1 218
mp 3 5090 5091
intro 5092
gen 5093
mp 90 5089 5094
intro 5095
* 66 106
* 17 132
= 5097 5098
imp 81 5099
all 5100
* 56 0
* 5 1130
= 5102 5103
ind 81
* 66 0
= 5106 1
= 0 1
* 5 0
* 17 0
= 5110 67
= 1 5109
mul0 1
law 5113
refl 1130
law 5115
subst 5112 1130 0 5114 5116
refl 5109
law 5118
subst 5111 0 1130 5117 5119
= 1 5110
mul0 5
law 5122
subst 5121 5109 0 5123 5119
subst 5108 5109 5103 5120 5124
mul0 56
law 5126
subst 5107 0 5103 5125 5127
mp 5104 5105 5128
* 125 17
* 5130 6
= 5131 1
+ 79 66
* 5130 5
+ 5134 5130
= 5135 1
+ 80 66
* 125 66
+ 5138 5130
= 5139 1
+ 56 5
* 17 5141
+ 66 17
* 125 5143
= 5144 2089
= 1 4560
mulS 5 1
law 5147
refl 132
law 5149
subst 5146 132 5141 5148 5150
refl 5142
law 5152
subst 5145 5141 132 5151 5153
= 1 5144
+ 66 1
* 125 5156
+ 5138 2089
= 5157 5158
spec 3719 56 3720
spec 5159 5 5160
subst 5155 5142 5137 5161 5153
subst 5140 5142 5098 5154 5162
+ 1 5130
= 5135 5164
refl 5133
law 5166
subst 5165 79 80 218 5167
subst 5136 5137 5098 5163 5168
mulS 66 1
law 5170
subst 5132 5133 5098 5169 5171
intro 5172
gen 5173
mp 5101 5129 5174
gen 5175
gen 5176
mp 84 5096 5177
intro 5178
+ 125 17
* 5180 5
= 5181 1
* 1 18
* 5 5180
= 5184 1
+ 145 61
+ 144 148
= 5187 1
+ 67 61
+ 1629 148
+ 1629 1
= 5190 5191
spec 63 1 218
spec 62 5 5193
refl 5189
law 5195
subst 5192 61 56 5194 5196
= 5187 4636
spec 62 17 5193
refl 5186
law 5200
subst 5198 145 67 5199 5201
subst 5188 5189 74 5197 5202
* 5 126
+ 144 56
= 5204 5205
spec 70 17 4645
spec 5206 5 5207
subst 5185 5186 74 5203 5208
* 5180 1
* 1 5180
= 5210 5211
spec 63 18 218
spec 5212 1 5213
subst 5182 5183 74 5209 5214
gen 5215
gen 5216
gen 5217
mp 78 5179 5218
intro 5219
* 17 4797
+ 66 131
= 5221 5222
imp 69 5223
all 5224
* 5 3733
+ 56 5109
= 5226 5227
ind 69
* 17 3735
= 5230 1
= 66 1
+ 56 0
+ 66 0
= 5234 5156
refl 5233
law 5236
subst 5235 0 5109 5124 5237
= 1 5234
add0 56
law 5240
subst 5239 5233 56 5241 5237
subst 5232 5233 5227 5238 5242
= 5230 67
refl 5226
law 5245
subst 5244 3733 1 3739 5246
subst 5231 56 5227 5243 5247
mp 5228 5229 5248
* 125 4816
= 5250 1
* 17 9
* 125 4814
= 5253 1
+ 65 17
* 125 18
+ 5256 125
= 5257 1
+ 68 17
+ 5130 1629
+ 5260 125
= 5261 1
+ 67 17
+ 66 5263
+ 1629 125
+ 5130 5265
+ 5130 1
= 5266 5267
mulS 17 1
law 5269
subst 4483 131 5263 5270 3751
refl 5264
law 5272
subst 5268 5263 131 5271 5273
+ 5260 1
+ 5130 5191
= 5275 5276
+ 239 5
+ 5278 1
+ 239 8
= 5279 5280
all 5281
spec 23 66 218
spec 5282 67 5283
spec 5277 17 5284
subst 5262 5264 5222 5274 5285
= 5257 3687
refl 5255
law 5288
subst 5287 65 68 218 5289
subst 5258 5259 5222 5286 5290
mulS 17 8
law 5292
subst 5254 5255 5222 5291 5293
= 5250 2089
refl 5221
law 5296
subst 5295 4797 9 4819 5297
subst 5251 5252 5222 5294 5298
intro 5299
gen 5300
mp 5225 5249 5301
gen 5302
gen 5303
mp 72 5220 5304
intro 5305
* 106 5
= 132 5307
imp 62 5308
all 5309
= 1130 48
ind 62
= 5109 1
* 0 5
= 1 5314
spec 49 1 218
refl 48
law 5317
subst 5315 48 0 5316 5318
subst 5313 0 48 5319 5114
mp 5311 5312 5320
= 4560 1
= 5143 1
+ 61 5
* 6 17
= 1 5325
spec 59 1 218
spec 58 5 5327
refl 5307
law 5329
subst 5326 5307 5324 5328 5330
= 5143 42
refl 5141
law 5333
subst 5332 56 61 218 5334
subst 5323 5324 5307 5331 5335
subst 5322 5141 5307 5336 5148
intro 5337
gen 5338
mp 5310 5321 5339
gen 5340
mp 64 5306 5341
intro 5342
* 6 106
+ 132 106
= 5344 5345
imp 58 5346
all 5347
* 106 0
+ 1130 0
= 5349 5350
ind 58
* 6 0
= 5353 1
+ 5109 0
= 1 5355
add0 1130
law 5357
refl 5350
law 5359
subst 5356 5350 1130 5358 5360
subst 5108 1130 5350 5361 5117
mul0 106
law 5363
subst 5354 0 5350 5362 5364
mp 5351 5352 5365
* 95 6
= 5367 1
+ 55 6
* 95 5
+ 5370 95
= 5371 1
+ 57 6
+ 66 5
+ 5374 95
= 5375 1
+ 57 5
s 5377
+ 5374 17
s 5379
= 5380 1
+ 5141 1
s 5382
+ 5143 5
s 5384
= 5385 1
+ 5141 106
+ 5143 6
+ 1 6
= 5388 5389
refl 5387
law 5391
subst 5390 5141 132 5151 5392
= 1 5388
addS 5141 1
law 5395
subst 5394 5387 5383 5396 5392
subst 5386 5387 5345 5393 5397
= 5380 106
+ 5374 1
+ 5156 5
= 5400 5401
+ 5130 5
+ 5403 1
+ 5267 5
= 5404 5405
all 5406
spec 29 56 218
spec 5407 1 5408
spec 5402 5 5409
refl 5378
law 5411
subst 5399 5377 5382 5410 5412
subst 5381 5383 5345 5398 5413
addS 57 5
law 5415
subst 5376 5378 5345 5414 5416
+ 1 95
= 5371 5418
refl 5369
law 5420
subst 5419 55 57 218 5421
subst 5372 5373 5345 5417 5422
mulS 6 1
law 5424
subst 5368 5369 5345 5423 5425
intro 5426
gen 5427
mp 5348 5366 5428
gen 5429
mp 60 5343 5430
intro 5431
= 4634 1
+ 1130 1
+ 5109 5
= 5435 1
= 5435 13
refl 5434
law 5438
subst 5437 1130 0 5114 5439
subst 5436 2 1 5091 5440
mulS 1 0
law 5442
subst 5433 5434 1 5441 5443
gen 5444
mp 54 5432 5445
intro 5446
* 0 106
= 5448 0
imp 49 5449
all 5450
* 0 0
= 5452 0
ind 49
mul0 0
law 5455
mp 5453 5454 5456
* 0 6
= 5458 1
+ 48 0
+ 5314 0
= 5461 1
add0 48
law 5463
subst 5462 48 0 218 5464
mulS 0 1
law 5466
subst 5459 5460 0 5465 5467
intro 5468
gen 5469
mp 5451 5457 5470
mp 50 5447 5471
intro 5472
= 126 25
imp 5474 142
= 3591 8
imp 5476 4142
all 5477
spec 40 17 218
spec 5478 5 5479
spec 5475 1 5480
= 4969 1
= 4982 1
spec 14 5 3728
subst 5483 13 8 5484 218
subst 5482 42 8 5485 5026
mp 36 5481 5486
intro 5487
gen 5488
gen 5489
gen 5490
mp 47 5473 5491
intro 5492
+ 17 106
= 5494 4797
imp 5495 37
imp 38 5496
all 5497
= 3735 3733
imp 5499 151
ind 38
= 17 1
= 4671 1
subst 5503 3733 1 3739 218
= 1 4671
refl 3735
law 5506
subst 5505 3735 5 4675 5507
subst 5502 3735 1 5504 5508
intro 5509
mp 5500 5501 5510
= 4977 9
inj 25 8
law 5513
+ 125 6
= 5515 1
subst 5516 4797 9 4819 218
= 1 5515
addS 17 1
law 5519
refl 5494
law 5521
subst 5518 5494 4977 5520 5522
subst 4980 5494 9 5517 5523
mp 5512 5514 5524
mp 36 218 5525
intro 5526
intro 5527
gen 5528
mp 5498 5511 5529
gen 5530
gen 5531
mp 41 5493 5532
intro 5533
+ 125 18
= 5535 1
+ 5180 5
= 5537 1
+ 5 17
+ 5539 1
+ 17 125
+ 5541 1
+ 17 126
= 5542 5543
+ 4969 1
+ 125 8
= 5545 5546
all 5547
spec 23 5 218
spec 5548 17 5549
spec 5544 1 5550
= 5537 13
spec 3688 5 3689
refl 19
law 5554
subst 5552 18 5539 5553 5555
subst 5538 5540 31 5551 5556
= 1 5537
+ 5180 1
+ 125 25
= 5559 5560
+ 4557 1
= 5562 3809
all 5563
spec 23 17 218
spec 5564 5 5565
spec 5561 1 5566
subst 5558 19 20 5567 5555
subst 5536 19 31 5557 5568
gen 5569
gen 5570
gen 5571
mp 35 5534 5572
intro 5573
+ 17 13
+ 4969 17
= 1 5576
spec 5564 1 5565
spec 5547 5 5578
refl 26
law 5580
subst 5577 26 5575 5579 5581
= 5535 126
spec 4665 1 4666
refl 20
law 5585
subst 5583 8 13 5584 5586
subst 5536 5575 26 5582 5587
subst 5538 20 26 5588 5567
gen 5589
gen 5590
gen 5591
mp 30 5574 5592
intro 5593
+ 18 106
+ 17 4797
= 5595 5596
imp 21 5597
all 5598
+ 8 0
+ 5 3733
= 5600 5601
ind 21
+ 18 0
= 5604 1
= 18 25
= 1 3735
refl 3733
law 5608
subst 5607 3733 1 3739 5609
refl 8
law 5611
subst 5606 1 3733 5610 5612
add0 8
law 5614
subst 5605 8 5601 5613 5615
mp 5602 5603 5616
+ 5180 6
= 5618 1
s 19
s 5537
= 5621 1
s 20
s 5535
= 5624 1
+ 17 9
+ 125 4814
= 5627 126
refl 5626
law 5629
subst 5628 9 4797 4822 5630
= 1 5627
addS 17 8
law 5633
subst 5632 5626 5623 5634 5630
subst 5625 5626 5596 5631 5635
= 5621 106
refl 5620
law 5638
subst 5637 19 20 218 5639
subst 5622 5623 5596 5636 5640
addS 18 1
law 5642
subst 5619 5620 5596 5641 5643
intro 5644
gen 5645
mp 5599 5617 5646
gen 5647
gen 5648
mp 24 5594 5649
intro 5650
+ 106 5
= 4797 5652
imp 14 5653
all 5654
= 3733 2
ind 14
= 3735 1
+ 0 5
= 1 5659
refl 2
law 5661
subst 5660 2 1 5091 5662
subst 5658 1 2 5663 3739
mp 5656 5657 5664
= 4816 1
s 13
+ 6 17
= 1 5668
spec 11 1 218
spec 10 5 5670
refl 5652
law 5672
subst 5669 5652 5667 5671 5673
= 4814 106
refl 9
law 5676
subst 5675 8 13 218 5677
subst 4815 5667 5652 5674 5678
subst 5666 9 5652 5679 4819
intro 5680
gen 5681
mp 5655 5665 5682
gen 5683
mp 16 5651 5684
intro 5685
+ 6 106
s 4797
= 5687 5688
imp 10 5689
all 5690
+ 106 0
= 5692 3734
ind 10
+ 6 0
= 5695 1
subst 4933 1 3733 5610 4050
add0 106
law 5698
subst 5696 106 3734 5697 5699
mp 5693 5694 5700
+ 95 6
= 5702 1
s 7
+ 95 5
s 5705
= 5706 1
s 9
s 4814
= 5709 106
refl 5708
law 5711
subst 5710 9 4797 4822 5712
= 5706 106
refl 5704
law 5715
subst 5714 7 9 218 5716
subst 5707 5708 5688 5713 5717
addS 6 1
law 5719
subst 5703 5704 5688 5718 5720
intro 5721
gen 5722
mp 5691 5701 5723
gen 5724
mp 12 5686 5725
intro 5726
+ 0 106
= 5728 106
imp 3 5729
all 5730
+ 0 0
= 5732 0
ind 3
add0 0
law 5735
mp 5733 5734 5736
+ 0 6
= 5738 1
s 2
s 5659
= 5741 106
refl 5740
law 5743
subst 5742 2 1 218 5744
addS 0 1
law 5746
subst 5739 5740 106 5745 5747
intro 5748
gen 5749
mp 5731 5737 5750
mp 4 5727 5751"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n4 + ((n3 * n8) + (n2 * n9))) = (n5 + ((n2 * n8) + (n3 * n9)))) → ((((n2 + 0) = (n3 + 0)) → False) → (((((n2 * n0) + (n3 * n1)) + ((n5 * n6) + (n4 * n7))) = (((n3 * n0) + (n2 * n1)) + ((n4 * n6) + (n5 * n7)))) → ((n0 + ((n9 * n6) + (n8 * n7))) = (n1 + ((n8 * n6) + (n9 * n7))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n4 + ((n3 * n8) + (n2 * n9))) = (n5 + ((n2 * n8) + (n3 * n9)))) → ((((n2 + 0) = (n3 + 0)) → False) → (((((n2 * n0) + (n3 * n1)) + ((n5 * n6) + (n4 * n7))) = (((n3 * n0) + (n2 * n1)) + ((n4 * n6) + (n5 * n7)))) → ((n0 + ((n9 * n6) + (n8 * n7))) = (n1 + ((n8 * n6) + (n9 * n7))))))))))))))))) :=
  exportedNegative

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
