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
  peanis_table% "v n13
v n6
v n5
* 1 2
v n7
v n4
* 4 5
+ 3 6
+ 0 7
v n12
* 4 2
* 1 5
+ 10 11
+ 9 12
= 8 13
v n11
v n3
* 1 16
v n2
* 4 18
+ 17 19
+ 15 20
v n10
* 4 16
* 1 18
+ 23 24
+ 22 25
= 21 26
v n9
v n1
* 1 29
v n0
* 4 31
+ 30 32
+ 28 33
v n8
* 4 29
* 1 31
+ 36 37
+ 35 38
= 34 39
+ 18 33
+ 2 41
+ 16 38
+ 5 43
= 42 44
bot
imp 45 46
all 47
imp 48 46
imp 49 46
all 50
imp 51 46
v n14
* 53 29
v n15
* 55 31
+ 54 56
+ 22 57
+ 0 58
* 55 29
* 53 31
+ 60 61
+ 15 62
+ 9 63
= 59 64
imp 65 46
all 66
imp 67 46
imp 68 46
all 69
imp 70 46
imp 52 71
imp 40 72
imp 27 73
imp 14 74
all 75
all 76
all 77
all 78
all 79
all 80
all 81
all 82
all 83
all 84
all 85
all 86
all 87
all 88"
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
v n6
* 159 5
v n7
* 161 1
+ 160 162
+ 17 163
+ 158 164
v n4
* 161 5
* 159 1
+ 167 168
+ 125 169
+ 166 170
= 165 171
imp 172 86
all 173
imp 174 86
imp 175 86
all 176
hyp
v n14
v n11
v n15
* 181 5
v n16
* 183 1
+ 182 184
+ 180 185
+ 179 186
v n13
v n12
* 183 5
* 181 1
+ 190 191
+ 189 192
+ 188 193
= 187 194
imp 195 86
all 196
imp 197 86
imp 198 86
all 199
imp 200 86
v n17
* 202 1
+ 190 203
+ 189 204
+ 181 205
* 202 5
+ 207 184
+ 188 208
+ 179 209
= 206 210
imp 211 86
all 212
imp 213 86
imp 214 86
all 215
imp 216 86
* 181 17
+ 218 184
+ 180 219
+ 179 220
* 183 17
+ 222 191
+ 189 223
+ 188 224
= 221 225
imp 226 86
all 227
imp 228 86
spec 215 5 178
v n10
* 179 5
+ 232 191
+ 231 233
+ 188 234
* 179 1
+ 182 236
+ 180 237
+ 189 238
= 235 239
spec 227 1 178
v n8
* 242 161
v n9
* 244 159
+ 243 245
+ 181 246
* 247 1
* 244 161
* 242 159
+ 249 250
+ 179 251
* 252 5
+ 248 253
* 242 158
* 244 166
+ 255 256
+ 188 257
* 258 51
* 244 158
* 242 166
+ 260 261
+ 189 262
* 263 0
+ 259 264
+ 254 265
* 242 125
* 244 17
+ 267 268
+ 180 269
* 270 0
* 244 125
* 242 17
+ 272 273
+ 231 274
* 275 51
+ 271 276
+ 266 277
* 165 244
* 171 242
+ 279 280
+ 278 281
* 252 1
* 247 5
+ 283 284
* 263 51
* 258 0
+ 286 287
+ 285 288
* 275 0
* 270 51
+ 290 291
+ 289 292
* 171 244
* 165 242
+ 294 295
+ 293 296
= 282 297
+ 235 297
+ 239 297
= 299 300
+ 218 190
+ 180 302
+ 179 303
+ 304 1
+ 222 182
+ 189 306
+ 188 307
+ 308 1
= 305 309
= 304 308
imp 310 311
* 183 125
* 202 17
+ 313 314
+ 189 315
+ 181 316
+ 317 1
= 318 8
= 317 5
imp 319 320
all 321
spec 40 235 178
spec 322 239 323
spec 312 297 324
mp 301 325 178
intro 326
* 231 242
+ 328 249
+ 181 329
* 330 5
* 244 242
* 231 161
+ 332 333
+ 183 334
* 335 17
+ 331 336
* 231 159
+ 338 260
+ 188 339
* 340 51
* 231 158
+ 245 342
+ 179 343
* 344 0
+ 341 345
+ 337 346
* 231 166
+ 348 272
+ 180 349
* 350 0
* 231 125
+ 256 352
+ 189 353
* 354 51
+ 351 355
+ 347 356
+ 273 167
+ 166 358
+ 158 359
* 360 231
* 161 17
* 242 5
+ 362 363
+ 125 364
+ 159 365
* 366 244
+ 361 367
+ 357 368
+ 304 369
= 370 1
+ 239 282
+ 308 369
= 309 373
* 335 5
* 330 17
+ 375 376
* 344 51
* 340 0
+ 378 379
+ 377 380
* 354 0
* 350 51
+ 382 383
+ 381 384
* 366 231
* 360 244
+ 386 387
+ 385 388
= 1 389
refl 282
law 391
subst 390 282 297 178 392
refl 300
law 394
subst 374 297 282 393 395
* 159 242
* 1 397
* 159 244
* 1 399
* 161 242
* 1 401
* 161 244
* 1 403
* 1 179
* 1 181
* 5 397
* 5 399
* 5 401
* 5 403
* 5 179
* 5 181
* 17 242
* 17 244
* 125 242
* 125 244
* 166 242
* 166 244
* 158 242
* 158 244
+ 189 188
+ 180 421
+ 231 422
+ 420 423
+ 419 424
+ 418 425
+ 417 426
+ 416 427
+ 415 428
+ 414 429
+ 413 430
+ 412 431
+ 411 432
+ 410 433
+ 409 434
+ 408 435
+ 407 436
+ 406 437
+ 405 438
+ 404 439
+ 402 440
+ 400 441
+ 398 442
+ 308 389
= 1 444
= 444 1
+ 180 189
+ 412 447
+ 405 448
+ 231 188
+ 420 450
+ 419 451
+ 418 452
+ 417 453
+ 416 454
+ 415 455
+ 414 456
+ 413 457
+ 411 458
+ 410 459
+ 409 460
+ 408 461
+ 407 462
+ 406 463
+ 404 464
+ 402 465
+ 400 466
+ 398 467
+ 449 468
* 17 183
+ 470 421
+ 412 471
* 161 231
* 5 473
* 242 244
* 5 475
* 242 231
* 5 477
* 5 183
* 17 403
* 17 473
* 17 475
* 17 477
* 17 181
* 125 231
* 166 231
* 158 231
* 159 231
+ 180 179
+ 488 489
+ 399 490
+ 487 491
+ 420 492
+ 486 493
+ 418 494
+ 485 495
+ 416 496
+ 484 497
+ 483 498
+ 482 499
+ 481 500
+ 480 501
+ 479 502
+ 478 503
+ 476 504
+ 474 505
+ 410 506
+ 472 507
= 508 1
+ 404 438
+ 402 510
+ 400 511
+ 398 512
+ 405 513
+ 188 179
+ 189 515
+ 180 516
+ 488 517
+ 399 518
+ 487 519
+ 420 520
+ 486 521
+ 418 522
+ 485 523
+ 416 524
+ 470 525
+ 484 526
+ 483 527
+ 482 528
+ 481 529
+ 480 530
+ 479 531
+ 478 532
+ 476 533
+ 474 534
+ 410 535
+ 412 536
= 537 1
+ 405 512
+ 398 539
+ 412 535
+ 410 541
+ 410 1
= 542 543
= 541 1
+ 405 511
+ 400 546
+ 412 534
+ 474 548
+ 474 1
= 549 550
= 548 1
+ 405 510
+ 402 553
+ 412 533
+ 476 555
+ 476 1
= 556 557
+ 478 1
+ 412 559
+ 412 1
+ 478 561
= 560 562
+ 470 8
+ 470 1
+ 5 565
= 564 566
all 567
spec 34 405 178
spec 568 404 569
spec 563 438 570
refl 554
law 572
subst 558 553 440 571 573
+ 412 557
+ 476 561
= 575 576
spec 568 402 569
spec 577 510 578
subst 552 554 441 574 579
refl 547
law 581
subst 551 546 441 580 582
+ 412 550
+ 474 561
= 584 585
spec 568 400 569
spec 586 511 587
subst 545 547 442 583 588
refl 540
law 590
subst 544 539 442 589 591
+ 412 543
+ 410 561
= 593 594
spec 568 398 569
spec 595 512 596
subst 538 540 443 592 597
+ 448 468
+ 405 599
+ 471 507
+ 412 601
= 602 561
= 601 1
+ 411 431
+ 410 605
+ 409 606
+ 408 607
+ 407 608
+ 406 609
+ 404 610
+ 402 611
+ 400 612
+ 398 613
+ 412 614
+ 484 525
+ 483 616
+ 482 617
+ 481 618
+ 480 619
+ 479 620
+ 478 621
+ 476 622
+ 474 623
+ 410 624
+ 470 625
= 626 1
+ 412 613
+ 398 628
+ 470 624
+ 410 630
= 631 543
= 630 1
+ 412 612
+ 400 634
+ 470 623
+ 474 636
= 637 550
= 636 1
+ 412 611
+ 402 640
+ 470 622
+ 476 642
= 643 557
= 642 1
+ 412 610
+ 404 646
+ 470 621
+ 478 648
= 649 559
= 648 1
+ 412 609
+ 406 652
+ 470 620
+ 479 654
+ 479 1
= 655 656
= 654 1
+ 412 608
+ 407 659
+ 470 619
+ 480 661
+ 480 1
= 662 663
= 661 1
+ 412 607
+ 408 666
+ 470 618
+ 481 668
+ 481 1
= 669 670
= 668 1
+ 412 606
+ 409 673
+ 470 617
+ 482 675
+ 482 1
= 676 677
= 675 1
+ 412 605
+ 410 680
+ 470 616
+ 483 682
+ 483 1
= 683 684
+ 484 1
+ 470 686
+ 484 565
= 687 688
* 125 202
+ 690 8
+ 690 1
+ 5 692
= 691 693
all 694
spec 34 412 178
spec 695 411 696
spec 689 431 697
refl 681
law 699
subst 685 680 433 698 700
+ 470 684
+ 483 565
= 702 703
spec 695 410 696
spec 704 605 705
subst 679 681 434 701 706
refl 674
law 708
subst 678 673 434 707 709
+ 470 677
+ 482 565
= 711 712
spec 695 409 696
spec 713 606 714
subst 672 674 435 710 715
refl 667
law 717
subst 671 666 435 716 718
+ 470 670
+ 481 565
= 720 721
spec 695 408 696
spec 722 607 723
subst 665 667 436 719 724
refl 660
law 726
subst 664 659 436 725 727
+ 470 663
+ 480 565
= 729 730
spec 695 407 696
spec 731 608 732
subst 658 660 437 728 733
refl 653
law 735
subst 657 652 437 734 736
+ 470 656
+ 479 565
= 738 739
spec 695 406 696
spec 740 609 741
subst 651 653 438 737 742
refl 647
law 744
subst 650 646 438 743 745
+ 470 559
+ 478 565
= 747 748
spec 695 404 696
spec 749 610 750
subst 645 647 510 746 751
refl 641
law 753
subst 644 640 510 752 754
+ 470 557
+ 476 565
= 756 757
spec 695 402 696
spec 758 611 759
subst 639 641 511 755 760
refl 635
law 762
subst 638 634 511 761 763
+ 470 550
+ 474 565
= 765 766
spec 695 400 696
spec 767 612 768
subst 633 635 512 764 769
refl 629
law 771
subst 632 628 512 770 772
+ 470 543
+ 410 565
= 774 775
spec 695 398 696
spec 776 613 777
subst 627 629 513 773 778
+ 447 468
+ 412 780
+ 421 507
+ 470 782
= 783 565
= 782 1
+ 231 421
+ 420 786
+ 419 787
+ 418 788
+ 417 789
+ 416 790
+ 415 791
+ 414 792
+ 413 793
+ 411 794
+ 410 795
+ 409 796
+ 408 797
+ 407 798
+ 406 799
+ 404 800
+ 402 801
+ 400 802
+ 398 803
+ 180 804
+ 180 515
+ 488 806
+ 399 807
+ 487 808
+ 420 809
+ 486 810
+ 418 811
+ 485 812
+ 416 813
+ 484 814
+ 483 815
+ 482 816
+ 481 817
+ 480 818
+ 479 819
+ 478 820
+ 476 821
+ 474 822
+ 410 823
+ 189 824
= 825 1
+ 180 803
+ 398 827
+ 189 823
+ 410 829
= 830 543
= 829 1
+ 180 802
+ 400 833
+ 189 822
+ 474 835
= 836 550
= 835 1
+ 180 801
+ 402 839
+ 189 821
+ 476 841
= 842 557
= 841 1
+ 180 800
+ 404 845
+ 189 820
+ 478 847
= 848 559
= 847 1
+ 180 799
+ 406 851
+ 189 819
+ 479 853
= 854 656
= 853 1
+ 180 798
+ 407 857
+ 189 818
+ 480 859
= 860 663
= 859 1
+ 180 797
+ 408 863
+ 189 817
+ 481 865
= 866 670
= 865 1
+ 180 796
+ 409 869
+ 189 816
+ 482 871
= 872 677
= 871 1
+ 180 795
+ 410 875
+ 189 815
+ 483 877
= 878 684
= 877 1
+ 180 794
+ 411 881
+ 189 814
+ 484 883
= 884 686
= 883 1
+ 180 793
+ 413 887
+ 189 813
+ 416 889
+ 416 1
= 890 891
= 889 1
+ 180 792
+ 414 894
+ 189 812
+ 485 896
+ 485 1
= 897 898
= 896 1
+ 180 791
+ 415 901
+ 189 811
+ 418 903
+ 418 1
= 904 905
= 903 1
+ 180 790
+ 416 908
+ 189 810
+ 486 910
+ 486 1
= 911 912
= 910 1
+ 180 789
+ 417 915
+ 189 809
+ 420 917
+ 420 1
= 918 919
= 917 1
+ 180 788
+ 418 922
+ 189 808
+ 487 924
+ 487 1
= 925 926
= 924 1
+ 180 787
+ 419 929
+ 189 807
+ 399 931
+ 399 1
= 932 933
= 931 1
+ 180 786
+ 420 936
+ 189 806
+ 488 938
+ 488 1
= 939 940
+ 180 1
+ 189 942
+ 189 1
+ 180 944
= 943 945
+ 188 8
+ 188 1
+ 5 948
= 947 949
all 950
spec 34 180 178
spec 951 231 952
spec 946 421 953
refl 937
law 955
subst 941 936 423 954 956
+ 189 940
+ 488 944
= 958 959
spec 951 420 952
spec 960 786 961
subst 935 937 424 957 962
refl 930
law 964
subst 934 929 424 963 965
+ 189 933
+ 399 944
= 967 968
spec 951 419 952
spec 969 787 970
subst 928 930 425 966 971
refl 923
law 973
subst 927 922 425 972 974
+ 189 926
+ 487 944
= 976 977
spec 951 418 952
spec 978 788 979
subst 921 923 426 975 980
refl 916
law 982
subst 920 915 426 981 983
+ 189 919
+ 420 944
= 985 986
spec 951 417 952
spec 987 789 988
subst 914 916 427 984 989
refl 909
law 991
subst 913 908 427 990 992
+ 189 912
+ 486 944
= 994 995
spec 951 416 952
spec 996 790 997
subst 907 909 428 993 998
refl 902
law 1000
subst 906 901 428 999 1001
+ 189 905
+ 418 944
= 1003 1004
spec 951 415 952
spec 1005 791 1006
subst 900 902 429 1002 1007
refl 895
law 1009
subst 899 894 429 1008 1010
+ 189 898
+ 485 944
= 1012 1013
spec 951 414 952
spec 1014 792 1015
subst 893 895 430 1011 1016
refl 888
law 1018
subst 892 887 430 1017 1019
+ 189 891
+ 416 944
= 1021 1022
spec 951 413 952
spec 1023 793 1024
subst 886 888 431 1020 1025
refl 882
law 1027
subst 885 881 431 1026 1028
+ 189 686
+ 484 944
= 1030 1031
spec 951 411 952
spec 1032 794 1033
subst 880 882 605 1029 1034
refl 876
law 1036
subst 879 875 605 1035 1037
+ 189 684
+ 483 944
= 1039 1040
spec 951 410 952
spec 1041 795 1042
subst 874 876 606 1038 1043
refl 870
law 1045
subst 873 869 606 1044 1046
+ 189 677
+ 482 944
= 1048 1049
spec 951 409 952
spec 1050 796 1051
subst 868 870 607 1047 1052
refl 864
law 1054
subst 867 863 607 1053 1055
+ 189 670
+ 481 944
= 1057 1058
spec 951 408 952
spec 1059 797 1060
subst 862 864 608 1056 1061
refl 858
law 1063
subst 861 857 608 1062 1064
+ 189 663
+ 480 944
= 1066 1067
spec 951 407 952
spec 1068 798 1069
subst 856 858 609 1065 1070
refl 852
law 1072
subst 855 851 609 1071 1073
+ 189 656
+ 479 944
= 1075 1076
spec 951 406 952
spec 1077 799 1078
subst 850 852 610 1074 1079
refl 846
law 1081
subst 849 845 610 1080 1082
+ 189 559
+ 478 944
= 1084 1085
spec 951 404 952
spec 1086 800 1087
subst 844 846 611 1083 1088
refl 840
law 1090
subst 843 839 611 1089 1091
+ 189 557
+ 476 944
= 1093 1094
spec 951 402 952
spec 1095 801 1096
subst 838 840 612 1092 1097
refl 834
law 1099
subst 837 833 612 1098 1100
+ 189 550
+ 474 944
= 1102 1103
spec 951 400 952
spec 1104 802 1105
subst 832 834 613 1101 1106
refl 828
law 1108
subst 831 827 613 1107 1109
+ 189 543
+ 410 944
= 1111 1112
spec 951 398 952
spec 1113 803 1114
subst 826 828 614 1110 1115
+ 189 468
+ 180 1117
+ 188 507
+ 189 1119
= 1120 944
= 1119 1
+ 189 467
+ 398 1123
+ 188 506
+ 410 1125
= 1126 543
= 1125 1
+ 189 466
+ 400 1129
+ 188 505
+ 474 1131
= 1132 550
= 1131 1
+ 189 465
+ 402 1135
+ 188 504
+ 476 1137
= 1138 557
= 1137 1
+ 189 464
+ 404 1141
+ 188 503
+ 478 1143
= 1144 559
= 1143 1
+ 189 463
+ 406 1147
+ 188 502
+ 479 1149
= 1150 656
= 1149 1
+ 189 462
+ 407 1153
+ 188 501
+ 480 1155
= 1156 663
= 1155 1
+ 189 461
+ 408 1159
+ 188 500
+ 481 1161
= 1162 670
= 1161 1
+ 189 460
+ 409 1165
+ 188 499
+ 482 1167
= 1168 677
= 1167 1
+ 189 459
+ 410 1171
+ 188 498
+ 483 1173
= 1174 684
= 1173 1
+ 189 458
+ 411 1177
+ 188 497
+ 484 1179
= 1180 686
= 1179 1
+ 189 457
+ 413 1183
+ 188 496
+ 416 1185
= 1186 891
= 1185 1
+ 189 456
+ 414 1189
+ 188 495
+ 485 1191
= 1192 898
= 1191 1
+ 189 455
+ 415 1195
+ 188 494
+ 418 1197
= 1198 905
= 1197 1
+ 189 454
+ 416 1201
+ 188 493
+ 486 1203
= 1204 912
= 1203 1
+ 189 453
+ 417 1207
+ 188 492
+ 420 1209
= 1210 919
= 1209 1
+ 189 452
+ 418 1213
+ 188 491
+ 487 1215
= 1216 926
= 1215 1
+ 189 451
+ 419 1219
+ 188 490
+ 399 1221
= 1222 933
= 1221 1
+ 189 450
+ 420 1225
+ 188 489
+ 488 1227
= 1228 940
+ 188 942
+ 180 948
= 1230 1231
+ 179 8
+ 179 1
+ 5 1234
= 1233 1235
all 1236
spec 34 189 178
spec 1237 231 1238
spec 1232 188 1239
refl 1226
law 1241
subst 1229 1225 786 1240 1242
+ 188 940
+ 488 948
= 1244 1245
spec 1237 420 1238
spec 1246 450 1247
subst 1224 1226 787 1243 1248
refl 1220
law 1250
subst 1223 1219 787 1249 1251
+ 188 933
+ 399 948
= 1253 1254
spec 1237 419 1238
spec 1255 451 1256
subst 1218 1220 788 1252 1257
refl 1214
law 1259
subst 1217 1213 788 1258 1260
+ 188 926
+ 487 948
= 1262 1263
spec 1237 418 1238
spec 1264 452 1265
subst 1212 1214 789 1261 1266
refl 1208
law 1268
subst 1211 1207 789 1267 1269
+ 188 919
+ 420 948
= 1271 1272
spec 1237 417 1238
spec 1273 453 1274
subst 1206 1208 790 1270 1275
refl 1202
law 1277
subst 1205 1201 790 1276 1278
+ 188 912
+ 486 948
= 1280 1281
spec 1237 416 1238
spec 1282 454 1283
subst 1200 1202 791 1279 1284
refl 1196
law 1286
subst 1199 1195 791 1285 1287
+ 188 905
+ 418 948
= 1289 1290
spec 1237 415 1238
spec 1291 455 1292
subst 1194 1196 792 1288 1293
refl 1190
law 1295
subst 1193 1189 792 1294 1296
+ 188 898
+ 485 948
= 1298 1299
spec 1237 414 1238
spec 1300 456 1301
subst 1188 1190 793 1297 1302
refl 1184
law 1304
subst 1187 1183 793 1303 1305
+ 188 891
+ 416 948
= 1307 1308
spec 1237 413 1238
spec 1309 457 1310
subst 1182 1184 794 1306 1311
refl 1178
law 1313
subst 1181 1177 794 1312 1314
+ 188 686
+ 484 948
= 1316 1317
spec 1237 411 1238
spec 1318 458 1319
subst 1176 1178 795 1315 1320
refl 1172
law 1322
subst 1175 1171 795 1321 1323
+ 188 684
+ 483 948
= 1325 1326
spec 1237 410 1238
spec 1327 459 1328
subst 1170 1172 796 1324 1329
refl 1166
law 1331
subst 1169 1165 796 1330 1332
+ 188 677
+ 482 948
= 1334 1335
spec 1237 409 1238
spec 1336 460 1337
subst 1164 1166 797 1333 1338
refl 1160
law 1340
subst 1163 1159 797 1339 1341
+ 188 670
+ 481 948
= 1343 1344
spec 1237 408 1238
spec 1345 461 1346
subst 1158 1160 798 1342 1347
refl 1154
law 1349
subst 1157 1153 798 1348 1350
+ 188 663
+ 480 948
= 1352 1353
spec 1237 407 1238
spec 1354 462 1355
subst 1152 1154 799 1351 1356
refl 1148
law 1358
subst 1151 1147 799 1357 1359
+ 188 656
+ 479 948
= 1361 1362
spec 1237 406 1238
spec 1363 463 1364
subst 1146 1148 800 1360 1365
refl 1142
law 1367
subst 1145 1141 800 1366 1368
+ 188 559
+ 478 948
= 1370 1371
spec 1237 404 1238
spec 1372 464 1373
subst 1140 1142 801 1369 1374
refl 1136
law 1376
subst 1139 1135 801 1375 1377
+ 188 557
+ 476 948
= 1379 1380
spec 1237 402 1238
spec 1381 465 1382
subst 1134 1136 802 1378 1383
refl 1130
law 1385
subst 1133 1129 802 1384 1386
+ 188 550
+ 474 948
= 1388 1389
spec 1237 400 1238
spec 1390 466 1391
subst 1128 1130 803 1387 1392
refl 1124
law 1394
subst 1127 1123 803 1393 1395
+ 188 543
+ 410 948
= 1397 1398
spec 1237 398 1238
spec 1399 467 1400
subst 1122 1124 804 1396 1401
refl 1118
law 1403
subst 1121 1117 804 1402 1404
+ 421 1
+ 189 948
= 1406 1407
+ 188 5
+ 1409 1
= 1410 947
all 1411
spec 23 180 178
spec 1412 189 1413
spec 1408 468 1414
subst 785 1118 805 1405 1415
subst 785 805 614 1116 1416
refl 781
law 1418
subst 784 780 614 1417 1419
+ 471 1
+ 470 1406
= 1421 1422
+ 690 5
+ 1424 1
= 1425 691
all 1426
spec 23 412 178
spec 1427 447 1428
spec 1423 468 1429
subst 604 781 615 1420 1430
subst 604 615 513 779 1431
refl 600
law 1433
subst 603 599 513 1432 1434
+ 472 1
+ 412 1421
= 1436 1437
+ 470 5
+ 1439 1
= 1440 564
all 1441
spec 23 405 178
spec 1442 448 1443
spec 1438 468 1444
subst 509 600 514 1435 1445
subst 509 514 443 598 1446
+ 449 282
+ 472 389
= 1449 1436
= 389 1
+ 419 450
+ 418 1452
+ 416 1453
+ 413 1454
+ 411 1455
+ 410 1456
+ 407 1457
+ 406 1458
+ 402 1459
+ 400 1460
+ 417 420
+ 415 1462
+ 414 1463
+ 409 1464
+ 408 1465
+ 404 1466
+ 398 1467
+ 1461 1468
+ 399 489
+ 487 1470
+ 486 1471
+ 416 1472
+ 484 1473
+ 483 1474
+ 480 1475
+ 479 1476
+ 476 1477
+ 474 1478
+ 420 488
+ 418 1480
+ 485 1481
+ 482 1482
+ 481 1483
+ 478 1484
+ 410 1485
+ 1479 1486
= 1487 1
+ 398 466
+ 400 1489
+ 474 543
+ 410 550
= 1491 1492
* 242 180
* 17 1494
+ 1495 8
+ 1495 1
+ 5 1497
= 1496 1498
all 1499
spec 34 400 178
spec 1500 398 1501
spec 1493 466 1502
+ 1460 1468
+ 400 1504
+ 1478 1486
+ 474 1506
= 1507 550
= 1506 1
+ 398 465
+ 402 1510
+ 476 543
+ 410 557
= 1512 1513
* 244 231
* 17 1515
+ 1516 8
+ 1516 1
+ 5 1518
= 1517 1519
all 1520
spec 34 402 178
spec 1521 398 1522
spec 1514 465 1523
+ 1459 1468
+ 402 1525
+ 1477 1486
+ 476 1527
= 1528 557
= 1527 1
+ 404 463
+ 398 1531
+ 406 1532
+ 478 502
+ 410 1534
+ 479 1535
= 1536 1
+ 406 1531
+ 398 1538
+ 479 1534
+ 410 1540
= 1541 543
+ 479 559
+ 478 656
= 1543 1544
* 17 202
+ 1546 8
+ 1546 1
+ 5 1548
= 1547 1549
all 1550
spec 34 406 178
spec 1551 404 1552
spec 1545 463 1553
refl 1539
law 1555
subst 1542 1538 465 1554 1556
+ 479 543
+ 410 656
= 1558 1559
spec 1551 398 1552
spec 1560 1531 1561
subst 1537 1539 1510 1557 1562
+ 1458 1468
+ 406 1564
+ 1476 1486
+ 479 1566
= 1567 656
= 1566 1
+ 404 462
+ 398 1570
+ 407 1571
+ 478 501
+ 410 1573
+ 480 1574
= 1575 1
+ 407 1570
+ 398 1577
+ 480 1573
+ 410 1579
= 1580 543
+ 480 559
+ 478 663
= 1582 1583
* 125 477
+ 1585 8
+ 1585 1
+ 5 1587
= 1586 1588
all 1589
spec 34 407 178
spec 1590 404 1591
spec 1584 462 1592
refl 1578
law 1594
subst 1581 1577 1531 1593 1595
+ 480 543
+ 410 663
= 1597 1598
spec 1590 398 1591
spec 1599 1570 1600
subst 1576 1578 1532 1596 1601
+ 1457 1468
+ 407 1603
+ 1475 1486
+ 480 1605
= 1606 663
= 1605 1
+ 409 459
+ 408 1609
+ 404 1610
+ 398 1611
+ 410 1612
+ 482 498
+ 481 1614
+ 478 1615
+ 410 1616
+ 483 1617
= 1618 1
+ 410 1611
+ 398 1620
+ 483 1616
+ 410 1622
= 1623 543
= 1622 1
+ 410 1610
+ 404 1626
+ 483 1615
+ 478 1628
= 1629 559
= 1628 1
+ 410 1609
+ 408 1632
+ 483 1614
+ 481 1634
= 1635 670
+ 483 677
+ 482 684
= 1637 1638
* 244 180
* 125 1640
+ 1641 8
+ 1641 1
+ 5 1643
= 1642 1644
all 1645
spec 34 410 178
spec 1646 409 1647
spec 1639 459 1648
refl 1633
law 1650
subst 1636 1632 461 1649 1651
+ 483 670
+ 481 684
= 1653 1654
spec 1646 408 1647
spec 1655 1609 1656
subst 1631 1633 462 1652 1657
refl 1627
law 1659
subst 1630 1626 462 1658 1660
+ 483 559
+ 478 684
= 1662 1663
spec 1646 404 1647
spec 1664 1610 1665
subst 1625 1627 1570 1661 1666
refl 1621
law 1668
subst 1624 1620 1570 1667 1669
+ 483 543
+ 410 684
= 1671 1672
spec 1646 398 1647
spec 1673 1611 1674
subst 1619 1621 1571 1670 1675
+ 1456 1468
+ 410 1677
+ 1474 1486
+ 483 1679
= 1680 684
= 1679 1
+ 409 458
+ 408 1683
+ 404 1684
+ 398 1685
+ 411 1686
+ 482 497
+ 481 1688
+ 478 1689
+ 410 1690
+ 484 1691
= 1692 1
+ 411 1685
+ 398 1694
+ 484 1690
+ 410 1696
= 1697 543
= 1696 1
+ 411 1684
+ 404 1700
+ 484 1689
+ 478 1702
= 1703 559
= 1702 1
+ 411 1683
+ 408 1706
+ 484 1688
+ 481 1708
= 1709 670
+ 484 677
+ 482 686
= 1711 1712
* 125 183
+ 1714 8
+ 1714 1
+ 5 1716
= 1715 1717
all 1718
spec 34 411 178
spec 1719 409 1720
spec 1713 458 1721
refl 1707
law 1723
subst 1710 1706 1609 1722 1724
+ 484 670
+ 481 686
= 1726 1727
spec 1719 408 1720
spec 1728 1683 1729
subst 1705 1707 1610 1725 1730
refl 1701
law 1732
subst 1704 1700 1610 1731 1733
+ 484 559
+ 478 686
= 1735 1736
spec 1719 404 1720
spec 1737 1684 1738
subst 1699 1701 1611 1734 1739
refl 1695
law 1741
subst 1698 1694 1611 1740 1742
+ 484 543
+ 410 686
= 1744 1745
spec 1719 398 1720
spec 1746 1685 1747
subst 1693 1695 1612 1743 1748
+ 1455 1468
+ 411 1750
+ 1473 1486
+ 484 1752
= 1753 686
= 1752 1
+ 409 457
+ 408 1756
+ 404 1757
+ 398 1758
+ 413 1759
+ 482 496
+ 481 1761
+ 478 1762
+ 410 1763
+ 416 1764
= 1765 1
+ 413 1758
+ 398 1767
+ 416 1763
+ 410 1769
= 1770 543
= 1769 1
+ 413 1757
+ 404 1773
+ 416 1762
+ 478 1775
= 1776 559
= 1775 1
+ 413 1756
+ 408 1779
+ 416 1761
+ 481 1781
= 1782 670
+ 416 677
+ 482 891
= 1784 1785
+ 486 8
+ 5 912
= 1787 1788
all 1789
spec 34 413 178
spec 1790 409 1791
spec 1786 457 1792
refl 1780
law 1794
subst 1783 1779 1683 1793 1795
+ 416 670
+ 481 891
= 1797 1798
spec 1790 408 1791
spec 1799 1756 1800
subst 1778 1780 1684 1796 1801
refl 1774
law 1803
subst 1777 1773 1684 1802 1804
+ 416 559
+ 478 891
= 1806 1807
spec 1790 404 1791
spec 1808 1757 1809
subst 1772 1774 1685 1805 1810
refl 1768
law 1812
subst 1771 1767 1685 1811 1813
+ 416 543
+ 410 891
= 1815 1816
spec 1790 398 1791
spec 1817 1758 1818
subst 1766 1768 1686 1814 1819
+ 1454 1468
+ 413 1821
+ 1472 1486
+ 416 1823
= 1824 891
= 1823 1
+ 415 454
+ 414 1827
+ 409 1828
+ 408 1829
+ 404 1830
+ 398 1831
+ 416 1832
+ 418 493
+ 485 1834
+ 482 1835
+ 481 1836
+ 478 1837
+ 410 1838
+ 486 1839
= 1840 1
+ 416 1831
+ 398 1842
+ 486 1838
+ 410 1844
= 1845 543
= 1844 1
+ 416 1830
+ 404 1848
+ 486 1837
+ 478 1850
= 1851 559
= 1850 1
+ 416 1829
+ 408 1854
+ 486 1836
+ 481 1856
= 1857 670
= 1856 1
+ 416 1828
+ 409 1860
+ 486 1835
+ 482 1862
= 1863 677
= 1862 1
+ 416 1827
+ 414 1866
+ 486 1834
+ 485 1868
= 1869 898
+ 486 905
+ 418 912
= 1871 1872
* 158 180
+ 1874 8
+ 1874 1
+ 5 1876
= 1875 1877
all 1878
spec 34 416 178
spec 1879 415 1880
spec 1873 454 1881
refl 1867
law 1883
subst 1870 1866 456 1882 1884
+ 486 898
+ 485 912
= 1886 1887
spec 1879 414 1880
spec 1888 1827 1889
subst 1865 1867 457 1885 1890
refl 1861
law 1892
subst 1864 1860 457 1891 1893
+ 486 677
+ 482 912
= 1895 1896
spec 1879 409 1880
spec 1897 1828 1898
subst 1859 1861 1756 1894 1899
refl 1855
law 1901
subst 1858 1854 1756 1900 1902
+ 486 670
+ 481 912
= 1904 1905
spec 1879 408 1880
spec 1906 1829 1907
subst 1853 1855 1757 1903 1908
refl 1849
law 1910
subst 1852 1848 1757 1909 1911
+ 486 559
+ 478 912
= 1913 1914
spec 1879 404 1880
spec 1915 1830 1916
subst 1847 1849 1758 1912 1917
refl 1843
law 1919
subst 1846 1842 1758 1918 1920
+ 486 543
+ 410 912
= 1922 1923
spec 1879 398 1880
spec 1924 1831 1925
subst 1841 1843 1759 1921 1926
+ 1453 1468
+ 416 1928
+ 1471 1486
+ 486 1930
= 1931 912
= 1930 1
+ 417 452
+ 415 1934
+ 414 1935
+ 409 1936
+ 408 1937
+ 404 1938
+ 398 1939
+ 418 1940
+ 420 491
+ 418 1942
+ 485 1943
+ 482 1944
+ 481 1945
+ 478 1946
+ 410 1947
+ 487 1948
= 1949 1
+ 418 1939
+ 398 1951
+ 487 1947
+ 410 1953
= 1954 543
= 1953 1
+ 418 1938
+ 404 1957
+ 487 1946
+ 478 1959
= 1960 559
= 1959 1
+ 418 1937
+ 408 1963
+ 487 1945
+ 481 1965
= 1966 670
= 1965 1
+ 418 1936
+ 409 1969
+ 487 1944
+ 482 1971
= 1972 677
= 1971 1
+ 418 1935
+ 414 1975
+ 487 1943
+ 485 1977
= 1978 898
= 1977 1
+ 418 1934
+ 415 1981
+ 487 1942
+ 418 1983
= 1984 905
+ 487 919
+ 420 926
= 1986 1987
* 159 180
+ 1989 8
+ 1989 1
+ 5 1991
= 1990 1992
all 1993
spec 34 418 178
spec 1994 417 1995
spec 1988 452 1996
refl 1982
law 1998
subst 1985 1981 454 1997 1999
+ 487 905
+ 418 926
= 2001 2002
spec 1994 415 1995
spec 2003 1934 2004
subst 1980 1982 1827 2000 2005
refl 1976
law 2007
subst 1979 1975 1827 2006 2008
+ 487 898
+ 485 926
= 2010 2011
spec 1994 414 1995
spec 2012 1935 2013
subst 1974 1976 1828 2009 2014
refl 1970
law 2016
subst 1973 1969 1828 2015 2017
+ 487 677
+ 482 926
= 2019 2020
spec 1994 409 1995
spec 2021 1936 2022
subst 1968 1970 1829 2018 2023
refl 1964
law 2025
subst 1967 1963 1829 2024 2026
+ 487 670
+ 481 926
= 2028 2029
spec 1994 408 1995
spec 2030 1937 2031
subst 1962 1964 1830 2027 2032
refl 1958
law 2034
subst 1961 1957 1830 2033 2035
+ 487 559
+ 478 926
= 2037 2038
spec 1994 404 1995
spec 2039 1938 2040
subst 1956 1958 1831 2036 2041
refl 1952
law 2043
subst 1955 1951 1831 2042 2044
+ 487 543
+ 410 926
= 2046 2047
spec 1994 398 1995
spec 2048 1939 2049
subst 1950 1952 1832 2045 2050
+ 1452 1468
+ 418 2052
+ 1470 1486
+ 487 2054
= 2055 926
= 2054 1
+ 417 451
+ 415 2058
+ 414 2059
+ 409 2060
+ 408 2061
+ 404 2062
+ 398 2063
+ 419 2064
+ 420 490
+ 418 2066
+ 485 2067
+ 482 2068
+ 481 2069
+ 478 2070
+ 410 2071
+ 399 2072
= 2073 1
+ 419 2063
+ 398 2075
+ 399 2071
+ 410 2077
= 2078 543
= 2077 1
+ 419 2062
+ 404 2081
+ 399 2070
+ 478 2083
= 2084 559
= 2083 1
+ 419 2061
+ 408 2087
+ 399 2069
+ 481 2089
= 2090 670
= 2089 1
+ 419 2060
+ 409 2093
+ 399 2068
+ 482 2095
= 2096 677
= 2095 1
+ 419 2059
+ 414 2099
+ 399 2067
+ 485 2101
= 2102 898
= 2101 1
+ 419 2058
+ 415 2105
+ 399 2066
+ 418 2107
= 2108 905
+ 399 919
+ 420 933
= 2110 2111
+ 473 8
+ 473 1
+ 5 2114
= 2113 2115
all 2116
spec 34 419 178
spec 2117 417 2118
spec 2112 451 2119
refl 2106
law 2121
subst 2109 2105 1934 2120 2122
+ 399 905
+ 418 933
= 2124 2125
spec 2117 415 2118
spec 2126 2058 2127
subst 2104 2106 1935 2123 2128
refl 2100
law 2130
subst 2103 2099 1935 2129 2131
+ 399 898
+ 485 933
= 2133 2134
spec 2117 414 2118
spec 2135 2059 2136
subst 2098 2100 1936 2132 2137
refl 2094
law 2139
subst 2097 2093 1936 2138 2140
+ 399 677
+ 482 933
= 2142 2143
spec 2117 409 2118
spec 2144 2060 2145
subst 2092 2094 1937 2141 2146
refl 2088
law 2148
subst 2091 2087 1937 2147 2149
+ 399 670
+ 481 933
= 2151 2152
spec 2117 408 2118
spec 2153 2061 2154
subst 2086 2088 1938 2150 2155
refl 2082
law 2157
subst 2085 2081 1938 2156 2158
+ 399 559
+ 478 933
= 2160 2161
spec 2117 404 2118
spec 2162 2062 2163
subst 2080 2082 1939 2159 2164
refl 2076
law 2166
subst 2079 2075 1939 2165 2167
+ 399 543
+ 410 933
= 2169 2170
spec 2117 398 2118
spec 2171 2063 2172
subst 2074 2076 1940 2168 2173
+ 450 1468
+ 419 2175
+ 489 1486
+ 399 2177
= 2178 933
= 2177 1
+ 420 188
+ 417 2181
+ 415 2182
+ 414 2183
+ 409 2184
+ 408 2185
+ 404 2186
+ 398 2187
+ 231 2188
+ 488 179
+ 420 2190
+ 418 2191
+ 485 2192
+ 482 2193
+ 481 2194
+ 478 2195
+ 410 2196
+ 180 2197
= 2198 1
+ 231 2187
+ 398 2200
+ 180 2196
+ 410 2202
= 2203 543
= 2202 1
+ 231 2186
+ 404 2206
+ 180 2195
+ 478 2208
= 2209 559
= 2208 1
+ 231 2185
+ 408 2212
+ 180 2194
+ 481 2214
= 2215 670
= 2214 1
+ 231 2184
+ 409 2218
+ 180 2193
+ 482 2220
= 2221 677
= 2220 1
+ 231 2183
+ 414 2224
+ 180 2192
+ 485 2226
= 2227 898
= 2226 1
+ 231 2182
+ 415 2230
+ 180 2191
+ 418 2232
= 2233 905
= 2232 1
+ 231 2181
+ 417 2236
+ 180 2190
+ 420 2238
= 2239 919
+ 180 940
+ 488 942
= 2241 2242
+ 189 8
+ 5 944
= 2244 2245
all 2246
spec 34 231 178
spec 2247 420 2248
spec 2243 188 2249
refl 2237
law 2251
subst 2240 2236 451 2250 2252
+ 180 919
+ 420 942
= 2254 2255
spec 2247 417 2248
spec 2256 2181 2257
subst 2235 2237 2058 2253 2258
refl 2231
law 2260
subst 2234 2230 2058 2259 2261
+ 180 905
+ 418 942
= 2263 2264
spec 2247 415 2248
spec 2265 2182 2266
subst 2229 2231 2059 2262 2267
refl 2225
law 2269
subst 2228 2224 2059 2268 2270
+ 180 898
+ 485 942
= 2272 2273
spec 2247 414 2248
spec 2274 2183 2275
subst 2223 2225 2060 2271 2276
refl 2219
law 2278
subst 2222 2218 2060 2277 2279
+ 180 677
+ 482 942
= 2281 2282
spec 2247 409 2248
spec 2283 2184 2284
subst 2217 2219 2061 2280 2285
refl 2213
law 2287
subst 2216 2212 2061 2286 2288
+ 180 670
+ 481 942
= 2290 2291
spec 2247 408 2248
spec 2292 2185 2293
subst 2211 2213 2062 2289 2294
refl 2207
law 2296
subst 2210 2206 2062 2295 2297
+ 180 559
+ 478 942
= 2299 2300
spec 2247 404 2248
spec 2301 2186 2302
subst 2205 2207 2063 2298 2303
refl 2201
law 2305
subst 2204 2200 2063 2304 2306
+ 180 543
+ 410 942
= 2308 2309
spec 2247 398 2248
spec 2310 2187 2311
subst 2199 2201 2064 2307 2312
+ 188 1468
+ 231 2314
+ 179 1486
+ 180 2316
= 2317 942
= 2316 1
+ 188 1467
+ 398 2320
+ 179 1485
+ 410 2322
= 2323 543
= 2322 1
+ 188 1466
+ 404 2326
+ 179 1484
+ 478 2328
= 2329 559
= 2328 1
+ 188 1465
+ 408 2332
+ 179 1483
+ 481 2334
= 2335 670
= 2334 1
+ 188 1464
+ 409 2338
+ 179 1482
+ 482 2340
= 2341 677
= 2340 1
+ 188 1463
+ 414 2344
+ 179 1481
+ 485 2346
= 2347 898
= 2346 1
+ 188 1462
+ 415 2350
+ 179 1480
+ 418 2352
= 2353 905
= 2352 1
+ 188 420
+ 417 2356
+ 179 488
+ 420 2358
= 2359 919
+ 1 179
= 1234 2361
spec 15 188 178
spec 2362 420 2363
refl 2357
law 2365
subst 2360 2356 2181 2364 2366
+ 179 919
+ 420 1234
= 2368 2369
+ 181 8
+ 181 1
+ 5 2372
= 2371 2373
all 2374
spec 34 188 178
spec 2375 417 2376
spec 2370 420 2377
subst 2355 2357 2182 2367 2378
refl 2351
law 2380
subst 2354 2350 2182 2379 2381
+ 179 905
+ 418 1234
= 2383 2384
spec 2375 415 2376
spec 2385 1462 2386
subst 2349 2351 2183 2382 2387
refl 2345
law 2389
subst 2348 2344 2183 2388 2390
+ 179 898
+ 485 1234
= 2392 2393
spec 2375 414 2376
spec 2394 1463 2395
subst 2343 2345 2184 2391 2396
refl 2339
law 2398
subst 2342 2338 2184 2397 2399
+ 179 677
+ 482 1234
= 2401 2402
spec 2375 409 2376
spec 2403 1464 2404
subst 2337 2339 2185 2400 2405
refl 2333
law 2407
subst 2336 2332 2185 2406 2408
+ 179 670
+ 481 1234
= 2410 2411
spec 2375 408 2376
spec 2412 1465 2413
subst 2331 2333 2186 2409 2414
refl 2327
law 2416
subst 2330 2326 2186 2415 2417
+ 179 559
+ 478 1234
= 2419 2420
spec 2375 404 2376
spec 2421 1466 2422
subst 2325 2327 2187 2418 2423
refl 2321
law 2425
subst 2324 2320 2187 2424 2426
+ 179 543
+ 410 1234
= 2428 2429
spec 2375 398 2376
spec 2430 1467 2431
subst 2319 2321 2188 2427 2432
refl 2315
law 2434
subst 2318 2314 2188 2433 2435
+ 489 1
+ 180 1234
= 2437 2438
+ 189 5
+ 2440 1
= 2441 2244
all 2442
spec 23 231 178
spec 2443 188 2444
spec 2439 1468 2445
subst 2180 2315 2189 2436 2446
subst 2180 2189 2064 2313 2447
refl 2176
law 2449
subst 2179 2175 2064 2448 2450
+ 1470 1
+ 399 2437
= 2452 2453
+ 473 5
+ 2455 1
= 2456 2113
all 2457
spec 23 419 178
spec 2458 450 2459
spec 2454 1468 2460
subst 2057 2176 2065 2451 2461
subst 2057 2065 1940 2174 2462
refl 2053
law 2464
subst 2056 2052 1940 2463 2465
+ 1471 1
+ 487 2452
= 2467 2468
+ 1989 5
+ 2470 1
= 2471 1990
all 2472
spec 23 418 178
spec 2473 1452 2474
spec 2469 1468 2475
subst 1933 2053 1941 2466 2476
subst 1933 1941 1832 2051 2477
refl 1929
law 2479
subst 1932 1928 1832 2478 2480
+ 1472 1
+ 486 2467
= 2482 2483
+ 1874 5
+ 2485 1
= 2486 1875
all 2487
spec 23 416 178
spec 2488 1453 2489
spec 2484 1468 2490
subst 1826 1929 1833 2481 2491
subst 1826 1833 1759 1927 2492
refl 1822
law 2494
subst 1825 1821 1759 2493 2495
+ 1473 1
+ 416 2482
= 2497 2498
+ 486 5
+ 2500 1
= 2501 1787
all 2502
spec 23 413 178
spec 2503 1454 2504
spec 2499 1468 2505
subst 1755 1822 1760 2496 2506
subst 1755 1760 1686 1820 2507
refl 1751
law 2509
subst 1754 1750 1686 2508 2510
+ 1474 1
+ 484 2497
= 2512 2513
+ 1714 5
+ 2515 1
= 2516 1715
all 2517
spec 23 411 178
spec 2518 1455 2519
spec 2514 1468 2520
subst 1682 1751 1687 2511 2521
subst 1682 1687 1612 1749 2522
refl 1678
law 2524
subst 1681 1677 1612 2523 2525
+ 1475 1
+ 483 2512
= 2527 2528
+ 1641 5
+ 2530 1
= 2531 1642
all 2532
spec 23 410 178
spec 2533 1456 2534
spec 2529 1468 2535
subst 1608 1678 1613 2526 2536
subst 1608 1613 1571 1676 2537
refl 1604
law 2539
subst 1607 1603 1571 2538 2540
+ 1476 1
+ 480 2527
= 2542 2543
+ 1585 5
+ 2545 1
= 2546 1586
all 2547
spec 23 407 178
spec 2548 1457 2549
spec 2544 1468 2550
subst 1569 1604 1572 2541 2551
subst 1569 1572 1532 1602 2552
refl 1565
law 2554
subst 1568 1564 1532 2553 2555
+ 1477 1
+ 479 2542
= 2557 2558
+ 1546 5
+ 2560 1
= 2561 1547
all 2562
spec 23 406 178
spec 2563 1458 2564
spec 2559 1468 2565
subst 1530 1565 1533 2556 2566
subst 1530 1533 1510 1563 2567
refl 1526
law 2569
subst 1529 1525 1510 2568 2570
+ 1478 1
+ 476 2557
= 2572 2573
+ 1516 5
+ 2575 1
= 2576 1517
all 2577
spec 23 402 178
spec 2578 1459 2579
spec 2574 1468 2580
subst 1509 1526 1511 2571 2581
subst 1509 1511 1489 1524 2582
refl 1505
law 2584
subst 1508 1504 1489 2583 2585
+ 1479 1
+ 474 2572
= 2587 2588
+ 1495 5
+ 2590 1
= 2591 1496
all 2592
spec 23 400 178
spec 2593 1460 2594
spec 2589 1468 2595
subst 1488 1505 1490 2586 2596
subst 1488 1490 468 1503 2597
+ 1461 281
+ 1479 388
= 2600 2587
= 388 1
+ 414 420
+ 408 2603
+ 404 2604
+ 415 417
+ 409 2606
+ 398 2607
+ 2605 2608
+ 485 488
+ 481 2610
+ 478 2611
+ 418 420
+ 482 2613
+ 410 2614
+ 2612 2615
= 2616 1
+ 398 1466
+ 404 2618
+ 478 543
+ 410 559
= 2620 2621
* 17 1640
+ 2623 8
+ 2623 1
+ 5 2625
= 2624 2626
all 2627
spec 34 404 178
spec 2628 398 2629
spec 2622 1466 2630
+ 2604 2608
+ 404 2632
+ 2611 2615
+ 478 2634
= 2635 559
= 2634 1
+ 398 1465
+ 408 2638
+ 481 543
+ 410 670
= 2640 2641
* 125 1494
+ 2643 8
+ 2643 1
+ 5 2645
= 2644 2646
all 2647
spec 34 408 178
spec 2648 398 2649
spec 2642 1465 2650
+ 2603 2608
+ 408 2652
+ 2610 2615
+ 481 2654
= 2655 670
= 2654 1
+ 409 1463
+ 398 2658
+ 414 2659
+ 482 1481
+ 410 2661
+ 485 2662
= 2663 1
+ 414 2658
+ 398 2665
+ 485 2661
+ 410 2667
= 2668 543
+ 485 677
+ 482 898
= 2670 2671
* 166 180
+ 2673 8
+ 2673 1
+ 5 2675
= 2674 2676
all 2677
spec 34 414 178
spec 2678 409 2679
spec 2672 1463 2680
refl 2666
law 2682
subst 2669 2665 1465 2681 2683
+ 485 543
+ 410 898
= 2685 2686
spec 2678 398 2679
spec 2687 2658 2688
subst 2664 2666 2638 2684 2689
+ 420 2608
+ 414 2691
+ 488 2615
+ 485 2693
= 2694 898
= 2693 1
+ 420 2607
+ 398 2697
+ 488 2614
+ 410 2699
= 2700 543
= 2699 1
+ 420 2606
+ 409 2703
+ 488 2613
+ 482 2705
= 2706 677
= 2705 1
+ 420 417
+ 415 2709
+ 488 420
+ 418 2711
= 2712 905
+ 1 488
= 940 2714
spec 15 420 178
spec 2715 417 2716
refl 2710
law 2718
subst 2713 2709 1462 2717 2719
+ 488 905
+ 418 940
= 2721 2722
* 161 180
+ 2724 8
+ 2724 1
+ 5 2726
= 2725 2727
all 2728
spec 34 420 178
spec 2729 415 2730
spec 2723 417 2731
subst 2708 2710 1463 2720 2732
refl 2704
law 2734
subst 2707 2703 1463 2733 2735
+ 488 677
+ 482 940
= 2737 2738
spec 2729 409 2730
spec 2739 2606 2740
subst 2702 2704 2658 2736 2741
refl 2698
law 2743
subst 2701 2697 2658 2742 2744
+ 488 543
+ 410 940
= 2746 2747
spec 2729 398 2730
spec 2748 2607 2749
subst 2696 2698 2659 2745 2750
refl 2692
law 2752
subst 2695 2691 2659 2751 2753
+ 2610 1
+ 485 940
= 2755 2756
+ 2673 5
+ 2758 1
= 2759 2674
all 2760
spec 23 414 178
spec 2761 420 2762
spec 2757 2608 2763
subst 2657 2692 2660 2754 2764
subst 2657 2660 2638 2690 2765
refl 2653
law 2767
subst 2656 2652 2638 2766 2768
+ 2611 1
+ 481 2755
= 2770 2771
+ 2643 5
+ 2773 1
= 2774 2644
all 2775
spec 23 408 178
spec 2776 2603 2777
spec 2772 2608 2778
subst 2637 2653 2639 2769 2779
subst 2637 2639 2618 2651 2780
refl 2633
law 2782
subst 2636 2632 2618 2781 2783
+ 2612 1
+ 478 2770
= 2785 2786
+ 2623 5
+ 2788 1
= 2789 2624
all 2790
spec 23 404 178
spec 2791 2604 2792
spec 2787 2608 2793
subst 2617 2633 2619 2784 2794
subst 2617 2619 1468 2631 2795
+ 2605 280
+ 2612 387
= 2798 2785
= 387 1
* 1 159
* 5 161
+ 125 166
+ 2802 2803
+ 2801 2804
* 2805 242
+ 166 158
+ 413 2807
+ 2802 2808
* 2809 244
= 2810 1
* 2801 242
* 2804 242
+ 2812 2813
* 2802 244
* 2808 244
+ 2815 2816
= 2817 1
+ 398 2813
+ 410 2816
= 2820 543
= 2816 1
* 2802 242
* 2803 242
+ 2823 2824
* 413 244
* 2807 244
+ 2826 2827
= 2828 1
+ 409 2824
+ 482 2827
= 2831 677
* 2807 1
* 166 1
* 158 1
+ 2834 2835
= 2833 2836
+ 158 5
* 2838 1
+ 2835 56
= 2839 2840
all 2841
spec 77 125 178
spec 2842 166 2843
spec 2837 242 2844
refl 2830
law 2846
subst 2832 2824 2606 2845 2847
+ 1 2827
= 2828 2849
* 413 1
* 242 1
* 17 2852
= 2851 2853
* 125 5
* 2855 1
* 125 56
= 2856 2857
all 2858
spec 83 5 178
spec 2859 161 2860
spec 2854 242 2861
refl 2825
law 2863
subst 2850 2823 409 2862 2864
subst 2829 2830 2607 2848 2865
* 2808 1
+ 2851 2833
= 2867 2868
+ 416 5
* 2870 1
* 416 1
+ 2872 56
= 2871 2873
all 2874
spec 77 2802 178
spec 2875 2803 2876
spec 2869 242 2877
subst 2822 2825 2607 2866 2878
refl 2819
law 2880
subst 2821 2813 2607 2879 2881
+ 1 2816
= 2817 2883
* 2802 1
* 5 162
= 2885 2886
spec 83 1 178
spec 82 159 2888
spec 2887 242 2889
refl 2814
law 2891
subst 2884 2812 398 2890 2892
subst 2818 2819 2608 2882 2893
* 2809 1
+ 2885 2867
= 2895 2896
+ 413 5
* 2898 1
+ 2851 56
= 2899 2900
all 2901
spec 77 2801 178
spec 2902 2804 2903
spec 2897 242 2904
subst 2811 2814 2608 2894 2905
* 1 244
= 387 2907
= 360 1
+ 2802 125
+ 2801 2910
+ 166 2911
+ 413 166
+ 2802 2913
+ 158 2914
= 2915 1
+ 166 2910
+ 2801 2917
+ 158 2913
+ 2802 2919
+ 2802 1
= 2920 2921
= 2919 1
+ 166 125
+ 2802 2924
+ 158 166
+ 413 2926
+ 413 1
= 2927 2928
+ 158 1
+ 1 158
= 2930 2931
spec 15 166 178
spec 2932 125 2933
refl 2925
law 2935
subst 2929 2924 2803 2934 2936
+ 158 2928
+ 413 2930
= 2938 2939
+ 159 8
+ 159 1
+ 5 2942
= 2941 2943
all 2944
spec 34 166 178
spec 2945 2802 2946
spec 2940 125 2947
subst 2923 2925 2804 2937 2948
refl 2918
law 2950
subst 2922 2917 2804 2949 2951
+ 158 2921
+ 2802 2930
= 2953 2954
spec 2945 2801 2946
spec 2955 2910 2956
subst 2916 2918 2805 2952 2957
= 360 2930
= 359 1
+ 2801 2802
+ 125 2961
+ 2802 413
+ 166 2963
= 2964 1
+ 125 2802
+ 2801 2966
+ 166 413
+ 2802 2968
= 2969 2921
+ 166 1
+ 1 166
= 2971 2972
spec 15 125 178
spec 2973 2802 2974
refl 2967
law 2976
subst 2970 2966 2910 2975 2977
+ 166 2921
+ 2802 2971
= 2979 2980
+ 158 8
+ 5 2930
= 2982 2983
all 2984
spec 34 125 178
spec 2985 2801 2986
spec 2981 2802 2987
subst 2965 2967 2911 2978 2988
= 359 2971
= 358 1
+ 2802 2801
+ 1 413
= 2928 2993
spec 15 2802 178
spec 2994 2801 2995
+ 2802 168
+ 413 167
= 2998 2928
* 1 161
= 162 3000
spec 63 159 178
spec 3001 1 3002
refl 2997
law 3004
subst 2999 168 2801 3003 3005
+ 1 167
= 358 3007
* 1 242
= 2852 3009
spec 63 161 178
spec 3010 5 3011
refl 169
law 3013
subst 3008 167 2802 3012 3014
subst 2991 2997 2992 3006 3015
subst 2991 2992 2961 2996 3016
refl 170
law 3018
subst 2990 169 2961 3017 3019
subst 2960 2962 2911 2989 3020
refl 171
law 3022
subst 2959 170 2911 3021 3023
subst 2909 2912 2805 2958 3024
refl 280
law 3026
subst 2908 171 2805 3025 3027
subst 2800 2806 2608 2906 3028
refl 2797
law 3030
subst 2799 280 2608 3029 3031
+ 1 387
= 388 3033
= 386 1
* 5 159
+ 17 158
+ 3036 3037
+ 3000 3038
* 3039 244
* 5 242
* 17 161
+ 125 159
+ 3042 3043
+ 3041 3044
* 3045 231
= 3046 1
* 3000 244
* 3038 244
+ 3048 3049
* 3041 231
* 3044 231
+ 3051 3052
= 3053 1
+ 404 3049
+ 478 3052
= 3056 559
= 3052 1
* 3036 244
* 3037 244
+ 3059 3060
* 3042 231
* 3043 231
+ 3062 3063
= 3064 1
+ 408 3060
+ 481 3063
= 3067 670
* 3043 1
* 125 1
+ 3070 168
= 3069 3071
+ 166 5
* 3073 1
+ 2834 56
= 3074 3075
all 3076
spec 77 17 178
spec 3077 158 3078
spec 3072 244 3079
refl 3066
law 3081
subst 3068 3060 2603 3080 3082
+ 1 3063
= 3064 3084
* 3042 1
* 17 162
= 3086 3087
spec 2859 159 2860
spec 3088 244 3089
refl 3061
law 3091
subst 3085 3059 408 3090 3092
subst 3065 3066 2604 3083 3093
* 3044 1
+ 3086 3069
= 3095 3096
+ 415 5
* 3098 1
* 415 1
+ 3100 56
= 3099 3101
all 3102
spec 77 3036 178
spec 3103 3037 3104
spec 3097 244 3105
subst 3058 3061 2604 3094 3106
refl 3055
law 3108
subst 3057 3049 2604 3107 3109
+ 1 3052
= 3053 3111
* 3041 1
* 5 2852
= 3113 3114
spec 82 161 2888
spec 3115 244 3116
refl 3050
law 3118
subst 3112 3048 404 3117 3119
subst 3054 3055 2605 3110 3120
* 3045 1
+ 3113 3095
= 3122 3123
+ 414 5
* 3125 1
* 414 1
+ 3127 56
= 3126 3128
all 3129
spec 77 3000 178
spec 3130 3038 3131
spec 3124 244 3132
subst 3047 3050 2605 3121 3133
* 1 231
= 386 3135
= 366 1
+ 3036 17
+ 3000 3138
+ 158 3139
+ 3042 125
+ 3041 3141
+ 159 3142
= 3143 1
+ 158 3138
+ 3000 3145
+ 159 3141
+ 3041 3147
+ 3041 1
= 3148 3149
= 3147 1
+ 158 17
+ 3036 3152
+ 159 125
+ 3042 3154
+ 3042 1
= 3155 3156
+ 1 159
= 2942 3158
spec 15 158 178
spec 3159 17 3160
refl 3153
law 3162
subst 3157 3152 3037 3161 3163
+ 159 3156
+ 3042 2942
= 3165 3166
+ 161 8
+ 161 1
+ 5 3169
= 3168 3170
all 3171
spec 34 158 178
spec 3172 3036 3173
spec 3167 17 3174
subst 3151 3153 3038 3164 3175
refl 3146
law 3177
subst 3150 3145 3038 3176 3178
+ 159 3149
+ 3041 2942
= 3180 3181
spec 3172 3000 3173
spec 3182 3138 3183
subst 3144 3146 3039 3179 3184
= 366 2942
= 365 1
+ 3000 3036
+ 17 3188
+ 3041 3042
+ 125 3190
= 3191 1
+ 17 3036
+ 3000 3193
+ 125 3042
+ 3041 3195
= 3196 3149
+ 1 125
= 126 3198
spec 15 17 178
spec 3199 3036 3200
refl 3194
law 3202
subst 3197 3193 3138 3201 3203
+ 125 3149
+ 3041 126
= 3205 3206
+ 166 8
+ 5 2971
= 3208 3209
all 3210
spec 34 17 178
spec 3211 3000 3212
spec 3207 3036 3213
subst 3192 3194 3139 3204 3214
= 365 126
= 364 1
+ 3036 3000
+ 1 3042
= 3156 3219
spec 15 3036 178
spec 3220 3000 3221
+ 3036 162
+ 3042 363
= 3224 3156
spec 3010 1 3011
refl 3223
law 3227
subst 3225 162 3000 3226 3228
+ 1 363
= 364 3230
spec 3001 5 3002
refl 163
law 3233
subst 3231 160 3036 3232 3234
subst 3217 3223 3218 3229 3235
subst 3217 3218 3188 3222 3236
refl 164
law 3238
subst 3216 163 3188 3237 3239
subst 3187 3189 3139 3215 3240
refl 165
law 3242
subst 3186 164 3139 3241 3243
subst 3137 3140 3039 3185 3244
refl 279
law 3246
subst 3136 165 3039 3245 3247
subst 3035 3040 2605 3134 3248
refl 281
law 3250
subst 3034 279 2605 3249 3251
subst 2602 2797 2609 3032 3252
subst 2602 2609 1468 2796 3253
refl 2599
law 3255
subst 2601 281 1468 3254 3256
+ 1 388
= 389 3258
= 385 1
+ 419 188
+ 418 3261
+ 411 3262
+ 410 3263
+ 407 3264
+ 406 3265
+ 402 3266
+ 400 3267
+ 416 231
+ 413 3269
+ 3268 3270
+ 399 179
+ 487 3272
+ 484 3273
+ 483 3274
+ 480 3275
+ 479 3276
+ 476 3277
+ 474 3278
+ 486 180
+ 416 3280
+ 3279 3281
= 3282 1
+ 3267 3270
+ 400 3284
+ 3278 3281
+ 474 3286
= 3287 550
= 3286 1
+ 3266 3270
+ 402 3290
+ 3277 3281
+ 476 3292
= 3293 557
= 3292 1
+ 3265 3270
+ 406 3296
+ 3276 3281
+ 479 3298
= 3299 656
= 3298 1
+ 3264 3270
+ 407 3302
+ 3275 3281
+ 480 3304
= 3305 663
= 3304 1
+ 3263 3270
+ 410 3308
+ 3274 3281
+ 483 3310
= 3311 684
= 3310 1
+ 3262 3270
+ 411 3314
+ 3273 3281
+ 484 3316
= 3317 686
= 3316 1
+ 416 1452
+ 413 3320
+ 418 3321
+ 486 1470
+ 416 3323
+ 487 3324
= 3325 1
+ 418 3320
+ 413 3327
+ 487 3323
+ 416 3329
= 3330 891
+ 487 912
+ 486 926
= 3332 3333
spec 1994 416 1995
spec 3334 1452 3335
refl 3328
law 3337
subst 3331 3327 1454 3336 3338
+ 487 891
+ 416 926
= 3340 3341
spec 1994 413 1995
spec 3342 3320 3343
subst 3326 3328 1455 3339 3344
+ 3261 3270
+ 418 3346
+ 3272 3281
+ 487 3348
= 3349 926
= 3348 1
+ 416 450
+ 413 3352
+ 419 3353
+ 486 489
+ 416 3355
+ 399 3356
= 3357 1
+ 419 3352
+ 413 3359
+ 399 3355
+ 416 3361
= 3362 891
+ 399 912
+ 486 933
= 3364 3365
spec 2117 416 2118
spec 3366 450 3367
refl 3360
law 3369
subst 3363 3359 3320 3368 3370
+ 399 891
+ 416 933
= 3372 3373
spec 2117 413 2118
spec 3374 3352 3375
subst 3358 3360 3321 3371 3376
+ 188 3270
+ 419 3378
+ 179 3281
+ 399 3380
= 3381 933
= 3380 1
+ 188 3269
+ 413 3384
+ 179 3280
+ 416 3386
= 3387 891
= 3386 1
+ 188 231
+ 416 3390
+ 179 180
+ 486 3392
= 3393 912
spec 2362 231 2363
refl 3391
law 3396
subst 3394 3390 450 3395 3397
+ 179 912
+ 486 1234
= 3399 3400
spec 2375 416 2376
spec 3401 231 3402
subst 3389 3391 3352 3398 3403
refl 3385
law 3405
subst 3388 3384 3352 3404 3406
+ 179 891
+ 416 1234
= 3408 3409
spec 2375 413 2376
spec 3410 3269 3411
subst 3383 3385 3353 3407 3412
refl 3379
law 3414
subst 3382 3378 3353 3413 3415
+ 3272 1
+ 399 1234
= 3417 3418
spec 2458 188 2459
spec 3419 3270 3420
subst 3351 3379 3354 3416 3421
subst 3351 3354 3321 3377 3422
refl 3347
law 3424
subst 3350 3346 3321 3423 3425
+ 3273 1
+ 487 3417
= 3427 3428
spec 2473 3261 2474
spec 3429 3270 3430
subst 3319 3347 3322 3426 3431
subst 3319 3322 1455 3345 3432
refl 3315
law 3434
subst 3318 3314 1455 3433 3435
+ 3274 1
+ 484 3427
= 3437 3438
spec 2518 3262 2519
spec 3439 3270 3440
subst 3313 3315 1456 3436 3441
refl 3309
law 3443
subst 3312 3308 1456 3442 3444
+ 3275 1
+ 483 3437
= 3446 3447
spec 2533 3263 2534
spec 3448 3270 3449
subst 3307 3309 1457 3445 3450
refl 3303
law 3452
subst 3306 3302 1457 3451 3453
+ 3276 1
+ 480 3446
= 3455 3456
spec 2548 3264 2549
spec 3457 3270 3458
subst 3301 3303 1458 3454 3459
refl 3297
law 3461
subst 3300 3296 1458 3460 3462
+ 3277 1
+ 479 3455
= 3464 3465
spec 2563 3265 2564
spec 3466 3270 3467
subst 3295 3297 1459 3463 3468
refl 3291
law 3470
subst 3294 3290 1459 3469 3471
+ 3278 1
+ 476 3464
= 3473 3474
spec 2578 3266 2579
spec 3475 3270 3476
subst 3289 3291 1460 3472 3477
refl 3285
law 3479
subst 3288 3284 1460 3478 3480
+ 3279 1
+ 474 3473
= 3482 3483
spec 2593 3267 2594
spec 3484 3270 3485
subst 3283 3285 1461 3481 3486
+ 3268 277
+ 3279 384
= 3489 3482
= 384 1
+ 0 3270
spec 3 3270 178
+ 0 276
+ 0 383
= 3495 2
= 383 1
* 3270 51
* 3281 51
= 3499 1
* 413 51
* 3269 51
+ 3501 3502
* 416 51
* 3280 51
+ 3504 3505
= 3506 1
+ 413 3502
+ 416 3505
= 3509 891
= 3505 1
* 231 51
+ 3504 3512
* 486 51
* 180 51
+ 3514 3515
= 3516 1
+ 416 3512
+ 486 3515
= 3519 912
spec 53 231 178
refl 3518
law 3522
subst 3520 3512 231 3521 3523
+ 1 3515
= 3516 3525
spec 53 416 178
refl 3513
law 3528
subst 3526 3504 416 3527 3529
subst 3517 3518 3269 3524 3530
* 3280 1
* 486 1
* 180 1
+ 3533 3534
= 3532 3535
* 2485 1
* 1874 1
+ 3538 56
= 3537 3539
all 3540
spec 77 416 178
spec 3541 231 3542
spec 3536 51 3543
subst 3511 3513 3269 3531 3544
refl 3508
law 3546
subst 3510 3502 3269 3545 3547
+ 1 3505
= 3506 3549
spec 53 413 178
refl 3503
law 3552
subst 3550 3501 413 3551 3553
subst 3507 3508 3270 3548 3554
* 3281 1
+ 2872 3532
= 3556 3557
* 2500 1
+ 3533 56
= 3559 3560
all 3561
spec 77 413 178
spec 3562 3269 3563
spec 3558 51 3564
subst 3500 3503 3270 3555 3565
= 383 52
= 350 1
+ 413 416
+ 231 3569
+ 416 486
+ 180 3571
= 3572 1
+ 231 416
+ 413 3574
+ 180 486
+ 416 3576
= 3577 891
+ 1 180
= 942 3579
spec 15 231 178
spec 3580 416 3581
refl 3575
law 3583
subst 3578 3574 3269 3582 3584
+ 180 891
+ 416 942
= 3586 3587
spec 2247 413 2248
spec 3588 416 3589
subst 3573 3575 3270 3585 3590
= 350 942
= 349 1
+ 416 413
+ 1 486
= 912 3595
spec 15 416 178
spec 3596 413 3597
+ 416 273
+ 486 272
= 3600 912
* 244 1
= 3602 2907
spec 63 242 178
spec 3603 17 3604
refl 3599
law 3606
subst 3601 273 413 3605 3607
+ 1 272
= 349 3609
* 231 1
= 3611 3135
spec 63 244 178
spec 3612 125 3613
refl 274
law 3615
subst 3610 272 416 3614 3616
subst 3593 3599 3594 3608 3617
subst 3593 3594 3569 3598 3618
refl 275
law 3620
subst 3592 274 3569 3619 3621
subst 3568 3570 3270 3591 3622
refl 276
law 3624
subst 3567 275 3270 3623 3625
subst 3497 3498 3270 3566 3626
refl 3494
law 3628
subst 3496 276 3270 3627 3629
+ 1 383
= 384 3631
= 382 1
+ 415 180
+ 414 3634
* 3635 0
mul0 3635
law 3637
* 1 0
= 382 3639
= 354 1
+ 414 415
+ 180 3642
+ 485 418
+ 189 3644
= 3645 1
+ 180 415
+ 414 3647
+ 189 418
+ 485 3649
= 3650 898
+ 1 189
= 944 3652
spec 15 180 178
spec 3653 415 3654
refl 3648
law 3656
subst 3651 3647 3634 3655 3657
spec 1014 415 1015
subst 3646 3648 3635 3658 3659
= 354 944
= 353 1
+ 415 414
+ 1 418
= 905 3664
spec 15 415 178
spec 3665 414 3666
+ 415 268
+ 418 352
= 3669 905
spec 3612 17 3613
refl 3668
law 3672
subst 3670 268 414 3671 3673
+ 1 352
= 353 3675
spec 3603 125 3604
refl 269
law 3678
subst 3676 267 415 3677 3679
subst 3662 3668 3663 3674 3680
subst 3662 3663 3642 3667 3681
refl 270
law 3683
subst 3661 269 3642 3682 3684
subst 3641 3643 3635 3660 3685
refl 271
law 3687
subst 3640 270 3635 3686 3688
subst 3633 3636 0 3638 3689
refl 277
law 3691
subst 3632 271 0 3690 3692
subst 3491 3494 3492 3630 3693
subst 3491 3492 3270 3493 3694
refl 3488
law 3696
subst 3490 277 3270 3695 3697
+ 1 384
= 385 3699
= 381 1
+ 410 411
+ 407 3702
+ 406 3703
+ 402 3704
+ 400 3705
+ 3706 3262
+ 483 484
+ 480 3708
+ 479 3709
+ 476 3710
+ 474 3711
+ 3712 3273
= 3713 1
+ 3705 3262
+ 400 3715
+ 3711 3273
+ 474 3717
= 3718 550
= 3717 1
+ 3704 3262
+ 402 3721
+ 3710 3273
+ 476 3723
= 3724 557
= 3723 1
+ 3703 3262
+ 406 3727
+ 3709 3273
+ 479 3729
= 3730 656
= 3729 1
+ 3702 3262
+ 407 3733
+ 3708 3273
+ 480 3735
= 3736 663
+ 3708 1
+ 483 686
= 3738 3739
spec 2533 411 2534
spec 3740 3262 3741
refl 3734
law 3743
subst 3737 3733 3264 3742 3744
+ 3709 1
+ 480 3738
= 3746 3747
spec 2548 3702 2549
spec 3748 3262 3749
subst 3732 3734 3265 3745 3750
refl 3728
law 3752
subst 3731 3727 3265 3751 3753
+ 3710 1
+ 479 3746
= 3755 3756
spec 2563 3703 2564
spec 3757 3262 3758
subst 3726 3728 3266 3754 3759
refl 3722
law 3761
subst 3725 3721 3266 3760 3762
+ 3711 1
+ 476 3755
= 3764 3765
spec 2578 3704 2579
spec 3766 3262 3767
subst 3720 3722 3267 3763 3768
refl 3716
law 3770
subst 3719 3715 3267 3769 3771
+ 3712 1
+ 474 3764
= 3773 3774
spec 2593 3705 2594
spec 3775 3262 3776
subst 3714 3716 3268 3772 3777
+ 3706 265
+ 3712 380
= 3780 3773
= 380 1
+ 3262 0
add0 3262
law 3784
+ 3262 264
+ 3273 379
= 3787 3427
= 379 1
+ 420 189
+ 417 3790
* 3791 0
mul0 3791
law 3793
= 379 3639
= 340 1
+ 189 1462
+ 188 1480
= 3798 1
+ 189 420
+ 417 3800
+ 188 488
+ 420 3802
= 3803 919
+ 1 188
= 948 3805
spec 15 189 178
spec 3806 420 3807
refl 3801
law 3809
subst 3804 3800 3790 3808 3810
spec 1273 420 1274
subst 3799 3801 3791 3811 3812
= 340 948
= 339 1
+ 420 261
+ 488 260
= 3817 940
spec 3603 166 3604
refl 3816
law 3820
subst 3818 261 417 3819 3821
+ 1 260
= 339 3823
spec 3612 158 3613
refl 262
law 3826
subst 3824 260 420 3825 3827
subst 3815 3816 2709 3822 3828
subst 3815 2709 1462 2717 3829
refl 263
law 3831
subst 3814 262 1462 3830 3832
subst 3796 3797 3791 3813 3833
refl 264
law 3835
subst 3795 263 3791 3834 3836
subst 3789 3792 0 3794 3837
refl 3786
law 3839
subst 3788 264 0 3838 3840
+ 1 379
= 380 3842
= 378 1
* 3262 51
* 3273 51
= 3846 1
* 418 51
* 3261 51
+ 3848 3849
* 487 51
* 3272 51
+ 3851 3852
= 3853 1
+ 418 3849
+ 487 3852
= 3856 926
= 3852 1
* 419 51
* 188 51
+ 3859 3860
* 399 51
* 179 51
+ 3862 3863
= 3864 1
+ 419 3860
+ 399 3863
= 3867 933
spec 53 188 178
refl 3866
law 3870
subst 3868 3860 188 3869 3871
+ 1 3863
= 3864 3873
spec 53 419 178
refl 3861
law 3876
subst 3874 3859 419 3875 3877
subst 3865 3866 3261 3872 3878
* 3272 1
* 399 1
+ 3881 236
= 3880 3882
* 2455 1
* 473 1
+ 3885 56
= 3884 3886
all 3887
spec 77 419 178
spec 3888 188 3889
spec 3883 51 3890
subst 3858 3861 3261 3879 3891
refl 3855
law 3893
subst 3857 3849 3261 3892 3894
+ 1 3852
= 3853 3896
spec 53 418 178
refl 3850
law 3899
subst 3897 3848 418 3898 3900
subst 3854 3855 3262 3895 3901
* 3273 1
* 487 1
+ 3904 3880
= 3903 3905
* 2470 1
* 1989 1
+ 3908 56
= 3907 3909
all 3910
spec 77 418 178
spec 3911 3261 3912
spec 3906 51 3913
subst 3847 3850 3262 3902 3914
= 378 52
= 344 1
+ 418 419
+ 188 3918
+ 487 399
+ 179 3920
= 3921 1
+ 188 419
+ 418 3923
+ 179 399
+ 487 3925
= 3926 926
spec 2362 419 2363
refl 3924
law 3929
subst 3927 3923 3261 3928 3930
+ 179 926
+ 487 1234
= 3932 3933
spec 2375 418 2376
spec 3934 419 3935
subst 3922 3924 3262 3931 3936
= 344 1234
= 343 1
+ 419 418
+ 1 399
= 933 3941
spec 15 419 178
spec 3942 418 3943
+ 419 256
+ 399 342
= 3946 933
spec 3612 166 3613
refl 3945
law 3949
subst 3947 256 418 3948 3950
+ 1 342
= 343 3952
spec 3603 158 3604
refl 257
law 3955
subst 3953 255 419 3954 3956
subst 3939 3945 3940 3951 3957
subst 3939 3940 3918 3944 3958
refl 258
law 3960
subst 3938 257 3918 3959 3961
subst 3917 3919 3262 3937 3962
refl 259
law 3964
subst 3916 258 3262 3963 3965
subst 3844 3845 3262 3915 3966
refl 265
law 3968
subst 3843 259 3262 3967 3969
subst 3782 3786 3783 3841 3970
subst 3782 3783 3262 3785 3971
refl 3779
law 3973
subst 3781 265 3262 3972 3974
+ 1 380
= 381 3976
= 377 1
+ 402 406
+ 400 3979
+ 3980 3703
+ 476 479
+ 474 3982
+ 3983 3709
= 3984 1
+ 3979 3703
+ 400 3986
+ 3982 3709
+ 474 3988
= 3989 550
+ 3982 1
+ 476 656
= 3991 3992
spec 2578 406 2579
spec 3993 3703 3994
refl 3987
law 3996
subst 3990 3986 3705 3995 3997
+ 3983 1
+ 474 3991
= 3999 4000
spec 2593 3979 2594
spec 4001 3703 4002
subst 3985 3987 3706 3998 4003
+ 3980 253
+ 3983 376
= 4006 3999
= 376 1
+ 403 179
+ 397 4009
* 4010 5
+ 477 181
+ 403 4012
* 4013 17
= 4014 1
* 397 5
* 4009 5
+ 4016 4017
* 403 17
* 4012 17
+ 4019 4020
= 4021 1
+ 407 4017
+ 480 4020
= 4024 663
= 4020 1
* 403 5
+ 4027 232
* 477 17
+ 4029 218
= 4030 1
+ 410 232
+ 483 218
= 4033 684
= 191 406
spec 63 179 178
spec 4035 5 4036
refl 4032
law 4038
subst 4034 232 411 4037 4039
+ 1 218
= 4030 4041
= 4029 1
* 5 244
* 161 4044
* 17 231
* 242 4046
= 4047 1
spec 2854 244 2861
* 167 244
* 273 231
= 4051 3135
refl 4050
law 4053
subst 4052 167 2802 3012 4054
= 1 4051
* 273 1
* 242 67
= 4057 4058
* 244 5
* 4060 1
* 244 56
= 4061 4062
all 4063
spec 83 161 178
spec 4064 5 4065
spec 4059 244 4066
subst 4056 4050 4045 4067 4054
subst 4048 4050 2815 4055 4068
subst 4048 2815 410 4049 4069
* 161 4060
* 231 17
* 242 4072
= 4073 2852
spec 3612 5 3613
refl 4071
law 4076
subst 4074 4060 4044 4075 4077
* 477 1
* 242 3611
= 4079 4080
spec 4064 244 4065
spec 4081 5 4082
subst 4043 4071 4045 4078 4083
subst 4043 4045 410 4070 4084
refl 4028
law 4086
subst 4042 4027 410 4085 4087
subst 4031 4032 3702 4040 4088
* 4012 1
+ 4079 191
= 4090 4091
+ 1640 5
* 4093 1
* 1640 1
+ 4095 56
= 4094 4096
all 4097
spec 77 403 178
spec 4098 179 4099
spec 4092 5 4100
subst 4026 4028 3702 4089 4101
refl 4023
law 4103
subst 4025 4017 3702 4102 4104
+ 1 4020
= 4021 4106
= 4019 1
* 159 3041
* 161 414
= 4110 1
* 3036 242
spec 3088 242 3089
* 160 242
* 362 244
= 4115 2907
refl 4114
law 4117
subst 4116 160 3036 3232 4118
= 1 4115
* 362 1
* 161 67
= 4121 4122
* 363 1
* 242 56
= 4124 4125
all 4126
spec 83 159 178
spec 4127 5 4128
spec 4123 242 4129
subst 4120 4114 4109 4130 4118
subst 4111 4114 4112 4119 4131
subst 4111 4112 407 4113 4132
* 159 363
* 161 268
= 4135 162
spec 3603 5 3604
refl 4134
law 4138
subst 4136 363 3041 4137 4139
* 403 1
* 161 3602
= 4141 4142
spec 4127 242 4128
spec 4143 5 4144
subst 4108 4134 4109 4140 4145
subst 4108 4109 407 4133 4146
refl 4018
law 4148
subst 4107 4016 407 4147 4149
subst 4022 4023 3703 4105 4150
* 4013 1
+ 4141 4090
= 4152 4153
+ 477 5
* 4155 1
+ 4079 56
= 4156 4157
all 4158
spec 77 397 178
spec 4159 4009 4160
spec 4154 5 4161
subst 4015 4018 3703 4151 4162
= 376 145
= 330 1
+ 397 403
+ 179 4166
+ 403 477
+ 181 4168
= 4169 1
+ 179 403
+ 397 4171
+ 181 477
+ 403 4173
+ 403 1
= 4174 4175
+ 1 181
= 2372 4177
spec 15 179 178
spec 4178 403 4179
refl 4172
law 4181
subst 4176 4171 4009 4180 4182
+ 181 4175
+ 403 2372
= 4184 4185
+ 183 8
+ 183 1
+ 5 4188
= 4187 4189
all 4190
spec 34 179 178
spec 4191 397 4192
spec 4186 403 4193
subst 4170 4172 4010 4183 4194
= 330 2372
= 329 1
+ 403 397
+ 477 1
+ 1 477
= 4199 4200
spec 15 403 178
spec 4201 397 4202
+ 403 250
+ 477 249
= 4205 4199
spec 3603 159 3604
refl 4204
law 4208
subst 4206 250 397 4207 4209
+ 1 249
= 329 4211
spec 3612 161 3613
refl 251
law 4214
subst 4212 249 403 4213 4215
subst 4197 4204 4198 4210 4216
subst 4197 4198 4166 4203 4217
refl 252
law 4219
subst 4196 251 4166 4218 4220
subst 4165 4167 4010 4195 4221
refl 253
law 4223
subst 4164 252 4010 4222 4224
subst 4008 4011 3703 4163 4225
refl 4005
law 4227
subst 4007 253 3703 4226 4228
+ 1 376
= 377 4230
= 375 1
+ 401 181
+ 399 4233
* 4234 1
+ 475 183
+ 473 4236
* 4237 5
= 4238 1
* 4233 1
+ 3881 4240
* 473 5
* 4236 5
+ 4242 4243
= 4244 1
+ 400 4240
+ 474 4243
= 4247 550
= 4243 1
* 401 1
+ 4250 191
* 475 5
+ 4252 190
= 4253 1
+ 402 191
+ 476 190
= 4256 557
* 1 183
= 184 4258
spec 63 181 178
spec 4259 1 4260
refl 4255
law 4262
subst 4257 191 406 4261 4263
+ 1 190
= 4253 4265
= 4252 1
* 161 3009
* 242 4044
= 4269 1
* 3000 242
spec 3115 242 3116
* 162 242
* 363 244
= 4274 2907
refl 4273
law 4276
subst 4275 162 3000 3226 4277
= 1 4274
spec 4064 1 4065
spec 4126 242 4280
subst 4279 4273 4268 4281 4277
subst 4270 4273 4271 4278 4282
subst 4270 4271 402 4272 4283
* 161 2852
* 242 4060
= 4286 2852
spec 3603 1 3604
refl 4285
law 4289
subst 4287 2852 3009 4288 4290
* 475 1
* 242 3602
= 4292 4293
spec 4064 242 4065
spec 4294 1 4295
subst 4267 4285 4268 4291 4296
subst 4267 4268 402 4284 4297
refl 4251
law 4299
subst 4266 4250 402 4298 4300
subst 4254 4255 3979 4264 4301
* 4236 1
+ 4292 184
= 4303 4304
+ 1515 5
* 4306 1
* 1515 1
+ 4308 56
= 4307 4309
all 4310
spec 77 401 178
spec 4311 181 4312
spec 4305 1 4313
subst 4249 4251 3979 4302 4314
refl 4246
law 4316
subst 4248 4240 3979 4315 4317
+ 1 4243
= 4244 4319
= 4242 1
* 159 2907
* 5 231
* 161 4323
= 4324 1
* 2801 244
spec 2887 244 2889
* 168 244
* 167 231
= 4329 3135
refl 4328
law 4331
subst 4330 168 2801 3003 4332
= 1 4329
* 167 1
* 161 56
= 4335 4336
spec 4127 1 4128
spec 4337 244 4338
subst 4334 4328 4322 4339 4332
subst 4325 4328 4326 4333 4340
subst 4325 4326 400 4327 4341
* 159 3602
* 231 5
* 161 4344
= 4345 162
spec 3612 1 3613
refl 4343
law 4348
subst 4346 3602 2907 4347 4349
* 161 3611
= 3885 4351
spec 4127 244 4128
spec 4352 1 4353
subst 4321 4343 4322 4350 4354
subst 4321 4322 400 4342 4355
refl 4241
law 4357
subst 4320 3881 400 4356 4358
subst 4245 4246 3980 4318 4359
* 4237 1
+ 3885 4303
= 4361 4362
+ 1494 5
* 4364 1
* 1494 1
+ 4366 56
= 4365 4367
all 4368
spec 77 399 178
spec 4369 4233 4370
spec 4363 1 4371
subst 4239 4241 3980 4360 4372
= 375 61
= 335 1
+ 399 401
+ 181 4376
+ 473 475
+ 183 4378
= 4379 1
+ 181 401
+ 399 4381
+ 183 475
+ 473 4383
= 4384 2114
+ 1 183
= 4188 4386
spec 15 181 178
spec 4387 401 4388
refl 4382
law 4390
subst 4385 4381 4233 4389 4391
+ 183 2114
+ 473 4188
= 4393 4394
+ 202 8
+ 202 1
+ 5 4397
= 4396 4398
all 4399
spec 34 181 178
spec 4400 399 4401
spec 4395 401 4402
subst 4380 4382 4234 4392 4403
= 335 4188
= 334 1
+ 401 399
+ 475 1
+ 1 475
= 4408 4409
spec 15 401 178
spec 4410 399 4411
+ 401 245
+ 475 333
= 4414 4408
spec 3612 159 3613
refl 4413
law 4417
subst 4415 245 399 4416 4418
+ 1 333
= 334 4420
spec 3603 161 3604
refl 246
law 4423
subst 4421 243 401 4422 4424
subst 4406 4413 4407 4419 4425
subst 4406 4407 4376 4412 4426
refl 247
law 4428
subst 4405 246 4376 4427 4429
subst 4375 4377 4234 4404 4430
refl 248
law 4432
subst 4374 247 4234 4431 4433
subst 4232 4235 3980 4373 4434
refl 254
law 4436
subst 4231 248 3980 4435 4437
subst 3978 4005 3981 4229 4438
subst 3978 3981 3706 4004 4439
refl 266
law 4441
subst 3977 254 3706 4440 4442
subst 3701 3779 3707 3975 4443
subst 3701 3707 3268 3778 4444
refl 278
law 4446
subst 3700 266 3268 4445 4447
subst 3260 3488 3271 3698 4448
subst 3260 3271 1461 3487 4449
subst 3259 278 1461 4450 392
subst 1451 2599 1469 3257 4451
subst 1451 1469 468 2598 4452
refl 1448
law 4454
subst 1450 282 468 4453 4455
+ 1 389
= 444 4457
= 308 1
+ 412 180
+ 405 4460
+ 189 4461
+ 470 189
+ 412 4463
+ 188 4464
= 4465 1
+ 189 4460
+ 405 4467
+ 188 4463
+ 412 4469
= 4470 561
= 4469 1
+ 189 180
+ 412 4473
+ 188 189
+ 470 4475
= 4476 565
spec 3806 180 3807
refl 4474
law 4479
subst 4477 4473 447 4478 4480
+ 188 565
+ 470 948
= 4482 4483
spec 1237 412 1238
spec 4484 180 4485
subst 4472 4474 448 4481 4486
refl 4468
law 4488
subst 4471 4467 448 4487 4489
+ 188 561
+ 412 948
= 4491 4492
spec 1237 405 1238
spec 4493 4460 4494
subst 4466 4468 449 4490 4495
= 308 948
= 307 1
+ 405 412
+ 180 4499
+ 412 470
+ 189 4501
= 4502 1
+ 180 412
+ 405 4504
+ 189 470
+ 412 4506
= 4507 561
spec 3653 412 3654
refl 4505
law 4510
subst 4508 4504 4460 4509 4511
+ 189 561
+ 412 944
= 4513 4514
spec 951 405 952
spec 4515 412 4516
subst 4503 4505 4461 4512 4517
= 307 944
= 306 1
+ 412 405
+ 1 470
= 565 4522
spec 15 412 178
spec 4523 405 4524
+ 412 236
+ 470 182
= 4527 565
spec 4035 1 4036
refl 4526
law 4530
subst 4528 236 405 4529 4531
+ 1 182
= 306 4533
spec 4259 5 4260
refl 237
law 4536
subst 4534 182 412 4535 4537
subst 4520 4526 4521 4532 4538
subst 4520 4521 4499 4525 4539
refl 238
law 4541
subst 4519 237 4499 4540 4542
subst 4498 4500 4461 4518 4543
refl 239
law 4545
subst 4497 238 4461 4544 4546
subst 4459 4462 449 4496 4547
refl 372
law 4549
subst 4458 239 449 4548 4550
subst 446 1448 469 4456 4551
subst 446 469 443 1447 4552
subst 445 372 443 4553 4550
+ 411 450
+ 406 4555
+ 420 447
+ 419 4557
+ 418 4558
+ 417 4559
+ 416 4560
+ 415 4561
+ 414 4562
+ 413 4563
+ 412 4564
+ 410 4565
+ 409 4566
+ 408 4567
+ 407 4568
+ 405 4569
+ 404 4570
+ 402 4571
+ 400 4572
+ 398 4573
+ 4556 4574
+ 484 489
+ 479 4576
+ 488 421
+ 399 4578
+ 487 4579
+ 420 4580
+ 486 4581
+ 418 4582
+ 485 4583
+ 416 4584
+ 470 4585
+ 483 4586
+ 482 4587
+ 481 4588
+ 480 4589
+ 412 4590
+ 478 4591
+ 476 4592
+ 474 4593
+ 410 4594
+ 4577 4595
= 4596 1
+ 405 437
+ 404 4598
+ 402 4599
+ 400 4600
+ 398 4601
+ 406 4602
+ 412 531
+ 478 4604
+ 476 4605
+ 474 4606
+ 410 4607
+ 479 4608
= 4609 1
+ 406 4601
+ 398 4611
+ 479 4607
+ 410 4613
= 4614 543
= 4613 1
+ 406 4600
+ 400 4617
+ 479 4606
+ 474 4619
= 4620 550
= 4619 1
+ 406 4599
+ 402 4623
+ 479 4605
+ 476 4625
= 4626 557
= 4625 1
+ 406 4598
+ 404 4629
+ 479 4604
+ 478 4631
= 4632 559
+ 479 561
+ 412 656
= 4634 4635
spec 1551 405 1552
spec 4636 437 4637
refl 4630
law 4639
subst 4633 4629 439 4638 4640
spec 1545 4598 1553
subst 4628 4630 440 4641 4642
refl 4624
law 4644
subst 4627 4623 440 4643 4645
+ 479 557
= 4647 3992
spec 1551 402 1552
spec 4648 4599 4649
subst 4622 4624 441 4646 4650
refl 4618
law 4652
subst 4621 4617 441 4651 4653
+ 479 550
+ 474 656
= 4655 4656
spec 1551 400 1552
spec 4657 4600 4658
subst 4616 4618 442 4654 4659
refl 4612
law 4661
subst 4615 4611 442 4660 4662
spec 1560 4601 1561
subst 4610 4612 443 4663 4664
+ 4555 4574
+ 406 4666
+ 4576 4595
+ 479 4668
= 4669 656
= 4668 1
+ 410 432
+ 409 4672
+ 408 4673
+ 407 4674
+ 405 4675
+ 404 4676
+ 402 4677
+ 400 4678
+ 398 4679
+ 411 4680
+ 483 526
+ 482 4682
+ 481 4683
+ 480 4684
+ 412 4685
+ 478 4686
+ 476 4687
+ 474 4688
+ 410 4689
+ 484 4690
= 4691 1
+ 411 4679
+ 398 4693
+ 484 4689
+ 410 4695
= 4696 543
= 4695 1
+ 411 4678
+ 400 4699
+ 484 4688
+ 474 4701
= 4702 550
= 4701 1
+ 411 4677
+ 402 4705
+ 484 4687
+ 476 4707
= 4708 557
= 4707 1
+ 411 4676
+ 404 4711
+ 484 4686
+ 478 4713
= 4714 559
= 4713 1
+ 411 4675
+ 405 4717
+ 484 4685
+ 412 4719
= 4720 561
= 4719 1
+ 411 4674
+ 407 4723
+ 484 4684
+ 480 4725
= 4726 663
= 4725 1
+ 411 4673
+ 408 4729
+ 484 4683
+ 481 4731
= 4732 670
= 4731 1
+ 411 4672
+ 409 4735
+ 484 4682
+ 482 4737
= 4738 677
+ 484 684
= 4740 3739
spec 1719 410 1720
spec 4741 432 4742
refl 4736
law 4744
subst 4739 4735 434 4743 4745
spec 1713 4672 1721
subst 4734 4736 435 4746 4747
refl 4730
law 4749
subst 4733 4729 435 4748 4750
spec 1728 4673 1729
subst 4728 4730 436 4751 4752
refl 4724
law 4754
subst 4727 4723 436 4753 4755
+ 484 663
+ 480 686
= 4757 4758
spec 1719 407 1720
spec 4759 4674 4760
subst 4722 4724 437 4756 4761
refl 4718
law 4763
subst 4721 4717 437 4762 4764
+ 484 561
+ 412 686
= 4766 4767
spec 1719 405 1720
spec 4768 4675 4769
subst 4716 4718 4598 4765 4770
refl 4712
law 4772
subst 4715 4711 4598 4771 4773
spec 1737 4676 1738
subst 4710 4712 4599 4774 4775
refl 4706
law 4777
subst 4709 4705 4599 4776 4778
+ 484 557
+ 476 686
= 4780 4781
spec 1719 402 1720
spec 4782 4677 4783
subst 4704 4706 4600 4779 4784
refl 4700
law 4786
subst 4703 4699 4600 4785 4787
+ 484 550
+ 474 686
= 4789 4790
spec 1719 400 1720
spec 4791 4678 4792
subst 4698 4700 4601 4788 4793
refl 4694
law 4795
subst 4697 4693 4601 4794 4796
spec 1746 4679 1747
subst 4692 4694 4602 4797 4798
+ 450 4574
+ 411 4800
+ 489 4595
+ 484 4802
= 4803 686
= 4802 1
+ 420 422
+ 419 4806
+ 418 4807
+ 417 4808
+ 416 4809
+ 415 4810
+ 414 4811
+ 413 4812
+ 412 4813
+ 410 4814
+ 409 4815
+ 408 4816
+ 407 4817
+ 405 4818
+ 404 4819
+ 402 4820
+ 400 4821
+ 398 4822
+ 231 4823
+ 488 516
+ 399 4825
+ 487 4826
+ 420 4827
+ 486 4828
+ 418 4829
+ 485 4830
+ 416 4831
+ 470 4832
+ 483 4833
+ 482 4834
+ 481 4835
+ 480 4836
+ 412 4837
+ 478 4838
+ 476 4839
+ 474 4840
+ 410 4841
+ 180 4842
= 4843 1
+ 231 4822
+ 398 4845
+ 180 4841
+ 410 4847
= 4848 543
= 4847 1
+ 231 4821
+ 400 4851
+ 180 4840
+ 474 4853
= 4854 550
= 4853 1
+ 231 4820
+ 402 4857
+ 180 4839
+ 476 4859
= 4860 557
= 4859 1
+ 231 4819
+ 404 4863
+ 180 4838
+ 478 4865
= 4866 559
= 4865 1
+ 231 4818
+ 405 4869
+ 180 4837
+ 412 4871
= 4872 561
= 4871 1
+ 231 4817
+ 407 4875
+ 180 4836
+ 480 4877
= 4878 663
= 4877 1
+ 231 4816
+ 408 4881
+ 180 4835
+ 481 4883
= 4884 670
= 4883 1
+ 231 4815
+ 409 4887
+ 180 4834
+ 482 4889
= 4890 677
= 4889 1
+ 231 4814
+ 410 4893
+ 180 4833
+ 483 4895
= 4896 684
= 4895 1
+ 231 4813
+ 412 4899
+ 180 4832
+ 470 4901
= 4902 565
= 4901 1
+ 231 4812
+ 413 4905
+ 180 4831
+ 416 4907
= 4908 891
= 4907 1
+ 231 4811
+ 414 4911
+ 180 4830
+ 485 4913
= 4914 898
= 4913 1
+ 231 4810
+ 415 4917
+ 180 4829
+ 418 4919
= 4920 905
= 4919 1
+ 231 4809
+ 416 4923
+ 180 4828
+ 486 4925
= 4926 912
= 4925 1
+ 231 4808
+ 417 4929
+ 180 4827
+ 420 4931
= 4932 919
= 4931 1
+ 231 4807
+ 418 4935
+ 180 4826
+ 487 4937
= 4938 926
= 4937 1
+ 231 4806
+ 419 4941
+ 180 4825
+ 399 4943
= 4944 933
spec 2243 422 2249
refl 4942
law 4947
subst 4945 4941 424 4946 4948
+ 180 933
+ 399 942
= 4950 4951
spec 2247 419 2248
spec 4952 4806 4953
subst 4940 4942 425 4949 4954
refl 4936
law 4956
subst 4939 4935 425 4955 4957
+ 180 926
+ 487 942
= 4959 4960
spec 2247 418 2248
spec 4961 4807 4962
subst 4934 4936 426 4958 4963
refl 4930
law 4965
subst 4933 4929 426 4964 4966
spec 2256 4808 2257
subst 4928 4930 427 4967 4968
refl 4924
law 4970
subst 4927 4923 427 4969 4971
+ 180 912
+ 486 942
= 4973 4974
spec 2247 416 2248
spec 4975 4809 4976
subst 4922 4924 428 4972 4977
refl 4918
law 4979
subst 4921 4917 428 4978 4980
spec 2265 4810 2266
subst 4916 4918 429 4981 4982
refl 4912
law 4984
subst 4915 4911 429 4983 4985
spec 2274 4811 2275
subst 4910 4912 430 4986 4987
refl 4906
law 4989
subst 4909 4905 430 4988 4990
spec 3588 4812 3589
subst 4904 4906 431 4991 4992
refl 4900
law 4994
subst 4903 4899 431 4993 4995
+ 180 565
+ 470 942
= 4997 4998
spec 2247 412 2248
spec 4999 4813 5000
subst 4898 4900 432 4996 5001
refl 4894
law 5003
subst 4897 4893 432 5002 5004
+ 180 684
+ 483 942
= 5006 5007
spec 2247 410 2248
spec 5008 4814 5009
subst 4892 4894 4672 5005 5010
refl 4888
law 5012
subst 4891 4887 4672 5011 5013
spec 2283 4815 2284
subst 4886 4888 4673 5014 5015
refl 4882
law 5017
subst 4885 4881 4673 5016 5018
spec 2292 4816 2293
subst 4880 4882 4674 5019 5020
refl 4876
law 5022
subst 4879 4875 4674 5021 5023
+ 180 663
+ 480 942
= 5025 5026
spec 2247 407 2248
spec 5027 4817 5028
subst 4874 4876 4675 5024 5029
refl 4870
law 5031
subst 4873 4869 4675 5030 5032
+ 180 561
+ 412 942
= 5034 5035
spec 2247 405 2248
spec 5036 4818 5037
subst 4868 4870 4676 5033 5038
refl 4864
law 5040
subst 4867 4863 4676 5039 5041
spec 2301 4819 2302
subst 4862 4864 4677 5042 5043
refl 4858
law 5045
subst 4861 4857 4677 5044 5046
+ 180 557
+ 476 942
= 5048 5049
spec 2247 402 2248
spec 5050 4820 5051
subst 4856 4858 4678 5047 5052
refl 4852
law 5054
subst 4855 4851 4678 5053 5055
+ 180 550
+ 474 942
= 5057 5058
spec 2247 400 2248
spec 5059 4821 5060
subst 4850 4852 4679 5056 5061
refl 4846
law 5063
subst 4849 4845 4679 5062 5064
spec 2310 4822 2311
subst 4844 4846 4680 5065 5066
+ 188 4574
+ 231 5068
+ 179 4595
+ 180 5070
= 5071 942
= 5070 1
+ 188 4573
+ 398 5074
+ 179 4594
+ 410 5076
= 5077 543
= 5076 1
+ 188 4572
+ 400 5080
+ 179 4593
+ 474 5082
= 5083 550
= 5082 1
+ 188 4571
+ 402 5086
+ 179 4592
+ 476 5088
= 5089 557
= 5088 1
+ 188 4570
+ 404 5092
+ 179 4591
+ 478 5094
= 5095 559
= 5094 1
+ 188 4569
+ 405 5098
+ 179 4590
+ 412 5100
= 5101 561
= 5100 1
+ 188 4568
+ 407 5104
+ 179 4589
+ 480 5106
= 5107 663
= 5106 1
+ 188 4567
+ 408 5110
+ 179 4588
+ 481 5112
= 5113 670
= 5112 1
+ 188 4566
+ 409 5116
+ 179 4587
+ 482 5118
= 5119 677
= 5118 1
+ 188 4565
+ 410 5122
+ 179 4586
+ 483 5124
= 5125 684
= 5124 1
+ 188 4564
+ 412 5128
+ 179 4585
+ 470 5130
= 5131 565
= 5130 1
+ 188 4563
+ 413 5134
+ 179 4584
+ 416 5136
= 5137 891
= 5136 1
+ 188 4562
+ 414 5140
+ 179 4583
+ 485 5142
= 5143 898
= 5142 1
+ 188 4561
+ 415 5146
+ 179 4582
+ 418 5148
= 5149 905
= 5148 1
+ 188 4560
+ 416 5152
+ 179 4581
+ 486 5154
= 5155 912
= 5154 1
+ 188 4559
+ 417 5158
+ 179 4580
+ 420 5160
= 5161 919
= 5160 1
+ 188 4558
+ 418 5164
+ 179 4579
+ 487 5166
= 5167 926
= 5166 1
+ 188 4557
+ 419 5170
+ 179 4578
+ 399 5172
= 5173 933
= 5172 1
+ 188 447
+ 420 5176
+ 179 421
+ 488 5178
= 5179 940
= 5178 1
+ 180 4475
+ 179 188
+ 189 5183
= 5184 944
spec 2362 189 2363
refl 5182
law 5187
subst 5185 4475 421 5186 5188
+ 179 944
+ 189 1234
= 5190 5191
spec 2375 180 2376
spec 5192 189 5193
subst 5181 5182 422 5189 5194
refl 5177
law 5196
subst 5180 5176 422 5195 5197
+ 179 940
+ 488 1234
= 5199 5200
spec 2375 420 2376
spec 5201 447 5202
subst 5175 5177 4806 5198 5203
refl 5171
law 5205
subst 5174 5170 4806 5204 5206
+ 179 933
= 5208 3418
spec 2375 419 2376
spec 5209 4557 5210
subst 5169 5171 4807 5207 5211
refl 5165
law 5213
subst 5168 5164 4807 5212 5214
spec 3934 4558 3935
subst 5163 5165 4808 5215 5216
refl 5159
law 5218
subst 5162 5158 4808 5217 5219
spec 2370 4559 2377
subst 5157 5159 4809 5220 5221
refl 5153
law 5223
subst 5156 5152 4809 5222 5224
spec 3401 4560 3402
subst 5151 5153 4810 5225 5226
refl 5147
law 5228
subst 5150 5146 4810 5227 5229
spec 2385 4561 2386
subst 5145 5147 4811 5230 5231
refl 5141
law 5233
subst 5144 5140 4811 5232 5234
spec 2394 4562 2395
subst 5139 5141 4812 5235 5236
refl 5135
law 5238
subst 5138 5134 4812 5237 5239
spec 3410 4563 3411
subst 5133 5135 4813 5240 5241
refl 5129
law 5243
subst 5132 5128 4813 5242 5244
+ 179 565
+ 470 1234
= 5246 5247
spec 2375 412 2376
spec 5248 4564 5249
subst 5127 5129 4814 5245 5250
refl 5123
law 5252
subst 5126 5122 4814 5251 5253
+ 179 684
+ 483 1234
= 5255 5256
spec 2375 410 2376
spec 5257 4565 5258
subst 5121 5123 4815 5254 5259
refl 5117
law 5261
subst 5120 5116 4815 5260 5262
spec 2403 4566 2404
subst 5115 5117 4816 5263 5264
refl 5111
law 5266
subst 5114 5110 4816 5265 5267
spec 2412 4567 2413
subst 5109 5111 4817 5268 5269
refl 5105
law 5271
subst 5108 5104 4817 5270 5272
+ 179 663
+ 480 1234
= 5274 5275
spec 2375 407 2376
spec 5276 4568 5277
subst 5103 5105 4818 5273 5278
refl 5099
law 5280
subst 5102 5098 4818 5279 5281
+ 179 561
+ 412 1234
= 5283 5284
spec 2375 405 2376
spec 5285 4569 5286
subst 5097 5099 4819 5282 5287
refl 5093
law 5289
subst 5096 5092 4819 5288 5290
spec 2421 4570 2422
subst 5091 5093 4820 5291 5292
refl 5087
law 5294
subst 5090 5086 4820 5293 5295
+ 179 557
+ 476 1234
= 5297 5298
spec 2375 402 2376
spec 5299 4571 5300
subst 5085 5087 4821 5296 5301
refl 5081
law 5303
subst 5084 5080 4821 5302 5304
+ 179 550
+ 474 1234
= 5306 5307
spec 2375 400 2376
spec 5308 4572 5309
subst 5079 5081 4822 5305 5310
refl 5075
law 5312
subst 5078 5074 4822 5311 5313
spec 2430 4573 2431
subst 5073 5075 4823 5314 5315
refl 5069
law 5317
subst 5072 5068 4823 5316 5318
spec 2439 4574 2445
subst 4805 5069 4824 5319 5320
subst 4805 4824 4680 5067 5321
refl 4801
law 5323
subst 4804 4800 4680 5322 5324
+ 4576 1
+ 484 2437
= 5326 5327
spec 2518 450 2519
spec 5328 4574 5329
subst 4671 4801 4681 5325 5330
subst 4671 4681 4602 4799 5331
refl 4667
law 5333
subst 4670 4666 4602 5332 5334
+ 4577 1
+ 479 5326
= 5336 5337
spec 2563 4555 2564
spec 5338 4574 5339
subst 4597 4667 4603 5335 5340
subst 4597 4603 443 4665 5341
+ 4556 297
+ 4577 369
= 5344 5336
= 369 1
+ 417 4557
+ 415 5347
+ 414 5348
+ 412 5349
+ 409 5350
+ 408 5351
+ 405 5352
+ 404 5353
+ 398 5354
+ 416 3918
+ 413 5356
+ 410 5357
+ 407 5358
+ 402 5359
+ 400 5360
+ 5355 5361
+ 420 4578
+ 418 5363
+ 485 5364
+ 470 5365
+ 482 5366
+ 481 5367
+ 412 5368
+ 478 5369
+ 410 5370
+ 486 3920
+ 416 5372
+ 483 5373
+ 480 5374
+ 476 5375
+ 474 5376
+ 5371 5377
= 5378 1
+ 5354 5361
+ 398 5380
+ 5370 5377
+ 410 5382
= 5383 543
= 5382 1
+ 402 4570
+ 400 5386
+ 404 5387
+ 476 4591
+ 474 5389
+ 478 5390
= 5391 1
+ 404 5386
+ 400 5393
+ 478 5389
+ 474 5395
= 5396 550
+ 478 557
+ 476 559
= 5398 5399
spec 2628 402 2629
spec 5400 4570 5401
refl 5394
law 5403
subst 5397 5393 4572 5402 5404
+ 478 550
+ 474 559
= 5406 5407
spec 2628 400 2629
spec 5408 5386 5409
subst 5392 5394 4573 5405 5410
+ 5353 5361
+ 404 5412
+ 5369 5377
+ 478 5414
= 5415 559
= 5414 1
+ 402 4569
+ 400 5418
+ 405 5419
+ 476 4590
+ 474 5421
+ 412 5422
= 5423 1
+ 405 5418
+ 400 5425
+ 412 5421
+ 474 5427
= 5428 550
spec 577 4569 578
refl 5426
law 5431
subst 5429 5425 5386 5430 5432
spec 586 5418 587
subst 5424 5426 5387 5433 5434
+ 5352 5361
+ 405 5436
+ 5368 5377
+ 412 5438
= 5439 561
= 5438 1
+ 407 4567
+ 402 5442
+ 400 5443
+ 408 5444
+ 480 4588
+ 476 5446
+ 474 5447
+ 481 5448
= 5449 1
+ 408 5443
+ 400 5451
+ 481 5447
+ 474 5453
= 5454 550
= 5453 1
+ 408 5442
+ 402 5457
+ 481 5446
+ 476 5459
= 5460 557
+ 481 663
+ 480 670
= 5462 5463
spec 2648 407 2649
spec 5464 4567 5465
refl 5458
law 5467
subst 5461 5457 4569 5466 5468
+ 481 557
+ 476 670
= 5470 5471
spec 2648 402 2649
spec 5472 5442 5473
subst 5456 5458 5418 5469 5474
refl 5452
law 5476
subst 5455 5451 5418 5475 5477
+ 481 550
+ 474 670
= 5479 5480
spec 2648 400 2649
spec 5481 5443 5482
subst 5450 5452 5419 5478 5483
+ 5351 5361
+ 408 5485
+ 5367 5377
+ 481 5487
= 5488 670
= 5487 1
+ 407 4566
+ 402 5491
+ 400 5492
+ 409 5493
+ 480 4587
+ 476 5495
+ 474 5496
+ 482 5497
= 5498 1
+ 409 5492
+ 400 5500
+ 482 5496
+ 474 5502
= 5503 550
= 5502 1
+ 409 5491
+ 402 5506
+ 482 5495
+ 476 5508
= 5509 557
+ 482 663
+ 480 677
= 5511 5512
* 125 1515
+ 5514 8
+ 5514 1
+ 5 5516
= 5515 5517
all 5518
spec 34 409 178
spec 5519 407 5520
spec 5513 4566 5521
refl 5507
law 5523
subst 5510 5506 5442 5522 5524
+ 482 557
+ 476 677
= 5526 5527
spec 5519 402 5520
spec 5528 5491 5529
subst 5505 5507 5443 5525 5530
refl 5501
law 5532
subst 5504 5500 5443 5531 5533
+ 482 550
+ 474 677
= 5535 5536
spec 5519 400 5520
spec 5537 5492 5538
subst 5499 5501 5444 5534 5539
+ 5350 5361
+ 409 5541
+ 5366 5377
+ 482 5543
= 5544 677
= 5543 1
+ 410 4564
+ 407 5547
+ 402 5548
+ 400 5549
+ 412 5550
+ 483 4585
+ 480 5552
+ 476 5553
+ 474 5554
+ 470 5555
= 5556 1
+ 412 5549
+ 400 5558
+ 470 5554
+ 474 5560
= 5561 550
= 5560 1
+ 412 5548
+ 402 5564
+ 470 5553
+ 476 5566
= 5567 557
= 5566 1
+ 412 5547
+ 407 5570
+ 470 5552
+ 480 5572
= 5573 663
spec 704 4564 705
refl 5571
law 5576
subst 5574 5570 4566 5575 5577
spec 731 5547 732
subst 5569 5571 5491 5578 5579
refl 5565
law 5581
subst 5568 5564 5491 5580 5582
spec 758 5548 759
subst 5563 5565 5492 5583 5584
refl 5559
law 5586
subst 5562 5558 5492 5585 5587
spec 767 5549 768
subst 5557 5559 5493 5588 5589
+ 5349 5361
+ 412 5591
+ 5365 5377
+ 470 5593
= 5594 565
= 5593 1
+ 413 4562
+ 410 5597
+ 407 5598
+ 402 5599
+ 400 5600
+ 414 5601
+ 416 4583
+ 483 5603
+ 480 5604
+ 476 5605
+ 474 5606
+ 485 5607
= 5608 1
+ 414 5600
+ 400 5610
+ 485 5606
+ 474 5612
= 5613 550
= 5612 1
+ 414 5599
+ 402 5616
+ 485 5605
+ 476 5618
= 5619 557
= 5618 1
+ 414 5598
+ 407 5622
+ 485 5604
+ 480 5624
= 5625 663
= 5624 1
+ 414 5597
+ 410 5628
+ 485 5603
+ 483 5630
= 5631 684
+ 485 891
+ 416 898
= 5633 5634
spec 2678 413 2679
spec 5635 4562 5636
refl 5629
law 5638
subst 5632 5628 4564 5637 5639
+ 485 684
+ 483 898
= 5641 5642
spec 2678 410 2679
spec 5643 5597 5644
subst 5627 5629 5547 5640 5645
refl 5623
law 5647
subst 5626 5622 5547 5646 5648
+ 485 663
+ 480 898
= 5650 5651
spec 2678 407 2679
spec 5652 5598 5653
subst 5621 5623 5548 5649 5654
refl 5617
law 5656
subst 5620 5616 5548 5655 5657
+ 485 557
+ 476 898
= 5659 5660
spec 2678 402 2679
spec 5661 5599 5662
subst 5615 5617 5549 5658 5663
refl 5611
law 5665
subst 5614 5610 5549 5664 5666
+ 485 550
+ 474 898
= 5668 5669
spec 2678 400 2679
spec 5670 5600 5671
subst 5609 5611 5550 5667 5672
+ 5348 5361
+ 414 5674
+ 5364 5377
+ 485 5676
= 5677 898
= 5676 1
+ 413 4561
+ 410 5680
+ 407 5681
+ 402 5682
+ 400 5683
+ 415 5684
+ 416 4582
+ 483 5686
+ 480 5687
+ 476 5688
+ 474 5689
+ 418 5690
= 5691 1
+ 415 5683
+ 400 5693
+ 418 5689
+ 474 5695
= 5696 550
= 5695 1
+ 415 5682
+ 402 5699
+ 418 5688
+ 476 5701
= 5702 557
= 5701 1
+ 415 5681
+ 407 5705
+ 418 5687
+ 480 5707
= 5708 663
= 5707 1
+ 415 5680
+ 410 5711
+ 418 5686
+ 483 5713
= 5714 684
+ 418 891
+ 416 905
= 5716 5717
+ 487 8
+ 5 926
= 5719 5720
all 5721
spec 34 415 178
spec 5722 413 5723
spec 5718 4561 5724
refl 5712
law 5726
subst 5715 5711 5597 5725 5727
+ 418 684
+ 483 905
= 5729 5730
spec 5722 410 5723
spec 5731 5680 5732
subst 5710 5712 5598 5728 5733
refl 5706
law 5735
subst 5709 5705 5598 5734 5736
+ 418 663
+ 480 905
= 5738 5739
spec 5722 407 5723
spec 5740 5681 5741
subst 5704 5706 5599 5737 5742
refl 5700
law 5744
subst 5703 5699 5599 5743 5745
+ 418 557
+ 476 905
= 5747 5748
spec 5722 402 5723
spec 5749 5682 5750
subst 5698 5700 5600 5746 5751
refl 5694
law 5753
subst 5697 5693 5600 5752 5754
+ 418 550
+ 474 905
= 5756 5757
spec 5722 400 5723
spec 5758 5683 5759
subst 5692 5694 5601 5755 5760
+ 5347 5361
+ 415 5762
+ 5363 5377
+ 418 5764
= 5765 905
= 5764 1
+ 416 4559
+ 413 5768
+ 410 5769
+ 407 5770
+ 402 5771
+ 400 5772
+ 417 5773
+ 486 4580
+ 416 5775
+ 483 5776
+ 480 5777
+ 476 5778
+ 474 5779
+ 420 5780
= 5781 1
+ 417 5772
+ 400 5783
+ 420 5779
+ 474 5785
= 5786 550
= 5785 1
+ 417 5771
+ 402 5789
+ 420 5778
+ 476 5791
= 5792 557
= 5791 1
+ 417 5770
+ 407 5795
+ 420 5777
+ 480 5797
= 5798 663
= 5797 1
+ 417 5769
+ 410 5801
+ 420 5776
+ 483 5803
= 5804 684
= 5803 1
+ 417 5768
+ 413 5807
+ 420 5775
+ 416 5809
= 5810 891
+ 420 912
+ 486 919
= 5812 5813
+ 488 8
+ 5 940
= 5815 5816
all 5817
spec 34 417 178
spec 5818 416 5819
spec 5814 4559 5820
refl 5808
law 5822
subst 5811 5807 4561 5821 5823
+ 420 891
+ 416 919
= 5825 5826
spec 5818 413 5819
spec 5827 5768 5828
subst 5806 5808 5680 5824 5829
refl 5802
law 5831
subst 5805 5801 5680 5830 5832
+ 420 684
+ 483 919
= 5834 5835
spec 5818 410 5819
spec 5836 5769 5837
subst 5800 5802 5681 5833 5838
refl 5796
law 5840
subst 5799 5795 5681 5839 5841
+ 420 663
+ 480 919
= 5843 5844
spec 5818 407 5819
spec 5845 5770 5846
subst 5794 5796 5682 5842 5847
refl 5790
law 5849
subst 5793 5789 5682 5848 5850
+ 420 557
+ 476 919
= 5852 5853
spec 5818 402 5819
spec 5854 5771 5855
subst 5788 5790 5683 5851 5856
refl 5784
law 5858
subst 5787 5783 5683 5857 5859
+ 420 550
+ 474 919
= 5861 5862
spec 5818 400 5819
spec 5863 5772 5864
subst 5782 5784 5684 5860 5865
+ 4557 5361
+ 417 5867
+ 4578 5377
+ 420 5869
= 5870 919
= 5869 1
+ 419 447
+ 418 5873
+ 416 5874
+ 413 5875
+ 410 5876
+ 407 5877
+ 402 5878
+ 400 5879
+ 420 5880
+ 399 421
+ 487 5882
+ 486 5883
+ 416 5884
+ 483 5885
+ 480 5886
+ 476 5887
+ 474 5888
+ 488 5889
= 5890 1
+ 420 5879
+ 400 5892
+ 488 5888
+ 474 5894
= 5895 550
= 5894 1
+ 420 5878
+ 402 5898
+ 488 5887
+ 476 5900
= 5901 557
= 5900 1
+ 420 5877
+ 407 5904
+ 488 5886
+ 480 5906
= 5907 663
= 5906 1
+ 420 5876
+ 410 5910
+ 488 5885
+ 483 5912
= 5913 684
= 5912 1
+ 420 5875
+ 413 5916
+ 488 5884
+ 416 5918
= 5919 891
= 5918 1
+ 420 5874
+ 416 5922
+ 488 5883
+ 486 5924
= 5925 912
= 5924 1
+ 420 5873
+ 418 5928
+ 488 5882
+ 487 5930
= 5931 926
+ 488 933
+ 399 940
= 5933 5934
spec 2729 419 2730
spec 5935 447 5936
refl 5929
law 5938
subst 5932 5928 4558 5937 5939
+ 488 926
+ 487 940
= 5941 5942
spec 2729 418 2730
spec 5943 5873 5944
subst 5927 5929 4559 5940 5945
refl 5923
law 5947
subst 5926 5922 4559 5946 5948
+ 488 912
+ 486 940
= 5950 5951
spec 2729 416 2730
spec 5952 5874 5953
subst 5921 5923 5768 5949 5954
refl 5917
law 5956
subst 5920 5916 5768 5955 5957
+ 488 891
+ 416 940
= 5959 5960
spec 2729 413 2730
spec 5961 5875 5962
subst 5915 5917 5769 5958 5963
refl 5911
law 5965
subst 5914 5910 5769 5964 5966
+ 488 684
+ 483 940
= 5968 5969
spec 2729 410 2730
spec 5970 5876 5971
subst 5909 5911 5770 5967 5972
refl 5905
law 5974
subst 5908 5904 5770 5973 5975
+ 488 663
+ 480 940
= 5977 5978
spec 2729 407 2730
spec 5979 5877 5980
subst 5903 5905 5771 5976 5981
refl 5899
law 5983
subst 5902 5898 5771 5982 5984
+ 488 557
+ 476 940
= 5986 5987
spec 2729 402 2730
spec 5988 5878 5989
subst 5897 5899 5772 5985 5990
refl 5893
law 5992
subst 5896 5892 5772 5991 5993
+ 488 550
+ 474 940
= 5995 5996
spec 2729 400 2730
spec 5997 5879 5998
subst 5891 5893 5773 5994 5999
+ 447 5361
+ 420 6001
+ 421 5377
+ 488 6003
= 6004 940
= 6003 1
+ 419 189
+ 418 6007
+ 416 6008
+ 413 6009
+ 410 6010
+ 407 6011
+ 402 6012
+ 400 6013
+ 180 6014
+ 399 188
+ 487 6016
+ 486 6017
+ 416 6018
+ 483 6019
+ 480 6020
+ 476 6021
+ 474 6022
+ 189 6023
= 6024 1
+ 180 6013
+ 400 6026
+ 189 6022
+ 474 6028
= 6029 550
= 6028 1
+ 180 6012
+ 402 6032
+ 189 6021
+ 476 6034
= 6035 557
= 6034 1
+ 180 6011
+ 407 6038
+ 189 6020
+ 480 6040
= 6041 663
= 6040 1
+ 180 6010
+ 410 6044
+ 189 6019
+ 483 6046
= 6047 684
= 6046 1
+ 180 6009
+ 413 6050
+ 189 6018
+ 416 6052
= 6053 891
= 6052 1
+ 180 6008
+ 416 6056
+ 189 6017
+ 486 6058
= 6059 912
= 6058 1
+ 180 6007
+ 418 6062
+ 189 6016
+ 487 6064
= 6065 926
spec 969 189 970
refl 6063
law 6068
subst 6066 6062 5873 6067 6069
spec 978 6007 979
subst 6061 6063 5874 6070 6071
refl 6057
law 6073
subst 6060 6056 5874 6072 6074
spec 996 6008 997
subst 6055 6057 5875 6075 6076
refl 6051
law 6078
subst 6054 6050 5875 6077 6079
spec 1023 6009 1024
subst 6049 6051 5876 6080 6081
refl 6045
law 6083
subst 6048 6044 5876 6082 6084
spec 1041 6010 1042
subst 6043 6045 5877 6085 6086
refl 6039
law 6088
subst 6042 6038 5877 6087 6089
spec 1068 6011 1069
subst 6037 6039 5878 6090 6091
refl 6033
law 6093
subst 6036 6032 5878 6092 6094
spec 1095 6012 1096
subst 6031 6033 5879 6095 6096
refl 6027
law 6098
subst 6030 6026 5879 6097 6099
spec 1104 6013 1105
subst 6025 6027 5880 6100 6101
+ 189 5361
+ 180 6103
+ 188 5377
+ 189 6105
= 6106 944
= 6105 1
+ 189 5360
+ 400 6109
+ 188 5376
+ 474 6111
= 6112 550
= 6111 1
+ 189 5359
+ 402 6115
+ 188 5375
+ 476 6117
= 6118 557
= 6117 1
+ 189 5358
+ 407 6121
+ 188 5374
+ 480 6123
= 6124 663
= 6123 1
+ 189 5357
+ 410 6127
+ 188 5373
+ 483 6129
= 6130 684
= 6129 1
+ 189 5356
+ 413 6133
+ 188 5372
+ 416 6135
= 6136 891
= 6135 1
+ 189 3918
+ 416 6139
+ 188 3920
+ 486 6141
= 6142 912
= 6141 1
+ 189 419
+ 418 6145
+ 188 399
+ 487 6147
= 6148 926
spec 3806 419 3807
refl 6146
law 6151
subst 6149 6145 6007 6150 6152
spec 1264 419 1265
subst 6144 6146 6008 6153 6154
refl 6140
law 6156
subst 6143 6139 6008 6155 6157
spec 1282 3918 1283
subst 6138 6140 6009 6158 6159
refl 6134
law 6161
subst 6137 6133 6009 6160 6162
spec 1309 5356 1310
subst 6132 6134 6010 6163 6164
refl 6128
law 6166
subst 6131 6127 6010 6165 6167
spec 1327 5357 1328
subst 6126 6128 6011 6168 6169
refl 6122
law 6171
subst 6125 6121 6011 6170 6172
spec 1354 5358 1355
subst 6120 6122 6012 6173 6174
refl 6116
law 6176
subst 6119 6115 6012 6175 6177
spec 1381 5359 1382
subst 6114 6116 6013 6178 6179
refl 6110
law 6181
subst 6113 6109 6013 6180 6182
spec 1390 5360 1391
subst 6108 6110 6014 6183 6184
refl 6104
law 6186
subst 6107 6103 6014 6185 6187
spec 1408 5361 1414
subst 6006 6104 6015 6188 6189
subst 6006 6015 5880 6102 6190
refl 6002
law 6192
subst 6005 6001 5880 6191 6193
+ 4578 1
+ 488 1406
= 6195 6196
+ 2724 5
+ 6198 1
= 6199 2725
all 6200
spec 23 420 178
spec 6201 447 6202
spec 6197 5361 6203
subst 5872 6002 5881 6194 6204
subst 5872 5881 5773 6000 6205
refl 5868
law 6207
subst 5871 5867 5773 6206 6208
+ 5363 1
+ 420 6195
= 6210 6211
+ 488 5
+ 6213 1
= 6214 5815
all 6215
spec 23 417 178
spec 6216 4557 6217
spec 6212 5361 6218
subst 5767 5868 5774 6209 6219
subst 5767 5774 5684 5866 6220
refl 5763
law 6222
subst 5766 5762 5684 6221 6223
+ 5364 1
+ 418 6210
= 6225 6226
+ 487 5
+ 6228 1
= 6229 5719
all 6230
spec 23 415 178
spec 6231 5347 6232
spec 6227 5361 6233
subst 5679 5763 5685 6224 6234
subst 5679 5685 5601 5761 6235
refl 5675
law 6237
subst 5678 5674 5601 6236 6238
+ 5365 1
+ 485 6225
= 6240 6241
spec 2761 5348 2762
spec 6242 5361 6243
subst 5596 5675 5602 6239 6244
subst 5596 5602 5550 5673 6245
refl 5592
law 6247
subst 5595 5591 5550 6246 6248
+ 5366 1
+ 470 6240
= 6250 6251
spec 1427 5349 1428
spec 6252 5361 6253
subst 5546 5592 5551 6249 6254
subst 5546 5551 5493 5590 6255
refl 5542
law 6257
subst 5545 5541 5493 6256 6258
+ 5367 1
+ 482 6250
= 6260 6261
+ 5514 5
+ 6263 1
= 6264 5515
all 6265
spec 23 409 178
spec 6266 5350 6267
spec 6262 5361 6268
subst 5490 5542 5494 6259 6269
subst 5490 5494 5444 5540 6270
refl 5486
law 6272
subst 5489 5485 5444 6271 6273
+ 5368 1
+ 481 6260
= 6275 6276
spec 2776 5351 2777
spec 6277 5361 6278
subst 5441 5486 5445 6274 6279
subst 5441 5445 5419 5484 6280
refl 5437
law 6282
subst 5440 5436 5419 6281 6283
+ 5369 1
+ 412 6275
= 6285 6286
spec 1442 5352 1443
spec 6287 5361 6288
subst 5417 5437 5420 6284 6289
subst 5417 5420 5387 5435 6290
refl 5413
law 6292
subst 5416 5412 5387 6291 6293
+ 5370 1
+ 478 6285
= 6295 6296
spec 2791 5353 2792
spec 6297 5361 6298
subst 5385 5413 5388 6294 6299
subst 5385 5388 4573 5411 6300
refl 5381
law 6302
subst 5384 5380 4573 6301 6303
+ 5371 1
+ 410 6295
= 6305 6306
+ 483 5
+ 6308 1
+ 483 8
= 6309 6310
all 6311
spec 23 398 178
spec 6312 5354 6313
spec 6307 5361 6314
subst 5379 5381 4574 6304 6315
+ 5355 296
+ 5371 368
= 6318 6305
= 368 1
+ 416 418
+ 410 6321
+ 400 6322
+ 413 419
+ 407 6324
+ 402 6325
+ 6323 6326
+ 486 487
+ 483 6328
+ 474 6329
+ 416 399
+ 480 6331
+ 476 6332
+ 6330 6333
= 6334 1
+ 6322 6326
+ 400 6336
+ 6329 6333
+ 474 6338
= 6339 550
= 6338 1
+ 407 5357
+ 402 6342
+ 410 6343
+ 480 5373
+ 476 6345
+ 483 6346
= 6347 1
+ 410 6342
+ 402 6349
+ 483 6345
+ 476 6351
= 6352 557
+ 483 663
+ 480 684
= 6354 6355
spec 1646 407 1647
spec 6356 5357 6357
refl 6350
law 6359
subst 6353 6349 5359 6358 6360
+ 483 557
+ 476 684
= 6362 6363
spec 1646 402 1647
spec 6364 6342 6365
subst 6348 6350 5360 6361 6366
+ 6321 6326
+ 410 6368
+ 6328 6333
+ 483 6370
= 6371 684
= 6370 1
+ 413 3918
+ 407 6374
+ 402 6375
+ 416 6376
+ 416 3920
+ 480 6378
+ 476 6379
+ 486 6380
= 6381 1
+ 416 6375
+ 402 6383
+ 486 6379
+ 476 6385
= 6386 557
= 6385 1
+ 416 6374
+ 407 6389
+ 486 6378
+ 480 6391
= 6392 663
+ 486 891
+ 416 912
= 6394 6395
spec 1879 413 1880
spec 6396 3918 6397
refl 6390
law 6399
subst 6393 6389 5357 6398 6400
+ 486 663
+ 480 912
= 6402 6403
spec 1879 407 1880
spec 6404 6374 6405
subst 6388 6390 6342 6401 6406
refl 6384
law 6408
subst 6387 6383 6342 6407 6409
+ 486 557
+ 476 912
= 6411 6412
spec 1879 402 1880
spec 6413 6375 6414
subst 6382 6384 6343 6410 6415
+ 418 6326
+ 416 6417
+ 487 6333
+ 486 6419
= 6420 912
= 6419 1
+ 418 6325
+ 402 6423
+ 487 6332
+ 476 6425
= 6426 557
= 6425 1
+ 418 6324
+ 407 6429
+ 487 6331
+ 480 6431
= 6432 663
spec 3342 419 3343
refl 6430
law 6435
subst 6433 6429 6374 6434 6436
+ 487 663
+ 480 926
= 6438 6439
spec 1994 407 1995
spec 6440 6324 6441
subst 6428 6430 6375 6437 6442
refl 6424
law 6444
subst 6427 6423 6375 6443 6445
+ 487 557
+ 476 926
= 6447 6448
spec 1994 402 1995
spec 6449 6325 6450
subst 6422 6424 6376 6446 6451
refl 6418
law 6453
subst 6421 6417 6376 6452 6454
+ 6328 1
= 6456 3333
spec 2488 418 2489
spec 6457 6326 6458
subst 6373 6418 6377 6455 6459
subst 6373 6377 6343 6416 6460
refl 6369
law 6462
subst 6372 6368 6343 6461 6463
+ 6329 1
+ 483 6456
= 6465 6466
spec 2533 6321 2534
spec 6467 6326 6468
subst 6341 6369 6344 6464 6469
subst 6341 6344 5360 6367 6470
refl 6337
law 6472
subst 6340 6336 5360 6471 6473
+ 6330 1
+ 474 6465
= 6475 6476
spec 2593 6322 2594
spec 6477 6326 6478
subst 6335 6337 5361 6474 6479
+ 6323 295
+ 6330 367
= 6482 6475
= 367 1
* 3039 242
* 3045 244
= 6486 1
* 3038 242
+ 4271 6488
* 3041 244
* 3044 244
+ 6490 6491
= 6492 1
+ 402 6488
+ 476 6491
= 6495 557
= 6491 1
* 3037 242
+ 4112 6498
* 3042 244
* 3043 244
+ 6500 6501
= 6502 1
+ 407 6498
+ 480 6501
= 6505 663
spec 3072 242 3079
refl 6504
law 6508
subst 6506 6498 6324 6507 6509
+ 1 6501
= 6502 6511
refl 6499
law 6513
subst 6512 4112 407 4113 6514
subst 6503 6504 6325 6510 6515
spec 3097 242 3105
subst 6497 6499 6325 6516 6517
refl 6494
law 6519
subst 6496 6488 6325 6518 6520
+ 1 6491
= 6492 6522
refl 6489
law 6524
subst 6523 4271 402 4272 6525
subst 6493 6494 6326 6521 6526
spec 3124 242 3132
subst 6487 6489 6326 6527 6528
= 367 2907
refl 295
law 6531
subst 6530 165 3039 3245 6532
subst 6484 6485 6326 6529 6533
refl 6481
law 6535
subst 6483 295 6326 6534 6536
+ 1 367
= 368 6538
= 361 1
* 2805 244
* 2809 231
= 6542 1
* 2804 244
+ 4326 6544
* 2802 231
* 2808 231
+ 6546 6547
= 6548 1
+ 400 6544
+ 474 6547
= 6551 550
= 6547 1
* 2803 244
+ 2815 6554
* 413 231
* 2807 231
+ 6556 6557
= 6558 1
+ 410 6554
+ 483 6557
= 6561 684
spec 2837 244 2844
refl 6560
law 6564
subst 6562 6554 6321 6563 6565
+ 1 6557
= 6558 6567
refl 6555
law 6569
subst 6568 2815 410 4049 6570
subst 6559 6560 6322 6566 6571
spec 2869 244 2877
subst 6553 6555 6322 6572 6573
refl 6550
law 6575
subst 6552 6544 6322 6574 6576
+ 1 6547
= 6548 6578
refl 6545
law 6580
subst 6579 4326 400 4327 6581
subst 6549 6550 6323 6577 6582
spec 2897 244 2904
subst 6543 6545 6323 6583 6584
= 361 3135
refl 294
law 6587
subst 6586 171 2805 3025 6588
subst 6540 6541 6323 6585 6589
refl 296
law 6591
subst 6539 294 6323 6590 6592
subst 6320 6481 6327 6537 6593
subst 6320 6327 5361 6480 6594
refl 6317
law 6596
subst 6319 296 5361 6595 6597
+ 1 368
= 369 6599
= 357 1
+ 412 3791
+ 409 6602
+ 408 6603
+ 405 6604
+ 404 6605
+ 398 6606
+ 6607 3635
+ 488 188
+ 420 6609
+ 470 6610
+ 482 6611
+ 481 6612
+ 412 6613
+ 478 6614
+ 410 6615
+ 418 189
+ 485 6617
+ 6616 6618
= 6619 1
+ 6606 3635
+ 398 6621
+ 6615 6618
+ 410 6623
= 6624 543
= 6623 1
+ 6605 3635
+ 404 6627
+ 6614 6618
+ 478 6629
= 6630 559
= 6629 1
+ 6604 3635
+ 405 6633
+ 6613 6618
+ 412 6635
= 6636 561
= 6635 1
+ 6603 3635
+ 408 6639
+ 6612 6618
+ 481 6641
= 6642 670
= 6641 1
+ 6602 3635
+ 409 6645
+ 6611 6618
+ 482 6647
= 6648 677
= 6647 1
+ 3791 3635
+ 412 6651
+ 6610 6618
+ 470 6653
= 6654 565
= 6653 1
+ 415 4557
+ 414 6657
+ 417 6658
+ 418 4578
+ 485 6660
+ 420 6661
= 6662 1
+ 417 6657
+ 414 6664
+ 420 6660
+ 485 6666
= 6667 898
+ 420 905
+ 418 919
= 6669 6670
spec 5818 415 5819
spec 6671 4557 6672
refl 6665
law 6674
subst 6668 6664 5348 6673 6675
+ 420 898
+ 485 919
= 6677 6678
spec 5818 414 5819
spec 6679 6657 6680
subst 6663 6665 5349 6676 6681
+ 3790 3635
+ 417 6683
+ 6609 6618
+ 420 6685
= 6686 919
= 6685 1
+ 415 447
+ 414 6689
+ 420 6690
+ 418 421
+ 485 6692
+ 488 6693
= 6694 1
+ 420 6689
+ 414 6696
+ 488 6692
+ 485 6698
= 6699 898
spec 2723 447 2731
refl 6697
law 6702
subst 6700 6696 6657 6701 6703
+ 488 898
= 6705 2756
spec 2729 414 2730
spec 6706 6689 6707
subst 6695 6697 6658 6704 6708
+ 189 3635
+ 420 6710
+ 188 6618
+ 488 6712
= 6713 940
= 6712 1
+ 189 3634
+ 414 6716
+ 188 6617
+ 485 6718
= 6719 898
= 6718 1
+ 415 4473
+ 418 4475
= 6723 905
refl 6722
law 6725
subst 6724 4473 447 4478 6726
spec 1291 180 1292
subst 6721 6722 6689 6727 6728
refl 6717
law 6730
subst 6720 6716 6689 6729 6731
spec 1300 3634 1301
subst 6715 6717 6690 6732 6733
refl 6711
law 6735
subst 6714 6710 6690 6734 6736
+ 6609 1
= 6738 1245
spec 6201 189 6202
spec 6739 3635 6740
subst 6688 6711 6691 6737 6741
subst 6688 6691 6658 6709 6742
refl 6684
law 6744
subst 6687 6683 6658 6743 6745
+ 6610 1
+ 420 6738
= 6747 6748
spec 6216 3790 6217
spec 6749 3635 6750
subst 6656 6684 6659 6746 6751
subst 6656 6659 5349 6682 6752
refl 6652
law 6754
subst 6655 6651 5349 6753 6755
+ 6611 1
+ 470 6747
= 6757 6758
spec 1427 3791 1428
spec 6759 3635 6760
subst 6650 6652 5350 6756 6761
refl 6646
law 6763
subst 6649 6645 5350 6762 6764
+ 6612 1
+ 482 6757
= 6766 6767
spec 6266 6602 6267
spec 6768 3635 6769
subst 6644 6646 5351 6765 6770
refl 6640
law 6772
subst 6643 6639 5351 6771 6773
+ 6613 1
+ 481 6766
= 6775 6776
spec 2776 6603 2777
spec 6777 3635 6778
subst 6638 6640 5352 6774 6779
refl 6634
law 6781
subst 6637 6633 5352 6780 6782
+ 6614 1
+ 412 6775
= 6784 6785
spec 1442 6604 1443
spec 6786 3635 6787
subst 6632 6634 5353 6783 6788
refl 6628
law 6790
subst 6631 6627 5353 6789 6791
+ 6615 1
+ 478 6784
= 6793 6794
spec 2791 6605 2792
spec 6795 3635 6796
subst 6626 6628 5354 6792 6797
refl 6622
law 6799
subst 6625 6621 5354 6798 6800
+ 6616 1
+ 410 6793
= 6802 6803
spec 6312 6606 6313
spec 6804 3635 6805
subst 6620 6622 5355 6801 6806
+ 6607 292
+ 6616 356
= 6809 6802
= 356 1
+ 0 3635
spec 3 3635 178
+ 0 291
+ 0 355
= 6815 2
= 355 1
* 3635 51
* 6618 51
= 6819 1
* 414 51
* 3634 51
+ 6821 6822
* 485 51
* 6617 51
+ 6824 6825
= 6826 1
+ 414 6822
+ 485 6825
= 6829 898
= 6825 1
* 415 51
+ 6832 3515
* 189 51
+ 3848 6834
= 6835 1
+ 415 3515
+ 418 6834
= 6838 905
spec 53 180 178
refl 6837
law 6841
subst 6839 3515 180 6840 6842
+ 1 6834
= 6835 6844
spec 53 415 178
refl 6833
law 6847
subst 6845 6832 415 6846 6848
subst 6836 6837 3634 6843 6849
* 6617 1
* 418 1
* 189 1
+ 6852 6853
= 6851 6854
* 6228 1
+ 3904 56
= 6856 6857
all 6858
spec 77 415 178
spec 6859 180 6860
spec 6855 51 6861
subst 6831 6833 3634 6850 6862
refl 6828
law 6864
subst 6830 6822 3634 6863 6865
+ 1 6825
= 6826 6867
spec 53 414 178
refl 6823
law 6870
subst 6868 6821 414 6869 6871
subst 6827 6828 3635 6866 6872
* 6618 1
* 485 1
+ 6875 6851
= 6874 6876
* 2758 1
* 2673 1
+ 6879 56
= 6878 6880
all 6881
spec 77 414 178
spec 6882 3634 6883
spec 6877 51 6884
subst 6820 6823 3635 6873 6885
= 355 52
refl 291
law 6888
subst 6887 270 3635 3686 6889
subst 6817 6818 3635 6886 6890
refl 6814
law 6892
subst 6816 291 3635 6891 6893
+ 1 355
= 356 6895
= 351 1
* 3270 0
mul0 3270
law 6899
= 351 3639
refl 290
law 6902
subst 6901 275 3270 3623 6903
subst 6897 6898 0 6900 6904
refl 292
law 6906
subst 6896 290 0 6905 6907
subst 6811 6814 6812 6894 6908
subst 6811 6812 3635 6813 6909
refl 6808
law 6911
subst 6810 292 3635 6910 6912
+ 1 356
= 357 6914
= 347 1
+ 409 412
+ 408 6917
+ 405 6918
+ 404 6919
+ 398 6920
+ 6921 3791
+ 482 470
+ 481 6923
+ 412 6924
+ 478 6925
+ 410 6926
+ 6927 6610
= 6928 1
+ 6920 3791
+ 398 6930
+ 6926 6610
+ 410 6932
= 6933 543
= 6932 1
+ 6919 3791
+ 404 6936
+ 6925 6610
+ 478 6938
= 6939 559
= 6938 1
+ 6918 3791
+ 405 6942
+ 6924 6610
+ 412 6944
= 6945 561
= 6944 1
+ 6917 3791
+ 408 6948
+ 6923 6610
+ 481 6950
= 6951 670
+ 6923 1
= 6953 712
spec 6266 412 6267
spec 6954 3791 6955
refl 6949
law 6957
subst 6952 6948 6603 6956 6958
+ 6924 1
+ 481 6953
= 6960 6961
spec 2776 6917 2777
spec 6962 3791 6963
subst 6947 6949 6604 6959 6964
refl 6943
law 6966
subst 6946 6942 6604 6965 6967
+ 6925 1
+ 412 6960
= 6969 6970
spec 1442 6918 1443
spec 6971 3791 6972
subst 6941 6943 6605 6968 6973
refl 6937
law 6975
subst 6940 6936 6605 6974 6976
+ 6926 1
+ 478 6969
= 6978 6979
spec 2791 6919 2792
spec 6980 3791 6981
subst 6935 6937 6606 6977 6982
refl 6931
law 6984
subst 6934 6930 6606 6983 6985
+ 6927 1
+ 410 6978
= 6987 6988
spec 6312 6920 6313
spec 6989 3791 6990
subst 6929 6931 6607 6986 6991
+ 6921 288
+ 6927 346
= 6994 6987
= 346 1
+ 3791 0
add0 3791
law 6998
+ 3791 287
+ 6610 345
= 7001 6747
= 345 1
* 3262 0
mul0 3262
law 7005
= 345 3639
refl 287
law 7008
subst 7007 258 3262 3963 7009
subst 7003 7004 0 7006 7010
refl 7000
law 7012
subst 7002 287 0 7011 7013
+ 1 345
= 346 7015
= 341 1
* 3791 51
* 6610 51
= 7019 1
* 417 51
* 3790 51
+ 7021 7022
* 420 51
* 6609 51
+ 7024 7025
= 7026 1
+ 417 7022
+ 420 7025
= 7029 919
= 7025 1
+ 7024 6834
* 488 51
+ 7033 3860
= 7034 1
+ 420 6834
+ 488 3860
= 7037 940
spec 53 189 178
refl 7036
law 7040
subst 7038 6834 189 7039 7041
+ 1 3860
= 7034 7043
spec 53 420 178
refl 7032
law 7046
subst 7044 7024 420 7045 7047
subst 7035 7036 3790 7042 7048
* 6609 1
* 488 1
* 188 1
+ 7051 7052
= 7050 7053
* 6198 1
* 2724 1
+ 7056 56
= 7055 7057
all 7058
spec 77 420 178
spec 7059 189 7060
spec 7054 51 7061
subst 7031 7032 3790 7049 7062
refl 7028
law 7064
subst 7030 7022 3790 7063 7065
+ 1 7025
= 7026 7067
spec 53 417 178
refl 7023
law 7070
subst 7068 7021 417 7069 7071
subst 7027 7028 3791 7066 7072
* 6610 1
* 420 1
+ 7075 7050
= 7074 7076
* 6213 1
+ 7051 56
= 7078 7079
all 7080
spec 77 417 178
spec 7081 3790 7082
spec 7077 51 7083
subst 7020 7023 3791 7073 7084
= 341 52
refl 286
law 7087
subst 7086 263 3791 3834 7088
subst 7017 7018 3791 7085 7089
refl 288
law 7091
subst 7016 286 3791 7090 7092
subst 6996 7000 6997 7014 7093
subst 6996 6997 3791 6999 7094
refl 6993
law 7096
subst 6995 288 3791 7095 7097
+ 1 346
= 347 7099
= 337 1
+ 404 405
+ 398 7102
+ 7103 6918
+ 478 412
+ 410 7105
+ 7106 6924
= 7107 1
+ 7102 6918
+ 398 7109
+ 7105 6924
+ 410 7111
= 7112 543
+ 7105 1
= 7114 562
spec 2791 405 2792
spec 7115 6918 7116
refl 7110
law 7118
subst 7113 7109 6920 7117 7119
+ 7106 1
+ 410 7114
= 7121 7122
spec 6312 7102 6313
spec 7123 6918 7124
subst 7108 7110 6921 7120 7125
+ 7103 284
+ 7106 336
= 7128 7121
= 336 1
* 4234 5
* 4237 17
= 7132 1
* 399 5
* 4233 5
+ 7134 7135
* 473 17
* 4236 17
+ 7137 7138
= 7139 1
+ 408 7135
+ 481 7138
= 7142 670
= 7138 1
* 401 5
+ 7145 182
* 475 17
+ 7147 222
= 7148 1
+ 409 182
+ 482 222
= 7151 677
refl 7150
law 7153
subst 7152 182 412 4535 7154
+ 1 222
= 7148 7156
= 7147 1
* 161 3041
* 242 414
= 7160 1
* 167 242
* 273 244
= 7163 2907
refl 7162
law 7165
subst 7164 167 2802 3012 7166
= 1 7163
spec 4059 242 4066
subst 7168 7162 7159 7169 7166
subst 7161 7162 2823 7167 7170
subst 7161 2823 409 2862 7171
* 161 363
* 242 268
= 7174 2852
refl 7173
law 7176
subst 7175 363 3041 4137 7177
spec 4294 5 4295
subst 7158 7173 7159 7178 7179
subst 7158 7159 409 7172 7180
refl 7146
law 7182
subst 7157 7145 409 7181 7183
subst 7149 7150 6917 7155 7184
spec 4305 5 4313
subst 7144 7146 6917 7185 7186
refl 7141
law 7188
subst 7143 7135 6917 7187 7189
+ 1 7138
= 7139 7191
= 7137 1
* 159 4044
* 161 4046
= 7195 1
* 160 244
* 362 231
= 7198 3135
refl 7197
law 7200
subst 7199 160 3036 3232 7201
= 1 7198
spec 4123 244 4129
subst 7203 7197 7194 7204 7201
subst 7196 7197 3059 7202 7205
subst 7196 3059 408 3090 7206
* 159 4060
* 161 4072
= 7209 162
refl 7208
law 7211
subst 7210 4060 4044 4075 7212
spec 4352 5 4353
subst 7193 7208 7194 7213 7214
subst 7193 7194 408 7207 7215
refl 7136
law 7217
subst 7192 7134 408 7216 7218
subst 7140 7141 6918 7190 7219
spec 4363 5 4371
subst 7133 7136 6918 7220 7221
= 336 145
refl 284
law 7224
subst 7223 247 4234 4431 7225
subst 7130 7131 6918 7222 7226
refl 7127
law 7228
subst 7129 284 6918 7227 7229
+ 1 336
= 337 7231
= 331 1
* 4010 1
* 4013 5
= 7235 1
* 397 1
* 4009 1
+ 7237 7238
* 4012 5
+ 4027 7240
= 7241 1
+ 398 7238
+ 410 7240
= 7244 543
= 7240 1
+ 4141 236
* 477 5
+ 7248 182
= 7249 1
+ 404 236
+ 478 182
= 7252 559
refl 7251
law 7254
subst 7253 236 405 4529 7255
= 7249 4533
= 7248 1
* 161 2907
* 242 4323
= 7260 1
* 162 244
* 363 231
= 7263 3135
refl 7262
law 7265
subst 7264 162 3000 3226 7266
= 1 7263
spec 4126 244 4280
subst 7268 7262 7259 7269 7266
subst 7261 7262 3048 7267 7270
subst 7261 3048 404 3117 7271
* 242 4344
= 7273 2852
refl 4142
law 7275
subst 7274 3602 2907 4347 7276
spec 4081 1 4082
subst 7258 4142 7259 7277 7278
subst 7258 7259 404 7272 7279
refl 7247
law 7281
subst 7257 4141 404 7280 7282
subst 7250 7251 7102 7256 7283
spec 4092 1 4100
subst 7246 7247 7102 7284 7285
refl 7243
law 7287
subst 7245 7238 7102 7286 7288
+ 1 7240
= 7241 7290
= 4027 1
* 159 3009
= 4045 1
* 168 242
= 4050 2907
refl 7295
law 7297
subst 7296 168 2801 3003 7298
= 1 4050
spec 4337 242 4338
subst 7300 7295 7293 7301 7298
subst 7294 7295 2812 7299 7302
subst 7294 2812 398 2890 7303
* 159 2852
= 4071 162
refl 7305
law 7307
subst 7306 2852 3009 4288 7308
spec 4143 1 4144
subst 7292 7305 7293 7309 7310
subst 7292 7293 398 7304 7311
refl 7239
law 7313
subst 7291 7237 398 7312 7314
subst 7242 7243 7103 7289 7315
spec 4154 1 4161
subst 7236 7239 7103 7316 7317
= 331 61
refl 283
law 7320
subst 7319 252 4010 4222 7321
subst 7233 7234 7103 7318 7322
refl 285
law 7324
subst 7232 283 7103 7323 7325
subst 7101 7127 7104 7230 7326
subst 7101 7104 6921 7126 7327
refl 289
law 7329
subst 7100 285 6921 7328 7330
subst 6916 6993 6922 7098 7331
subst 6916 6922 6607 6992 7332
refl 293
law 7334
subst 6915 289 6607 7333 7335
subst 6601 6808 6608 6913 7336
subst 6601 6608 5355 6807 7337
refl 297
law 7339
subst 6600 293 5355 7338 7340
subst 5346 6317 5362 6598 7341
subst 5346 5362 4574 6316 7342
refl 5343
law 7344
subst 5345 297 4574 7343 7345
+ 1 369
= 370 7347
= 304 1
+ 411 231
+ 406 7350
+ 188 7351
+ 484 180
+ 479 7353
+ 179 7354
= 7355 1
+ 188 7350
+ 406 7357
+ 179 7353
+ 479 7359
= 7360 656
= 7359 1
+ 411 3390
+ 484 3392
= 7364 686
refl 7363
law 7366
subst 7365 3390 450 3395 7367
+ 179 686
+ 484 1234
= 7369 7370
spec 2375 411 2376
spec 7371 231 7372
subst 7362 7363 4555 7368 7373
refl 7358
law 7375
subst 7361 7357 4555 7374 7376
+ 179 656
+ 479 1234
= 7378 7379
spec 2375 406 2376
spec 7380 7350 7381
subst 7356 7358 4556 7377 7382
= 304 1234
= 303 1
+ 406 411
+ 231 7386
+ 479 484
+ 180 7388
= 7389 1
+ 231 411
+ 406 7391
+ 180 484
+ 479 7393
= 7394 656
spec 3580 411 3581
refl 7392
law 7397
subst 7395 7391 7350 7396 7398
+ 180 656
+ 479 942
= 7400 7401
spec 2247 406 2248
spec 7402 411 7403
subst 7390 7392 7351 7399 7404
= 303 942
= 302 1
+ 411 406
+ 1 484
= 686 7409
spec 15 411 178
spec 7410 406 7411
+ 411 191
+ 484 190
= 7414 686
refl 7413
law 7416
subst 7415 191 406 4261 7417
= 302 4265
refl 233
law 7420
subst 7419 232 411 4037 7421
subst 7407 7413 7408 7418 7422
subst 7407 7408 7386 7412 7423
refl 234
law 7425
subst 7406 233 7386 7424 7426
subst 7385 7387 7351 7405 7427
refl 235
law 7429
subst 7384 234 7351 7428 7430
subst 7349 7352 4556 7383 7431
refl 299
law 7433
subst 7348 235 4556 7432 7434
subst 371 5343 4575 7346 7435
subst 371 4575 443 5342 7436
subst 371 443 372 4554 7437
subst 371 372 300 396 7438
mp 301 327 7439
intro 7440
+ 3135 387
+ 385 7442
+ 361 2907
+ 357 7444
= 7443 7445
= 1 366
subst 7447 165 171 178 3243
+ 3639 383
+ 381 7449
+ 361 387
+ 7450 7451
+ 351 52
+ 347 7453
+ 7454 7451
= 7452 7455
= 1 354
subst 7457 270 275 178 3684
+ 52 379
+ 377 7459
+ 351 383
+ 7460 7461
+ 7462 7451
+ 341 3639
+ 337 7464
+ 7465 7461
+ 7466 7451
= 7463 7467
= 1 344
subst 7469 258 263 178 3961
+ 61 376
+ 341 379
+ 7471 7472
+ 7473 7461
+ 7474 7451
+ 331 145
+ 7476 7472
+ 7477 7461
+ 7478 7451
= 7475 7479
= 1 335
subst 7481 247 252 178 4429
+ 283 253
+ 286 264
+ 7483 7484
+ 290 276
+ 7485 7486
+ 294 280
+ 7487 7488
refl 7489
law 7490
subst 7480 252 247 7482 7491
subst 7468 263 258 7470 7492
subst 7456 275 270 7458 7493
subst 7446 171 165 7448 7494
mp 298 7441 7495
mp 240 241 7496
intro 7497
mp 229 230 7498
intro 7499
mp 217 178 7500
intro 7501
gen 7502
mp 174 178 7503
intro 7504
dne 7505
mp 201 178 7506
intro 7507
gen 7508
mp 177 178 7509
intro 7510
dne 7511
intro 7512
intro 7513
intro 7514
intro 7515
gen 7516
gen 7517
gen 7518
gen 7519
gen 7520
gen 7521
gen 7522
gen 7523
gen 7524
gen 7525
gen 7526
gen 7527
gen 7528
gen 7529
intro 7530
= 2971 125
imp 7532 86
all 7533
imp 7534 86
imp 7535 86
= 126 166
imp 7537 86
all 7538
imp 7539 86
= 17 125
imp 7541 86
+ 145 144
+ 148 147
= 7543 7544
spec 111 1 178
mp 105 7546 178
+ 166 106
= 7548 158
* 125 106
* 17 166
* 125 166
+ 7551 7552
+ 7550 7553
+ 131 7553
= 7554 7555
= 7550 131
* 166 106
= 7558 7550
= 166 125
imp 7559 7560
* 158 106
= 7562 132
= 158 5
imp 7563 7564
all 7565
spec 140 125 178
spec 7566 17 7567
spec 7561 1 7568
* 166 6
+ 7570 1
* 125 6
+ 7572 1
= 7571 7573
= 7570 7572
imp 7574 7575
* 158 95
+ 7577 1
= 7578 8
= 7577 5
imp 7579 7580
all 7581
spec 40 7550 178
spec 7582 131 7583
spec 7576 7553 7584
mp 7556 7585 178
mp 7557 7569 7586
intro 7587
* 125 158
* 166 158
+ 7589 7590
+ 7570 7591
= 7592 1
* 125 7548
+ 7551 7594
+ 158 6
* 166 7596
+ 7589 7597
= 7598 1
* 17 7548
+ 7552 7600
* 125 7596
+ 7590 7602
= 7603 1
+ 17 7553
+ 145 7605
+ 7572 7591
= 1 7607
= 7607 1
+ 145 17
+ 7610 7553
+ 144 125
+ 7612 1
+ 144 126
= 7613 7614
+ 7551 5
+ 7616 1
+ 7551 8
= 7617 7618
all 7619
spec 23 145 178
spec 7620 17 7621
spec 7615 7553 7622
+ 1 7591
= 7607 7624
= 7572 1
+ 51 1
* 17 7627
+ 51 5
* 125 7629
= 7630 1
+ 17 145
spec 3199 145 3200
* 17 51
+ 7634 67
* 125 51
+ 7636 2855
= 7637 1
+ 17 67
+ 125 2855
= 7640 126
= 3070 147
spec 63 17 178
spec 7642 1 7643
refl 7639
law 7645
subst 7641 67 145 7644 7646
+ 1 2855
= 7637 7648
spec 53 17 178
refl 7635
law 7651
subst 7649 7634 17 7650 7652
subst 7638 7639 7632 7647 7653
* 125 7627
+ 7636 3070
= 7655 7656
* 166 8
* 166 5
+ 7659 2834
= 7658 7660
all 7661
spec 71 17 178
spec 7662 51 7663
spec 7657 1 7664
subst 7631 7635 7632 7654 7665
subst 7631 7632 7610 7633 7666
= 7572 3070
= 6 1
+ 1 51
spec 15 1 178
spec 14 51 7671
+ 5 51
= 1 7673
= 7673 1
+ 1 0
s 7676
+ 5 0
s 7678
= 7679 106
add0 1
law 7681
refl 7677
law 7683
subst 7680 7676 1 7682 7684
addS 1 0
law 7686
subst 7675 7677 106 7685 7687
refl 7670
law 7689
subst 7674 7670 106 7688 7690
subst 7669 7670 7627 7672 7691
refl 131
law 7693
subst 7668 106 7627 7692 7694
subst 7626 7628 7610 7667 7695
refl 7555
law 7697
subst 7625 131 7610 7696 7698
subst 7609 7611 7606 7623 7699
subst 7608 7555 7606 7700 7698
+ 17 7551
+ 145 7702
+ 7552 7703
+ 125 7589
+ 144 7705
+ 7590 7706
= 7707 1
+ 7552 7702
+ 145 7709
+ 7590 7705
+ 144 7711
+ 144 1
= 7712 7713
= 7711 1
+ 7552 7551
+ 17 7716
+ 7590 7589
+ 125 7718
= 7719 126
+ 7590 1
+ 1 7590
= 7721 7722
spec 15 7552 178
spec 7723 7551 7724
refl 7717
law 7726
subst 7720 7716 7553 7725 7727
+ 7590 126
+ 125 7721
= 7729 7730
* 158 159
+ 7732 8
+ 7732 1
+ 5 7734
= 7733 7735
all 7736
spec 34 7552 178
spec 7737 17 7738
spec 7731 7551 7739
subst 7715 7717 7605 7728 7740
refl 7710
law 7742
subst 7714 7709 7605 7741 7743
+ 7590 7713
+ 144 7721
= 7745 7746
spec 7737 145 7738
spec 7747 7702 7748
subst 7708 7710 7606 7744 7749
= 7603 7721
= 7602 1
+ 51 2972
* 17 7753
+ 5 158
+ 51 7755
* 125 7756
= 7757 1
+ 145 7551
+ 17 7759
+ 125 7713
= 7761 7614
spec 3211 145 3212
spec 7762 7551 7763
* 17 2972
+ 7634 7765
* 125 7755
+ 7636 7767
= 7768 1
+ 17 7765
+ 125 7767
= 7771 126
= 7767 1
+ 67 7551
+ 2855 7589
+ 1 7589
= 7775 7776
refl 7774
law 7778
subst 7777 67 145 7644 7779
* 125 8
+ 2855 3070
= 7781 7782
spec 7662 1 7663
spec 7783 166 7784
subst 7773 7774 7759 7780 7785
refl 7770
law 7787
subst 7772 7765 7759 7786 7788
+ 1 7767
= 7768 7790
refl 7766
law 7792
subst 7791 7634 17 7650 7793
subst 7769 7770 7760 7789 7794
spec 7657 2972 7664
subst 7758 7766 7760 7795 7796
subst 7758 7760 7703 7764 7797
= 7602 3070
= 7596 1
+ 166 7627
+ 158 7629
= 7802 1
+ 51 2971
+ 51 2838
= 7805 7627
spec 2932 1 2933
refl 7804
law 7808
subst 7806 2971 2972 7807 7809
+ 158 7627
+ 51 2930
= 7811 7812
spec 2945 51 2946
spec 7813 1 7814
subst 7803 7804 7753 7810 7815
= 7596 2930
refl 7548
law 7818
subst 7817 106 7627 7692 7819
subst 7800 7801 7753 7816 7820
refl 7600
law 7822
subst 7799 7548 7753 7821 7823
subst 7752 7754 7703 7798 7824
refl 7601
law 7826
subst 7751 7600 7703 7825 7827
subst 7604 7704 7606 7750 7828
subst 7604 7606 7555 7701 7829
+ 7589 2834
+ 7590 3070
= 7831 7832
= 1 7596
subst 7834 7548 158 178 7819
subst 7833 158 7548 7835 178
subst 7599 7601 7555 7830 7836
+ 125 7552
+ 7551 7838
+ 147 7839
= 1 7598
+ 147 7838
+ 7551 7842
* 5 166
+ 7844 1
+ 7589 7845
+ 7589 1
+ 7844 7847
= 7846 7848
* 166 159
+ 7850 8
+ 7850 1
+ 5 7852
= 7851 7853
all 7854
spec 34 7551 178
spec 7855 147 7856
spec 7849 7838 7857
= 7598 7847
= 7597 1
* 125 7753
* 166 7756
= 7862 1
+ 147 7552
+ 125 7864
+ 166 7845
+ 7844 2971
= 7866 7867
spec 2985 147 2986
spec 7868 7552 7869
* 125 2972
+ 7636 7871
* 166 51
* 166 7755
+ 7873 7874
= 7875 1
+ 125 7871
+ 166 7874
= 7878 2971
= 7874 1
+ 3070 7552
+ 7659 7590
= 7882 7722
* 1 166
= 2834 7884
spec 63 125 178
spec 7885 1 7886
refl 7881
law 7888
subst 7883 3070 147 7887 7889
* 158 8
* 158 5
+ 7892 2835
= 7891 7893
all 7894
spec 71 125 178
spec 7895 1 7896
spec 7661 166 7897
subst 7880 7881 7864 7890 7898
refl 7877
law 7900
subst 7879 7871 7864 7899 7901
+ 1 7874
= 7875 7903
spec 53 125 178
refl 7872
law 7906
subst 7904 7636 125 7905 7907
subst 7876 7877 7865 7902 7908
* 166 7627
+ 7873 2834
= 7910 7911
spec 7895 51 7896
spec 7912 2972 7913
subst 7863 7872 7865 7909 7914
subst 7863 7865 7842 7870 7915
= 7597 2834
refl 7594
law 7918
subst 7917 7548 7753 7821 7919
subst 7860 7861 7842 7916 7920
refl 7595
law 7922
subst 7859 7594 7842 7921 7923
subst 7599 7843 7840 7858 7924
subst 7841 7595 7840 7925 7923
+ 147 125
+ 7927 7553
+ 7844 166
+ 7929 7591
= 7930 1
+ 125 7553
+ 147 7932
+ 166 7591
+ 7844 7934
= 7935 7845
+ 166 7847
+ 7589 2971
= 7937 7938
spec 2985 7551 2986
spec 7939 7552 7940
refl 7933
law 7942
subst 7936 7932 7839 7941 7943
+ 7929 1
= 7945 7867
* 17 158
+ 7947 5
+ 7948 1
+ 7947 8
= 7949 7950
all 7951
spec 23 147 178
spec 7952 125 7953
spec 7946 7553 7954
subst 7931 7933 7840 7944 7955
= 7592 7624
= 7570 1
* 166 7629
= 7959 1
+ 125 147
spec 2973 147 2974
+ 7873 7659
= 7963 1
+ 125 3070
+ 166 7659
= 7966 2971
refl 7965
law 7968
subst 7967 3070 147 7887 7969
+ 1 7659
= 7963 7971
refl 7656
law 7973
subst 7972 7636 125 7905 7974
subst 7964 7965 7961 7970 7975
spec 7912 1 7913
subst 7960 7656 7961 7976 7977
subst 7960 7961 7927 7962 7978
= 7570 2834
refl 7550
law 7981
subst 7980 106 7627 7692 7982
subst 7958 7655 7927 7979 7983
refl 7554
law 7985
subst 7957 7550 7927 7984 7986
subst 7593 7928 7840 7956 7987
subst 7593 7840 7595 7926 7988
subst 7593 7595 7555 7837 7989
mp 7556 7588 7990
intro 7991
= 2930 159
= 1 6
= 1 17
refl 5
law 7996
subst 7995 5 106 178 7997
refl 106
law 7999
subst 7994 106 5 7998 8000
subst 7993 5 106 8001 178
mp 7549 7992 8002
mp 142 178 8003
intro 8004
gen 8005
mp 109 7547 8006
intro 8007
dne 8008
intro 8009
= 125 166
= 166 1
= 166 2971
= 1 5
refl 1
law 8015
subst 8014 1 0 178 8016
+ 166 0
= 1 8018
+ 125 0
add0 125
law 8021
refl 8020
law 8023
subst 8019 8020 125 8022 8024
subst 8013 0 1 8017 8025
subst 8012 126 166 178 8026
mp 8011 178 8027
intro 8028
mp 105 8010 8029
mp 37 178 8030
intro 8031
gen 8032
mp 7539 178 8033
intro 8034
dne 8035
intro 8036
+ 144 7551
= 8038 1
+ 7551 144
= 8040 1
* 17 125
+ 8042 7844
= 1 8043
+ 8042 1
+ 1 8042
= 8045 8046
spec 15 148 178
spec 8047 147 8048
refl 7544
law 8050
subst 8044 7544 149 8049 8051
subst 8041 149 7544 8052 178
= 1 8040
+ 7551 1
+ 1 7551
= 8055 8056
spec 15 144 178
spec 8057 145 8058
refl 146
law 8060
subst 8054 146 7543 8059 8061
subst 8039 146 7544 8053 8062
mp 7545 8037 8063
intro 8064
= 1 125
refl 17
law 8067
subst 8066 17 125 178 8068
mp 142 178 8069
intro 8070
mp 7542 8065 8071
intro 8072
= 2930 5
imp 8074 86
all 8075
imp 8076 86
imp 8077 86
= 8 158
imp 8079 86
all 8080
imp 8081 86
imp 8078 8082
spec 119 125 178
spec 8083 17 8084
mp 7536 8085 178
mp 7540 8073 8086
mp 151 178 8087
intro 8088
+ 158 106
= 8090 166
+ 7589 7947
+ 131 8092
+ 7550 8092
= 8093 8094
= 131 7550
= 7550 7558
imp 8097 8011
= 7558 132
= 166 5
imp 8099 8100
all 8101
spec 140 17 178
spec 8102 125 8103
spec 8098 1 8104
= 7573 7571
= 7572 7570
imp 8106 8107
* 166 95
+ 8109 1
= 8110 8
= 8109 5
imp 8111 8112
all 8113
spec 40 131 178
spec 8114 7550 8115
spec 8108 8092 8116
mp 8095 8117 178
mp 8096 8105 8118
subst 8066 17 125 8119 8068
intro 8120
* 125 159
+ 7850 8122
+ 7572 8123
= 8124 1
* 17 8090
+ 7589 8126
+ 159 6
* 125 8128
+ 7850 8129
= 8130 1
* 125 8090
+ 7947 8132
* 166 8128
+ 8122 8134
= 8135 1
+ 7947 7705
+ 147 8137
+ 7570 8123
= 1 8139
= 8139 1
+ 7947 7589
+ 7927 8142
+ 8122 7850
+ 7929 8144
= 8145 1
+ 125 8142
+ 147 8147
+ 166 8144
+ 7844 8149
= 8150 7845
+ 8122 1
+ 166 8152
+ 8122 2971
= 8153 8154
spec 2985 7947 2986
spec 8155 7589 8156
refl 8148
law 8158
subst 8151 8147 8137 8157 8159
spec 7946 8142 7954
subst 8146 8148 8138 8160 8161
+ 7927 8092
+ 7929 8123
= 8164 7945
+ 1 7850
= 7852 8166
spec 15 7589 178
spec 8167 7947 8168
refl 8163
law 8170
subst 8165 8092 8142 8169 8171
+ 1 8123
= 8139 8173
refl 8094
law 8175
subst 8174 7550 7927 7984 8176
subst 8141 8163 8143 8172 8177
subst 8141 8143 8138 8162 8178
subst 8140 8094 8138 8179 8176
+ 147 7705
+ 7947 8181
+ 8122 7845
+ 7844 8152
= 8183 8184
* 166 161
+ 8186 8
+ 8186 1
+ 5 8188
= 8187 8189
all 8190
spec 34 7947 178
spec 8191 147 8192
spec 8185 7705 8193
= 8135 8152
= 8134 1
+ 51 2931
* 125 8197
+ 5 159
+ 51 8199
* 166 8200
= 8201 1
+ 147 7589
+ 125 8203
spec 7868 7589 7869
* 125 2931
+ 7636 8206
* 166 8199
+ 7873 8208
= 8209 1
+ 125 8206
+ 166 8208
= 8212 2971
= 8208 1
+ 3070 7589
+ 7659 7850
= 8216 8166
refl 8215
law 8218
subst 8217 3070 147 7887 8219
spec 7661 158 7897
subst 8214 8215 8203 8220 8221
refl 8211
law 8223
subst 8213 8206 8203 8222 8224
+ 1 8208
= 8209 8226
refl 8207
law 8228
subst 8227 7636 125 7905 8229
subst 8210 8211 8204 8225 8230
spec 7912 2931 7913
subst 8202 8207 8204 8231 8232
subst 8202 8204 8181 8205 8233
= 8134 2834
= 8128 1
+ 159 7629
= 8237 1
+ 159 5
+ 51 8239
= 8240 7627
spec 3159 1 3160
refl 7812
law 8243
subst 8241 2930 2931 8242 8244
+ 159 7627
+ 51 2942
= 8246 8247
spec 3172 51 3173
spec 8248 1 8249
subst 8238 7812 8197 8245 8250
= 8128 2942
refl 8090
law 8253
subst 8252 106 7627 7692 8254
subst 8236 7811 8197 8251 8255
refl 8132
law 8257
subst 8235 8090 8197 8256 8258
subst 8196 8198 8181 8234 8259
refl 8133
law 8261
subst 8195 8132 8181 8260 8262
subst 8136 8182 8138 8194 8263
subst 8136 8138 8094 8180 8264
+ 7850 3070
+ 8122 2834
= 8266 8267
= 1 8128
subst 8269 8090 166 178 8254
subst 8268 166 8090 8270 178
subst 8131 8133 8094 8265 8271
+ 17 8142
+ 145 8273
= 1 8130
+ 17 7947
+ 145 8276
+ 7589 8277
+ 125 8122
+ 144 8279
+ 7850 8280
= 8281 1
+ 7589 8276
+ 145 8283
+ 7850 8279
+ 144 8285
= 8286 7713
= 8285 1
+ 17 8092
+ 125 8123
= 8290 126
refl 8289
law 8292
subst 8291 8092 8142 8169 8293
+ 7850 126
+ 125 7852
= 8295 8296
* 158 161
+ 8298 8
+ 8298 1
+ 5 8300
= 8299 8301
all 8302
spec 34 7589 178
spec 8303 17 8304
spec 8297 7947 8305
subst 8288 8289 8273 8294 8306
refl 8284
law 8308
subst 8287 8283 8273 8307 8309
+ 7850 7713
+ 144 7852
= 8311 8312
spec 8303 145 8304
spec 8313 8276 8314
subst 8282 8284 8274 8310 8315
= 8130 7852
= 8129 1
* 17 8197
* 125 8200
= 8320 1
+ 145 7947
+ 17 8322
spec 7762 7947 7763
* 17 2931
+ 7634 8325
* 125 8199
+ 7636 8327
= 8328 1
+ 17 8325
+ 125 8327
= 8331 126
= 8327 1
+ 67 7947
+ 2855 8122
+ 1 8122
= 8335 8336
refl 8334
law 8338
subst 8337 67 145 7644 8339
spec 7783 158 7784
subst 8333 8334 8322 8340 8341
refl 8330
law 8343
subst 8332 8325 8322 8342 8344
+ 1 8327
= 8328 8346
refl 8326
law 8348
subst 8347 7634 17 7650 8349
subst 8329 8330 8323 8345 8350
spec 7657 2931 7664
subst 8321 8326 8323 8351 8352
subst 8321 8323 8277 8324 8353
= 8129 3070
refl 8126
law 8356
subst 8355 8090 8197 8256 8357
subst 8318 8319 8277 8354 8358
refl 8127
law 8360
subst 8317 8126 8277 8359 8361
subst 8131 8278 8274 8316 8362
subst 8275 8127 8274 8363 8361
+ 7610 8142
spec 7615 8142 7622
+ 7610 8092
+ 7612 8123
= 8368 7613
refl 8367
law 8370
subst 8369 8092 8142 8169 8371
= 8124 8173
refl 8093
law 8374
subst 8373 131 7610 7696 8375
subst 8125 8367 8365 8372 8376
subst 8125 8365 8274 8366 8377
subst 8125 8274 8127 8364 8378
subst 8125 8127 8094 8272 8379
mp 8095 8121 8380
intro 8381
= 2942 158
subst 8383 5 106 8001 178
mp 8091 8382 8384
mp 142 178 8385
intro 8386
gen 8387
mp 109 7547 8388
intro 8389
dne 8390
intro 8391
= 158 1
= 158 2930
+ 158 0
= 1 8395
add0 166
law 8397
refl 8018
law 8399
subst 8396 8018 166 8398 8400
subst 8394 0 1 8017 8401
subst 8393 2971 125 178 8402
mp 7560 178 8403
intro 8404
mp 105 8392 8405
mp 37 178 8406
intro 8407
gen 8408
mp 7534 178 8409
intro 8410
dne 8411
mp 151 178 8412
intro 8413
mp 7536 8089 8414
intro 8415
dne 8416
intro 8417
intro 8418
gen 8419
gen 8420
gen 8421
gen 8422
mp 157 7531 8423
intro 8424
imp 130 86
= 132 131
= 25 125
imp 8428 86
all 8429
imp 8430 86
imp 8096 7541
imp 7540 8432
= 2971 17
imp 8434 86
all 8435
imp 8436 86
= 7550 132
= 125 5
imp 8438 8439
imp 8437 8440
all 8441
spec 137 5 178
spec 8442 17 8443
spec 8433 1 8444
= 2971 5
imp 8446 86
all 8447
imp 8448 86
imp 8449 86
= 8 166
imp 8451 86
all 8452
imp 8453 86
imp 8450 8454
spec 119 17 178
spec 8455 5 8456
mp 8426 8457 178
mp 8431 8445 8458
= 1 7572
subst 8460 131 132 178 7694
mp 8427 8459 8461
subst 7995 5 17 8462 7997
mp 37 178 8463
intro 8464
imp 7557 142
imp 7535 8466
= 2930 17
imp 8468 86
all 8469
imp 8470 86
imp 8471 8101
all 8472
spec 137 17 178
spec 8473 5 8474
spec 8467 1 8475
mp 130 8476 178
mp 133 8477 178
mp 37 178 8478
intro 8479
mp 8426 8465 8480
intro 8481
dne 8482
intro 8483
gen 8484
gen 8485
gen 8486
mp 141 8425 8487
intro 8488
* 1 6
= 8490 0
subst 8012 126 17 178 8026
intro 8492
+ 61 1
= 8494 0
+ 148 1
= 8496 0
imp 8497 104
spec 123 61 178
spec 8498 1 8499
+ 148 5
= 8501 1
* 5 95
= 1 8503
mulS 1 5
law 8505
refl 8490
law 8507
subst 8504 8490 8494 8506 8508
subst 8502 8490 0 178 8509
mp 8495 8500 8510
mp 104 8493 8511
intro 8512
+ 7572 8490
+ 7572 0
= 8514 8515
+ 1 8503
= 8517 7676
= 8503 0
imp 8518 8519
s 125
* 17 8521
+ 1 8522
= 8523 13
= 8522 5
imp 8524 8525
all 8526
spec 46 8490 178
spec 8527 0 8528
spec 8520 7572 8529
+ 8109 8503
= 8531 1
* 126 6
* 3073 95
= 8534 1
* 17 6
* 125 95
= 8537 1
+ 8109 0
= 1 8539
add0 7572
law 8541
refl 8515
law 8543
subst 8540 8515 7572 8542 8544
= 1 8109
refl 7572
law 8547
subst 8546 7572 8536 178 8548
subst 8538 7572 8515 8545 8549
* 1 95
= 8534 8551
refl 8533
law 8553
subst 8552 126 17 178 8554
subst 8535 8536 8515 8550 8555
+ 61 7612
+ 1 8557
= 1 8534
* 3198 7629
+ 5 166
+ 51 17
* 8561 8562
= 8563 1
+ 1 61
+ 8565 7612
+ 5 148
+ 8567 1
+ 5 8496
= 8568 8569
spec 23 1 178
spec 22 61 8571
spec 8570 7612 8572
* 1 7629
+ 8574 7630
* 5 8562
* 166 8562
+ 8576 8577
= 8578 1
+ 8565 7630
+ 8567 8577
= 8581 8568
= 8577 1
+ 125 144
spec 2973 144 2974
* 166 17
+ 7873 8586
= 8587 1
+ 166 8586
= 8589 2971
spec 7885 5 7886
refl 7640
law 8592
subst 8590 2855 144 8591 8593
+ 1 8586
= 8587 8595
refl 7637
law 8597
subst 8596 7636 125 7905 8598
subst 8588 7640 8584 8594 8599
spec 7912 5 7913
subst 8583 7637 8584 8600 8601
subst 8583 8584 7612 8585 8602
refl 8580
law 8604
subst 8582 7630 7612 8603 8605
+ 1 8577
= 8578 8607
= 8576 1
+ 52 61
* 5 51
+ 8611 148
+ 1 148
= 8612 8613
spec 53 1 178
refl 8610
law 8616
subst 8614 52 1 8615 8617
* 5 7627
+ 8611 56
= 8619 8620
spec 71 1 178
spec 70 51 8622
spec 8621 5 8623
subst 8609 8610 8565 8618 8624
refl 8575
law 8626
subst 8608 8574 8565 8625 8627
subst 8579 8580 8566 8606 8628
* 8561 1
+ 56 2834
= 8630 8631
spec 77 1 178
spec 76 125 8633
spec 8632 7629 8634
subst 8564 8575 8566 8629 8635
subst 8564 8566 8558 8573 8636
* 3198 6
* 8561 95
= 8639 8630
= 95 1
= 25 42
spec 15 5 178
spec 8642 51 8643
+ 17 51
= 1 8645
= 8645 1
+ 17 0
s 8648
= 8649 106
add0 5
law 8651
refl 7679
law 8653
subst 8650 7678 5 8652 8654
addS 5 0
law 8656
subst 8647 7679 6 8655 8657
refl 7673
law 8659
subst 8646 7673 6 8658 8660
subst 8641 7673 7629 8644 8661
refl 8638
law 8663
subst 8640 6 7629 8662 8664
spec 2973 1 2974
subst 8552 126 3198 8666 8554
subst 8535 8638 8560 8665 8667
subst 8535 8560 8558 8637 8668
subst 8559 8533 8558 8669 8554
+ 7612 8565
+ 7551 166
+ 8672 8567
= 8673 1
+ 61 125
+ 1 8675
+ 144 8676
+ 148 166
+ 5 8678
+ 7551 8679
= 8680 1
+ 144 8675
+ 1 8682
+ 7551 8678
+ 5 8684
= 8685 8
+ 7551 8496
+ 148 8055
= 8687 8688
+ 7589 8
+ 5 7847
= 8690 8691
all 8692
spec 34 144 178
spec 8693 61 8694
spec 8689 125 8695
refl 8683
law 8697
subst 8686 8682 8557 8696 8698
+ 5 8055
= 7618 8700
spec 8693 1 8694
spec 8701 8675 8702
subst 8681 8683 8558 8699 8703
+ 125 8565
+ 144 8705
+ 166 8567
+ 7551 8707
= 8708 8055
= 8707 1
+ 125 61
+ 1 8711
+ 166 148
+ 5 8713
= 8714 8
spec 2973 61 2974
refl 8712
law 8717
subst 8715 8711 8675 8716 8718
spec 2985 1 2986
spec 3210 61 8720
subst 8710 8712 8676 8719 8721
refl 8706
law 8723
subst 8709 8705 8676 8722 8724
+ 8672 1
+ 7551 2971
= 8726 8727
+ 7589 5
+ 8729 1
= 8730 8690
all 8731
spec 23 144 178
spec 8732 125 8733
spec 8728 8565 8734
subst 8674 8706 8677 8725 8735
subst 8674 8677 8558 8704 8736
+ 7612 8490
+ 8672 8503
= 8739 8726
= 8503 1
= 8503 56
subst 8742 6 7629 8662 8508
subst 8741 8574 8565 8625 8743
refl 8738
law 8745
subst 8740 8490 8565 8744 8746
= 8531 8517
= 8109 1
= 8109 2834
subst 8750 6 7629 8662 8548
subst 8749 7630 7612 8603 8751
refl 8514
law 8753
subst 8748 7572 7612 8752 8754
subst 8532 8738 8671 8747 8755
subst 8532 8671 8558 8737 8756
subst 8532 8558 8533 8670 8757
subst 8532 8533 8515 8556 8758
mp 8516 8530 8759
mp 8491 8513 8760
mp 142 178 8761
intro 8762
gen 8763
mp 129 178 8764
intro 8765
dne 8766
intro 8767
intro 8768
gen 8769
gen 8770
gen 8771
mp 138 8489 8772
intro 8773
+ 5 106
= 8775 0
= 106 0
imp 8776 8777
imp 122 8778
all 8779
= 7676 0
= 0 0
imp 8781 8782
ind 122
refl 0
law 8785
intro 8786
mp 8783 8784 8787
= 9 0
nz 8
law 8790
s 18
= 8792 1
+ 17 6
= 1 8794
addS 5 1
law 8796
refl 8775
law 8798
subst 8795 8775 9 8797 8799
subst 8793 8775 0 178 8800
mp 8789 8791 8801
intro 8802
dne 8803
intro 8804
intro 8805
gen 8806
mp 8780 8788 8807
gen 8808
mp 124 8774 8809
intro 8810
= 96 5
imp 8812 86
all 8813
imp 8814 86
imp 8815 86
= 8 95
imp 8817 86
all 8818
imp 8819 86
imp 8816 8820
all 8821
imp 119 8822
all 8823
imp 89 86
imp 121 86
all 8826
imp 8827 86
imp 8825 8828
all 8829
ind 119
spec 89 1 178
mp 89 178 8832
intro 8833
dne 8834
intro 8835
gen 8836
mp 8830 8831 8837
= 25 8521
imp 8839 86
all 8840
imp 8841 86
s 166
= 8 8843
imp 8844 86
all 8845
imp 8846 86
= 8 125
imp 8848 86
all 8849
imp 8850 86
spec 102 1 178
spec 101 17 8852
= 126 5
imp 8854 86
all 8855
imp 8856 86
imp 8857 86
spec 8455 1 178
+ 8521 1
= 8860 17
imp 8861 86
all 8862
imp 8863 86
+ 8843 1
= 8865 5
imp 8866 86
all 8867
imp 8868 86
= 8865 6
imp 8870 86
all 8871
imp 8872 86
imp 8449 8873
spec 102 17 178
spec 8874 1 8875
mp 8857 8876 178
subst 8869 106 5 7998 8877
mp 8864 178 8878
intro 8879
mp 8858 8859 8880
mp 8851 8853 8881
subst 8847 106 5 7998 8882
mp 8842 178 8883
intro 8884
gen 8885
mp 109 7547 8886
intro 8887
dne 8888
mp 8820 178 8889
intro 8890
= 8 8521
imp 8892 86
all 8893
imp 8894 86
spec 89 6 178
subst 8895 0 1 8017 8896
mp 8820 178 8897
intro 8898
mp 105 8891 8899
intro 8900
dne 8901
intro 8902
gen 8903
intro 8904
gen 8905
mp 8824 8838 8906
mp 120 8811 8907
intro 8908
imp 8777 86
= 6 106
imp 8911 86
all 8912
imp 8913 86
imp 8910 8914
imp 111 8915
all 8916
imp 8782 86
= 0 106
imp 8919 86
all 8920
imp 8921 86
imp 8918 8922
ind 111
mp 8782 178 8786
intro 8925
dne 8926
intro 8927
mp 8923 8924 8928
= 106 106
spec 8912 1 178
mp 8930 8931 8000
intro 8932
intro 8933
intro 8934
gen 8935
mp 8917 8929 8936
mp 112 8909 8937
intro 8938
= 8860 95
imp 8940 86
all 8941
imp 8942 86
spec 8941 1 178
+ 8521 5
= 8945 106
+ 125 5
= 1 8947
refl 25
law 8949
subst 8948 25 5 178 8950
subst 7995 5 25 8951 7997
= 8945 1
+ 51 42
s 25
s 8947
= 1 8956
= 8956 1
+ 42 51
+ 5 125
+ 8960 51
= 8961 1
+ 1 8562
+ 5 7627
+ 51 8
= 8964 8965
spec 34 1 178
spec 33 51 8967
spec 8966 17 8968
+ 1 8645
+ 125 51
+ 5 8971
= 8972 8
spec 3199 51 3200
refl 8970
law 8975
subst 8973 8645 8562 8974 8976
+ 8960 1
+ 5 126
= 8978 8979
spec 22 17 8571
spec 8980 51 8981
subst 8962 8970 8963 8977 8982
subst 8962 8963 8954 8969 8983
s 42
= 1 8961
+ 42 0
s 8987
+ 8960 0
s 8989
= 8990 106
add0 42
law 8992
refl 8988
law 8994
subst 8991 8987 42 8993 8995
addS 42 0
law 8997
subst 8962 8988 8985 8996 8998
refl 8959
law 9000
subst 8986 8959 8985 8999 9001
= 8956 106
spec 3199 1 3200
refl 8955
law 9005
subst 9003 25 42 9004 9006
subst 8958 8985 8959 9002 9007
subst 8958 8959 8954 8984 9008
subst 8957 8955 8954 9009 9006
+ 8562 1
+ 51 125
+ 9012 5
= 9013 1
+ 51 25
+ 51 8947
= 9016 7627
refl 9015
law 9018
subst 9017 25 42 9004 9019
+ 9012 1
+ 51 126
= 9021 9022
+ 7629 1
= 9024 8965
all 9025
spec 23 51 178
spec 9026 17 9027
spec 9023 1 9028
subst 9014 9015 8954 9020 9029
= 8945 13
= 8521 1
= 1 8971
= 8971 1
s 8020
= 9035 106
add0 17
law 9037
refl 8649
law 9039
subst 9036 8648 17 9038 9040
addS 17 0
law 9042
subst 9034 8649 95 9041 9043
refl 8645
law 9045
subst 9033 8645 95 9044 9046
subst 9032 8645 8562 8974 9047
refl 96
law 9049
subst 9031 95 8562 9048 9050
subst 8953 9011 8954 9030 9051
subst 8953 8954 8955 9010 9052
subst 8946 25 5 8952 9053
mp 97 8944 9054
intro 9055
mp 8943 178 9056
intro 9057
gen 9058
mp 93 178 9059
intro 9060
dne 9061
intro 9062
gen 9063
gen 9064
mp 103 8939 9065
intro 9066
spec 87 1 178
spec 3 1 178
mp 3 9068 9069
intro 9070
gen 9071
mp 90 9067 9072
intro 9073
* 66 106
* 17 132
= 9075 9076
imp 81 9077
all 9078
* 56 0
* 5 3639
= 9080 9081
ind 81
* 66 0
= 9084 1
= 0 1
* 5 0
* 17 0
= 9088 67
= 1 9087
mul0 1
law 9091
refl 3639
law 9093
subst 9090 3639 0 9092 9094
refl 9087
law 9096
subst 9089 0 3639 9095 9097
= 1 9088
mul0 5
law 9100
subst 9099 9087 0 9101 9097
subst 9086 9087 9081 9098 9102
mul0 56
law 9104
subst 9085 0 9081 9103 9105
mp 9082 9083 9106
* 125 17
* 9108 6
= 9109 1
+ 79 66
* 9108 5
+ 9112 9108
= 9113 1
+ 80 66
* 125 66
+ 9116 9108
= 9117 1
+ 56 5
* 17 9119
+ 66 17
* 125 9121
= 9122 3070
= 1 8536
mulS 5 1
law 9125
refl 132
law 9127
subst 9124 132 9119 9126 9128
refl 9120
law 9130
subst 9123 9119 132 9129 9131
= 1 9122
+ 66 1
* 125 9134
+ 9116 3070
= 9135 9136
spec 7662 56 7663
spec 9137 5 9138
subst 9133 9120 9115 9139 9131
subst 9118 9120 9076 9132 9140
+ 1 9108
= 9113 9142
refl 9111
law 9144
subst 9143 79 80 178 9145
subst 9114 9115 9076 9141 9146
mulS 66 1
law 9148
subst 9110 9111 9076 9147 9149
intro 9150
gen 9151
mp 9079 9107 9152
gen 9153
gen 9154
mp 84 9074 9155
intro 9156
+ 125 17
* 9158 5
= 9159 1
* 1 18
* 5 9158
= 9162 1
+ 145 61
+ 144 148
= 9165 1
+ 67 61
+ 2855 148
+ 2855 1
= 9168 9169
spec 63 1 178
spec 62 5 9171
refl 9167
law 9173
subst 9170 61 56 9172 9174
= 9165 8613
spec 62 17 9171
refl 9164
law 9178
subst 9176 145 67 9177 9179
subst 9166 9167 74 9175 9180
* 5 126
+ 144 56
= 9182 9183
spec 70 17 8622
spec 9184 5 9185
subst 9163 9164 74 9181 9186
* 9158 1
* 1 9158
= 9188 9189
spec 63 18 178
spec 9190 1 9191
subst 9160 9161 74 9187 9192
gen 9193
gen 9194
gen 9195
mp 78 9157 9196
intro 9197
* 17 8775
+ 66 131
= 9199 9200
imp 69 9201
all 9202
* 5 7676
+ 56 9087
= 9204 9205
ind 69
* 17 7678
= 9208 1
= 66 1
+ 56 0
+ 66 0
= 9212 9134
refl 9211
law 9214
subst 9213 0 9087 9102 9215
= 1 9212
add0 56
law 9218
subst 9217 9211 56 9219 9215
subst 9210 9211 9205 9216 9220
= 9208 67
refl 9204
law 9223
subst 9222 7676 1 7682 9224
subst 9209 56 9205 9221 9225
mp 9206 9207 9226
* 125 8794
= 9228 1
* 17 9
* 125 8792
= 9231 1
+ 65 17
* 125 18
+ 9234 125
= 9235 1
+ 68 17
+ 9108 2855
+ 9238 125
= 9239 1
+ 67 17
+ 66 9241
+ 2855 125
+ 9108 9243
+ 9108 1
= 9244 9245
mulS 17 1
law 9247
subst 8460 131 9241 9248 7694
refl 9242
law 9250
subst 9246 9241 131 9249 9251
+ 9238 1
+ 9108 9169
= 9253 9254
* 166 125
+ 9256 5
+ 9257 1
+ 9256 8
= 9258 9259
all 9260
spec 23 66 178
spec 9261 67 9262
spec 9255 17 9263
subst 9240 9242 9200 9252 9264
= 9235 3198
refl 9233
law 9267
subst 9266 65 68 178 9268
subst 9236 9237 9200 9265 9269
mulS 17 8
law 9271
subst 9232 9233 9200 9270 9272
= 9228 3070
refl 9199
law 9275
subst 9274 8775 9 8797 9276
subst 9229 9230 9200 9273 9277
intro 9278
gen 9279
mp 9203 9227 9280
gen 9281
gen 9282
mp 72 9198 9283
intro 9284
* 106 5
= 132 9286
imp 62 9287
all 9288
= 3639 48
ind 62
= 9087 1
* 0 5
= 1 9293
spec 49 1 178
refl 48
law 9296
subst 9294 48 0 9295 9297
subst 9292 0 48 9298 9092
mp 9290 9291 9299
= 8536 1
= 9121 1
+ 61 5
* 6 17
= 1 9304
spec 59 1 178
spec 58 5 9306
refl 9286
law 9308
subst 9305 9286 9303 9307 9309
= 9121 42
refl 9119
law 9312
subst 9311 56 61 178 9313
subst 9302 9303 9286 9310 9314
subst 9301 9119 9286 9315 9126
intro 9316
gen 9317
mp 9289 9300 9318
gen 9319
mp 64 9285 9320
intro 9321
* 6 106
+ 132 106
= 9323 9324
imp 58 9325
all 9326
* 106 0
+ 3639 0
= 9328 9329
ind 58
* 6 0
= 9332 1
+ 9087 0
= 1 9334
add0 3639
law 9336
refl 9329
law 9338
subst 9335 9329 3639 9337 9339
subst 9086 3639 9329 9340 9095
mul0 106
law 9342
subst 9333 0 9329 9341 9343
mp 9330 9331 9344
* 95 6
= 9346 1
+ 55 6
* 95 5
+ 9349 95
= 9350 1
+ 57 6
+ 66 5
+ 9353 95
= 9354 1
+ 57 5
s 9356
+ 9353 17
s 9358
= 9359 1
+ 9119 1
s 9361
+ 9121 5
s 9363
= 9364 1
+ 9119 106
+ 9121 6
+ 1 6
= 9367 9368
refl 9366
law 9370
subst 9369 9119 132 9129 9371
= 1 9367
addS 9119 1
law 9374
subst 9373 9366 9362 9375 9371
subst 9365 9366 9324 9372 9376
= 9359 106
+ 9353 1
+ 9134 5
= 9379 9380
+ 9108 5
+ 9382 1
+ 9245 5
= 9383 9384
all 9385
spec 29 56 178
spec 9386 1 9387
spec 9381 5 9388
refl 9357
law 9390
subst 9378 9356 9361 9389 9391
subst 9360 9362 9324 9377 9392
addS 57 5
law 9394
subst 9355 9357 9324 9393 9395
+ 1 95
= 9350 9397
refl 9348
law 9399
subst 9398 55 57 178 9400
subst 9351 9352 9324 9396 9401
mulS 6 1
law 9403
subst 9347 9348 9324 9402 9404
intro 9405
gen 9406
mp 9327 9345 9407
gen 9408
mp 60 9322 9409
intro 9410
= 8611 1
+ 3639 1
+ 9087 5
= 9414 1
= 9414 13
refl 9413
law 9417
subst 9416 3639 0 9092 9418
subst 9415 2 1 9069 9419
mulS 1 0
law 9421
subst 9412 9413 1 9420 9422
gen 9423
mp 54 9411 9424
intro 9425
* 0 106
= 9427 0
imp 49 9428
all 9429
* 0 0
= 9431 0
ind 49
mul0 0
law 9434
mp 9432 9433 9435
* 0 6
= 9437 1
+ 48 0
+ 9293 0
= 9440 1
add0 48
law 9442
subst 9441 48 0 178 9443
mulS 0 1
law 9445
subst 9438 9439 0 9444 9446
intro 9447
gen 9448
mp 9430 9436 9449
mp 50 9426 9450
intro 9451
= 126 25
imp 9453 142
= 2971 8
imp 9455 8100
all 9456
spec 40 17 178
spec 9457 5 9458
spec 9454 1 9459
= 8947 1
= 8960 1
spec 14 5 7671
subst 9462 13 8 9463 178
subst 9461 42 8 9464 9004
mp 36 9460 9465
intro 9466
gen 9467
gen 9468
gen 9469
mp 47 9452 9470
intro 9471
+ 17 106
= 9473 8775
imp 9474 37
imp 38 9475
all 9476
= 7678 7676
imp 9478 151
ind 38
= 17 1
= 8648 1
subst 9482 7676 1 7682 178
= 1 8648
refl 7678
law 9485
subst 9484 7678 5 8652 9486
subst 9481 7678 1 9483 9487
intro 9488
mp 9479 9480 9489
= 8955 9
inj 25 8
law 9492
+ 125 6
= 9494 1
subst 9495 8775 9 8797 178
= 1 9494
addS 17 1
law 9498
refl 9473
law 9500
subst 9497 9473 8955 9499 9501
subst 8958 9473 9 9496 9502
mp 9491 9493 9503
mp 36 178 9504
intro 9505
intro 9506
gen 9507
mp 9477 9490 9508
gen 9509
gen 9510
mp 41 9472 9511
intro 9512
+ 125 18
= 9514 1
+ 9158 5
= 9516 1
+ 5 17
+ 9518 1
+ 17 125
+ 9520 1
+ 17 126
= 9521 9522
+ 8947 1
+ 125 8
= 9524 9525
all 9526
spec 23 5 178
spec 9527 17 9528
spec 9523 1 9529
= 9516 13
spec 3199 5 3200
refl 19
law 9533
subst 9531 18 9518 9532 9534
subst 9517 9519 31 9530 9535
= 1 9516
+ 9158 1
+ 125 25
= 9538 9539
+ 3073 1
= 9541 3208
all 9542
spec 23 17 178
spec 9543 5 9544
spec 9540 1 9545
subst 9537 19 20 9546 9534
subst 9515 19 31 9536 9547
gen 9548
gen 9549
gen 9550
mp 35 9513 9551
intro 9552
+ 17 13
+ 8947 17
= 1 9555
spec 9543 1 9544
spec 9526 5 9557
refl 26
law 9559
subst 9556 26 9554 9558 9560
= 9514 126
spec 8642 1 8643
refl 20
law 9564
subst 9562 8 13 9563 9565
subst 9515 9554 26 9561 9566
subst 9517 20 26 9567 9546
gen 9568
gen 9569
gen 9570
mp 30 9553 9571
intro 9572
+ 18 106
+ 17 8775
= 9574 9575
imp 21 9576
all 9577
+ 8 0
+ 5 7676
= 9579 9580
ind 21
+ 18 0
= 9583 1
= 18 25
= 1 7678
refl 7676
law 9587
subst 9586 7676 1 7682 9588
refl 8
law 9590
subst 9585 1 7676 9589 9591
add0 8
law 9593
subst 9584 8 9580 9592 9594
mp 9581 9582 9595
+ 9158 6
= 9597 1
s 19
s 9516
= 9600 1
s 20
s 9514
= 9603 1
+ 17 9
+ 125 8792
= 9606 126
refl 9605
law 9608
subst 9607 9 8775 8800 9609
= 1 9606
addS 17 8
law 9612
subst 9611 9605 9602 9613 9609
subst 9604 9605 9575 9610 9614
= 9600 106
refl 9599
law 9617
subst 9616 19 20 178 9618
subst 9601 9602 9575 9615 9619
addS 18 1
law 9621
subst 9598 9599 9575 9620 9622
intro 9623
gen 9624
mp 9578 9596 9625
gen 9626
gen 9627
mp 24 9573 9628
intro 9629
+ 106 5
= 8775 9631
imp 14 9632
all 9633
= 7676 2
ind 14
= 7678 1
+ 0 5
= 1 9638
refl 2
law 9640
subst 9639 2 1 9069 9641
subst 9637 1 2 9642 7682
mp 9635 9636 9643
= 8794 1
s 13
+ 6 17
= 1 9647
spec 11 1 178
spec 10 5 9649
refl 9631
law 9651
subst 9648 9631 9646 9650 9652
= 8792 106
refl 9
law 9655
subst 9654 8 13 178 9656
subst 8793 9646 9631 9653 9657
subst 9645 9 9631 9658 8797
intro 9659
gen 9660
mp 9634 9644 9661
gen 9662
mp 16 9630 9663
intro 9664
+ 6 106
s 8775
= 9666 9667
imp 10 9668
all 9669
+ 106 0
= 9671 7677
ind 10
+ 6 0
= 9674 1
subst 8911 1 7676 9589 8000
add0 106
law 9677
subst 9675 106 7677 9676 9678
mp 9672 9673 9679
+ 95 6
= 9681 1
s 7
+ 95 5
s 9684
= 9685 1
s 9
s 8792
= 9688 106
refl 9687
law 9690
subst 9689 9 8775 8800 9691
= 9685 106
refl 9683
law 9694
subst 9693 7 9 178 9695
subst 9686 9687 9667 9692 9696
addS 6 1
law 9698
subst 9682 9683 9667 9697 9699
intro 9700
gen 9701
mp 9670 9680 9702
gen 9703
mp 12 9665 9704
intro 9705
+ 0 106
= 9707 106
imp 3 9708
all 9709
+ 0 0
= 9711 0
ind 3
add0 0
law 9714
mp 9712 9713 9715
+ 0 6
= 9717 1
s 2
s 9638
= 9720 106
refl 9719
law 9722
subst 9721 2 1 178 9723
addS 0 1
law 9725
subst 9718 9719 106 9724 9726
intro 9727
gen 9728
mp 9710 9716 9729
mp 4 9706 9730"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 + ((n7 * n8) + (n6 * n9))) = (n1 + ((n6 * n8) + (n7 * n9)))) → (((n2 + ((n7 * n10) + (n6 * n11))) = (n3 + ((n6 * n10) + (n7 * n11)))) → (((n4 + ((n7 * n12) + (n6 * n13))) = (n5 + ((n6 * n12) + (n7 * n13)))) → (((∀ n14 : Nat, (((∀ n15 : Nat, (((n10 + (n13 + ((n9 * n14) + (n8 * n15)))) = (n11 + (n12 + ((n8 * n14) + (n9 * n15))))) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n2 + (n5 + ((n1 * n14) + (n0 * n15)))) = (n3 + (n4 + ((n0 * n14) + (n1 * n15))))) → False)) → False) → False)) → False))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n0 + ((n7 * n8) + (n6 * n9))) = (n1 + ((n6 * n8) + (n7 * n9)))) → (((n2 + ((n7 * n10) + (n6 * n11))) = (n3 + ((n6 * n10) + (n7 * n11)))) → (((n4 + ((n7 * n12) + (n6 * n13))) = (n5 + ((n6 * n12) + (n7 * n13)))) → ((∃ n14 : Nat, (∃ n15 : Nat, ((n10 + (n13 + ((n9 * n14) + (n8 * n15)))) = (n11 + (n12 + ((n8 * n14) + (n9 * n15))))))) → (∃ n14 : Nat, (∃ n15 : Nat, ((n2 + (n5 + ((n1 * n14) + (n0 * n15)))) = (n3 + (n4 + ((n0 * n14) + (n1 * n15))))))))))))))))))))))))) :=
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
