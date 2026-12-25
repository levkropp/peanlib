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
  peanis_table% "v n9
v n0
v n6
v n5
* 2 3
v n7
v n4
* 5 6
+ 4 7
v n3
* 8 9
* 5 3
* 2 6
+ 11 12
v n2
* 13 14
+ 10 15
+ 1 16
+ 0 17
v n8
v n1
* 13 9
* 8 14
+ 21 22
+ 20 23
+ 19 24
= 18 25
v n10
* 19 20
* 0 1
+ 28 29
+ 27 30
+ 9 31
v n11
* 0 20
* 19 1
+ 34 35
+ 33 36
+ 14 37
= 32 38
bot
imp 39 40
all 41
imp 42 40
imp 43 40
all 44
imp 45 40
imp 26 46
all 47
all 48
all 49
all 50
all 51
all 52
all 53
all 54
all 55
all 56"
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
v n7
v n5
v n4
* 160 161
v n6
* 125 163
+ 162 164
* 159 165
v n8
* 167 1
+ 166 168
+ 158 169
+ 17 170
v n10
* 167 165
* 159 1
+ 173 174
+ 172 175
+ 5 176
= 171 177
imp 178 86
all 179
imp 180 86
* 167 5
* 158 1
+ 182 183
+ 172 184
+ 125 185
v n11
* 158 5
+ 188 168
+ 187 189
+ 17 190
= 186 191
imp 192 86
all 193
imp 194 86
imp 195 86
* 161 125
* 17 160
+ 197 198
hyp
spec 196 199 200
* 163 199
* 161 17
* 160 125
+ 203 204
* 159 205
+ 202 206
+ 167 207
+ 5 208
* 159 199
* 163 205
+ 210 211
+ 158 212
+ 1 213
= 209 214
spec 179 205 200
* 163 160
* 159 161
+ 217 218
* 219 125
* 159 160
* 163 161
+ 221 222
* 223 17
+ 220 224
+ 1 225
+ 158 226
* 227 0
* 223 125
* 219 17
+ 229 230
+ 5 231
+ 167 232
* 233 51
+ 228 234
* 233 0
* 227 51
+ 236 237
= 235 238
+ 209 238
+ 214 238
= 240 241
+ 204 222
* 167 243
+ 166 244
+ 158 245
+ 17 246
+ 247 1
* 159 243
+ 173 249
+ 172 250
+ 5 251
+ 252 1
= 248 253
= 247 252
imp 254 255
* 161 159
+ 217 257
* 167 258
+ 222 221
* 158 260
+ 259 261
+ 172 262
+ 125 263
+ 264 1
= 265 8
= 264 5
imp 266 267
all 268
spec 40 209 200
spec 269 214 270
spec 256 238 271
mp 242 272 200
intro 273
* 167 163
+ 275 221
* 276 161
* 159 163
* 167 160
+ 278 279
* 280 125
+ 277 281
+ 17 282
+ 158 283
* 284 0
* 280 161
* 276 125
+ 286 287
+ 5 288
+ 172 289
* 290 51
+ 285 291
+ 247 292
= 293 1
+ 214 235
+ 252 292
= 253 296
* 290 0
* 284 51
+ 298 299
= 1 300
refl 235
law 302
subst 301 235 238 200 303
refl 241
law 305
subst 297 238 235 304 306
* 161 163
* 17 308
* 17 257
* 160 163
* 17 311
* 160 159
* 17 313
* 125 308
* 125 257
* 125 311
* 125 313
+ 167 158
+ 318 319
+ 317 320
+ 316 321
+ 315 322
+ 314 323
+ 312 324
+ 310 325
+ 309 326
+ 5 327
+ 1 328
+ 252 300
= 1 330
= 330 1
+ 317 158
+ 316 333
+ 314 334
+ 309 335
+ 1 336
+ 318 167
+ 315 338
+ 312 339
+ 310 340
+ 5 341
+ 337 342
* 163 167
* 125 344
* 160 167
* 161 346
* 163 159
* 161 348
+ 349 172
+ 347 350
+ 345 351
+ 318 352
+ 5 353
* 125 346
* 125 348
* 161 313
* 161 344
+ 358 158
+ 357 359
+ 356 360
+ 355 361
+ 17 362
+ 354 363
= 364 1
+ 336 342
+ 1 366
+ 353 363
+ 5 368
= 369 8
= 368 1
+ 5 326
+ 309 372
+ 318 25
+ 318 1
+ 17 375
= 374 376
+ 358 8
+ 358 1
+ 5 379
= 378 380
all 381
spec 34 309 200
spec 382 5 383
spec 377 326 384
+ 335 342
+ 309 386
+ 352 363
+ 318 388
= 389 375
= 388 1
+ 312 323
+ 310 392
+ 5 393
+ 314 394
+ 158 172
+ 358 396
+ 349 397
+ 347 398
+ 357 399
+ 356 400
+ 355 401
+ 17 402
+ 345 403
= 404 1
+ 314 393
+ 5 406
+ 345 402
+ 17 408
= 409 25
= 408 1
+ 314 392
+ 310 412
+ 345 401
+ 355 414
+ 355 1
= 415 416
+ 356 1
+ 345 418
+ 345 1
+ 356 420
= 419 421
* 159 158
* 161 423
+ 424 8
+ 424 1
+ 5 426
= 425 427
all 428
spec 34 314 200
spec 429 312 430
spec 422 323 431
refl 413
law 433
subst 417 412 325 432 434
+ 345 416
+ 355 420
= 436 437
spec 429 310 430
spec 438 392 439
subst 411 413 326 435 440
refl 407
law 442
subst 410 406 326 441 443
+ 345 25
+ 17 420
= 445 446
spec 429 5 430
spec 447 393 448
subst 405 407 372 444 449
+ 334 342
+ 314 451
+ 351 363
+ 345 453
= 454 420
= 453 1
+ 315 321
+ 312 457
+ 310 458
+ 5 459
+ 316 460
+ 357 398
+ 356 462
+ 355 463
+ 17 464
+ 347 465
= 466 1
+ 316 459
+ 5 468
+ 347 464
+ 17 470
= 471 25
= 470 1
+ 316 458
+ 310 474
+ 347 463
+ 355 476
= 477 416
= 476 1
+ 316 457
+ 312 480
+ 347 462
+ 356 482
= 483 418
+ 357 1
+ 347 485
+ 347 1
+ 357 487
= 486 488
* 163 158
* 160 490
+ 491 8
+ 491 1
+ 5 493
= 492 494
all 495
spec 34 316 200
spec 496 315 497
spec 489 321 498
refl 481
law 500
subst 484 480 323 499 501
+ 347 418
+ 356 487
= 503 504
spec 496 312 497
spec 505 457 506
subst 479 481 392 502 507
refl 475
law 509
subst 478 474 392 508 510
+ 347 416
+ 355 487
= 512 513
spec 496 310 497
spec 514 458 515
subst 473 475 393 511 516
refl 469
law 518
subst 472 468 393 517 519
+ 347 25
+ 17 487
= 521 522
spec 496 5 497
spec 523 459 524
subst 467 469 394 520 525
+ 333 342
+ 316 527
+ 350 363
+ 347 529
= 530 487
= 529 1
+ 315 320
+ 312 533
+ 310 534
+ 5 535
+ 317 536
+ 357 397
+ 356 538
+ 355 539
+ 17 540
+ 349 541
= 542 1
+ 317 535
+ 5 544
+ 349 540
+ 17 546
= 547 25
= 546 1
+ 317 534
+ 310 550
+ 349 539
+ 355 552
= 553 416
= 552 1
+ 317 533
+ 312 556
+ 349 538
+ 356 558
= 559 418
+ 349 485
+ 349 1
+ 357 562
= 561 563
* 159 167
* 160 565
+ 566 8
+ 566 1
+ 5 568
= 567 569
all 570
spec 34 317 200
spec 571 315 572
spec 564 320 573
refl 557
law 575
subst 560 556 457 574 576
+ 349 418
+ 356 562
= 578 579
spec 571 312 572
spec 580 533 581
subst 555 557 458 577 582
refl 551
law 584
subst 554 550 458 583 585
+ 349 416
+ 355 562
= 587 588
spec 571 310 572
spec 589 534 590
subst 549 551 459 586 591
refl 545
law 593
subst 548 544 459 592 594
+ 349 25
+ 17 562
= 596 597
spec 571 5 572
spec 598 535 599
subst 543 545 460 595 600
+ 158 342
+ 317 602
+ 172 363
+ 349 604
= 605 562
= 604 1
+ 158 341
+ 5 608
+ 172 362
+ 17 610
= 611 25
= 610 1
+ 158 340
+ 310 614
+ 172 361
+ 355 616
= 617 416
= 616 1
+ 158 339
+ 312 620
+ 172 360
+ 356 622
= 623 418
= 622 1
+ 158 338
+ 315 626
+ 172 359
+ 357 628
= 629 485
= 628 1
+ 158 167
+ 318 632
+ 172 158
+ 358 634
= 635 379
+ 172 1
+ 1 172
= 637 638
spec 15 158 200
spec 639 167 640
refl 633
law 642
subst 636 632 319 641 643
+ 172 379
+ 358 637
= 645 646
+ 187 8
+ 187 1
+ 5 649
= 648 650
all 651
spec 34 158 200
spec 652 318 653
spec 647 167 654
subst 631 633 320 644 655
refl 627
law 657
subst 630 626 320 656 658
+ 172 485
+ 357 637
= 660 661
spec 652 315 653
spec 662 338 663
subst 625 627 533 659 664
refl 621
law 666
subst 624 620 533 665 667
+ 172 418
+ 356 637
= 669 670
spec 652 312 653
spec 671 339 672
subst 619 621 534 668 673
refl 615
law 675
subst 618 614 534 674 676
+ 172 416
+ 355 637
= 678 679
spec 652 310 653
spec 680 340 681
subst 613 615 535 677 682
refl 609
law 684
subst 612 608 535 683 685
+ 172 25
+ 17 637
= 687 688
spec 652 5 653
spec 689 341 690
subst 607 609 536 686 691
refl 603
law 693
subst 606 602 536 692 694
+ 350 1
+ 349 637
= 696 697
+ 566 5
+ 699 1
= 700 567
all 701
spec 23 317 200
spec 702 158 703
spec 698 342 704
subst 532 603 537 695 705
subst 532 537 460 601 706
refl 528
law 708
subst 531 527 460 707 709
+ 351 1
+ 347 696
= 711 712
+ 491 5
+ 714 1
= 715 492
all 716
spec 23 316 200
spec 717 333 718
spec 713 342 719
subst 456 528 461 710 720
subst 456 461 394 526 721
refl 452
law 723
subst 455 451 394 722 724
+ 352 1
+ 345 711
= 726 727
+ 424 5
+ 729 1
= 730 425
all 731
spec 23 314 200
spec 732 334 733
spec 728 342 734
subst 391 452 395 725 735
subst 391 395 372 450 736
refl 387
law 738
subst 390 386 372 737 739
+ 353 1
+ 318 726
= 741 742
+ 358 5
+ 744 1
= 745 378
all 746
spec 23 309 200
spec 747 335 748
spec 743 342 749
subst 371 387 373 740 750
subst 371 373 328 385 751
refl 367
law 753
subst 370 366 328 752 754
+ 354 1
+ 5 741
= 756 757
spec 23 1 200
spec 22 336 759
spec 758 342 760
subst 365 367 329 755 761
+ 337 235
+ 354 300
= 764 756
= 300 1
+ 0 342
spec 3 342 200
+ 0 234
+ 0 299
= 770 2
= 299 1
* 342 51
* 363 51
= 774 1
* 5 51
* 341 51
+ 776 777
* 17 51
* 362 51
+ 779 780
= 781 1
+ 5 777
+ 17 780
= 784 25
= 780 1
* 310 51
* 340 51
+ 787 788
* 355 51
* 361 51
+ 790 791
= 792 1
+ 310 788
+ 355 791
= 795 416
= 791 1
* 312 51
* 339 51
+ 798 799
* 356 51
* 360 51
+ 801 802
= 803 1
+ 312 799
+ 356 802
= 806 418
= 802 1
* 315 51
* 338 51
+ 809 810
* 357 51
* 359 51
+ 812 813
= 814 1
+ 315 810
+ 357 813
= 817 485
= 813 1
* 318 51
* 167 51
+ 820 821
* 358 51
* 158 51
+ 823 824
= 825 1
+ 318 821
+ 358 824
= 828 379
spec 53 167 200
refl 827
law 831
subst 829 821 167 830 832
+ 1 824
= 825 834
spec 53 318 200
refl 822
law 837
subst 835 820 318 836 838
subst 826 827 338 833 839
* 359 1
* 358 1
+ 842 183
= 841 843
* 160 423
+ 845 5
* 846 1
* 845 1
+ 848 56
= 847 849
all 850
spec 77 318 200
spec 851 167 852
spec 844 51 853
subst 819 822 338 840 854
refl 816
law 856
subst 818 810 338 855 857
+ 1 813
= 814 859
spec 53 315 200
refl 811
law 862
subst 860 809 315 861 863
subst 815 816 339 858 864
* 360 1
* 357 1
+ 867 841
= 866 868
* 160 344
+ 870 5
* 871 1
* 870 1
+ 873 56
= 872 874
all 875
spec 77 315 200
spec 876 338 877
spec 869 51 878
subst 808 811 339 865 879
refl 805
law 881
subst 807 799 339 880 882
+ 1 802
= 803 884
spec 53 312 200
refl 800
law 887
subst 885 798 312 886 888
subst 804 805 340 883 889
* 361 1
* 356 1
+ 892 866
= 891 893
* 161 565
+ 895 5
* 896 1
* 895 1
+ 898 56
= 897 899
all 900
spec 77 312 200
spec 901 339 902
spec 894 51 903
subst 797 800 340 890 904
refl 794
law 906
subst 796 788 340 905 907
+ 1 791
= 792 909
spec 53 310 200
refl 789
law 912
subst 910 787 310 911 913
subst 793 794 341 908 914
* 362 1
* 355 1
+ 917 891
= 916 918
* 161 490
+ 920 5
* 921 1
* 920 1
+ 923 56
= 922 924
all 925
spec 77 310 200
spec 926 340 927
spec 919 51 928
subst 786 789 341 915 929
refl 783
law 931
subst 785 777 341 930 932
+ 1 780
= 781 934
spec 53 5 200
refl 778
law 937
subst 935 776 5 936 938
subst 782 783 342 933 939
* 363 1
+ 67 916
= 941 942
+ 125 5
* 944 1
* 125 1
+ 946 56
= 945 947
all 948
spec 77 5 200
spec 949 341 950
spec 943 51 951
subst 775 778 342 940 952
= 299 52
= 284 1
+ 315 318
+ 312 956
+ 310 957
+ 5 958
+ 167 959
+ 357 358
+ 356 961
+ 355 962
+ 17 963
+ 158 964
= 965 1
+ 167 958
+ 5 967
+ 158 963
+ 17 969
= 970 25
= 969 1
+ 167 957
+ 310 973
+ 158 962
+ 355 975
= 976 416
= 975 1
+ 167 956
+ 312 979
+ 158 961
+ 356 981
= 982 418
= 981 1
+ 167 318
+ 315 985
+ 158 358
+ 357 987
= 988 485
+ 158 1
+ 1 158
= 990 991
spec 15 167 200
spec 992 318 993
refl 986
law 995
subst 989 985 338 994 996
+ 158 485
+ 357 990
= 998 999
+ 172 8
+ 5 637
= 1001 1002
all 1003
spec 34 167 200
spec 1004 315 1005
spec 1000 318 1006
subst 984 986 339 997 1007
refl 980
law 1009
subst 983 979 339 1008 1010
+ 158 418
+ 356 990
= 1012 1013
spec 1004 312 1005
spec 1014 956 1015
subst 978 980 340 1011 1016
refl 974
law 1018
subst 977 973 340 1017 1019
+ 158 416
+ 355 990
= 1021 1022
spec 1004 310 1005
spec 1023 957 1024
subst 972 974 341 1020 1025
refl 968
law 1027
subst 971 967 341 1026 1028
+ 158 25
+ 17 990
= 1030 1031
spec 1004 5 1005
spec 1032 958 1033
subst 966 968 342 1029 1034
= 284 990
= 283 25
= 282 1
+ 310 312
+ 956 1039
+ 355 356
+ 961 1041
= 1042 1
+ 312 318
+ 310 1044
+ 315 1045
+ 356 358
+ 355 1047
+ 357 1048
= 1049 1
+ 315 1044
+ 310 1051
+ 357 1047
+ 355 1053
= 1054 416
+ 357 418
+ 356 485
= 1056 1057
+ 870 8
+ 870 1
+ 5 1060
= 1059 1061
all 1062
spec 34 315 200
spec 1063 312 1064
spec 1058 318 1065
refl 1052
law 1067
subst 1055 1051 957 1066 1068
+ 357 416
+ 355 485
= 1070 1071
spec 1063 310 1064
spec 1072 1044 1073
subst 1050 1052 958 1069 1074
+ 318 1039
+ 315 1076
+ 358 1041
+ 357 1078
= 1079 485
= 1078 1
+ 318 312
+ 310 1082
+ 358 356
+ 355 1084
= 1085 416
+ 1 358
= 379 1087
spec 15 318 200
spec 1088 312 1089
refl 1083
law 1091
subst 1086 1082 1044 1090 1092
+ 358 416
+ 355 379
= 1094 1095
+ 845 8
+ 845 1
+ 5 1098
= 1097 1099
all 1100
spec 34 318 200
spec 1101 310 1102
spec 1096 312 1103
subst 1081 1083 1045 1093 1104
refl 1077
law 1106
subst 1080 1076 1045 1105 1107
+ 961 1
+ 357 379
= 1109 1110
+ 871 1
= 1112 1059
all 1113
spec 23 315 200
spec 1114 318 1115
spec 1111 1039 1116
subst 1043 1077 1046 1108 1117
subst 1043 1046 958 1075 1118
+ 956 230
+ 961 281
= 1121 1109
= 281 1
+ 257 311
* 1124 17
+ 346 348
* 1126 125
= 1127 1
* 257 17
* 311 17
+ 1129 1130
* 346 125
* 348 125
+ 1132 1133
= 1134 1
+ 310 1130
+ 355 1133
= 1137 416
= 1133 1
* 17 163
* 160 1140
* 125 159
* 163 1142
= 1143 1
* 198 163
* 164 1
* 163 1
* 125 1147
= 1146 1148
* 161 5
* 1150 1
* 161 56
= 1151 1152
all 1153
spec 83 17 200
spec 1154 160 1155
spec 1149 163 1156
* 160 17
* 1158 163
* 163 125
* 1160 159
* 1 159
= 1161 1162
* 1 163
= 1147 1164
spec 63 160 200
spec 1165 17 1166
refl 1159
law 1168
subst 1163 1158 198 1167 1169
= 1 1161
* 1160 1
* 163 946
= 1172 1173
* 159 5
* 1175 1
* 159 56
= 1176 1177
all 1178
spec 83 160 200
spec 1179 17 1180
spec 1174 163 1181
subst 1171 1159 1141 1182 1169
subst 1144 1159 1145 1170 1183
subst 1144 1145 312 1157 1184
* 163 17
* 160 1186
* 159 125
* 163 1188
= 1189 1147
= 174 1162
spec 63 163 200
spec 1191 17 1192
refl 1187
law 1194
subst 1190 1186 1140 1193 1195
* 348 1
* 163 174
= 1197 1198
spec 1179 163 1180
spec 1199 17 1200
subst 1139 1187 1141 1196 1201
subst 1139 1141 312 1185 1202
refl 1136
law 1204
subst 1138 1130 312 1203 1205
+ 1 1133
= 1134 1207
= 1132 1
* 17 159
* 161 1210
* 125 167
* 160 1212
= 1213 1
* 17 161
* 1215 159
* 125 160
* 1217 1
* 160 1
* 125 1219
= 1218 1220
spec 1154 161 1155
spec 1221 159 1222
* 203 159
* 204 167
* 1 167
= 1225 1226
* 1 160
= 1219 1228
spec 63 161 200
spec 1229 17 1230
refl 1224
law 1232
subst 1227 203 1215 1231 1233
= 1 1225
* 204 1
* 160 946
= 1236 1237
* 163 5
* 1239 1
* 163 56
= 1240 1241
all 1242
spec 83 161 200
spec 1243 17 1244
spec 1238 159 1245
subst 1235 1224 1211 1246 1233
subst 1214 1224 1216 1234 1247
subst 1214 1216 310 1223 1248
* 159 17
* 161 1250
* 167 125
* 160 1252
= 1253 1219
= 168 1226
spec 63 159 200
spec 1255 17 1256
refl 1251
law 1258
subst 1254 1250 1210 1257 1259
* 346 1
* 160 168
= 1261 1262
spec 1243 159 1244
spec 1263 17 1264
subst 1209 1251 1211 1260 1265
subst 1209 1211 310 1249 1266
refl 1131
law 1268
subst 1208 1129 310 1267 1269
subst 1135 1136 1039 1206 1270
* 1126 1
+ 1261 1197
= 1272 1273
+ 490 5
* 1275 1
* 490 1
+ 1277 56
= 1276 1278
all 1279
spec 77 257 200
spec 1280 311 1281
spec 1274 17 1282
subst 1128 1131 1039 1271 1283
= 281 147
= 280 1
+ 311 257
+ 348 1
+ 1 348
= 1288 1289
spec 15 311 200
spec 1290 257 1291
+ 311 218
+ 348 279
= 1294 1288
spec 1255 161 1256
refl 1293
law 1297
subst 1295 218 257 1296 1298
+ 1 279
= 280 1300
spec 1191 160 1192
refl 219
law 1303
subst 1301 217 311 1302 1304
subst 1286 1293 1287 1299 1305
subst 1286 1287 1124 1292 1306
refl 230
law 1308
subst 1285 219 1124 1307 1309
subst 1123 1125 1039 1284 1310
refl 1120
law 1312
subst 1122 230 1039 1311 1313
+ 1 281
= 282 1315
= 277 1
+ 308 313
* 1318 125
+ 313 344
* 1320 161
= 1321 1
* 308 125
* 313 125
+ 1323 1324
* 313 161
* 344 161
+ 1326 1327
= 1328 1
+ 315 1324
+ 357 1327
= 1331 485
= 1327 1
* 160 1142
* 161 167
* 163 1335
= 1336 1
* 1217 159
* 308 1
* 161 1147
= 1339 1340
* 160 5
* 1342 1
* 160 56
= 1343 1344
all 1345
spec 83 125 200
spec 1346 160 1347
spec 1341 159 1348
* 204 159
* 222 167
= 1351 1226
spec 1165 125 1166
refl 1350
law 1354
subst 1352 204 1217 1353 1355
= 1 1351
* 222 1
* 161 1
* 163 1359
= 1358 1360
spec 1179 125 1180
spec 1361 159 1362
subst 1357 1350 1334 1363 1355
subst 1337 1350 1338 1356 1364
subst 1337 1338 318 1349 1365
* 160 1188
* 167 161
* 163 1368
= 1369 1147
spec 1255 125 1256
refl 1367
law 1372
subst 1370 1188 1142 1371 1373
* 344 1
* 163 168
= 1375 1376
spec 1179 159 1180
spec 1377 125 1378
subst 1333 1367 1334 1374 1379
subst 1333 1334 318 1366 1380
refl 1330
law 1382
subst 1332 1324 318 1381 1383
+ 1 1327
= 1328 1385
= 1326 1
* 161 164
* 160 257
= 1389 1
* 125 161
* 1391 163
* 161 160
* 1393 1
* 161 1219
= 1394 1395
spec 1346 161 1347
spec 1396 163 1397
* 197 163
* 162 159
= 1400 1162
spec 1229 125 1230
refl 1399
law 1403
subst 1401 197 1391 1402 1404
= 1 1400
* 162 1
* 160 1359
= 1407 1408
spec 1243 125 1244
spec 1409 163 1410
subst 1406 1399 1388 1411 1404
subst 1390 1399 1392 1405 1412
subst 1390 1392 315 1398 1413
* 161 1160
* 160 218
= 1416 1219
spec 1191 125 1192
refl 1415
law 1419
subst 1417 1160 164 1418 1420
* 313 1
* 160 174
= 1422 1423
spec 1243 163 1244
spec 1424 125 1425
subst 1387 1415 1388 1421 1426
subst 1387 1388 315 1414 1427
refl 1325
law 1429
subst 1386 1323 315 1428 1430
subst 1329 1330 956 1384 1431
* 1320 1
+ 1422 1375
= 1433 1434
+ 344 5
* 1436 1
+ 1375 56
= 1437 1438
all 1439
spec 77 308 200
spec 1440 313 1441
spec 1435 125 1442
subst 1322 1325 956 1432 1443
* 1 161
= 277 1445
= 276 1
+ 313 308
+ 344 1
+ 1 344
= 1449 1450
spec 15 313 200
spec 1451 308 1452
+ 313 222
+ 344 221
= 1455 1449
spec 1191 161 1192
refl 1454
law 1458
subst 1456 222 308 1457 1459
+ 1 221
= 276 1461
spec 1255 160 1256
refl 223
law 1464
subst 1462 221 313 1463 1465
subst 1447 1454 1448 1460 1466
subst 1447 1448 1318 1453 1467
refl 229
law 1469
subst 1446 223 1318 1468 1470
subst 1317 1319 956 1444 1471
refl 231
law 1473
subst 1316 229 956 1472 1474
subst 1038 1120 1040 1314 1475
subst 1038 1040 958 1119 1476
refl 232
law 1478
subst 1037 231 958 1477 1479
refl 233
law 1481
subst 1036 232 959 1480 1482
subst 955 960 342 1035 1483
refl 234
law 1485
subst 954 233 342 1484 1486
subst 772 773 342 953 1487
refl 769
law 1489
subst 771 234 342 1488 1490
+ 1 299
= 300 1492
= 298 1
* 337 0
mul0 337
law 1496
* 1 0
= 298 1498
= 290 1
+ 316 317
+ 314 1501
+ 309 1502
+ 1 1503
+ 158 1504
+ 347 349
+ 345 1506
+ 318 1507
+ 5 1508
+ 172 1509
= 1510 1
+ 158 1503
+ 1 1512
+ 172 1508
+ 5 1514
= 1515 8
= 1514 1
+ 158 1502
+ 309 1518
+ 172 1507
+ 318 1520
= 1521 375
= 1520 1
+ 158 1501
+ 314 1524
+ 172 1506
+ 345 1526
= 1527 420
= 1526 1
+ 158 317
+ 316 1530
+ 172 349
+ 347 1532
= 1533 487
spec 639 317 640
refl 1531
law 1536
subst 1534 1530 333 1535 1537
+ 172 487
+ 347 637
= 1539 1540
spec 652 316 653
spec 1541 317 1542
subst 1529 1531 334 1538 1543
refl 1525
law 1545
subst 1528 1524 334 1544 1546
+ 172 420
+ 345 637
= 1548 1549
spec 652 314 653
spec 1550 1501 1551
subst 1523 1525 335 1547 1552
refl 1519
law 1554
subst 1522 1518 335 1553 1555
+ 172 375
+ 318 637
= 1557 1558
spec 652 309 653
spec 1559 1502 1560
subst 1517 1519 336 1556 1561
refl 1513
law 1563
subst 1516 1512 336 1562 1564
spec 652 1 653
spec 1003 1503 1566
subst 1511 1513 337 1565 1567
= 290 637
= 289 8
= 288 1
+ 309 314
+ 1501 1572
+ 318 345
+ 1506 1574
= 1575 1
+ 314 317
+ 309 1577
+ 316 1578
+ 345 349
+ 318 1580
+ 347 1581
= 1582 1
+ 316 1577
+ 309 1584
+ 347 1580
+ 318 1586
= 1587 375
+ 347 420
+ 345 487
= 1589 1590
spec 496 314 497
spec 1591 317 1592
refl 1585
law 1594
subst 1588 1584 1502 1593 1595
+ 347 375
+ 318 487
= 1597 1598
spec 496 309 497
spec 1599 1577 1600
subst 1583 1585 1503 1596 1601
+ 317 1572
+ 316 1603
+ 349 1574
+ 347 1605
= 1606 487
= 1605 1
+ 317 314
+ 309 1609
+ 349 345
+ 318 1611
= 1612 375
+ 1 349
= 562 1614
spec 15 317 200
spec 1615 314 1616
refl 1610
law 1618
subst 1613 1609 1577 1617 1619
+ 349 375
+ 318 562
= 1621 1622
spec 571 309 572
spec 1623 314 1624
subst 1608 1610 1578 1620 1625
refl 1604
law 1627
subst 1607 1603 1578 1626 1628
+ 1506 1
+ 347 562
= 1630 1631
spec 717 317 718
spec 1632 1572 1633
subst 1576 1604 1579 1629 1634
subst 1576 1579 1503 1602 1635
+ 1501 224
+ 1506 287
= 1638 1630
= 287 1
* 1318 17
* 1320 125
= 1642 1
* 308 17
* 313 17
+ 1644 1645
* 344 125
+ 1324 1647
= 1648 1
+ 309 1645
+ 318 1647
= 1651 375
= 1647 1
* 160 1210
* 163 1212
= 1655 1
* 198 159
spec 1149 159 1156
* 1158 159
* 1160 167
= 1660 1226
refl 1659
law 1662
subst 1661 1158 198 1167 1663
= 1 1660
spec 1174 159 1181
subst 1665 1659 1654 1666 1663
subst 1656 1659 1657 1664 1667
subst 1656 1657 314 1658 1668
* 160 1250
* 163 1252
= 1671 1147
refl 1670
law 1673
subst 1672 1250 1210 1257 1674
spec 1377 17 1378
subst 1653 1670 1654 1675 1676
subst 1653 1654 314 1669 1677
refl 1650
law 1679
subst 1652 1645 314 1678 1680
+ 1 1647
= 1648 1682
= 1324 1
* 161 1140
= 1334 1
* 1215 163
spec 1221 163 1222
* 203 163
= 1350 1162
refl 1689
law 1691
subst 1690 203 1215 1231 1692
= 1 1350
spec 1238 163 1245
subst 1694 1689 1685 1695 1692
subst 1686 1689 1687 1693 1696
subst 1686 1687 309 1688 1697
* 161 1186
= 1367 1219
refl 1699
law 1701
subst 1700 1186 1140 1193 1702
spec 1424 17 1425
subst 1684 1699 1685 1703 1704
subst 1684 1685 309 1698 1705
refl 1646
law 1707
subst 1683 1644 309 1706 1708
subst 1649 1650 1572 1681 1709
spec 1435 17 1442
subst 1643 1646 1572 1710 1711
= 287 147
refl 224
law 1714
subst 1713 223 1318 1468 1715
subst 1640 1641 1572 1712 1716
refl 1637
law 1718
subst 1639 224 1572 1717 1719
+ 1 287
= 288 1721
= 286 1
* 1124 125
* 1126 161
= 1725 1
* 257 125
* 311 125
+ 1727 1728
* 346 161
* 348 161
+ 1730 1731
= 1732 1
+ 316 1728
+ 347 1731
= 1735 487
= 1731 1
* 160 164
* 163 257
= 1739 1
* 1217 163
spec 1341 163 1348
* 204 163
* 222 159
= 1744 1162
refl 1743
law 1746
subst 1745 204 1217 1353 1747
= 1 1744
spec 1361 163 1362
subst 1749 1743 1738 1750 1747
subst 1740 1743 1741 1748 1751
subst 1740 1741 317 1742 1752
* 160 1160
* 163 218
= 1755 1147
refl 1754
law 1757
subst 1756 1160 164 1418 1758
spec 1199 125 1200
subst 1737 1754 1738 1759 1760
subst 1737 1738 317 1753 1761
refl 1734
law 1763
subst 1736 1728 317 1762 1764
+ 1 1731
= 1732 1766
= 1730 1
* 161 1142
* 160 1335
= 1770 1
* 1391 159
spec 1396 159 1397
* 197 159
* 162 167
= 1775 1226
refl 1774
law 1777
subst 1776 197 1391 1402 1778
= 1 1775
spec 1409 159 1410
subst 1780 1774 1769 1781 1778
subst 1771 1774 1772 1779 1782
subst 1771 1772 316 1773 1783
* 161 1188
* 160 1368
= 1786 1219
refl 1785
law 1788
subst 1787 1188 1142 1371 1789
spec 1263 125 1264
subst 1768 1785 1769 1790 1791
subst 1768 1769 316 1784 1792
refl 1729
law 1794
subst 1767 1727 316 1793 1795
subst 1733 1734 1501 1765 1796
spec 1274 125 1282
subst 1726 1729 1501 1797 1798
= 286 1445
refl 220
law 1801
subst 1800 219 1124 1307 1802
subst 1723 1724 1501 1799 1803
refl 225
law 1805
subst 1722 220 1501 1804 1806
subst 1571 1637 1573 1720 1807
subst 1571 1573 1503 1636 1808
refl 226
law 1810
subst 1570 225 1503 1809 1811
refl 227
law 1813
subst 1569 226 1504 1812 1814
subst 1500 1505 337 1568 1815
refl 228
law 1817
subst 1499 227 337 1816 1818
subst 1494 1495 0 1497 1819
subst 1493 228 0 1820 303
subst 766 769 767 1491 1821
subst 766 767 342 768 1822
refl 763
law 1824
subst 765 235 342 1823 1825
+ 1 300
= 330 1827
= 252 8
= 251 1
= 251 637
= 250 1
+ 314 316
+ 309 317
+ 1833 1834
+ 345 347
+ 318 349
+ 1836 1837
= 1838 1
+ 309 1501
+ 314 1840
+ 345 375
+ 318 420
= 1842 1843
spec 429 309 430
spec 1844 1501 1845
+ 316 1834
+ 314 1847
+ 347 1837
+ 345 1849
= 1850 420
spec 1599 317 1600
refl 1848
law 1853
subst 1851 1847 1840 1852 1854
+ 1836 1
= 1856 1590
spec 732 316 733
spec 1857 1834 1858
subst 1839 1848 1841 1855 1859
subst 1839 1841 1503 1846 1860
+ 1833 211
+ 1836 249
= 1863 1856
= 249 1
+ 1215 1217
* 163 1866
+ 1217 308
* 159 1868
= 1869 1
* 163 1215
* 163 1217
+ 1871 1872
* 159 1217
* 159 308
+ 1874 1875
= 1876 1
+ 309 1872
+ 318 1875
= 1879 375
= 1875 1
* 125 217
* 161 278
= 1883 1359
refl 1882
law 1885
subst 1884 217 311 1302 1886
* 164 160
* 257 1
* 161 174
= 1889 1890
spec 1346 163 1347
spec 1891 160 1892
* 1160 160
* 218 163
= 1895 1164
refl 1894
law 1897
subst 1896 1160 164 1418 1898
= 1 1895
* 218 1
* 159 1359
= 1901 1902
* 182 1
* 167 56
= 1904 1905
all 1906
spec 83 163 200
spec 1907 125 1908
spec 1903 160 1909
subst 1900 1894 1872 1910 1898
subst 1881 1894 1888 1899 1911
subst 1881 1888 1882 1893 1912
subst 1881 1882 317 1887 1913
refl 1878
law 1915
subst 1880 1872 317 1914 1916
+ 1 1875
= 1876 1918
= 1874 1
* 17 222
* 125 221
= 1922 946
refl 1921
law 1924
subst 1923 222 308 1457 1925
* 1140 161
* 1142 1
* 125 174
= 1928 1929
spec 1154 163 1155
spec 1930 161 1931
* 1186 161
* 1188 160
= 1934 1228
refl 1933
law 1936
subst 1935 1186 1140 1193 1937
= 1 1934
* 1188 1
* 159 946
= 1940 1941
spec 1907 17 1908
spec 1942 161 1943
subst 1939 1933 1871 1944 1937
subst 1920 1933 1927 1938 1945
subst 1920 1927 1921 1932 1946
subst 1920 1921 309 1926 1947
refl 1873
law 1949
subst 1919 1871 309 1948 1950
subst 1877 1878 1834 1917 1951
+ 1217 1
* 159 1953
+ 1874 174
= 1954 1955
* 167 8
+ 182 168
= 1957 1958
all 1959
spec 71 163 200
spec 1960 1215 1961
spec 1956 1217 1962
subst 1870 1873 1834 1952 1963
= 249 174
= 243 1
+ 1215 204
+ 1217 222
= 1968 1953
refl 1967
law 1970
subst 1969 204 1217 1353 1971
+ 1 222
= 243 1973
refl 205
law 1975
subst 1974 203 1215 1231 1976
subst 1966 1967 1866 1972 1977
refl 211
law 1979
subst 1965 205 1866 1978 1980
subst 1865 1867 1834 1964 1981
refl 1862
law 1983
subst 1864 211 1834 1982 1984
+ 1 249
= 250 1986
= 173 1
+ 198 1391
* 159 1989
+ 164 1393
* 167 1991
= 1992 1
* 159 198
* 159 1391
+ 1994 1995
* 167 164
* 167 1393
+ 1997 1998
= 1999 1
+ 314 1995
+ 345 1998
= 2002 420
= 1998 1
* 125 218
* 161 279
= 2006 1359
refl 2005
law 2008
subst 2007 218 257 1296 2009
* 1142 161
* 1335 1
* 161 168
= 2012 2013
spec 1346 159 1347
spec 2014 161 2015
* 1188 161
* 1368 160
= 2018 1228
refl 2017
law 2020
subst 2019 1188 1142 1371 2021
= 1 2018
* 1368 1
* 167 1359
= 2024 2025
* 188 1
* 158 56
= 2027 2028
all 2029
spec 83 159 200
spec 2030 125 2031
spec 2026 161 2032
subst 2023 2017 1995 2033 2021
subst 2004 2017 2011 2022 2034
subst 2004 2011 2005 2016 2035
subst 2004 2005 316 2010 2036
refl 2001
law 2038
subst 2003 1995 316 2037 2039
+ 1 1998
= 1999 2041
= 1997 1
* 17 221
* 125 275
= 2045 946
refl 2044
law 2047
subst 2046 221 313 1463 2048
* 1210 160
* 1212 1
* 125 168
= 2051 2052
spec 1154 159 1155
spec 2053 160 2054
* 1250 160
* 1252 163
= 2057 1164
refl 2056
law 2059
subst 2058 1250 1210 1257 2060
= 1 2057
* 1252 1
* 167 946
= 2063 2064
spec 2030 17 2031
spec 2065 160 2066
subst 2062 2056 1994 2067 2060
subst 2043 2056 2050 2061 2068
subst 2043 2050 2044 2055 2069
subst 2043 2044 314 2049 2070
refl 1996
law 2072
subst 2042 1994 314 2071 2073
subst 2000 2001 1833 2040 2074
+ 164 1
* 167 2076
+ 1997 168
= 2077 2078
* 158 8
+ 188 183
= 2080 2081
all 2082
spec 71 159 200
spec 2083 198 2084
spec 2079 1391 2085
subst 1993 1996 1833 2075 2086
= 173 168
= 165 1
+ 1391 198
+ 1393 1
+ 1 1393
= 2091 2092
spec 15 1391 200
spec 2093 198 2094
+ 1 164
= 165 2096
refl 199
law 2098
subst 2097 197 1391 1402 2099
subst 2089 2090 1989 2095 2100
refl 210
law 2102
subst 2088 199 1989 2101 2103
subst 1988 1990 1833 2087 2104
refl 212
law 2106
subst 1987 210 1833 2105 2107
subst 1832 1862 1835 1985 2108
subst 1832 1835 1503 1861 2109
refl 213
law 2111
subst 1831 212 1503 2110 2112
subst 1830 1512 336 1562 2113
refl 214
law 2115
subst 1829 213 336 2114 2116
refl 295
law 2118
subst 1828 214 337 2117 2119
subst 332 763 343 1826 2120
subst 332 343 329 762 2121
subst 331 295 329 2122 2119
+ 342 337
+ 363 354
= 2125 1
+ 1 327
+ 5 2127
+ 125 8
+ 5 126
= 2129 2130
all 2131
spec 34 5 200
spec 2132 1 2133
spec 32 327 2134
+ 341 337
+ 5 2136
+ 362 354
+ 17 2138
= 2139 25
= 2138 1
+ 309 325
+ 1 2142
+ 310 2143
+ 345 400
+ 356 2145
+ 318 2146
+ 5 2147
+ 355 2148
= 2149 1
+ 310 2142
+ 1 2151
+ 355 2147
+ 5 2153
= 2154 8
+ 355 375
+ 318 416
= 2156 2157
+ 920 8
+ 920 1
+ 5 2160
= 2159 2161
all 2162
spec 34 310 200
spec 2163 309 2164
spec 2158 325 2165
refl 2152
law 2167
subst 2155 2151 327 2166 2168
+ 355 8
+ 5 416
= 2170 2171
spec 2163 1 2164
spec 2172 2142 2173
subst 2150 2152 2127 2169 2174
+ 340 337
+ 310 2176
+ 361 354
+ 355 2178
= 2179 416
= 2178 1
+ 309 324
+ 1 2182
+ 312 2183
+ 318 2145
+ 5 2185
+ 356 2186
= 2187 1
+ 312 2182
+ 1 2189
+ 356 2185
+ 5 2191
= 2192 8
+ 356 375
+ 318 418
= 2194 2195
+ 895 8
+ 895 1
+ 5 2198
= 2197 2199
all 2200
spec 34 312 200
spec 2201 309 2202
spec 2196 324 2203
refl 2190
law 2205
subst 2193 2189 2142 2204 2206
+ 356 8
+ 5 418
= 2208 2209
spec 2201 1 2202
spec 2210 2182 2211
subst 2188 2190 2143 2207 2212
+ 339 337
+ 312 2214
+ 360 354
+ 356 2216
= 2217 418
= 2216 1
+ 314 322
+ 309 2220
+ 1 2221
+ 315 2222
+ 345 399
+ 318 2224
+ 5 2225
+ 357 2226
= 2227 1
+ 315 2221
+ 1 2229
+ 357 2225
+ 5 2231
= 2232 8
= 2231 1
+ 315 2220
+ 309 2235
+ 357 2224
+ 318 2237
= 2238 375
+ 357 420
+ 345 485
= 2240 2241
spec 1063 314 1064
spec 2242 322 2243
refl 2236
law 2245
subst 2239 2235 324 2244 2246
+ 357 375
+ 318 485
= 2248 2249
spec 1063 309 1064
spec 2250 2220 2251
subst 2234 2236 2182 2247 2252
refl 2230
law 2254
subst 2233 2229 2182 2253 2255
+ 357 8
+ 5 485
= 2257 2258
spec 1063 1 1064
spec 2259 2221 2260
subst 2228 2230 2183 2256 2261
+ 338 337
+ 315 2263
+ 359 354
+ 357 2265
= 2266 485
= 2265 1
+ 317 319
+ 316 2269
+ 314 2270
+ 309 2271
+ 1 2272
+ 318 2273
+ 349 396
+ 347 2275
+ 345 2276
+ 318 2277
+ 5 2278
+ 358 2279
= 2280 1
+ 318 2272
+ 1 2282
+ 358 2278
+ 5 2284
= 2285 8
= 2284 1
+ 318 2271
+ 309 2288
+ 358 2277
+ 318 2290
= 2291 375
= 2290 1
+ 318 2270
+ 314 2294
+ 358 2276
+ 345 2296
= 2297 420
= 2296 1
+ 318 2269
+ 316 2300
+ 358 2275
+ 347 2302
= 2303 487
+ 358 562
+ 349 379
= 2305 2306
spec 1101 317 1102
spec 2307 319 2308
refl 2301
law 2310
subst 2304 2300 321 2309 2311
+ 358 487
+ 347 379
= 2313 2314
spec 1101 316 1102
spec 2315 2269 2316
subst 2299 2301 322 2312 2317
refl 2295
law 2319
subst 2298 2294 322 2318 2320
+ 358 420
+ 345 379
= 2322 2323
spec 1101 314 1102
spec 2324 2270 2325
subst 2293 2295 2220 2321 2326
refl 2289
law 2328
subst 2292 2288 2220 2327 2329
+ 358 375
+ 318 379
= 2331 2332
spec 1101 309 1102
spec 2333 2271 2334
subst 2287 2289 2221 2330 2335
refl 2283
law 2337
subst 2286 2282 2221 2336 2338
spec 1101 1 1102
spec 381 2272 2340
subst 2281 2283 2222 2339 2341
+ 167 337
+ 318 2343
+ 158 354
+ 358 2345
= 2346 379
= 2345 1
+ 167 336
+ 1 2349
+ 158 353
+ 5 2351
= 2352 8
= 2351 1
+ 167 335
+ 309 2355
+ 158 352
+ 318 2357
= 2358 375
= 2357 1
+ 167 334
+ 314 2361
+ 158 351
+ 345 2363
= 2364 420
= 2363 1
+ 167 333
+ 316 2367
+ 158 350
+ 347 2369
= 2370 487
+ 158 562
+ 349 990
= 2372 2373
spec 1004 317 1005
spec 2374 158 2375
refl 2368
law 2377
subst 2371 2367 2269 2376 2378
+ 158 487
+ 347 990
= 2380 2381
spec 1004 316 1005
spec 2382 333 2383
subst 2366 2368 2270 2379 2384
refl 2362
law 2386
subst 2365 2361 2270 2385 2387
+ 158 420
+ 345 990
= 2389 2390
spec 1004 314 1005
spec 2391 334 2392
subst 2360 2362 2271 2388 2393
refl 2356
law 2395
subst 2359 2355 2271 2394 2396
+ 158 375
+ 318 990
= 2398 2399
spec 1004 309 1005
spec 2400 335 2401
subst 2354 2356 2272 2397 2402
refl 2350
law 2404
subst 2353 2349 2272 2403 2405
+ 158 8
+ 5 990
= 2407 2408
spec 1004 1 1005
spec 2409 336 2410
subst 2348 2350 2273 2406 2411
refl 2344
law 2413
subst 2347 2343 2273 2412 2414
+ 359 1
+ 358 990
= 2416 2417
+ 846 1
= 2419 1097
all 2420
spec 23 318 200
spec 2421 167 2422
spec 2418 337 2423
subst 2268 2344 2274 2415 2424
subst 2268 2274 2222 2342 2425
refl 2264
law 2427
subst 2267 2263 2222 2426 2428
+ 360 1
+ 357 2416
= 2430 2431
spec 1114 338 1115
spec 2432 337 2433
subst 2219 2264 2223 2429 2434
subst 2219 2223 2183 2262 2435
refl 2215
law 2437
subst 2218 2214 2183 2436 2438
+ 361 1
+ 356 2430
= 2440 2441
+ 896 1
= 2443 2197
all 2444
spec 23 312 200
spec 2445 339 2446
spec 2442 337 2447
subst 2181 2215 2184 2439 2448
subst 2181 2184 2143 2213 2449
refl 2177
law 2451
subst 2180 2176 2143 2450 2452
+ 362 1
+ 355 2440
= 2454 2455
+ 921 1
= 2457 2159
all 2458
spec 23 310 200
spec 2459 340 2460
spec 2456 337 2461
subst 2141 2177 2144 2453 2462
subst 2141 2144 2127 2175 2463
refl 2137
law 2465
subst 2140 2136 2127 2464 2466
+ 363 1
+ 17 2454
= 2468 2469
+ 944 1
= 2471 2129
all 2472
spec 23 5 200
spec 2473 341 2474
spec 2470 337 2475
subst 2126 2137 2128 2467 2476
subst 2126 2128 329 2135 2477
+ 342 238
+ 363 292
= 2480 2468
= 292 1
+ 0 337
spec 3 337 200
+ 0 237
+ 0 291
= 2486 2
= 291 1
* 337 51
* 354 51
= 2490 1
* 336 51
+ 52 2492
* 353 51
+ 776 2494
= 2495 1
+ 1 2492
+ 5 2494
= 2498 8
= 2494 1
* 309 51
* 335 51
+ 2501 2502
* 352 51
+ 820 2504
= 2505 1
+ 309 2502
+ 318 2504
= 2508 375
= 2504 1
* 314 51
* 334 51
+ 2511 2512
* 345 51
* 351 51
+ 2514 2515
= 2516 1
+ 314 2512
+ 345 2515
= 2519 420
= 2515 1
* 316 51
* 333 51
+ 2522 2523
* 347 51
* 350 51
+ 2525 2526
= 2527 1
+ 316 2523
+ 347 2526
= 2530 487
= 2526 1
* 317 51
+ 2533 824
* 349 51
* 172 51
+ 2535 2536
= 2537 1
+ 317 824
+ 349 2536
= 2540 562
spec 53 158 200
refl 2539
law 2543
subst 2541 824 158 2542 2544
+ 1 2536
= 2537 2546
spec 53 317 200
refl 2534
law 2549
subst 2547 2533 317 2548 2550
subst 2538 2539 333 2545 2551
* 350 1
* 349 1
* 172 1
+ 2554 2555
= 2553 2556
* 699 1
* 566 1
+ 2559 56
= 2558 2560
all 2561
spec 77 317 200
spec 2562 158 2563
spec 2557 51 2564
subst 2532 2534 333 2552 2565
refl 2529
law 2567
subst 2531 2523 333 2566 2568
+ 1 2526
= 2527 2570
spec 53 316 200
refl 2524
law 2573
subst 2571 2522 316 2572 2574
subst 2528 2529 334 2569 2575
* 351 1
* 347 1
+ 2578 2553
= 2577 2579
* 714 1
* 491 1
+ 2582 56
= 2581 2583
all 2584
spec 77 316 200
spec 2585 333 2586
spec 2580 51 2587
subst 2521 2524 334 2576 2588
refl 2518
law 2590
subst 2520 2512 334 2589 2591
+ 1 2515
= 2516 2593
spec 53 314 200
refl 2513
law 2596
subst 2594 2511 314 2595 2597
subst 2517 2518 335 2592 2598
* 352 1
* 345 1
+ 2601 2577
= 2600 2602
* 729 1
* 424 1
+ 2605 56
= 2604 2606
all 2607
spec 77 314 200
spec 2608 334 2609
spec 2603 51 2610
subst 2510 2513 335 2599 2611
refl 2507
law 2613
subst 2509 2502 335 2612 2614
+ 1 2504
= 2505 2616
spec 53 309 200
refl 2503
law 2619
subst 2617 2501 309 2618 2620
subst 2506 2507 336 2615 2621
* 353 1
* 318 1
+ 2624 2600
= 2623 2625
* 744 1
+ 842 56
= 2627 2628
all 2629
spec 77 309 200
spec 2630 335 2631
spec 2626 51 2632
subst 2500 2503 336 2622 2633
refl 2497
law 2635
subst 2499 2492 336 2634 2636
+ 1 2494
= 2495 2638
spec 53 1 200
refl 2493
law 2641
subst 2639 52 1 2640 2642
subst 2496 2497 337 2637 2643
* 354 1
+ 56 2623
= 2645 2646
spec 77 1 200
spec 76 336 2648
spec 2647 51 2649
subst 2491 2493 337 2644 2650
= 291 52
refl 237
law 2653
subst 2652 227 337 1816 2654
subst 2488 2489 337 2651 2655
refl 2485
law 2657
subst 2487 237 337 2656 2658
+ 1 291
= 292 2660
= 285 1
* 342 0
mul0 342
law 2664
= 285 1498
refl 236
law 2667
subst 2666 233 342 1484 2668
subst 2662 2663 0 2665 2669
refl 238
law 2671
subst 2661 236 0 2670 2672
subst 2482 2485 2483 2659 2673
subst 2482 2483 337 2484 2674
refl 2479
law 2676
subst 2481 238 337 2675 2677
+ 1 292
= 293 2679
= 247 25
= 246 1
= 246 990
= 245 1
+ 312 315
+ 310 318
+ 2685 2686
+ 356 357
+ 355 358
+ 2688 2689
= 2690 1
+ 310 956
+ 312 2692
+ 356 416
+ 355 418
= 2694 2695
spec 2201 310 2202
spec 2696 956 2697
+ 315 2686
+ 312 2699
+ 357 2689
+ 356 2701
= 2702 418
spec 1072 318 1073
refl 2700
law 2705
subst 2703 2699 2692 2704 2706
+ 2688 1
= 2708 1057
spec 2445 315 2446
spec 2709 2686 2710
subst 2691 2700 2693 2707 2711
subst 2691 2693 958 2698 2712
+ 2685 206
+ 2688 244
= 2715 2708
= 244 1
* 159 1866
* 167 1868
= 2719 1
* 159 1215
+ 2721 1874
* 167 1217
* 167 308
+ 2723 2724
= 2725 1
+ 310 1874
+ 355 2724
= 2728 416
= 2724 1
* 161 275
= 2731 1359
refl 1922
law 2733
subst 2732 221 313 1463 2734
* 1142 160
spec 2014 160 2015
* 1368 163
= 2738 1164
refl 1934
law 2740
subst 2739 1188 1142 1371 2741
= 1 2738
spec 2026 160 2032
subst 2743 1934 1874 2744 2741
subst 2730 1934 2736 2742 2745
subst 2730 2736 1922 2737 2746
subst 2730 1922 318 2735 2747
refl 2727
law 2749
subst 2729 1874 318 2748 2750
+ 1 2724
= 2725 2752
= 2723 1
* 17 218
* 125 279
= 2756 946
refl 2755
law 2758
subst 2757 218 257 1296 2759
* 1210 161
spec 2053 161 2054
* 1250 161
* 1252 160
= 2764 1228
refl 2763
law 2766
subst 2765 1250 1210 1257 2767
= 1 2764
spec 2065 161 2066
subst 2769 2763 2721 2770 2767
subst 2754 2763 2761 2768 2771
subst 2754 2761 2755 2762 2772
subst 2754 2755 310 2760 2773
refl 2722
law 2775
subst 2753 2721 310 2774 2776
subst 2726 2727 2686 2751 2777
* 167 1953
+ 2723 168
= 2779 2780
spec 2083 1215 2084
spec 2781 1217 2782
subst 2720 2722 2686 2778 2783
= 244 168
refl 206
law 2786
subst 2785 205 1866 1978 2787
subst 2717 2718 2686 2784 2788
refl 2714
law 2790
subst 2716 206 2686 2789 2791
+ 1 244
= 245 2793
= 166 1
* 163 1989
* 159 1991
= 2797 1
* 163 198
* 163 1391
+ 2799 2800
* 159 164
* 159 1393
+ 2802 2803
= 2804 1
+ 312 2800
+ 356 2803
= 2807 418
= 2803 1
* 125 222
* 161 221
= 2811 1359
refl 2810
law 2813
subst 2812 222 308 1457 2814
* 164 161
spec 1891 161 1892
* 1160 161
* 218 160
= 2819 1228
refl 2818
law 2821
subst 2820 1160 164 1418 2822
= 1 2819
spec 1903 161 1909
subst 2824 2818 2800 2825 2822
subst 2809 2818 2816 2823 2826
subst 2809 2816 2810 2817 2827
subst 2809 2810 315 2815 2828
refl 2806
law 2830
subst 2808 2800 315 2829 2831
+ 1 2803
= 2804 2833
= 2802 1
* 17 217
* 125 278
= 2837 946
refl 2836
law 2839
subst 2838 217 311 1302 2840
* 1140 160
spec 1930 160 1931
* 1186 160
* 1188 163
= 2845 1164
refl 2844
law 2847
subst 2846 1186 1140 1193 2848
= 1 2845
spec 1942 160 1943
subst 2850 2844 2799 2851 2848
subst 2835 2844 2842 2849 2852
subst 2835 2842 2836 2843 2853
subst 2835 2836 312 2841 2854
refl 2801
law 2856
subst 2834 2799 312 2855 2857
subst 2805 2806 2685 2832 2858
* 159 2076
+ 2802 174
= 2860 2861
spec 1960 198 1961
spec 2862 1391 2863
subst 2798 2801 2685 2859 2864
= 166 174
refl 202
law 2867
subst 2866 199 1989 2101 2868
subst 2795 2796 2685 2865 2869
refl 207
law 2871
subst 2794 202 2685 2870 2872
subst 2684 2714 2687 2792 2873
subst 2684 2687 958 2713 2874
refl 208
law 2876
subst 2683 207 958 2875 2877
subst 2682 967 341 1026 2878
refl 209
law 2880
subst 2681 208 341 2879 2881
refl 240
law 2883
subst 2680 209 342 2882 2884
subst 294 2479 2124 2678 2885
subst 294 2124 329 2478 2886
subst 294 329 295 2123 2887
subst 294 295 241 307 2888
mp 242 274 2889
intro 2890
+ 1498 299
+ 285 52
= 2892 2893
= 1 290
subst 2895 227 233 200 1814
+ 236 234
refl 2897
law 2898
subst 2894 233 227 2896 2899
mp 239 2891 2900
mp 215 216 2901
intro 2902
mp 181 201 2903
intro 2904
intro 2905
gen 2906
gen 2907
gen 2908
gen 2909
gen 2910
gen 2911
gen 2912
gen 2913
gen 2914
gen 2915
intro 2916
+ 161 1
= 2918 125
imp 2919 86
all 2920
imp 2921 86
imp 2922 86
= 126 161
imp 2924 86
all 2925
imp 2926 86
= 17 125
imp 2928 86
+ 145 144
+ 148 147
= 2930 2931
spec 111 1 200
mp 105 2933 200
+ 161 106
= 2935 160
* 125 106
+ 1215 1391
+ 2937 2938
+ 131 2938
= 2939 2940
= 2937 131
* 161 106
= 2943 2937
= 161 125
imp 2944 2945
* 160 106
= 2947 132
= 160 5
imp 2948 2949
all 2950
spec 140 125 200
spec 2951 17 2952
spec 2946 1 2953
* 161 6
+ 2955 1
* 125 6
+ 2957 1
= 2956 2958
= 2955 2957
imp 2959 2960
* 160 95
+ 2962 1
= 2963 8
= 2962 5
imp 2964 2965
all 2966
spec 40 2937 200
spec 2967 131 2968
spec 2961 2938 2969
mp 2941 2970 200
mp 2942 2954 2971
intro 2972
+ 1217 1393
+ 2955 2974
= 2975 1
* 125 2935
+ 1215 2977
+ 160 6
* 161 2979
+ 1217 2980
= 2981 1
* 17 2935
+ 1391 2983
* 125 2979
+ 1393 2985
= 2986 1
+ 17 2938
+ 145 2988
+ 2957 2974
= 1 2990
= 2990 1
+ 145 17
+ 2993 2938
+ 144 125
+ 2995 1
+ 144 126
= 2996 2997
+ 1215 5
+ 2999 1
+ 1215 8
= 3000 3001
all 3002
spec 23 145 200
spec 3003 17 3004
spec 2998 2938 3005
+ 1 2974
= 2990 3007
= 2957 1
+ 51 1
* 17 3010
+ 51 5
* 125 3012
= 3013 1
+ 17 145
+ 1 125
= 126 3016
spec 15 17 200
spec 3017 145 3018
+ 779 67
* 125 51
* 125 5
+ 3021 3022
= 3023 1
+ 17 67
+ 125 3022
= 3026 126
= 946 147
spec 63 17 200
spec 3028 1 3029
refl 3025
law 3031
subst 3027 67 145 3030 3032
+ 1 3022
= 3023 3034
spec 53 17 200
refl 3020
law 3037
subst 3035 779 17 3036 3038
subst 3024 3025 3015 3033 3039
* 125 3010
+ 3021 946
= 3041 3042
* 161 8
+ 1150 1359
= 3044 3045
all 3046
spec 71 17 200
spec 3047 51 3048
spec 3043 1 3049
subst 3014 3020 3015 3040 3050
subst 3014 3015 2993 3019 3051
= 2957 946
= 6 1
+ 1 51
spec 15 1 200
spec 14 51 3056
+ 5 51
= 1 3058
= 3058 1
+ 1 0
s 3061
+ 5 0
s 3063
= 3064 106
add0 1
law 3066
refl 3062
law 3068
subst 3065 3061 1 3067 3069
addS 1 0
law 3071
subst 3060 3062 106 3070 3072
refl 3055
law 3074
subst 3059 3055 106 3073 3075
subst 3054 3055 3010 3057 3076
refl 131
law 3078
subst 3053 106 3010 3077 3079
subst 3009 3011 2993 3052 3080
refl 2940
law 3082
subst 3008 131 2993 3081 3083
subst 2992 2994 2989 3006 3084
subst 2991 2940 2989 3085 3083
+ 17 1215
+ 145 3087
+ 1391 3088
+ 125 1217
+ 144 3090
+ 1393 3091
= 3092 1
+ 1391 3087
+ 145 3094
+ 1393 3090
+ 144 3096
+ 144 1
= 3097 3098
= 3096 1
+ 1391 1215
+ 17 3101
+ 1393 1217
+ 125 3103
= 3104 126
spec 2093 1215 2094
refl 3102
law 3107
subst 3105 3101 2938 3106 3108
+ 1393 126
+ 125 2091
= 3110 3111
+ 311 8
+ 311 1
+ 5 3114
= 3113 3115
all 3116
spec 34 1391 200
spec 3117 17 3118
spec 3112 1215 3119
subst 3100 3102 2988 3109 3120
refl 3095
law 3122
subst 3099 3094 2988 3121 3123
+ 1393 3098
+ 144 2091
= 3125 3126
spec 3117 145 3118
spec 3127 3087 3128
subst 3093 3095 2989 3124 3129
= 2986 2091
= 2985 1
+ 1 161
+ 51 3133
* 17 3134
+ 5 160
+ 51 3136
* 125 3137
= 3138 1
+ 145 1215
+ 17 3140
+ 125 3098
= 3142 2997
+ 161 8
+ 5 2918
= 3144 3145
all 3146
spec 34 17 200
spec 3147 145 3148
spec 3143 1215 3149
* 17 3133
+ 779 3151
* 125 3136
+ 3021 3153
= 3154 1
+ 17 3151
+ 125 3153
= 3157 126
= 3153 1
+ 67 1215
+ 3022 1217
+ 1 1217
= 3161 3162
refl 3160
law 3164
subst 3163 67 145 3030 3165
* 125 8
+ 3022 946
= 3167 3168
spec 3047 1 3048
spec 3169 161 3170
subst 3159 3160 3140 3166 3171
refl 3156
law 3173
subst 3158 3151 3140 3172 3174
+ 1 3153
= 3154 3176
refl 3152
law 3178
subst 3177 779 17 3036 3179
subst 3155 3156 3141 3175 3180
spec 3043 3133 3049
subst 3139 3152 3141 3181 3182
subst 3139 3141 3088 3150 3183
= 2985 946
= 2979 1
+ 161 3010
+ 160 3012
= 3188 1
+ 51 2918
+ 160 5
+ 51 3191
= 3192 3010
+ 160 1
+ 1 160
= 3194 3195
spec 15 161 200
spec 3196 1 3197
refl 3190
law 3199
subst 3193 2918 3133 3198 3200
+ 160 3010
+ 51 3194
= 3202 3203
+ 163 8
+ 163 1
+ 5 3206
= 3205 3207
all 3208
spec 34 161 200
spec 3209 51 3210
spec 3204 1 3211
subst 3189 3190 3134 3201 3212
= 2979 3194
refl 2935
law 3215
subst 3214 106 3010 3077 3216
subst 3186 3187 3134 3213 3217
refl 2983
law 3219
subst 3185 2935 3134 3218 3220
subst 3132 3135 3088 3184 3221
refl 2984
law 3223
subst 3131 2983 3088 3222 3224
subst 2987 3089 2989 3130 3225
subst 2987 2989 2940 3086 3226
+ 1217 1359
+ 1393 946
= 3228 3229
= 1 2979
subst 3231 2935 160 200 3216
subst 3230 160 2935 3232 200
subst 2982 2984 2940 3227 3233
+ 125 1391
+ 1215 3235
+ 147 3236
= 1 2981
+ 147 3235
+ 1215 3239
* 5 161
+ 3241 1
+ 1217 3242
+ 3241 1953
= 3243 3244
+ 308 8
+ 308 1
+ 5 3247
= 3246 3248
all 3249
spec 34 1215 200
spec 3250 147 3251
spec 3245 3235 3252
= 2981 1953
= 2980 1
* 125 3134
* 161 3137
= 3257 1
+ 147 1391
+ 125 3259
+ 161 3242
+ 3241 2918
= 3261 3262
+ 160 8
+ 5 3194
= 3264 3265
all 3266
spec 34 125 200
spec 3267 147 3268
spec 3263 1391 3269
* 125 3133
+ 3021 3271
* 161 51
* 161 3136
+ 3273 3274
= 3275 1
+ 125 3271
+ 161 3274
= 3278 2918
= 3274 1
+ 946 1391
+ 1150 1393
= 3282 2092
= 1359 1445
spec 63 125 200
spec 3284 1 3285
refl 3281
law 3287
subst 3283 946 147 3286 3288
* 160 8
+ 1342 1219
= 3290 3291
all 3292
spec 71 125 200
spec 3293 1 3294
spec 3046 161 3295
subst 3280 3281 3259 3289 3296
refl 3277
law 3298
subst 3279 3271 3259 3297 3299
+ 1 3274
= 3275 3301
spec 53 125 200
refl 3272
law 3304
subst 3302 3021 125 3303 3305
subst 3276 3277 3260 3300 3306
* 161 3010
+ 3273 1359
= 3308 3309
spec 3293 51 3294
spec 3310 3133 3311
subst 3258 3272 3260 3307 3312
subst 3258 3260 3239 3270 3313
= 2980 1359
refl 2977
law 3316
subst 3315 2935 3134 3218 3317
subst 3255 3256 3239 3314 3318
refl 2978
law 3320
subst 3254 2977 3239 3319 3321
subst 2982 3240 3237 3253 3322
subst 3238 2978 3237 3323 3321
+ 147 125
+ 3325 2938
+ 3241 161
+ 3327 2974
= 3328 1
+ 125 2938
+ 147 3330
+ 161 2974
+ 3241 3332
= 3333 3242
+ 161 1953
+ 1217 2918
= 3335 3336
spec 3267 1215 3268
spec 3337 1391 3338
refl 3331
law 3340
subst 3334 3330 3236 3339 3341
+ 3327 1
= 3343 3262
+ 198 5
+ 3345 1
+ 198 8
= 3346 3347
all 3348
spec 23 147 200
spec 3349 125 3350
spec 3344 2938 3351
subst 3329 3331 3237 3342 3352
= 2975 3007
= 2955 1
* 161 3012
= 3356 1
+ 125 147
= 2918 3133
spec 15 125 200
spec 3359 147 3360
+ 3273 1150
= 3362 1
+ 125 946
+ 161 1150
= 3365 2918
refl 3364
law 3367
subst 3366 946 147 3286 3368
+ 1 1150
= 3362 3370
refl 3042
law 3372
subst 3371 3021 125 3303 3373
subst 3363 3364 3358 3369 3374
spec 3310 1 3311
subst 3357 3042 3358 3375 3376
subst 3357 3358 3325 3361 3377
= 2955 1359
refl 2937
law 3380
subst 3379 106 3010 3077 3381
subst 3355 3041 3325 3378 3382
refl 2939
law 3384
subst 3354 2937 3325 3383 3385
subst 2976 3326 3237 3353 3386
subst 2976 3237 2978 3324 3387
subst 2976 2978 2940 3234 3388
mp 2941 2973 3389
intro 3390
= 3194 163
= 1 6
= 1 17
refl 5
law 3395
subst 3394 5 106 200 3396
refl 106
law 3398
subst 3393 106 5 3397 3399
subst 3392 5 106 3400 200
mp 2936 3391 3401
mp 142 200 3402
intro 3403
gen 3404
mp 109 2934 3405
intro 3406
dne 3407
intro 3408
= 125 161
= 161 1
= 161 2918
= 1 5
refl 1
law 3414
subst 3413 1 0 200 3415
+ 161 0
= 1 3417
+ 125 0
add0 125
law 3420
refl 3419
law 3422
subst 3418 3419 125 3421 3423
subst 3412 0 1 3416 3424
subst 3411 126 161 200 3425
mp 3410 200 3426
intro 3427
mp 105 3409 3428
mp 37 200 3429
intro 3430
gen 3431
mp 2926 200 3432
intro 3433
dne 3434
intro 3435
+ 144 1215
= 3437 1
+ 1215 144
= 3439 1
* 17 125
+ 3441 3241
= 1 3442
+ 3441 1
+ 1 3441
= 3444 3445
spec 15 148 200
spec 3446 147 3447
refl 2931
law 3449
subst 3443 2931 149 3448 3450
subst 3440 149 2931 3451 200
= 1 3439
+ 1215 1
+ 1 1215
= 3454 3455
spec 15 144 200
spec 3456 145 3457
refl 146
law 3459
subst 3453 146 2930 3458 3460
subst 3438 146 2931 3452 3461
mp 2932 3436 3462
intro 3463
= 1 125
refl 17
law 3466
subst 3465 17 125 200 3467
mp 142 200 3468
intro 3469
mp 2929 3464 3470
intro 3471
= 3194 5
imp 3473 86
all 3474
imp 3475 86
imp 3476 86
= 8 160
imp 3478 86
all 3479
imp 3480 86
imp 3477 3481
spec 119 125 200
spec 3482 17 3483
mp 2923 3484 200
mp 2927 3472 3485
mp 151 200 3486
intro 3487
+ 160 106
= 3489 161
+ 1217 198
+ 131 3491
+ 2937 3491
= 3492 3493
= 131 2937
= 2937 2943
imp 3496 3410
= 2943 132
= 161 5
imp 3498 3499
all 3500
spec 140 17 200
spec 3501 125 3502
spec 3497 1 3503
= 2958 2956
= 2957 2955
imp 3505 3506
* 161 95
+ 3508 1
= 3509 8
= 3508 5
imp 3510 3511
all 3512
spec 40 131 200
spec 3513 2937 3514
spec 3507 3491 3515
mp 3494 3516 200
mp 3495 3504 3517
subst 3465 17 125 3518 3467
intro 3519
+ 308 164
+ 2957 3521
= 3522 1
* 17 3489
+ 1217 3524
+ 163 6
* 125 3526
+ 308 3527
= 3528 1
* 125 3489
+ 198 3530
* 161 3526
+ 164 3532
= 3533 1
+ 198 3090
+ 147 3535
+ 2955 3521
= 1 3537
= 3537 1
+ 198 1217
+ 3325 3540
+ 164 308
+ 3327 3542
= 3543 1
+ 125 3540
+ 147 3545
+ 161 3542
+ 3241 3547
= 3548 3242
+ 161 2076
+ 164 2918
= 3550 3551
spec 3267 198 3268
spec 3552 1217 3553
refl 3546
law 3555
subst 3549 3545 3535 3554 3556
spec 3344 3540 3351
subst 3544 3546 3536 3557 3558
+ 3325 3491
+ 3327 3521
= 3561 3343
+ 1 308
= 3247 3563
spec 15 1217 200
spec 3564 198 3565
refl 3560
law 3567
subst 3562 3491 3540 3566 3568
+ 1 3521
= 3537 3570
refl 3493
law 3572
subst 3571 2937 3325 3383 3573
subst 3539 3560 3541 3569 3574
subst 3539 3541 3536 3559 3575
subst 3538 3493 3536 3576 3573
+ 147 3090
+ 198 3578
+ 164 3242
+ 3241 2076
= 3580 3581
+ 257 8
+ 257 1
+ 5 3584
= 3583 3585
all 3586
spec 34 198 200
spec 3587 147 3588
spec 3582 3090 3589
= 3533 2076
= 3532 1
+ 51 3195
* 125 3593
+ 5 163
+ 51 3595
* 161 3596
= 3597 1
+ 147 1217
+ 125 3599
spec 3263 1217 3269
* 125 3195
+ 3021 3602
* 161 3595
+ 3273 3604
= 3605 1
+ 125 3602
+ 161 3604
= 3608 2918
= 3604 1
+ 946 1217
+ 1150 308
= 3612 3563
refl 3611
law 3614
subst 3613 946 147 3286 3615
spec 3046 160 3295
subst 3610 3611 3599 3616 3617
refl 3607
law 3619
subst 3609 3602 3599 3618 3620
+ 1 3604
= 3605 3622
refl 3603
law 3624
subst 3623 3021 125 3303 3625
subst 3606 3607 3600 3621 3626
spec 3310 3195 3311
subst 3598 3603 3600 3627 3628
subst 3598 3600 3578 3601 3629
= 3532 1359
= 3526 1
+ 163 3012
= 3633 1
+ 163 5
+ 51 3635
= 3636 3010
+ 1 163
= 3206 3638
spec 15 160 200
spec 3639 1 3640
refl 3203
law 3642
subst 3637 3194 3195 3641 3643
+ 163 3010
+ 51 3206
= 3645 3646
+ 159 8
+ 159 1
+ 5 3649
= 3648 3650
all 3651
spec 34 160 200
spec 3652 51 3653
spec 3647 1 3654
subst 3634 3203 3593 3644 3655
= 3526 3206
refl 3489
law 3658
subst 3657 106 3010 3077 3659
subst 3632 3202 3593 3656 3660
refl 3530
law 3662
subst 3631 3489 3593 3661 3663
subst 3592 3594 3578 3630 3664
refl 3531
law 3666
subst 3591 3530 3578 3665 3667
subst 3534 3579 3536 3590 3668
subst 3534 3536 3493 3577 3669
+ 308 946
+ 164 1359
= 3671 3672
= 1 3526
subst 3674 3489 161 200 3659
subst 3673 161 3489 3675 200
subst 3529 3531 3493 3670 3676
+ 17 3540
+ 145 3678
= 1 3528
+ 17 198
+ 145 3681
+ 1217 3682
+ 125 164
+ 144 3684
+ 308 3685
= 3686 1
+ 1217 3681
+ 145 3688
+ 308 3684
+ 144 3690
= 3691 3098
= 3690 1
+ 17 3491
+ 125 3521
= 3695 126
refl 3694
law 3697
subst 3696 3491 3540 3566 3698
+ 308 126
+ 125 3247
= 3700 3701
+ 313 8
+ 313 1
+ 5 3704
= 3703 3705
all 3706
spec 34 1217 200
spec 3707 17 3708
spec 3702 198 3709
subst 3693 3694 3678 3699 3710
refl 3689
law 3712
subst 3692 3688 3678 3711 3713
+ 308 3098
+ 144 3247
= 3715 3716
spec 3707 145 3708
spec 3717 3681 3718
subst 3687 3689 3679 3714 3719
= 3528 3247
= 3527 1
* 17 3593
* 125 3596
= 3724 1
+ 145 198
+ 17 3726
spec 3143 198 3149
* 17 3195
+ 779 3729
* 125 3595
+ 3021 3731
= 3732 1
+ 17 3729
+ 125 3731
= 3735 126
= 3731 1
+ 67 198
+ 3022 164
= 3739 2096
refl 3738
law 3741
subst 3740 67 145 3030 3742
spec 3169 160 3170
subst 3737 3738 3726 3743 3744
refl 3734
law 3746
subst 3736 3729 3726 3745 3747
+ 1 3731
= 3732 3749
refl 3730
law 3751
subst 3750 779 17 3036 3752
subst 3733 3734 3727 3748 3753
spec 3043 3195 3049
subst 3725 3730 3727 3754 3755
subst 3725 3727 3682 3728 3756
= 3527 946
refl 3524
law 3759
subst 3758 3489 3593 3661 3760
subst 3722 3723 3682 3757 3761
refl 3525
law 3763
subst 3721 3524 3682 3762 3764
subst 3529 3683 3679 3720 3765
subst 3680 3525 3679 3766 3764
+ 2993 3540
spec 2998 3540 3005
+ 2993 3491
+ 2995 3521
= 3771 2996
refl 3770
law 3773
subst 3772 3491 3540 3566 3774
= 3522 3570
refl 3492
law 3777
subst 3776 131 2993 3081 3778
subst 3523 3770 3768 3775 3779
subst 3523 3768 3679 3769 3780
subst 3523 3679 3525 3767 3781
subst 3523 3525 3493 3677 3782
mp 3494 3520 3783
intro 3784
= 3206 160
subst 3786 5 106 3400 200
mp 3490 3785 3787
mp 142 200 3788
intro 3789
gen 3790
mp 109 2934 3791
intro 3792
dne 3793
intro 3794
= 160 1
= 160 3194
+ 160 0
= 1 3798
add0 161
law 3800
refl 3417
law 3802
subst 3799 3417 161 3801 3803
subst 3797 0 1 3416 3804
subst 3796 2918 125 200 3805
mp 2945 200 3806
intro 3807
mp 105 3795 3808
mp 37 200 3809
intro 3810
gen 3811
mp 2921 200 3812
intro 3813
dne 3814
mp 151 200 3815
intro 3816
mp 2923 3488 3817
intro 3818
dne 3819
intro 3820
intro 3821
gen 3822
gen 3823
gen 3824
gen 3825
mp 157 2917 3826
intro 3827
imp 130 86
= 132 131
= 25 125
imp 3831 86
all 3832
imp 3833 86
imp 3495 2928
imp 2927 3835
= 2918 17
imp 3837 86
all 3838
imp 3839 86
= 2937 132
= 125 5
imp 3841 3842
imp 3840 3843
all 3844
spec 137 5 200
spec 3845 17 3846
spec 3836 1 3847
= 2918 5
imp 3849 86
all 3850
imp 3851 86
imp 3852 86
= 8 161
imp 3854 86
all 3855
imp 3856 86
imp 3853 3857
spec 119 17 200
spec 3858 5 3859
mp 3829 3860 200
mp 3834 3848 3861
= 1 2957
subst 3863 131 132 200 3079
mp 3830 3862 3864
subst 3394 5 17 3865 3396
mp 37 200 3866
intro 3867
imp 2942 142
imp 2922 3869
= 3194 17
imp 3871 86
all 3872
imp 3873 86
imp 3874 3500
all 3875
spec 137 17 200
spec 3876 5 3877
spec 3870 1 3878
mp 130 3879 200
mp 133 3880 200
mp 37 200 3881
intro 3882
mp 3829 3868 3883
intro 3884
dne 3885
intro 3886
gen 3887
gen 3888
gen 3889
mp 141 3828 3890
intro 3891
* 1 6
= 3893 0
subst 3411 126 17 200 3425
intro 3895
+ 61 1
= 3897 0
+ 148 1
= 3899 0
imp 3900 104
spec 123 61 200
spec 3901 1 3902
+ 148 5
= 3904 1
* 5 95
= 1 3906
mulS 1 5
law 3908
refl 3893
law 3910
subst 3907 3893 3897 3909 3911
subst 3905 3893 0 200 3912
mp 3898 3903 3913
mp 104 3896 3914
intro 3915
+ 2957 3893
+ 2957 0
= 3917 3918
+ 1 3906
= 3920 3061
= 3906 0
imp 3921 3922
s 125
* 17 3924
+ 1 3925
= 3926 13
= 3925 5
imp 3927 3928
all 3929
spec 46 3893 200
spec 3930 0 3931
spec 3923 2957 3932
+ 3508 3906
= 3934 1
* 126 6
+ 161 5
* 3937 95
= 3938 1
* 17 6
* 125 95
= 3941 1
+ 3508 0
= 1 3943
add0 2957
law 3945
refl 3918
law 3947
subst 3944 3918 2957 3946 3948
= 1 3508
refl 2957
law 3951
subst 3950 2957 3940 200 3952
subst 3942 2957 3918 3949 3953
* 1 95
= 3938 3955
refl 3936
law 3957
subst 3956 126 17 200 3958
subst 3939 3940 3918 3954 3959
+ 61 2995
+ 1 3961
= 1 3938
* 3016 3012
+ 5 161
+ 51 17
* 3965 3966
= 3967 1
+ 1 61
+ 3969 2995
+ 5 148
+ 3971 1
+ 5 3899
= 3972 3973
spec 22 61 759
spec 3974 2995 3975
* 1 3012
+ 3977 3013
* 5 3966
* 161 3966
+ 3979 3980
= 3981 1
+ 3969 3013
+ 3971 3980
= 3984 3972
= 3980 1
+ 125 144
spec 3359 144 3360
+ 3273 203
= 3989 1
+ 161 203
= 3991 2918
spec 3284 5 3285
refl 3026
law 3994
subst 3992 3022 144 3993 3995
+ 1 203
= 3989 3997
refl 3023
law 3999
subst 3998 3021 125 3303 4000
subst 3990 3026 3987 3996 4001
spec 3310 5 3311
subst 3986 3023 3987 4002 4003
subst 3986 3987 2995 3988 4004
refl 3983
law 4006
subst 3985 3013 2995 4005 4007
+ 1 3980
= 3981 4009
= 3979 1
+ 52 61
+ 776 148
+ 1 148
= 4013 4014
refl 4012
law 4016
subst 4015 52 1 2640 4017
* 5 3010
+ 776 56
= 4019 4020
spec 71 1 200
spec 70 51 4022
spec 4021 5 4023
subst 4011 4012 3969 4018 4024
refl 3978
law 4026
subst 4010 3977 3969 4025 4027
subst 3982 3983 3970 4008 4028
* 3965 1
+ 56 1359
= 4030 4031
spec 76 125 2648
spec 4032 3012 4033
subst 3968 3978 3970 4029 4034
subst 3968 3970 3962 3976 4035
* 3016 6
* 3965 95
= 4038 4030
= 95 1
= 25 42
spec 15 5 200
spec 4041 51 4042
+ 17 51
= 1 4044
= 4044 1
+ 17 0
s 4047
= 4048 106
add0 5
law 4050
refl 3064
law 4052
subst 4049 3063 5 4051 4053
addS 5 0
law 4055
subst 4046 3064 6 4054 4056
refl 3058
law 4058
subst 4045 3058 6 4057 4059
subst 4040 3058 3012 4043 4060
refl 4037
law 4062
subst 4039 6 3012 4061 4063
spec 3359 1 3360
subst 3956 126 3016 4065 3958
subst 3939 4037 3964 4064 4066
subst 3939 3964 3962 4036 4067
subst 3963 3936 3962 4068 3958
+ 2995 3969
+ 1215 161
+ 4071 3971
= 4072 1
+ 61 125
+ 1 4074
+ 144 4075
+ 148 161
+ 5 4077
+ 1215 4078
= 4079 1
+ 144 4074
+ 1 4081
+ 1215 4077
+ 5 4083
= 4084 8
+ 1215 3899
+ 148 3454
= 4086 4087
+ 1217 8
+ 5 1953
= 4089 4090
all 4091
spec 34 144 200
spec 4092 61 4093
spec 4088 125 4094
refl 4082
law 4096
subst 4085 4081 3961 4095 4097
+ 5 3454
= 3001 4099
spec 4092 1 4093
spec 4100 4074 4101
subst 4080 4082 3962 4098 4102
+ 125 3969
+ 144 4104
+ 161 3971
+ 1215 4106
= 4107 3454
= 4106 1
+ 125 61
+ 1 4110
+ 161 148
+ 5 4112
= 4113 8
spec 3359 61 3360
refl 4111
law 4116
subst 4114 4110 4074 4115 4117
spec 3267 1 3268
spec 3146 61 4119
subst 4109 4111 4075 4118 4120
refl 4105
law 4122
subst 4108 4104 4075 4121 4123
+ 4071 1
+ 1215 2918
= 4125 4126
+ 1217 5
+ 4128 1
= 4129 4089
all 4130
spec 23 144 200
spec 4131 125 4132
spec 4127 3969 4133
subst 4073 4105 4076 4124 4134
subst 4073 4076 3962 4103 4135
+ 2995 3893
+ 4071 3906
= 4138 4125
= 3906 1
= 3906 56
subst 4141 6 3012 4061 3911
subst 4140 3977 3969 4025 4142
refl 4137
law 4144
subst 4139 3893 3969 4143 4145
= 3934 3920
= 3508 1
= 3508 1359
subst 4149 6 3012 4061 3952
subst 4148 3013 2995 4005 4150
refl 3917
law 4152
subst 4147 2957 2995 4151 4153
subst 3935 4137 4070 4146 4154
subst 3935 4070 3962 4136 4155
subst 3935 3962 3936 4069 4156
subst 3935 3936 3918 3960 4157
mp 3919 3933 4158
mp 3894 3916 4159
mp 142 200 4160
intro 4161
gen 4162
mp 129 200 4163
intro 4164
dne 4165
intro 4166
intro 4167
gen 4168
gen 4169
gen 4170
mp 138 3892 4171
intro 4172
+ 5 106
= 4174 0
= 106 0
imp 4175 4176
imp 122 4177
all 4178
= 3061 0
= 0 0
imp 4180 4181
ind 122
refl 0
law 4184
intro 4185
mp 4182 4183 4186
= 9 0
nz 8
law 4189
s 18
= 4191 1
+ 17 6
= 1 4193
addS 5 1
law 4195
refl 4174
law 4197
subst 4194 4174 9 4196 4198
subst 4192 4174 0 200 4199
mp 4188 4190 4200
intro 4201
dne 4202
intro 4203
intro 4204
gen 4205
mp 4179 4187 4206
gen 4207
mp 124 4173 4208
intro 4209
= 96 5
imp 4211 86
all 4212
imp 4213 86
imp 4214 86
= 8 95
imp 4216 86
all 4217
imp 4218 86
imp 4215 4219
all 4220
imp 119 4221
all 4222
imp 89 86
imp 121 86
all 4225
imp 4226 86
imp 4224 4227
all 4228
ind 119
spec 89 1 200
mp 89 200 4231
intro 4232
dne 4233
intro 4234
gen 4235
mp 4229 4230 4236
= 25 3924
imp 4238 86
all 4239
imp 4240 86
s 161
= 8 4242
imp 4243 86
all 4244
imp 4245 86
= 8 125
imp 4247 86
all 4248
imp 4249 86
spec 102 1 200
spec 101 17 4251
= 126 5
imp 4253 86
all 4254
imp 4255 86
imp 4256 86
spec 3858 1 200
+ 3924 1
= 4259 17
imp 4260 86
all 4261
imp 4262 86
+ 4242 1
= 4264 5
imp 4265 86
all 4266
imp 4267 86
= 4264 6
imp 4269 86
all 4270
imp 4271 86
imp 3852 4272
spec 102 17 200
spec 4273 1 4274
mp 4256 4275 200
subst 4268 106 5 3397 4276
mp 4263 200 4277
intro 4278
mp 4257 4258 4279
mp 4250 4252 4280
subst 4246 106 5 3397 4281
mp 4241 200 4282
intro 4283
gen 4284
mp 109 2934 4285
intro 4286
dne 4287
mp 4219 200 4288
intro 4289
= 8 3924
imp 4291 86
all 4292
imp 4293 86
spec 89 6 200
subst 4294 0 1 3416 4295
mp 4219 200 4296
intro 4297
mp 105 4290 4298
intro 4299
dne 4300
intro 4301
gen 4302
intro 4303
gen 4304
mp 4223 4237 4305
mp 120 4210 4306
intro 4307
imp 4176 86
= 6 106
imp 4310 86
all 4311
imp 4312 86
imp 4309 4313
imp 111 4314
all 4315
imp 4181 86
= 0 106
imp 4318 86
all 4319
imp 4320 86
imp 4317 4321
ind 111
mp 4181 200 4185
intro 4324
dne 4325
intro 4326
mp 4322 4323 4327
= 106 106
spec 4311 1 200
mp 4329 4330 3399
intro 4331
intro 4332
intro 4333
gen 4334
mp 4316 4328 4335
mp 112 4308 4336
intro 4337
= 4259 95
imp 4339 86
all 4340
imp 4341 86
spec 4340 1 200
+ 3924 5
= 4344 106
= 1 944
refl 25
law 4347
subst 4346 25 5 200 4348
subst 3394 5 25 4349 3396
= 4344 1
+ 51 42
s 25
s 944
= 1 4354
= 4354 1
+ 42 51
+ 5 125
+ 4358 51
= 4359 1
+ 1 3966
+ 5 3010
+ 51 8
= 4362 4363
spec 34 1 200
spec 33 51 4365
spec 4364 17 4366
+ 1 4044
+ 125 51
+ 5 4369
= 4370 8
spec 3017 51 3018
refl 4368
law 4373
subst 4371 4044 3966 4372 4374
+ 4358 1
= 4376 2130
spec 22 17 759
spec 4377 51 4378
subst 4360 4368 4361 4375 4379
subst 4360 4361 4352 4367 4380
s 42
= 1 4359
+ 42 0
s 4384
+ 4358 0
s 4386
= 4387 106
add0 42
law 4389
refl 4385
law 4391
subst 4388 4384 42 4390 4392
addS 42 0
law 4394
subst 4360 4385 4382 4393 4395
refl 4357
law 4397
subst 4383 4357 4382 4396 4398
= 4354 106
spec 3017 1 3018
refl 4353
law 4402
subst 4400 25 42 4401 4403
subst 4356 4382 4357 4399 4404
subst 4356 4357 4352 4381 4405
subst 4355 4353 4352 4406 4403
+ 3966 1
+ 51 125
+ 4409 5
= 4410 1
+ 51 25
+ 51 944
= 4413 3010
refl 4412
law 4415
subst 4414 25 42 4401 4416
+ 4409 1
+ 51 126
= 4418 4419
+ 3012 1
= 4421 4363
all 4422
spec 23 51 200
spec 4423 17 4424
spec 4420 1 4425
subst 4411 4412 4352 4417 4426
= 4344 13
= 3924 1
= 1 4369
= 4369 1
s 3419
= 4432 106
add0 17
law 4434
refl 4048
law 4436
subst 4433 4047 17 4435 4437
addS 17 0
law 4439
subst 4431 4048 95 4438 4440
refl 4044
law 4442
subst 4430 4044 95 4441 4443
subst 4429 4044 3966 4372 4444
refl 96
law 4446
subst 4428 95 3966 4445 4447
subst 4351 4408 4352 4427 4448
subst 4351 4352 4353 4407 4449
subst 4345 25 5 4350 4450
mp 97 4343 4451
intro 4452
mp 4342 200 4453
intro 4454
gen 4455
mp 93 200 4456
intro 4457
dne 4458
intro 4459
gen 4460
gen 4461
mp 103 4338 4462
intro 4463
spec 87 1 200
spec 3 1 200
mp 3 4465 4466
intro 4467
gen 4468
mp 90 4464 4469
intro 4470
* 66 106
* 17 132
= 4472 4473
imp 81 4474
all 4475
* 56 0
* 5 1498
= 4477 4478
ind 81
* 66 0
= 4481 1
= 0 1
* 5 0
* 17 0
= 4485 67
= 1 4484
mul0 1
law 4488
refl 1498
law 4490
subst 4487 1498 0 4489 4491
refl 4484
law 4493
subst 4486 0 1498 4492 4494
= 1 4485
mul0 5
law 4497
subst 4496 4484 0 4498 4494
subst 4483 4484 4478 4495 4499
mul0 56
law 4501
subst 4482 0 4478 4500 4502
mp 4479 4480 4503
* 125 17
* 4505 6
= 4506 1
+ 79 66
* 4505 5
+ 4509 4505
= 4510 1
+ 80 66
* 125 66
+ 4513 4505
= 4514 1
+ 56 5
* 17 4516
+ 66 17
* 125 4518
= 4519 946
= 1 3940
mulS 5 1
law 4522
refl 132
law 4524
subst 4521 132 4516 4523 4525
refl 4517
law 4527
subst 4520 4516 132 4526 4528
= 1 4519
+ 66 1
* 125 4531
+ 4513 946
= 4532 4533
spec 3047 56 3048
spec 4534 5 4535
subst 4530 4517 4512 4536 4528
subst 4515 4517 4473 4529 4537
+ 1 4505
= 4510 4539
refl 4508
law 4541
subst 4540 79 80 200 4542
subst 4511 4512 4473 4538 4543
mulS 66 1
law 4545
subst 4507 4508 4473 4544 4546
intro 4547
gen 4548
mp 4476 4504 4549
gen 4550
gen 4551
mp 84 4471 4552
intro 4553
+ 125 17
* 4555 5
= 4556 1
* 1 18
* 5 4555
= 4559 1
+ 145 61
+ 144 148
= 4562 1
+ 67 61
+ 3022 148
+ 3022 1
= 4565 4566
spec 63 1 200
spec 62 5 4568
refl 4564
law 4570
subst 4567 61 56 4569 4571
= 4562 4014
spec 62 17 4568
refl 4561
law 4575
subst 4573 145 67 4574 4576
subst 4563 4564 74 4572 4577
* 5 126
+ 144 56
= 4579 4580
spec 70 17 4022
spec 4581 5 4582
subst 4560 4561 74 4578 4583
* 4555 1
* 1 4555
= 4585 4586
spec 63 18 200
spec 4587 1 4588
subst 4557 4558 74 4584 4589
gen 4590
gen 4591
gen 4592
mp 78 4554 4593
intro 4594
* 17 4174
+ 66 131
= 4596 4597
imp 69 4598
all 4599
* 5 3061
+ 56 4484
= 4601 4602
ind 69
* 17 3063
= 4605 1
= 66 1
+ 56 0
+ 66 0
= 4609 4531
refl 4608
law 4611
subst 4610 0 4484 4499 4612
= 1 4609
add0 56
law 4615
subst 4614 4608 56 4616 4612
subst 4607 4608 4602 4613 4617
= 4605 67
refl 4601
law 4620
subst 4619 3061 1 3067 4621
subst 4606 56 4602 4618 4622
mp 4603 4604 4623
* 125 4193
= 4625 1
* 17 9
* 125 4191
= 4628 1
+ 65 17
* 125 18
+ 4631 125
= 4632 1
+ 68 17
+ 4505 3022
+ 4635 125
= 4636 1
+ 67 17
+ 66 4638
+ 3022 125
+ 4505 4640
+ 4505 1
= 4641 4642
mulS 17 1
law 4644
subst 3863 131 4638 4645 3079
refl 4639
law 4647
subst 4643 4638 131 4646 4648
+ 4635 1
+ 4505 4566
= 4650 4651
+ 197 5
+ 4653 1
+ 197 8
= 4654 4655
all 4656
spec 23 66 200
spec 4657 67 4658
spec 4652 17 4659
subst 4637 4639 4597 4649 4660
= 4632 3016
refl 4630
law 4663
subst 4662 65 68 200 4664
subst 4633 4634 4597 4661 4665
mulS 17 8
law 4667
subst 4629 4630 4597 4666 4668
= 4625 946
refl 4596
law 4671
subst 4670 4174 9 4196 4672
subst 4626 4627 4597 4669 4673
intro 4674
gen 4675
mp 4600 4624 4676
gen 4677
gen 4678
mp 72 4595 4679
intro 4680
* 106 5
= 132 4682
imp 62 4683
all 4684
= 1498 48
ind 62
= 4484 1
* 0 5
= 1 4689
spec 49 1 200
refl 48
law 4692
subst 4690 48 0 4691 4693
subst 4688 0 48 4694 4489
mp 4686 4687 4695
= 3940 1
= 4518 1
+ 61 5
* 6 17
= 1 4700
spec 59 1 200
spec 58 5 4702
refl 4682
law 4704
subst 4701 4682 4699 4703 4705
= 4518 42
refl 4516
law 4708
subst 4707 56 61 200 4709
subst 4698 4699 4682 4706 4710
subst 4697 4516 4682 4711 4523
intro 4712
gen 4713
mp 4685 4696 4714
gen 4715
mp 64 4681 4716
intro 4717
* 6 106
+ 132 106
= 4719 4720
imp 58 4721
all 4722
* 106 0
+ 1498 0
= 4724 4725
ind 58
* 6 0
= 4728 1
+ 4484 0
= 1 4730
add0 1498
law 4732
refl 4725
law 4734
subst 4731 4725 1498 4733 4735
subst 4483 1498 4725 4736 4492
mul0 106
law 4738
subst 4729 0 4725 4737 4739
mp 4726 4727 4740
* 95 6
= 4742 1
+ 55 6
* 95 5
+ 4745 95
= 4746 1
+ 57 6
+ 66 5
+ 4749 95
= 4750 1
+ 57 5
s 4752
+ 4749 17
s 4754
= 4755 1
+ 4516 1
s 4757
+ 4518 5
s 4759
= 4760 1
+ 4516 106
+ 4518 6
+ 1 6
= 4763 4764
refl 4762
law 4766
subst 4765 4516 132 4526 4767
= 1 4763
addS 4516 1
law 4770
subst 4769 4762 4758 4771 4767
subst 4761 4762 4720 4768 4772
= 4755 106
+ 4749 1
+ 4531 5
= 4775 4776
+ 4505 5
+ 4778 1
+ 4642 5
= 4779 4780
all 4781
spec 29 56 200
spec 4782 1 4783
spec 4777 5 4784
refl 4753
law 4786
subst 4774 4752 4757 4785 4787
subst 4756 4758 4720 4773 4788
addS 57 5
law 4790
subst 4751 4753 4720 4789 4791
+ 1 95
= 4746 4793
refl 4744
law 4795
subst 4794 55 57 200 4796
subst 4747 4748 4720 4792 4797
mulS 6 1
law 4799
subst 4743 4744 4720 4798 4800
intro 4801
gen 4802
mp 4723 4741 4803
gen 4804
mp 60 4718 4805
intro 4806
= 776 1
+ 1498 1
+ 4484 5
= 4810 1
= 4810 13
refl 4809
law 4813
subst 4812 1498 0 4489 4814
subst 4811 2 1 4466 4815
mulS 1 0
law 4817
subst 4808 4809 1 4816 4818
gen 4819
mp 54 4807 4820
intro 4821
* 0 106
= 4823 0
imp 49 4824
all 4825
* 0 0
= 4827 0
ind 49
mul0 0
law 4830
mp 4828 4829 4831
* 0 6
= 4833 1
+ 48 0
+ 4689 0
= 4836 1
add0 48
law 4838
subst 4837 48 0 200 4839
mulS 0 1
law 4841
subst 4834 4835 0 4840 4842
intro 4843
gen 4844
mp 4826 4832 4845
mp 50 4822 4846
intro 4847
= 126 25
imp 4849 142
= 2918 8
imp 4851 3499
all 4852
spec 40 17 200
spec 4853 5 4854
spec 4850 1 4855
= 944 1
= 4358 1
spec 14 5 3056
subst 4858 13 8 4859 200
subst 4857 42 8 4860 4401
mp 36 4856 4861
intro 4862
gen 4863
gen 4864
gen 4865
mp 47 4848 4866
intro 4867
+ 17 106
= 4869 4174
imp 4870 37
imp 38 4871
all 4872
= 3063 3061
imp 4874 151
ind 38
= 17 1
= 4047 1
subst 4878 3061 1 3067 200
= 1 4047
refl 3063
law 4881
subst 4880 3063 5 4051 4882
subst 4877 3063 1 4879 4883
intro 4884
mp 4875 4876 4885
= 4353 9
inj 25 8
law 4888
+ 125 6
= 4890 1
subst 4891 4174 9 4196 200
= 1 4890
addS 17 1
law 4894
refl 4869
law 4896
subst 4893 4869 4353 4895 4897
subst 4356 4869 9 4892 4898
mp 4887 4889 4899
mp 36 200 4900
intro 4901
intro 4902
gen 4903
mp 4873 4886 4904
gen 4905
gen 4906
mp 41 4868 4907
intro 4908
+ 125 18
= 4910 1
+ 4555 5
= 4912 1
+ 5 17
+ 4914 1
+ 17 125
+ 4916 1
+ 17 126
= 4917 4918
spec 2473 17 2474
spec 4919 1 4920
= 4912 13
spec 3017 5 3018
refl 19
law 4924
subst 4922 18 4914 4923 4925
subst 4913 4915 31 4921 4926
= 1 4912
+ 4555 1
+ 125 25
= 4929 4930
+ 3937 1
= 4932 3144
all 4933
spec 23 17 200
spec 4934 5 4935
spec 4931 1 4936
subst 4928 19 20 4937 4925
subst 4911 19 31 4927 4938
gen 4939
gen 4940
gen 4941
mp 35 4909 4942
intro 4943
+ 17 13
+ 944 17
= 1 4946
spec 4934 1 4935
spec 2472 5 4948
refl 26
law 4950
subst 4947 26 4945 4949 4951
= 4910 126
spec 4041 1 4042
refl 20
law 4955
subst 4953 8 13 4954 4956
subst 4911 4945 26 4952 4957
subst 4913 20 26 4958 4937
gen 4959
gen 4960
gen 4961
mp 30 4944 4962
intro 4963
+ 18 106
+ 17 4174
= 4965 4966
imp 21 4967
all 4968
+ 8 0
+ 5 3061
= 4970 4971
ind 21
+ 18 0
= 4974 1
= 18 25
= 1 3063
refl 3061
law 4978
subst 4977 3061 1 3067 4979
refl 8
law 4981
subst 4976 1 3061 4980 4982
add0 8
law 4984
subst 4975 8 4971 4983 4985
mp 4972 4973 4986
+ 4555 6
= 4988 1
s 19
s 4912
= 4991 1
s 20
s 4910
= 4994 1
+ 17 9
+ 125 4191
= 4997 126
refl 4996
law 4999
subst 4998 9 4174 4199 5000
= 1 4997
addS 17 8
law 5003
subst 5002 4996 4993 5004 5000
subst 4995 4996 4966 5001 5005
= 4991 106
refl 4990
law 5008
subst 5007 19 20 200 5009
subst 4992 4993 4966 5006 5010
addS 18 1
law 5012
subst 4989 4990 4966 5011 5013
intro 5014
gen 5015
mp 4969 4987 5016
gen 5017
gen 5018
mp 24 4964 5019
intro 5020
+ 106 5
= 4174 5022
imp 14 5023
all 5024
= 3061 2
ind 14
= 3063 1
+ 0 5
= 1 5029
refl 2
law 5031
subst 5030 2 1 4466 5032
subst 5028 1 2 5033 3067
mp 5026 5027 5034
= 4193 1
s 13
+ 6 17
= 1 5038
spec 11 1 200
spec 10 5 5040
refl 5022
law 5042
subst 5039 5022 5037 5041 5043
= 4191 106
refl 9
law 5046
subst 5045 8 13 200 5047
subst 4192 5037 5022 5044 5048
subst 5036 9 5022 5049 4196
intro 5050
gen 5051
mp 5025 5035 5052
gen 5053
mp 16 5021 5054
intro 5055
+ 6 106
s 4174
= 5057 5058
imp 10 5059
all 5060
+ 106 0
= 5062 3062
ind 10
+ 6 0
= 5065 1
subst 4310 1 3061 4980 3399
add0 106
law 5068
subst 5066 106 3062 5067 5069
mp 5063 5064 5070
+ 95 6
= 5072 1
s 7
+ 95 5
s 5075
= 5076 1
s 9
s 4191
= 5079 106
refl 5078
law 5081
subst 5080 9 4174 4199 5082
= 5076 106
refl 5074
law 5085
subst 5084 7 9 200 5086
subst 5077 5078 5058 5083 5087
addS 6 1
law 5089
subst 5073 5074 5058 5088 5090
intro 5091
gen 5092
mp 5061 5071 5093
gen 5094
mp 12 5056 5095
intro 5096
+ 0 106
= 5098 106
imp 3 5099
all 5100
+ 0 0
= 5102 0
ind 3
add0 0
law 5105
mp 5103 5104 5106
+ 0 6
= 5108 1
s 2
s 5029
= 5111 106
refl 5110
law 5113
subst 5112 2 1 200 5114
addS 0 1
law 5116
subst 5109 5110 106 5115 5117
intro 5118
gen 5119
mp 5101 5107 5120
mp 4 5097 5121"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 + (n9 + ((((n3 * n4) + (n2 * n5)) * n6) + (((n2 * n4) + (n3 * n5)) * n7)))) = (n1 + (n8 + ((((n2 * n4) + (n3 * n5)) * n6) + (((n3 * n4) + (n2 * n5)) * n7))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + (n1 + ((n3 * n10) + (n2 * n11)))) = (n9 + (n0 + ((n2 * n10) + (n3 * n11))))) → False)) → False) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 + (n9 + ((((n3 * n4) + (n2 * n5)) * n6) + (((n2 * n4) + (n3 * n5)) * n7)))) = (n1 + (n8 + ((((n2 * n4) + (n3 * n5)) * n6) + (((n3 * n4) + (n2 * n5)) * n7))))) → (∃ n10 : Nat, (∃ n11 : Nat, ((n8 + (n1 + ((n3 * n10) + (n2 * n11)))) = (n9 + (n0 + ((n2 * n10) + (n3 * n11)))))))))))))))))) :=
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
