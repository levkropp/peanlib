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
v n4
v n3
+ 1 2
v n2
v n1
* 4 5
v n0
* 2 7
+ 6 8
+ 3 9
+ 0 10
+ 0 4
* 2 5
* 4 7
+ 13 14
+ 12 15
+ 1 16
= 11 17
bot
imp 18 19
all 20
imp 21 19
imp 22 19
all 23
imp 24 19
all 25
all 26
all 27
all 28"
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
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 25 5
imp 85 80
all 86
imp 87 80
s 17
+ 89 1
= 90 6
imp 91 80
all 92
imp 93 80
imp 88 94
all 95
all 96
= 1 0
imp 98 80
s 1
= 5 100
imp 101 80
all 102
imp 103 80
imp 99 104
all 105
imp 88 80
= 8 17
imp 108 80
all 109
imp 110 80
imp 107 111
all 112
all 113
= 8 0
imp 115 98
all 116
all 117
v n3
+ 119 1
= 120 17
imp 121 80
all 122
imp 123 80
* 17 100
* 5 100
= 125 126
imp 127 37
imp 124 128
all 129
all 130
all 131
all 128
all 133
all 134
= 119 17
imp 136 80
* 5 119
* 1 17
+ 138 139
* 1 119
* 5 17
+ 141 142
= 140 143
= 5 1
imp 144 145
imp 137 146
all 147
all 148
all 149
all 150
v n4
+ 119 17
* 5 51
+ 154 67
+ 153 155
+ 152 156
+ 152 5
* 17 51
+ 159 56
+ 158 160
+ 119 161
= 157 162
imp 163 80
all 164
imp 165 80
v n5
+ 152 119
* 119 1
+ 66 169
+ 168 170
+ 167 171
+ 167 17
* 119 5
+ 174 67
+ 173 175
+ 152 176
= 172 177
imp 178 80
all 179
imp 180 80
imp 181 80
hyp
spec 182 51 183
* 5 0
+ 52 185
+ 18 186
+ 119 187
* 1 0
+ 154 189
+ 120 190
+ 17 191
= 188 192
spec 164 0 183
* 17 0
+ 154 195
+ 153 196
+ 152 197
= 198 1
+ 17 119
+ 5 200
+ 1 201
+ 159 185
+ 158 203
+ 119 204
= 1 205
= 205 1
+ 5 119
+ 1 208
+ 17 209
+ 17 152
+ 5 211
+ 119 212
= 213 1
+ 17 208
+ 1 215
+ 119 211
+ 5 217
= 218 8
+ 119 25
+ 17 120
= 220 221
+ 152 8
+ 152 1
+ 5 224
= 223 225
all 226
spec 34 17 183
spec 227 5 228
spec 222 119 229
refl 216
law 231
subst 219 215 201 230 232
+ 119 8
+ 5 120
= 234 235
spec 227 1 228
spec 236 208 237
subst 214 216 202 233 238
= 205 120
= 204 1
+ 1 119
+ 242 5
+ 5 152
+ 244 17
= 245 1
+ 119 5
+ 1 247
+ 152 17
+ 5 249
= 250 8
+ 1 152
= 224 252
spec 15 119 183
spec 253 5 254
refl 248
law 256
subst 251 247 208 255 257
+ 244 1
= 259 225
spec 23 1 183
spec 22 119 261
spec 260 5 262
subst 246 248 209 258 263
+ 242 190
+ 244 203
= 266 259
= 203 1
+ 5 0
add0 5
law 270
+ 5 189
+ 17 185
= 273 25
mul0 1
law 275
refl 272
law 277
subst 274 189 0 276 278
+ 1 185
= 203 280
spec 53 5 183
refl 190
law 283
subst 281 154 5 282 284
subst 268 272 269 279 285
subst 268 269 5 271 286
refl 265
law 288
subst 267 190 5 287 289
+ 1 203
= 204 291
spec 253 1 254
refl 191
law 294
subst 292 120 242 293 295
subst 241 265 243 290 296
subst 241 243 209 264 297
refl 192
law 299
subst 240 191 209 298 300
subst 207 210 202 239 301
subst 206 192 202 302 300
+ 5 17
+ 1 304
+ 119 305
+ 152 201
= 307 1
+ 119 304
+ 1 309
+ 152 200
+ 5 311
= 312 8
= 311 1
+ 5 153
+ 17 168
= 316 25
spec 253 17 254
refl 315
law 319
subst 317 153 200 318 320
+ 152 25
+ 17 224
= 322 323
+ 167 8
+ 167 1
+ 5 326
= 325 327
all 328
spec 34 119 183
spec 329 5 330
spec 324 17 331
subst 314 315 201 321 332
refl 310
law 334
subst 313 309 201 333 335
spec 329 1 330
spec 226 304 337
subst 308 310 202 336 338
= 198 224
= 197 1
+ 304 1
+ 200 5
= 343 1
+ 5 42
all 236
spec 34 5 183
spec 346 1 347
spec 32 17 348
+ 17 247
= 350 25
= 120 242
spec 15 17 183
spec 352 1 353
refl 31
law 355
subst 351 25 42 354 356
+ 200 1
= 358 221
+ 247 1
= 360 234
all 361
spec 23 5 183
spec 362 17 363
spec 359 1 364
subst 344 31 345 357 365
subst 344 345 305 349 366
+ 304 186
+ 200 196
= 369 358
= 196 1
+ 1 0
add0 1
law 373
+ 5 195
= 375 8
mul0 5
law 377
refl 280
law 379
subst 376 185 0 378 380
+ 1 195
= 196 382
spec 53 1 183
refl 186
law 385
subst 383 52 1 384 386
subst 371 280 372 381 387
subst 371 372 1 374 388
refl 368
law 390
subst 370 186 1 389 391
+ 1 196
= 197 393
spec 352 5 353
refl 187
law 396
subst 394 18 304 395 397
subst 341 368 342 392 398
subst 341 342 305 367 399
refl 188
law 401
subst 340 187 305 400 402
subst 199 306 202 339 403
subst 199 202 192 303 404
mp 193 194 405
intro 406
mp 166 184 407
intro 408
gen 409
gen 410
gen 411
gen 412
intro 413
= 224 119
imp 415 80
all 416
imp 417 80
imp 418 80
= 120 152
imp 420 80
all 421
imp 422 80
= 17 119
imp 424 80
+ 139 138
+ 142 141
= 426 427
spec 105 1 183
mp 99 429 183
+ 152 100
= 431 167
* 119 100
* 17 152
* 119 152
+ 434 435
+ 433 436
+ 125 436
= 437 438
= 433 125
* 152 100
= 441 433
= 152 119
imp 442 443
* 167 100
= 445 126
= 167 5
imp 446 447
all 448
spec 134 119 183
spec 449 17 450
spec 444 1 451
* 152 6
+ 453 1
* 119 6
+ 455 1
= 454 456
= 453 455
imp 457 458
* 167 89
+ 460 1
= 461 8
= 460 5
imp 462 463
all 464
spec 40 433 183
spec 465 125 466
spec 459 436 467
mp 439 468 183
mp 440 452 469
intro 470
* 119 167
* 152 167
+ 472 473
+ 453 474
= 475 1
* 119 431
+ 434 477
+ 167 6
* 152 479
+ 472 480
= 481 1
* 17 431
+ 435 483
* 119 479
+ 473 485
= 486 1
+ 17 436
+ 139 488
+ 455 474
= 1 490
= 490 1
+ 139 17
+ 493 436
+ 138 119
+ 495 1
+ 138 120
= 496 497
+ 434 5
+ 499 1
+ 434 8
= 500 501
all 502
spec 23 139 183
spec 503 17 504
spec 498 436 505
+ 1 474
= 490 507
= 455 1
+ 51 1
* 17 510
+ 51 5
* 119 512
= 513 1
+ 17 139
spec 352 139 353
+ 159 67
* 119 51
+ 518 174
= 519 1
+ 17 67
+ 119 174
= 522 120
= 169 141
spec 63 17 183
spec 524 1 525
refl 521
law 527
subst 523 67 139 526 528
+ 1 174
= 519 530
spec 53 17 183
refl 517
law 533
subst 531 159 17 532 534
subst 520 521 515 529 535
* 119 510
+ 518 169
= 537 538
* 152 8
* 152 5
* 152 1
+ 541 542
= 540 543
all 544
spec 71 17 183
spec 545 51 546
spec 539 1 547
subst 514 517 515 536 548
subst 514 515 493 516 549
= 455 169
= 6 1
+ 1 51
spec 15 1 183
spec 14 51 554
+ 5 51
= 1 556
= 556 1
s 372
s 269
= 560 100
refl 559
law 562
subst 561 372 1 374 563
addS 1 0
law 565
subst 558 559 100 564 566
refl 553
law 568
subst 557 553 100 567 569
subst 552 553 510 555 570
refl 125
law 572
subst 551 100 510 571 573
subst 509 511 493 550 574
refl 438
law 576
subst 508 125 493 575 577
subst 492 494 489 506 578
subst 491 438 489 579 577
+ 17 434
+ 139 581
+ 435 582
+ 119 472
+ 138 584
+ 473 585
= 586 1
+ 435 581
+ 139 588
+ 473 584
+ 138 590
+ 138 1
= 591 592
= 590 1
+ 435 434
+ 17 595
+ 473 472
+ 119 597
= 598 120
+ 473 1
+ 1 473
= 600 601
spec 15 435 183
spec 602 434 603
refl 596
law 605
subst 599 595 436 604 606
+ 473 120
+ 119 600
= 608 609
v n6
* 167 611
+ 612 8
+ 612 1
+ 5 614
= 613 615
all 616
spec 34 435 183
spec 617 17 618
spec 610 434 619
subst 594 596 488 607 620
refl 589
law 622
subst 593 588 488 621 623
+ 473 592
+ 138 600
= 625 626
spec 617 139 618
spec 627 581 628
subst 587 589 489 624 629
= 486 600
= 485 1
+ 51 252
* 17 633
+ 5 167
+ 51 635
* 119 636
= 637 1
+ 139 434
+ 17 639
+ 119 592
= 641 497
spec 227 139 228
spec 642 434 643
* 17 252
+ 159 645
* 119 635
+ 518 647
= 648 1
+ 17 645
+ 119 647
= 651 120
= 647 1
+ 67 434
+ 174 472
+ 1 472
= 655 656
refl 654
law 658
subst 657 67 139 526 659
* 119 8
+ 174 169
= 661 662
spec 545 1 546
spec 663 152 664
subst 653 654 639 660 665
refl 650
law 667
subst 652 645 639 666 668
+ 1 647
= 648 670
refl 646
law 672
subst 671 159 17 532 673
subst 649 650 640 669 674
spec 539 252 547
subst 638 646 640 675 676
subst 638 640 582 644 677
= 485 169
= 479 1
+ 152 510
+ 167 512
= 682 1
+ 51 224
+ 167 5
+ 51 685
= 686 510
+ 1 167
= 326 688
spec 15 152 183
spec 689 1 690
refl 684
law 692
subst 687 224 252 691 693
+ 167 510
+ 51 326
= 695 696
+ 611 8
+ 611 1
+ 5 699
= 698 700
all 701
spec 34 152 183
spec 702 51 703
spec 697 1 704
subst 683 684 633 694 705
= 479 326
refl 431
law 708
subst 707 100 510 571 709
subst 680 681 633 706 710
refl 483
law 712
subst 679 431 633 711 713
subst 632 634 582 678 714
refl 484
law 716
subst 631 483 582 715 717
subst 487 583 489 630 718
subst 487 489 438 580 719
+ 472 542
+ 473 169
= 721 722
= 1 479
subst 724 431 167 183 709
subst 723 167 431 725 183
subst 482 484 438 720 726
+ 119 435
+ 434 728
+ 141 729
= 1 481
+ 141 728
+ 434 732
* 5 152
+ 734 1
+ 472 735
+ 472 1
+ 734 737
= 736 738
* 152 611
+ 740 8
+ 740 1
+ 5 742
= 741 743
all 744
spec 34 434 183
spec 745 141 746
spec 739 728 747
= 481 737
= 480 1
* 119 633
* 152 636
= 752 1
+ 141 435
+ 119 754
+ 152 735
+ 734 224
= 756 757
spec 329 141 330
spec 758 435 759
* 119 252
+ 518 761
* 152 51
* 152 635
+ 763 764
= 765 1
+ 119 761
+ 152 764
= 768 224
= 764 1
+ 169 435
+ 541 473
= 772 601
* 1 152
= 542 774
spec 63 119 183
spec 775 1 776
refl 771
law 778
subst 773 169 141 777 779
* 167 8
* 167 5
* 167 1
+ 782 783
= 781 784
all 785
spec 71 119 183
spec 786 1 787
spec 544 152 788
subst 770 771 754 780 789
refl 767
law 791
subst 769 761 754 790 792
+ 1 764
= 765 794
spec 53 119 183
refl 762
law 797
subst 795 518 119 796 798
subst 766 767 755 793 799
* 152 510
+ 763 542
= 801 802
spec 786 51 787
spec 803 252 804
subst 753 762 755 800 805
subst 753 755 732 760 806
= 480 542
refl 477
law 809
subst 808 431 633 711 810
subst 750 751 732 807 811
refl 478
law 813
subst 749 477 732 812 814
subst 482 733 730 748 815
subst 731 478 730 816 814
+ 141 119
+ 818 436
+ 734 152
+ 820 474
= 821 1
+ 119 436
+ 141 823
+ 152 474
+ 734 825
= 826 735
+ 152 737
+ 472 224
= 828 829
spec 329 434 330
spec 830 435 831
refl 824
law 833
subst 827 823 729 832 834
+ 820 1
= 836 757
* 17 167
+ 838 5
+ 839 1
+ 838 8
= 840 841
all 842
spec 23 141 183
spec 843 119 844
spec 837 436 845
subst 822 824 730 835 846
= 475 507
= 453 1
* 152 512
= 850 1
+ 119 141
spec 253 141 254
+ 763 541
= 854 1
+ 119 169
+ 152 541
= 857 224
refl 856
law 859
subst 858 169 141 777 860
+ 1 541
= 854 862
refl 538
law 864
subst 863 518 119 796 865
subst 855 856 852 861 866
spec 803 1 804
subst 851 538 852 867 868
subst 851 852 818 853 869
= 453 542
refl 433
law 872
subst 871 100 510 571 873
subst 849 537 818 870 874
refl 437
law 876
subst 848 433 818 875 877
subst 476 819 730 847 878
subst 476 730 478 817 879
subst 476 478 438 727 880
mp 439 471 881
intro 882
= 326 611
= 1 6
= 1 17
refl 5
law 887
subst 886 5 100 183 888
refl 100
law 890
subst 885 100 5 889 891
subst 884 5 100 892 183
mp 432 883 893
mp 136 183 894
intro 895
gen 896
mp 103 430 897
intro 898
dne 899
intro 900
= 119 152
= 152 1
= 152 224
= 1 5
refl 1
law 906
subst 905 1 0 183 907
+ 152 0
= 1 909
+ 119 0
add0 119
law 912
refl 911
law 914
subst 910 911 119 913 915
subst 904 0 1 908 916
subst 903 120 152 183 917
mp 902 183 918
intro 919
mp 99 901 920
mp 37 183 921
intro 922
gen 923
mp 422 183 924
intro 925
dne 926
intro 927
+ 138 434
= 929 1
+ 434 138
= 931 1
* 17 119
+ 933 734
= 1 934
+ 933 1
+ 1 933
= 936 937
spec 15 142 183
spec 938 141 939
refl 427
law 941
subst 935 427 143 940 942
subst 932 143 427 943 183
= 1 931
+ 434 1
+ 1 434
= 946 947
spec 15 138 183
spec 948 139 949
refl 140
law 951
subst 945 140 426 950 952
subst 930 140 427 944 953
mp 428 928 954
intro 955
= 1 119
refl 17
law 958
subst 957 17 119 183 959
mp 136 183 960
intro 961
mp 425 956 962
intro 963
= 326 5
imp 965 80
all 966
imp 967 80
imp 968 80
= 8 167
imp 970 80
all 971
imp 972 80
imp 969 973
spec 113 119 183
spec 974 17 975
mp 419 976 183
mp 423 964 977
mp 145 183 978
intro 979
+ 167 100
= 981 152
+ 472 838
+ 125 983
+ 433 983
= 984 985
= 125 433
= 433 441
imp 988 902
= 441 126
= 152 5
imp 990 991
all 992
spec 134 17 183
spec 993 119 994
spec 989 1 995
= 456 454
= 455 453
imp 997 998
* 152 89
+ 1000 1
= 1001 8
= 1000 5
imp 1002 1003
all 1004
spec 40 125 183
spec 1005 433 1006
spec 999 983 1007
mp 986 1008 183
mp 987 996 1009
subst 957 17 119 1010 959
intro 1011
* 119 611
+ 740 1013
+ 455 1014
= 1015 1
* 17 981
+ 472 1017
+ 611 6
* 119 1019
+ 740 1020
= 1021 1
* 119 981
+ 838 1023
* 152 1019
+ 1013 1025
= 1026 1
+ 838 584
+ 141 1028
+ 453 1014
= 1 1030
= 1030 1
+ 838 472
+ 818 1033
+ 1013 740
+ 820 1035
= 1036 1
+ 119 1033
+ 141 1038
+ 152 1035
+ 734 1040
= 1041 735
+ 1013 1
+ 152 1043
+ 1013 224
= 1044 1045
spec 329 838 330
spec 1046 472 1047
refl 1039
law 1049
subst 1042 1038 1028 1048 1050
spec 837 1033 845
subst 1037 1039 1029 1051 1052
+ 818 983
+ 820 1014
= 1055 836
+ 1 740
= 742 1057
spec 15 472 183
spec 1058 838 1059
refl 1054
law 1061
subst 1056 983 1033 1060 1062
+ 1 1014
= 1030 1064
refl 985
law 1066
subst 1065 433 818 875 1067
subst 1032 1054 1034 1063 1068
subst 1032 1034 1029 1053 1069
subst 1031 985 1029 1070 1067
+ 141 584
+ 838 1072
+ 1013 735
+ 734 1043
= 1074 1075
v n7
* 152 1077
+ 1078 8
+ 1078 1
+ 5 1080
= 1079 1081
all 1082
spec 34 838 183
spec 1083 141 1084
spec 1076 584 1085
= 1026 1043
= 1025 1
+ 51 688
* 119 1089
+ 5 611
+ 51 1091
* 152 1092
= 1093 1
+ 141 472
+ 119 1095
spec 758 472 759
* 119 688
+ 518 1098
* 152 1091
+ 763 1100
= 1101 1
+ 119 1098
+ 152 1100
= 1104 224
= 1100 1
+ 169 472
+ 541 740
= 1108 1057
refl 1107
law 1110
subst 1109 169 141 777 1111
spec 544 167 788
subst 1106 1107 1095 1112 1113
refl 1103
law 1115
subst 1105 1098 1095 1114 1116
+ 1 1100
= 1101 1118
refl 1099
law 1120
subst 1119 518 119 796 1121
subst 1102 1103 1096 1117 1122
spec 803 688 804
subst 1094 1099 1096 1123 1124
subst 1094 1096 1072 1097 1125
= 1025 542
= 1019 1
+ 611 512
= 1129 1
+ 611 5
+ 51 1131
= 1132 510
+ 1 611
= 699 1134
spec 15 167 183
spec 1135 1 1136
refl 696
law 1138
subst 1133 326 688 1137 1139
+ 611 510
+ 51 699
= 1141 1142
+ 1077 8
+ 1077 1
+ 5 1145
= 1144 1146
all 1147
spec 34 167 183
spec 1148 51 1149
spec 1143 1 1150
subst 1130 696 1089 1140 1151
= 1019 699
refl 981
law 1154
subst 1153 100 510 571 1155
subst 1128 695 1089 1152 1156
refl 1023
law 1158
subst 1127 981 1089 1157 1159
subst 1088 1090 1072 1126 1160
refl 1024
law 1162
subst 1087 1023 1072 1161 1163
subst 1027 1073 1029 1086 1164
subst 1027 1029 985 1071 1165
+ 740 169
+ 1013 542
= 1167 1168
= 1 1019
subst 1170 981 152 183 1155
subst 1169 152 981 1171 183
subst 1022 1024 985 1166 1172
+ 17 1033
+ 139 1174
= 1 1021
+ 17 838
+ 139 1177
+ 472 1178
+ 119 1013
+ 138 1180
+ 740 1181
= 1182 1
+ 472 1177
+ 139 1184
+ 740 1180
+ 138 1186
= 1187 592
= 1186 1
+ 17 983
+ 119 1014
= 1191 120
refl 1190
law 1193
subst 1192 983 1033 1060 1194
+ 740 120
+ 119 742
= 1196 1197
* 167 1077
+ 1199 8
+ 1199 1
+ 5 1201
= 1200 1202
all 1203
spec 34 472 183
spec 1204 17 1205
spec 1198 838 1206
subst 1189 1190 1174 1195 1207
refl 1185
law 1209
subst 1188 1184 1174 1208 1210
+ 740 592
+ 138 742
= 1212 1213
spec 1204 139 1205
spec 1214 1177 1215
subst 1183 1185 1175 1211 1216
= 1021 742
= 1020 1
* 17 1089
* 119 1092
= 1221 1
+ 139 838
+ 17 1223
spec 642 838 643
* 17 688
+ 159 1226
* 119 1091
+ 518 1228
= 1229 1
+ 17 1226
+ 119 1228
= 1232 120
= 1228 1
+ 67 838
+ 174 1013
+ 1 1013
= 1236 1237
refl 1235
law 1239
subst 1238 67 139 526 1240
spec 663 167 664
subst 1234 1235 1223 1241 1242
refl 1231
law 1244
subst 1233 1226 1223 1243 1245
+ 1 1228
= 1229 1247
refl 1227
law 1249
subst 1248 159 17 532 1250
subst 1230 1231 1224 1246 1251
spec 539 688 547
subst 1222 1227 1224 1252 1253
subst 1222 1224 1178 1225 1254
= 1020 169
refl 1017
law 1257
subst 1256 981 1089 1157 1258
subst 1219 1220 1178 1255 1259
refl 1018
law 1261
subst 1218 1017 1178 1260 1262
subst 1022 1179 1175 1217 1263
subst 1176 1018 1175 1264 1262
+ 493 1033
spec 498 1033 505
+ 493 983
+ 495 1014
= 1269 496
refl 1268
law 1271
subst 1270 983 1033 1060 1272
= 1015 1064
refl 984
law 1275
subst 1274 125 493 575 1276
subst 1016 1268 1266 1273 1277
subst 1016 1266 1175 1267 1278
subst 1016 1175 1018 1265 1279
subst 1016 1018 985 1173 1280
mp 986 1012 1281
intro 1282
= 699 167
subst 1284 5 100 892 183
mp 982 1283 1285
mp 136 183 1286
intro 1287
gen 1288
mp 103 430 1289
intro 1290
dne 1291
intro 1292
= 167 1
= 167 326
+ 167 0
= 1 1296
add0 152
law 1298
refl 909
law 1300
subst 1297 909 152 1299 1301
subst 1295 0 1 908 1302
subst 1294 224 119 183 1303
mp 443 183 1304
intro 1305
mp 99 1293 1306
mp 37 183 1307
intro 1308
gen 1309
mp 417 183 1310
intro 1311
dne 1312
mp 145 183 1313
intro 1314
mp 419 980 1315
intro 1316
dne 1317
intro 1318
intro 1319
gen 1320
gen 1321
gen 1322
gen 1323
mp 151 414 1324
intro 1325
imp 124 80
= 126 125
= 25 119
imp 1329 80
all 1330
imp 1331 80
imp 987 424
imp 423 1333
= 224 17
imp 1335 80
all 1336
imp 1337 80
= 433 126
= 119 5
imp 1339 1340
imp 1338 1341
all 1342
spec 131 5 183
spec 1343 17 1344
spec 1334 1 1345
= 224 5
imp 1347 80
all 1348
imp 1349 80
imp 1350 80
= 8 152
imp 1352 80
all 1353
imp 1354 80
imp 1351 1355
spec 113 17 183
spec 1356 5 1357
mp 1327 1358 183
mp 1332 1346 1359
= 1 455
subst 1361 125 126 183 573
mp 1328 1360 1362
subst 886 5 17 1363 888
mp 37 183 1364
intro 1365
imp 440 136
imp 418 1367
= 326 17
imp 1369 80
all 1370
imp 1371 80
imp 1372 992
all 1373
spec 131 17 183
spec 1374 5 1375
spec 1368 1 1376
mp 124 1377 183
mp 127 1378 183
mp 37 183 1379
intro 1380
mp 1327 1366 1381
intro 1382
dne 1383
intro 1384
gen 1385
gen 1386
gen 1387
mp 135 1326 1388
intro 1389
* 1 6
= 1391 0
subst 903 120 17 183 917
intro 1393
+ 61 1
= 1395 0
+ 142 1
= 1397 0
imp 1398 98
spec 117 61 183
spec 1399 1 1400
+ 142 5
= 1402 1
* 5 89
= 1 1404
mulS 1 5
law 1406
refl 1391
law 1408
subst 1405 1391 1395 1407 1409
subst 1403 1391 0 183 1410
mp 1396 1401 1411
mp 98 1394 1412
intro 1413
+ 455 1391
+ 455 0
= 1415 1416
+ 1 1404
= 1418 372
= 1404 0
imp 1419 1420
s 119
* 17 1422
+ 1 1423
= 1424 13
= 1423 5
imp 1425 1426
all 1427
spec 46 1391 183
spec 1428 0 1429
spec 1421 455 1430
+ 1000 1404
= 1432 1
* 120 6
* 158 89
= 1435 1
* 17 6
* 119 89
= 1438 1
+ 1000 0
= 1 1440
add0 455
law 1442
refl 1416
law 1444
subst 1441 1416 455 1443 1445
= 1 1000
refl 455
law 1448
subst 1447 455 1437 183 1449
subst 1439 455 1416 1446 1450
* 1 89
= 1435 1452
refl 1434
law 1454
subst 1453 120 17 183 1455
subst 1436 1437 1416 1451 1456
+ 61 495
+ 1 1458
= 1 1435
* 242 512
+ 51 17
* 244 1462
= 1463 1
+ 1 61
+ 1465 495
+ 5 142
+ 1467 1
+ 5 1397
= 1468 1469
spec 22 61 261
spec 1470 495 1471
* 1 512
+ 1473 513
* 5 1462
* 152 1462
+ 1475 1476
= 1477 1
+ 1465 513
+ 1467 1476
= 1480 1468
= 1476 1
+ 119 138
spec 253 138 254
* 152 17
+ 763 1485
= 1486 1
+ 152 1485
= 1488 224
spec 775 5 776
refl 522
law 1491
subst 1489 174 138 1490 1492
+ 1 1485
= 1486 1494
refl 519
law 1496
subst 1495 518 119 796 1497
subst 1487 522 1483 1493 1498
spec 803 5 804
subst 1482 519 1483 1499 1500
subst 1482 1483 495 1484 1501
refl 1479
law 1503
subst 1481 513 495 1502 1504
+ 1 1476
= 1477 1506
= 1475 1
+ 52 61
+ 154 142
+ 1 142
= 1510 1511
refl 1509
law 1513
subst 1512 52 1 384 1514
* 5 510
+ 154 56
= 1516 1517
spec 71 1 183
spec 70 51 1519
spec 1518 5 1520
subst 1508 1509 1465 1515 1521
refl 1474
law 1523
subst 1507 1473 1465 1522 1524
subst 1478 1479 1466 1505 1525
* 244 1
+ 56 542
= 1527 1528
spec 77 1 183
spec 76 119 1530
spec 1529 512 1531
subst 1464 1474 1466 1526 1532
subst 1464 1466 1459 1472 1533
* 242 6
* 244 89
= 1536 1527
= 89 1
= 25 42
spec 15 5 183
spec 1539 51 1540
+ 17 51
= 1 1542
= 1542 1
+ 17 0
s 1545
= 1546 100
refl 560
law 1548
subst 1547 269 5 271 1549
addS 5 0
law 1551
subst 1544 560 6 1550 1552
refl 556
law 1554
subst 1543 556 6 1553 1555
subst 1538 556 512 1541 1556
refl 1535
law 1558
subst 1537 6 512 1557 1559
subst 1453 120 242 293 1455
subst 1436 1535 1461 1560 1561
subst 1436 1461 1459 1534 1562
subst 1460 1434 1459 1563 1455
+ 495 1465
+ 434 152
+ 1566 1467
= 1567 1
+ 61 119
+ 1 1569
+ 138 1570
+ 142 152
+ 5 1572
+ 434 1573
= 1574 1
+ 138 1569
+ 1 1576
+ 434 1572
+ 5 1578
= 1579 8
+ 434 1397
+ 142 946
= 1581 1582
+ 472 8
+ 5 737
= 1584 1585
all 1586
spec 34 138 183
spec 1587 61 1588
spec 1583 119 1589
refl 1577
law 1591
subst 1580 1576 1458 1590 1592
+ 5 946
= 501 1594
spec 1587 1 1588
spec 1595 1569 1596
subst 1575 1577 1459 1593 1597
+ 119 1465
+ 138 1599
+ 152 1467
+ 434 1601
= 1602 946
= 1601 1
+ 119 61
+ 1 1605
+ 152 142
+ 5 1607
= 1608 8
spec 253 61 254
refl 1606
law 1611
subst 1609 1605 1569 1610 1612
spec 226 61 337
subst 1604 1606 1570 1613 1614
refl 1600
law 1616
subst 1603 1599 1570 1615 1617
+ 1566 1
+ 434 224
= 1619 1620
+ 472 5
+ 1622 1
= 1623 1584
all 1624
spec 23 138 183
spec 1625 119 1626
spec 1621 1465 1627
subst 1568 1600 1571 1618 1628
subst 1568 1571 1459 1598 1629
+ 495 1391
+ 1566 1404
= 1632 1619
= 1404 1
= 1404 56
subst 1635 6 512 1557 1409
subst 1634 1473 1465 1522 1636
refl 1631
law 1638
subst 1633 1391 1465 1637 1639
= 1432 1418
= 1000 1
= 1000 542
subst 1643 6 512 1557 1449
subst 1642 513 495 1502 1644
refl 1415
law 1646
subst 1641 455 495 1645 1647
subst 1433 1631 1565 1640 1648
subst 1433 1565 1459 1630 1649
subst 1433 1459 1434 1564 1650
subst 1433 1434 1416 1457 1651
mp 1417 1431 1652
mp 1392 1414 1653
mp 136 183 1654
intro 1655
gen 1656
mp 123 183 1657
intro 1658
dne 1659
intro 1660
intro 1661
gen 1662
gen 1663
gen 1664
mp 132 1390 1665
intro 1666
+ 5 100
= 1668 0
= 100 0
imp 1669 1670
imp 116 1671
all 1672
= 372 0
= 0 0
imp 1674 1675
ind 116
refl 0
law 1678
intro 1679
mp 1676 1677 1680
= 9 0
nz 8
law 1683
s 18
= 1685 1
+ 17 6
= 1 1687
addS 5 1
law 1689
refl 1668
law 1691
subst 1688 1668 9 1690 1692
subst 1686 1668 0 183 1693
mp 1682 1684 1694
intro 1695
dne 1696
intro 1697
intro 1698
gen 1699
mp 1673 1681 1700
gen 1701
mp 118 1667 1702
intro 1703
= 90 5
imp 1705 80
all 1706
imp 1707 80
imp 1708 80
= 8 89
imp 1710 80
all 1711
imp 1712 80
imp 1709 1713
all 1714
imp 113 1715
all 1716
imp 83 80
imp 115 80
all 1719
imp 1720 80
imp 1718 1721
all 1722
ind 113
spec 83 1 183
mp 83 183 1725
intro 1726
dne 1727
intro 1728
gen 1729
mp 1723 1724 1730
= 25 1422
imp 1732 80
all 1733
imp 1734 80
s 152
= 8 1736
imp 1737 80
all 1738
imp 1739 80
= 8 119
imp 1741 80
all 1742
imp 1743 80
spec 96 1 183
spec 95 17 1745
= 120 5
imp 1747 80
all 1748
imp 1749 80
imp 1750 80
spec 1356 1 183
+ 1422 1
= 1753 17
imp 1754 80
all 1755
imp 1756 80
+ 1736 1
= 1758 5
imp 1759 80
all 1760
imp 1761 80
= 1758 6
imp 1763 80
all 1764
imp 1765 80
imp 1350 1766
spec 96 17 183
spec 1767 1 1768
mp 1750 1769 183
subst 1762 100 5 889 1770
mp 1757 183 1771
intro 1772
mp 1751 1752 1773
mp 1744 1746 1774
subst 1740 100 5 889 1775
mp 1735 183 1776
intro 1777
gen 1778
mp 103 430 1779
intro 1780
dne 1781
mp 1713 183 1782
intro 1783
= 8 1422
imp 1785 80
all 1786
imp 1787 80
spec 83 6 183
subst 1788 0 1 908 1789
mp 1713 183 1790
intro 1791
mp 99 1784 1792
intro 1793
dne 1794
intro 1795
gen 1796
intro 1797
gen 1798
mp 1717 1731 1799
mp 114 1704 1800
intro 1801
imp 1670 80
= 6 100
imp 1804 80
all 1805
imp 1806 80
imp 1803 1807
imp 105 1808
all 1809
imp 1675 80
= 0 100
imp 1812 80
all 1813
imp 1814 80
imp 1811 1815
ind 105
mp 1675 183 1679
intro 1818
dne 1819
intro 1820
mp 1816 1817 1821
= 100 100
spec 1805 1 183
mp 1823 1824 891
intro 1825
intro 1826
intro 1827
gen 1828
mp 1810 1822 1829
mp 106 1802 1830
intro 1831
= 1753 89
imp 1833 80
all 1834
imp 1835 80
spec 1834 1 183
+ 1422 5
= 1838 100
= 1 247
refl 25
law 1841
subst 1840 25 5 183 1842
subst 886 5 25 1843 888
= 1838 1
+ 51 42
s 25
s 247
= 1 1848
= 1848 1
+ 42 51
+ 208 51
= 1852 1
+ 1 1462
+ 5 510
+ 51 8
= 1855 1856
spec 34 1 183
spec 33 51 1858
spec 1857 17 1859
+ 1 1542
+ 119 51
+ 5 1862
= 1863 8
spec 352 51 353
refl 1861
law 1866
subst 1864 1542 1462 1865 1867
+ 208 1
= 1869 235
spec 22 17 261
spec 1870 51 1871
subst 1853 1861 1854 1868 1872
subst 1853 1854 1846 1860 1873
s 42
= 1 1852
+ 42 0
s 1877
+ 208 0
s 1879
= 1880 100
add0 42
law 1882
refl 1878
law 1884
subst 1881 1877 42 1883 1885
addS 42 0
law 1887
subst 1853 1878 1875 1886 1888
refl 1851
law 1890
subst 1876 1851 1875 1889 1891
= 1848 100
refl 1847
law 1894
subst 1893 25 42 354 1895
subst 1850 1875 1851 1892 1896
subst 1850 1851 1846 1874 1897
subst 1849 1847 1846 1898 1895
+ 1462 1
+ 51 119
+ 1901 5
= 1902 1
+ 51 25
+ 51 247
= 1905 510
refl 1904
law 1907
subst 1906 25 42 354 1908
+ 1901 1
+ 51 120
= 1910 1911
+ 512 1
= 1913 1856
all 1914
spec 23 51 183
spec 1915 17 1916
spec 1912 1 1917
subst 1903 1904 1846 1909 1918
= 1838 13
= 1422 1
= 1 1862
= 1862 1
s 911
= 1924 100
add0 17
law 1926
refl 1546
law 1928
subst 1925 1545 17 1927 1929
addS 17 0
law 1931
subst 1923 1546 89 1930 1932
refl 1542
law 1934
subst 1922 1542 89 1933 1935
subst 1921 1542 1462 1865 1936
refl 90
law 1938
subst 1920 89 1462 1937 1939
subst 1845 1900 1846 1919 1940
subst 1845 1846 1847 1899 1941
subst 1839 25 5 1844 1942
mp 91 1837 1943
intro 1944
mp 1836 183 1945
intro 1946
gen 1947
mp 87 183 1948
intro 1949
dne 1950
intro 1951
gen 1952
gen 1953
mp 97 1832 1954
intro 1955
spec 81 1 183
spec 3 1 183
mp 3 1957 1958
intro 1959
gen 1960
mp 84 1956 1961
intro 1962
* 153 5
= 1964 1
* 1 18
* 5 153
= 1967 1
+ 139 61
+ 138 142
= 1970 1
+ 67 61
+ 174 142
+ 174 1
= 1973 1974
spec 63 1 183
spec 62 5 1976
refl 1972
law 1978
subst 1975 61 56 1977 1979
= 1970 1511
spec 62 17 1976
refl 1969
law 1983
subst 1981 139 67 1982 1984
subst 1971 1972 74 1980 1985
* 5 120
+ 138 56
= 1987 1988
spec 70 17 1519
spec 1989 5 1990
subst 1968 1969 74 1986 1991
* 153 1
* 1 153
= 1993 1994
spec 63 18 183
spec 1995 1 1996
subst 1965 1966 74 1992 1997
gen 1998
gen 1999
gen 2000
mp 78 1963 2001
intro 2002
* 17 1668
+ 66 125
= 2004 2005
imp 69 2006
all 2007
* 5 372
+ 56 185
= 2009 2010
ind 69
* 17 269
= 2013 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 2017 2018
= 1 195
refl 185
law 2021
subst 2020 185 0 378 2022
refl 2016
law 2024
subst 2019 0 185 2023 2025
= 1 2017
add0 56
law 2028
subst 2027 2016 56 2029 2025
subst 2015 2016 2010 2026 2030
= 2013 67
refl 2009
law 2033
subst 2032 372 1 374 2034
subst 2014 56 2010 2031 2035
mp 2011 2012 2036
* 119 1687
= 2038 1
* 17 9
* 119 1685
= 2041 1
+ 65 17
* 119 18
+ 2044 119
= 2045 1
+ 68 17
* 119 17
+ 2048 174
+ 2049 119
= 2050 1
+ 67 17
+ 66 2052
+ 174 119
+ 2048 2054
+ 2048 1
= 2055 2056
mulS 17 1
law 2058
subst 1361 125 2052 2059 573
refl 2053
law 2061
subst 2057 2052 125 2060 2062
+ 2049 1
+ 2048 1974
= 2064 2065
* 152 119
+ 2067 5
+ 2068 1
+ 2067 8
= 2069 2070
all 2071
spec 23 66 183
spec 2072 67 2073
spec 2066 17 2074
subst 2051 2053 2005 2063 2075
= 2045 242
refl 2043
law 2078
subst 2077 65 68 183 2079
subst 2046 2047 2005 2076 2080
mulS 17 8
law 2082
subst 2042 2043 2005 2081 2083
= 2038 169
refl 2004
law 2086
subst 2085 1668 9 1690 2087
subst 2039 2040 2005 2084 2088
intro 2089
gen 2090
mp 2008 2037 2091
gen 2092
gen 2093
mp 72 2003 2094
intro 2095
* 100 5
= 126 2097
imp 62 2098
all 2099
= 189 48
ind 62
= 185 1
* 0 5
= 1 2104
spec 49 1 183
refl 48
law 2107
subst 2105 48 0 2106 2108
subst 2103 0 48 2109 276
mp 2101 2102 2110
= 1437 1
+ 56 5
+ 66 17
= 2114 1
+ 61 5
* 6 17
= 1 2117
spec 59 1 183
spec 58 5 2119
refl 2097
law 2121
subst 2118 2097 2116 2120 2122
= 2114 42
refl 2113
law 2125
subst 2124 56 61 183 2126
subst 2115 2116 2097 2123 2127
mulS 5 1
law 2129
subst 2112 2113 2097 2128 2130
intro 2131
gen 2132
mp 2100 2111 2133
gen 2134
mp 64 2096 2135
intro 2136
* 6 100
+ 126 100
= 2138 2139
imp 58 2140
all 2141
* 100 0
+ 189 0
= 2143 2144
ind 58
* 6 0
= 2147 1
= 0 1
+ 185 0
= 1 2150
add0 189
law 2152
refl 2144
law 2154
subst 2151 2144 189 2153 2155
= 1 185
refl 189
law 2158
subst 2157 189 0 276 2159
subst 2149 189 2144 2156 2160
mul0 100
law 2162
subst 2148 0 2144 2161 2163
mp 2145 2146 2164
* 89 6
= 2166 1
+ 55 6
* 89 5
+ 2169 89
= 2170 1
+ 57 6
+ 66 5
+ 2173 89
= 2174 1
+ 57 5
s 2176
+ 2173 17
s 2178
= 2179 1
+ 2113 1
s 2181
+ 2114 5
s 2183
= 2184 1
+ 2113 100
+ 2114 6
+ 1 6
= 2187 2188
= 1 1437
refl 126
law 2191
subst 2190 126 2113 2130 2192
refl 2186
law 2194
subst 2189 2113 126 2193 2195
= 1 2187
addS 2113 1
law 2198
subst 2197 2186 2182 2199 2195
subst 2185 2186 2139 2196 2200
= 2179 100
+ 2173 1
+ 2018 5
= 2203 2204
+ 2048 5
+ 2206 1
+ 2056 5
= 2207 2208
all 2209
spec 29 56 183
spec 2210 1 2211
spec 2205 5 2212
refl 2177
law 2214
subst 2202 2176 2181 2213 2215
subst 2180 2182 2139 2201 2216
addS 57 5
law 2218
subst 2175 2177 2139 2217 2219
+ 1 89
= 2170 2221
refl 2168
law 2223
subst 2222 55 57 183 2224
subst 2171 2172 2139 2220 2225
mulS 6 1
law 2227
subst 2167 2168 2139 2226 2228
intro 2229
gen 2230
mp 2142 2165 2231
gen 2232
mp 60 2137 2233
intro 2234
= 154 1
+ 189 1
+ 185 5
= 2238 1
= 2238 13
refl 2237
law 2241
subst 2240 189 0 276 2242
subst 2239 2 1 1958 2243
mulS 1 0
law 2245
subst 2236 2237 1 2244 2246
gen 2247
mp 54 2235 2248
intro 2249
* 0 100
= 2251 0
imp 49 2252
all 2253
* 0 0
= 2255 0
ind 49
mul0 0
law 2258
mp 2256 2257 2259
* 0 6
= 2261 1
+ 48 0
+ 2104 0
= 2264 1
add0 48
law 2266
subst 2265 48 0 183 2267
mulS 0 1
law 2269
subst 2262 2263 0 2268 2270
intro 2271
gen 2272
mp 2254 2260 2273
mp 50 2250 2274
intro 2275
= 120 25
imp 2277 136
= 224 8
imp 2279 991
all 2280
spec 40 17 183
spec 2281 5 2282
spec 2278 1 2283
= 247 1
= 208 1
spec 14 5 554
subst 2286 13 8 2287 183
subst 2285 42 8 2288 354
mp 36 2284 2289
intro 2290
gen 2291
gen 2292
gen 2293
mp 47 2276 2294
intro 2295
+ 17 100
= 2297 1668
imp 2298 37
imp 38 2299
all 2300
= 269 372
imp 2302 145
ind 38
= 17 1
= 1545 1
subst 2306 372 1 374 183
= 1 1545
refl 269
law 2309
subst 2308 269 5 271 2310
subst 2305 269 1 2307 2311
intro 2312
mp 2303 2304 2313
= 1847 9
inj 25 8
law 2316
+ 119 6
= 2318 1
subst 2319 1668 9 1690 183
= 1 2318
addS 17 1
law 2322
refl 2297
law 2324
subst 2321 2297 1847 2323 2325
subst 1850 2297 9 2320 2326
mp 2315 2317 2327
mp 36 183 2328
intro 2329
intro 2330
gen 2331
mp 2301 2314 2332
gen 2333
gen 2334
mp 41 2296 2335
intro 2336
+ 119 18
= 2338 1
+ 153 5
= 2340 1
= 2340 13
refl 19
law 2343
subst 2342 18 304 395 2344
subst 2341 342 31 365 2345
= 1 2340
+ 153 1
= 2348 220
+ 158 1
= 2350 223
all 2351
spec 23 17 183
spec 2352 5 2353
spec 2349 1 2354
subst 2347 19 20 2355 2344
subst 2339 19 31 2346 2356
gen 2357
gen 2358
gen 2359
mp 35 2337 2360
intro 2361
+ 17 13
+ 247 17
= 1 2364
spec 2352 1 2353
spec 361 5 2366
refl 26
law 2368
subst 2365 26 2363 2367 2369
= 2338 120
spec 1539 1 1540
refl 20
law 2373
subst 2371 8 13 2372 2374
subst 2339 2363 26 2370 2375
subst 2341 20 26 2376 2355
gen 2377
gen 2378
gen 2379
mp 30 2362 2380
intro 2381
+ 18 100
+ 17 1668
= 2383 2384
imp 21 2385
all 2386
+ 8 0
+ 5 372
= 2388 2389
ind 21
+ 18 0
= 2392 1
= 18 25
= 1 269
refl 372
law 2396
subst 2395 372 1 374 2397
refl 8
law 2399
subst 2394 1 372 2398 2400
add0 8
law 2402
subst 2393 8 2389 2401 2403
mp 2390 2391 2404
+ 153 6
= 2406 1
s 19
s 2340
= 2409 1
s 20
s 2338
= 2412 1
+ 17 9
+ 119 1685
= 2415 120
refl 2414
law 2417
subst 2416 9 1668 1693 2418
= 1 2415
addS 17 8
law 2421
subst 2420 2414 2411 2422 2418
subst 2413 2414 2384 2419 2423
= 2409 100
refl 2408
law 2426
subst 2425 19 20 183 2427
subst 2410 2411 2384 2424 2428
addS 18 1
law 2430
subst 2407 2408 2384 2429 2431
intro 2432
gen 2433
mp 2387 2405 2434
gen 2435
gen 2436
mp 24 2382 2437
intro 2438
+ 100 5
= 1668 2440
imp 14 2441
all 2442
= 372 2
ind 14
= 269 1
+ 0 5
= 1 2447
refl 2
law 2449
subst 2448 2 1 1958 2450
subst 2446 1 2 2451 374
mp 2444 2445 2452
= 1687 1
s 13
+ 6 17
= 1 2456
spec 11 1 183
spec 10 5 2458
refl 2440
law 2460
subst 2457 2440 2455 2459 2461
= 1685 100
refl 9
law 2464
subst 2463 8 13 183 2465
subst 1686 2455 2440 2462 2466
subst 2454 9 2440 2467 1690
intro 2468
gen 2469
mp 2443 2453 2470
gen 2471
mp 16 2439 2472
intro 2473
+ 6 100
s 1668
= 2475 2476
imp 10 2477
all 2478
+ 100 0
= 2480 559
ind 10
+ 6 0
= 2483 1
subst 1804 1 372 2398 891
add0 100
law 2486
subst 2484 100 559 2485 2487
mp 2481 2482 2488
+ 89 6
= 2490 1
s 7
+ 89 5
s 2493
= 2494 1
s 9
s 1685
= 2497 100
refl 2496
law 2499
subst 2498 9 1668 1693 2500
= 2494 100
refl 2492
law 2503
subst 2502 7 9 183 2504
subst 2495 2496 2476 2501 2505
addS 6 1
law 2507
subst 2491 2492 2476 2506 2508
intro 2509
gen 2510
mp 2479 2489 2511
gen 2512
mp 12 2474 2513
intro 2514
+ 0 100
= 2516 100
imp 3 2517
all 2518
+ 0 0
= 2520 0
ind 3
add0 0
law 2523
mp 2521 2522 2524
+ 0 6
= 2526 1
s 2
s 2447
= 2529 100
refl 2528
law 2531
subst 2530 2 1 183 2532
addS 0 1
law 2534
subst 2527 2528 100 2533 2535
intro 2536
gen 2537
mp 2519 2525 2538
mp 4 2515 2539"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + ((n1 + n2) + ((n3 * n4) + (n2 * n5)))) = (n1 + ((n0 + n3) + ((n2 * n4) + (n3 * n5))))) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((n0 + ((n1 + n2) + ((n3 * n4) + (n2 * n5)))) = (n1 + ((n0 + n3) + ((n2 * n4) + (n3 * n5))))))))))) :=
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
