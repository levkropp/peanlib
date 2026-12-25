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
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
* 10 2
= 11 4
imp 12 6
all 13
imp 14 6
v n4
= 11 16
imp 17 6
all 18
imp 19 6
v n1
* 21 2
v n6
= 22 23
imp 24 6
all 25
imp 26 6
= 22 4
imp 28 6
all 29
imp 30 6
= 22 16
imp 32 6
all 33
imp 34 6
imp 31 35
imp 27 36
all 37
imp 38 6
imp 20 39
imp 40 6
imp 41 6
imp 15 42
imp 43 6
v n2
= 45 0
= 21 0
imp 46 47
= 3 10
imp 49 6
all 50
imp 51 6
s 21
+ 53 2
= 54 16
imp 55 6
all 56
imp 57 6
* 10 45
+ 59 2
= 60 4
imp 61 6
imp 58 62
imp 63 6
imp 64 6
all 65
imp 66 6
imp 52 67
imp 68 6
imp 48 69
imp 70 6
* 4 2
* 16 21
= 72 73
imp 74 6
all 75
imp 76 6
* 45 2
= 78 21
imp 79 6
all 80
imp 81 6
imp 77 82
imp 71 83
imp 44 84
imp 9 85
all 86
all 87
all 88
all 89
all 90"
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
= 56 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 56 0
imp 91 86
all 92
imp 93 86
all 94
= 8 5
imp 96 86
all 97
imp 98 86
all 99
= 2 5
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 17
+ 135 1
+ 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 5
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 1 0
imp 193 86
s 1
= 5 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 8 17
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
= 8 0
imp 218 193
all 219
all 220
* 17 195
* 5 195
= 222 223
imp 224 37
imp 119 225
all 226
all 227
all 228
all 225
all 230
all 231
= 17 0
imp 233 86
* 114 17
* 235 1
= 236 150
imp 237 86
all 238
imp 239 86
= 67 5
imp 241 86
all 242
imp 243 86
imp 240 244
imp 234 245
all 246
all 247
all 248
= 48 5
imp 250 86
all 251
imp 252 86
imp 253 193
all 254
+ 51 1
= 256 5
imp 257 86
all 258
imp 259 86
imp 260 199
all 261
= 7 17
imp 263 86
all 264
imp 265 86
imp 202 266
all 267
all 268
s 129
+ 270 1
v n5
s 272
= 271 273
imp 274 86
all 275
imp 276 86
* 270 5
+ 278 114
= 279 272
* 270 1
+ 281 17
= 282 272
imp 283 206
imp 280 284
imp 277 285
all 286
all 287
all 288
all 289
all 290
all 291
s 114
+ 293 1
= 294 272
imp 295 86
all 296
imp 297 86
* 129 114
+ 299 17
= 300 272
imp 301 86
imp 298 302
imp 303 86
= 7 272
imp 305 86
all 306
imp 307 86
* 129 5
+ 309 1
= 310 272
imp 311 86
imp 308 312
imp 313 86
= 114 5
= 17 1
imp 316 86
imp 315 317
imp 318 86
imp 314 319
imp 304 320
all 321
all 322
all 323
all 324
all 325
all 326
= 5 0
imp 233 328
= 256 114
imp 330 86
all 331
imp 332 86
= 7 129
imp 334 86
all 335
imp 336 86
+ 235 1
= 338 129
imp 339 86
imp 337 340
imp 341 86
imp 342 86
all 343
imp 344 86
imp 333 345
imp 346 86
imp 329 347
imp 348 86
imp 233 193
+ 150 1
= 351 129
imp 352 86
imp 337 353
imp 354 86
imp 355 86
all 356
imp 357 86
imp 333 358
imp 359 86
imp 350 360
imp 361 86
imp 362 106
imp 349 363
all 364
all 365
all 366
all 367
= 7 114
imp 369 86
all 370
imp 371 86
+ 66 1
= 373 114
imp 374 86
imp 372 375
imp 376 86
imp 377 349
all 378
all 379
all 380
all 381
* 114 1
= 383 17
imp 384 86
all 385
imp 386 86
= 351 17
imp 388 86
imp 337 389
imp 390 86
imp 391 86
all 392
imp 393 86
imp 333 394
imp 395 86
imp 350 396
imp 397 86
imp 398 241
imp 387 399
all 400
all 401
all 402
imp 218 86
all 404
imp 405 86
imp 406 193
all 407
= 56 17
imp 409 86
all 410
imp 411 86
imp 412 412
imp 94 413
all 414
imp 415 86
imp 89 416
imp 417 86
imp 418 86
imp 94 419
imp 420 86
all 421
= 256 6
imp 423 86
all 424
imp 425 86
all 426
= 7 293
imp 428 86
all 429
imp 430 86
* 293 1
+ 432 5
= 433 17
imp 434 86
all 435
imp 436 86
imp 437 86
imp 431 438
imp 439 86
imp 440 86
all 441
imp 442 86
all 443
all 444
imp 377 86
all 446
imp 447 86
imp 448 86
all 449
imp 450 86
imp 260 451
all 452
all 453
= 1 114
imp 233 455
+ 383 5
= 457 129
imp 458 86
all 459
imp 460 86
imp 461 86
imp 372 462
imp 463 86
imp 333 464
imp 465 86
imp 456 466
imp 467 86
imp 377 468
all 469
all 470
all 471
all 472
= 1 17
imp 328 474
= 256 17
imp 476 86
all 477
imp 478 86
+ 67 5
= 480 114
imp 481 86
all 482
imp 483 86
imp 484 86
imp 266 485
imp 486 86
imp 479 487
imp 488 86
imp 475 489
imp 490 86
imp 491 86
all 492
imp 493 86
all 494
all 495
imp 175 110
all 497
all 498
= 56 114
imp 500 86
all 501
imp 502 86
= 56 129
imp 504 86
all 505
imp 506 86
imp 503 412
imp 507 508
all 509
imp 510 86
imp 412 511
imp 512 86
imp 513 86
imp 503 514
imp 515 86
imp 507 412
imp 503 517
all 518
imp 519 86
imp 503 520
imp 521 86
imp 522 86
imp 412 523
imp 524 86
imp 516 525
all 526
all 527
all 528
= 383 18
imp 530 86
all 531
imp 532 86
= 383 5
imp 534 86
all 535
imp 536 86
imp 533 537
imp 387 538
all 539
all 540
all 541
imp 533 387
imp 537 543
all 544
all 545
all 546
+ 17 150
+ 0 383
= 548 549
imp 550 86
all 551
imp 552 86
imp 553 86
all 554
imp 555 86
imp 556 244
all 557
all 558
* 272 5
+ 129 560
* 272 1
+ 114 562
= 561 563
imp 564 86
all 565
imp 566 86
imp 567 86
all 568
imp 569 86
+ 114 560
+ 17 562
= 571 572
imp 573 86
all 574
imp 575 86
imp 576 86
all 577
imp 578 86
= 561 572
imp 580 86
all 581
imp 582 86
imp 583 86
all 584
imp 585 86
imp 579 586
imp 570 587
all 588
all 589
all 590
all 591
+ 114 309
* 129 1
+ 17 594
= 593 595
imp 596 86
all 597
imp 598 86
imp 599 86
all 600
imp 601 86
+ 17 309
+ 114 594
= 603 604
imp 605 86
all 606
imp 607 86
imp 608 86
all 609
imp 610 86
imp 602 611
all 612
all 613
all 614
= 594 114
imp 616 86
all 617
imp 618 86
imp 602 579
imp 619 620
all 621
all 622
all 623
all 624
imp 244 556
all 626
all 627
= 56 272
imp 629 86
all 630
imp 631 86
imp 632 412
imp 507 633
all 634
imp 635 86
imp 507 636
imp 637 86
imp 638 86
imp 503 639
imp 640 86
imp 503 633
all 642
imp 643 86
imp 507 644
imp 645 86
imp 646 86
imp 412 647
imp 648 86
imp 641 649
imp 570 650
all 651
all 652
all 653
all 654
imp 328 193
imp 479 448
imp 657 86
imp 656 658
imp 659 86
imp 660 86
all 661
imp 662 86
all 663
all 664
imp 468 377
imp 349 666
imp 333 667
all 668
all 669
all 670
all 671
imp 468 374
imp 349 673
all 674
all 675
all 676
all 677
+ 129 383
= 548 679
imp 680 86
all 681
imp 682 86
imp 683 86
all 684
imp 685 86
imp 491 686
all 687
all 688
all 689
= 114 0
= 5 17
imp 691 692
= 256 129
imp 694 86
all 695
imp 696 86
= 171 129
imp 698 86
all 699
imp 700 86
+ 594 17
= 702 114
imp 703 86
all 704
imp 705 86
imp 706 86
imp 701 707
imp 708 86
imp 697 709
imp 710 86
imp 693 711
imp 712 86
imp 632 517
all 714
imp 715 86
imp 503 716
imp 717 86
imp 718 86
imp 507 719
imp 720 86
imp 649 721
imp 713 722
all 723
all 724
all 725
all 726
= 25 114
imp 728 86
all 729
imp 730 86
imp 516 86
all 732
imp 733 86
imp 731 734
all 735
all 736
all 737
all 734
all 739
imp 244 537
imp 387 741
all 742
all 743
all 744
imp 244 240
all 746
all 747
all 748
= 383 272
imp 750 86
all 751
imp 752 86
= 383 129
imp 754 86
all 755
imp 756 86
v n6
= 56 758
imp 759 86
all 760
imp 761 86
imp 632 507
imp 762 763
all 764
imp 765 86
imp 757 766
imp 767 86
imp 768 86
imp 753 769
imp 770 86
* 17 272
= 56 772
imp 773 86
all 774
imp 775 86
* 17 129
= 56 777
imp 778 86
all 779
imp 780 86
* 17 114
= 56 782
imp 783 86
all 784
imp 785 86
imp 781 786
imp 776 787
imp 771 788
all 789
all 790
all 791
all 792
all 793
imp 691 86
* 299 1
= 796 309
imp 797 86
all 798
imp 799 86
imp 800 537
imp 795 801
= 129 0
imp 803 86
* 272 17
* 805 1
= 806 560
imp 807 86
all 808
imp 809 86
imp 810 244
imp 804 811
all 812
hyp
spec 248 17 814
spec 813 5 815
spec 802 1 816
= 0 129
= 256 272
imp 819 86
all 820
imp 821 86
= 0 1
imp 823 86
imp 260 824
spec 191 0 814
spec 825 129 826
mp 822 827 814
= 1 272
= 48 272
imp 830 86
all 831
imp 832 86
spec 254 129 814
mp 753 814 814
intro 835
intro 836
mp 770 814 837
intro 838
dne 839
subst 762 17 0 814 840
mp 833 834 841
refl 129
law 843
subst 829 129 0 842 844
mp 818 828 845
intro 846
mp 234 817 847
= 56 148
imp 849 86
all 850
imp 851 86
= 1 235
= 338 272
imp 854 86
imp 337 855
imp 856 86
imp 857 86
all 858
imp 859 86
imp 333 860
imp 861 86
imp 329 862
imp 863 86
= 594 758
imp 865 86
all 866
imp 867 86
imp 691 193
= 310 758
imp 870 86
imp 308 871
imp 872 86
imp 873 86
all 874
imp 875 86
imp 697 876
imp 877 86
imp 869 878
imp 879 86
imp 880 750
imp 868 881
= 562 17
imp 883 86
all 884
imp 885 86
imp 803 193
= 7 758
imp 888 86
all 889
imp 890 86
+ 560 1
= 892 17
imp 893 86
imp 891 894
imp 895 86
imp 896 86
all 897
imp 898 86
imp 822 899
imp 900 86
imp 887 901
imp 902 86
= 594 5
imp 903 904
imp 886 905
all 906
spec 402 17 814
spec 907 129 908
spec 882 5 909
mp 753 910 840
mp 864 911 814
refl 66
law 913
subst 853 66 129 912 914
* 758 1
= 916 5
imp 917 86
all 918
imp 919 86
* 1 17
= 1 150
* 1 114
= 383 923
spec 63 17 814
spec 924 1 925
refl 67
law 927
subst 922 67 921 926 928
* 5 129
= 562 930
imp 931 86
all 932
imp 933 86
* 5 272
= 562 935
imp 936 86
all 937
imp 938 86
= 594 272
imp 940 86
all 941
imp 942 86
v n7
= 56 944
imp 945 86
all 946
imp 947 86
imp 762 632
imp 948 949
all 950
imp 951 86
imp 943 952
imp 953 86
imp 954 86
imp 868 955
imp 956 86
* 17 758
= 56 958
imp 959 86
all 960
imp 961 86
imp 776 781
imp 962 963
imp 957 964
= 562 944
imp 966 86
all 967
imp 968 86
= 562 758
imp 970 86
all 971
imp 972 86
v n8
= 56 974
imp 975 86
all 976
imp 977 86
imp 948 762
imp 978 979
all 980
imp 981 86
imp 973 982
imp 983 86
imp 984 86
imp 969 985
imp 986 86
* 17 944
= 56 988
imp 989 86
all 990
imp 991 86
imp 962 776
imp 992 993
imp 987 994
all 995
= 383 974
imp 997 86
all 998
imp 999 86
= 383 944
imp 1001 86
all 1002
imp 1003 86
v n9
= 56 1005
imp 1006 86
all 1007
imp 1008 86
imp 978 507
imp 1009 1010
all 1011
imp 1012 86
imp 1004 1013
imp 1014 86
imp 1015 86
imp 1000 1016
imp 1017 86
* 17 974
= 56 1019
imp 1020 86
all 1021
imp 1022 86
imp 992 786
imp 1023 1024
imp 1018 1025
all 1026
all 1027
= 383 1005
imp 1029 86
all 1030
imp 1031 86
v n10
= 56 1033
imp 1034 86
all 1035
imp 1036 86
imp 1037 763
all 1038
imp 1039 86
imp 757 1040
imp 1041 86
imp 1042 86
imp 1032 1043
imp 1044 86
* 17 1005
= 56 1046
imp 1047 86
all 1048
imp 1049 86
imp 1050 787
imp 1045 1051
all 1052
all 1053
all 1054
spec 793 129 814
spec 1055 114 1056
spec 1028 17 1057
spec 996 1 1058
spec 965 129 1059
mp 771 1060 814
* 1 129
= 594 1062
spec 937 1 814
* 1 272
= 562 1065
spec 63 129 814
spec 1066 1 1067
mp 1063 1064 1068
intro 1069
mp 939 1061 1070
spec 63 114 814
spec 1063 1 1072
subst 920 383 923 1073 814
mp 934 1071 1074
subst 920 921 67 929 1075
subst 852 129 66 915 1076
mp 240 848 1077
intro 1078
intro 1079
intro 1080
intro 1081
gen 1082
gen 1083
gen 1084
gen 1085
gen 1086
intro 1087
imp 328 86
* 114 758
= 56 1090
imp 1091 86
all 1092
imp 1093 86
* 114 272
= 56 1095
imp 1096 86
all 1097
imp 1098 86
* 129 944
= 56 1100
imp 1101 86
all 1102
imp 1103 86
* 129 758
= 56 1105
imp 1106 86
all 1107
imp 1108 86
imp 1109 412
imp 1104 1110
all 1111
imp 1112 86
imp 1099 1113
imp 1114 86
imp 1115 86
imp 1094 1116
imp 1117 86
imp 1118 86
all 1119
* 272 974
= 56 1121
imp 1122 86
all 1123
imp 1124 86
imp 1125 508
all 1126
imp 1127 86
imp 412 1128
imp 1129 86
imp 1130 86
imp 1104 1131
imp 1132 86
imp 1133 86
all 1134
imp 1135 86
* 5 114
spec 739 930 814
spec 1136 1137 1138
* 114 129
= 67 1140
imp 1141 86
all 1142
imp 1143 86
= 383 1095
imp 1145 86
all 1146
imp 1147 86
= 383 1090
imp 1149 86
all 1150
imp 1151 86
mp 1115 814 814
intro 1153
intro 1154
mp 1117 814 1155
intro 1156
dne 1157
mp 1112 814 814
intro 1159
intro 1160
mp 1114 1158 1161
intro 1162
dne 1163
spec 1111 17 1164
= 772 772
spec 1150 272 814
refl 772
law 1168
mp 1166 1167 1169
intro 1170
mp 1152 1165 1171
= 777 777
spec 1146 129 814
refl 777
law 1175
mp 1173 1174 1176
intro 1177
mp 1148 1172 1178
* 129 272
= 383 1180
imp 1181 86
all 1182
imp 1183 86
= 67 1180
imp 1185 86
all 1186
imp 1187 86
imp 904 86
all 1189
imp 1190 86
imp 537 1191
imp 619 1192
= 562 5
imp 1194 86
all 1195
imp 1196 86
imp 244 1197
imp 886 1198
all 1199
spec 744 17 814
spec 1200 5 1201
spec 1193 1140 1202
= 383 1105
imp 1204 86
all 1205
imp 1206 86
= 383 1100
imp 1208 86
all 1209
imp 1210 86
* 272 944
= 56 1212
imp 1213 86
all 1214
imp 1215 86
imp 1216 503
imp 1125 1217
= 67 1105
imp 1219 86
all 1220
imp 1221 86
all 1218
imp 1223 86
imp 1222 1224
= 67 1100
imp 1226 86
all 1227
imp 1228 86
imp 1225 86
imp 1230 86
imp 1229 1231
mp 1230 814 814
intro 1233
intro 1234
mp 1232 814 1235
intro 1236
dne 1237
mp 1223 814 814
intro 1239
intro 1240
mp 1225 1238 1241
intro 1242
dne 1243
spec 1218 17 1244
mp 1211 1245 814
mp 1207 1246 814
mp 387 1203 1247
* 272 758
= 56 1249
imp 1250 86
all 1251
imp 1252 86
imp 244 810
* 758 17
* 1255 1
* 758 5
= 1256 1257
imp 1258 86
all 1259
imp 1260 86
imp 244 1261
all 1262
spec 748 114 814
spec 1263 1 1264
spec 1254 129 1265
mp 984 814 814
intro 1267
intro 1268
mp 986 814 1269
intro 1270
dne 1271
mp 981 814 814
intro 1273
intro 1274
mp 983 1272 1275
intro 1276
dne 1277
spec 980 1 1278
* 309 1
= 1280 1100
imp 1281 86
all 1282
imp 1283 86
= 272 0
imp 1285 86
imp 1261 244
imp 1286 1287
all 1288
spec 248 114 814
spec 1289 1 1290
spec 812 758 1291
mp 795 1292 814
= 1 309
refl 383
law 1295
subst 1294 383 5 814 1296
mp 1229 814 814
intro 1298
intro 1299
mp 1232 814 1300
intro 1301
dne 1302
subst 1125 5 383 1297 1303
mp 1284 1293 1304
mp 948 1279 1305
= 1280 1105
imp 1307 86
all 1308
imp 1309 86
spec 812 272 1291
mp 795 1311 814
mp 1222 814 814
intro 1313
intro 1314
mp 1225 1238 1315
intro 1316
dne 1317
subst 1216 5 383 1297 1318
mp 1310 1312 1319
mp 762 1306 1320
mp 632 1266 1321
subst 1253 383 5 814 1322
mp 1188 1248 1323
mp 1184 814 1324
intro 1325
gen 1326
mp 536 1179 1327
intro 1328
dne 1329
mp 1144 814 1330
intro 1331
gen 1332
mp 1120 1139 1333
intro 1334
dne 1335
mp 786 814 1336
intro 1337
* 5 17
= 1 782
= 923 0
refl 5
law 1342
subst 474 5 0 814 1343
spec 49 17 814
subst 1341 0 5 1344 1345
refl 1339
law 1347
subst 1340 1339 0 1346 1348
spec 94 1 814
subst 244 0 1339 1349 1350
mp 786 814 1351
intro 1352
mp 1089 1338 1353
intro 1354
dne 1355
intro 1356
intro 1357
intro 1358
gen 1359
gen 1360
gen 1361
gen 1362
gen 1363
mp 794 1088 1364
intro 1365
= 796 148
imp 1367 86
all 1368
imp 1369 86
spec 1368 1 814
* 299 5
= 1372 1
* 114 67
* 129 150
= 1375 594
refl 1374
law 1377
subst 1376 67 5 814 1378
* 1 782
= 1 1375
= 1375 1
* 114 921
* 129 1137
= 1384 1
* 1 235
* 5 299
= 1387 56
spec 1063 17 1072
refl 1386
law 1390
subst 1388 235 782 1389 1391
* 923 17
* 930 1
* 5 594
= 1394 1395
spec 83 1 814
spec 82 114 1397
spec 1396 17 1398
* 383 17
* 309 114
= 1401 923
refl 1400
law 1403
subst 1402 383 923 1073 1404
= 1 1401
* 129 56
= 1280 1407
* 560 1
* 272 56
= 1409 1410
all 1411
spec 83 114 814
spec 1412 1 1413
spec 1408 17 1414
subst 1406 1400 1383 1415 1404
subst 1385 1400 1393 1405 1416
subst 1385 1393 1386 1399 1417
subst 1385 1386 1380 1392 1418
subst 1376 67 921 926 1378
subst 1382 1383 1380 1419 1420
subst 1381 1374 1380 1421 1378
* 782 1
* 1140 5
= 1424 1
* 17 923
* 114 930
= 1427 1
* 921 114
* 1137 1
* 5 383
= 1430 1431
spec 82 17 1397
spec 1432 114 1433
* 67 114
* 150 129
= 1436 1062
refl 1435
law 1438
subst 1437 67 921 926 1439
= 1 1436
* 150 1
* 114 56
= 1442 1443
all 1408
spec 83 17 814
spec 1445 1 1446
spec 1444 114 1447
subst 1441 1435 1426 1448 1439
subst 1428 1435 1429 1440 1449
subst 1428 1429 1380 1434 1450
* 17 383
* 114 309
= 1453 383
refl 1452
law 1455
subst 1454 383 923 1073 1456
* 1140 1
* 114 594
= 1458 1459
spec 1445 114 1446
spec 1460 1 1461
subst 1425 1452 1426 1457 1462
subst 1425 1426 1380 1451 1463
= 1372 61
refl 236
law 1466
subst 1465 235 782 1389 1467
subst 1373 1423 1380 1464 1468
subst 1373 1380 1374 1422 1469
subst 1373 1374 150 1379 1470
mp 237 1371 1471
intro 1472
mp 1370 814 1473
intro 1474
gen 1475
mp 243 814 1476
intro 1477
dne 1478
intro 1479
gen 1480
gen 1481
gen 1482
mp 749 1366 1483
intro 1484
= 594 17
imp 1486 86
all 1487
imp 1488 86
= 562 114
imp 1490 86
all 1491
imp 1492 86
= 1407 17
spec 1491 56 814
* 272 66
= 1496 1
* 805 5
= 1498 1
= 1498 61
refl 1280
law 1501
subst 1500 309 114 814 1502
subst 1499 383 17 814 1503
= 1 1498
* 272 67
= 806 1506
* 1257 1
* 758 56
= 1508 1509
all 1510
spec 83 129 814
spec 1511 5 1512
spec 1507 1 1513
subst 1505 1280 1407 1514 1502
subst 1497 1280 17 1504 1515
mp 1494 1495 1516
intro 1517
mp 1493 814 1518
intro 1519
gen 1520
mp 386 814 1521
intro 1522
dne 1523
mp 1489 814 1524
intro 1525
gen 1526
mp 386 814 1527
intro 1528
dne 1529
intro 1530
intro 1531
gen 1532
gen 1533
gen 1534
mp 745 1485 1535
intro 1536
= 25 17
imp 1538 86
all 1539
imp 1540 86
= 115 114
imp 1542 86
all 1543
imp 1544 86
imp 632 508
all 1546
imp 1547 86
imp 412 1548
imp 1549 86
imp 1550 86
imp 507 1551
imp 1552 86
imp 1553 86
all 1554
imp 1555 86
imp 1545 1556
= 25 129
imp 1558 86
all 1559
imp 1560 86
imp 1561 734
all 1562
spec 737 5 814
spec 1563 5 1564
spec 1557 1 1565
spec 99 5 814
mp 1541 1566 1567
gen 1568
gen 1569
mp 740 1537 1570
intro 1571
= 25 293
imp 1573 86
all 1574
imp 1575 86
imp 1576 734
all 1577
all 1578
imp 737 1579
all 1580
= 25 0
imp 1582 86
all 1583
imp 1584 86
imp 1585 734
all 1586
all 1587
ind 737
imp 503 413
all 1590
imp 1591 86
imp 89 1592
imp 1593 86
imp 1594 86
imp 412 1595
imp 1596 86
spec 732 1 814
= 67 17
imp 1599 86
all 1600
imp 1601 86
imp 503 503
imp 412 1603
all 1604
imp 1605 86
imp 1602 1606
imp 1607 86
imp 1608 86
imp 244 1609
imp 1610 86
spec 407 5 814
mp 1585 1612 814
subst 474 5 0 1613 1343
spec 421 1 814
subst 1611 0 5 1614 1615
mp 1597 1598 1616
intro 1617
intro 1618
gen 1619
gen 1620
mp 1588 1589 1621
= 1 5
imp 233 1623
= 457 17
imp 1625 86
all 1626
imp 1627 86
imp 1628 86
imp 372 1629
imp 1630 86
imp 333 1631
imp 1632 86
imp 1624 1633
imp 1634 86
imp 1635 86
all 1636
spec 495 1 814
spec 494 5 1638
imp 721 86
all 1640
imp 1641 86
imp 649 86
all 1643
= 8 129
imp 1645 86
all 1646
imp 1647 86
= 25 272
imp 1649 86
all 1650
imp 1651 86
imp 1652 734
= 25 758
imp 1654 86
all 1655
imp 1656 86
imp 1657 734
all 1658
spec 1659 1 814
spec 1653 17 1660
= 7 270
imp 1662 86
all 1663
imp 1664 86
spec 498 1 814
spec 497 114 1666
= 115 270
imp 1668 86
all 1669
imp 1670 86
= 130 5
imp 1672 86
all 1673
imp 1674 86
imp 1675 188
imp 701 1676
= 294 17
imp 1678 86
all 1679
imp 1680 86
= 294 5
imp 1682 86
all 1683
imp 1684 86
imp 110 1685
imp 1681 1686
all 1687
spec 127 195 814
spec 1688 17 1689
spec 1677 293 1690
mp 1632 814 814
intro 1692
intro 1693
mp 1634 814 1694
intro 1695
dne 1696
= 0 17
imp 1698 86
= 2 114
imp 1700 86
all 1701
imp 1702 86
imp 824 260
imp 104 1704
spec 212 0 814
spec 1705 17 1706
spec 104 17 814
mp 1703 1707 1708
refl 0
law 1710
subst 193 0 17 814 1711
mp 233 814 1712
intro 1713
mp 1699 1709 1714
mp 333 1697 1715
mp 372 814 814
intro 1717
intro 1718
mp 1630 1716 1719
intro 1720
dne 1721
mp 372 1691 1722
mp 1671 1723 814
mp 1665 1667 1724
mp 1648 1661 1725
imp 762 633
all 1727
imp 1728 86
imp 507 1729
imp 1730 86
imp 1731 86
imp 632 1732
imp 1733 86
imp 1734 86
all 1735
imp 1736 86
spec 1735 1 814
= 17 114
imp 803 1739
+ 562 114
= 1741 129
imp 1742 86
all 1743
imp 1744 86
imp 1745 86
imp 298 1746
imp 1747 86
imp 822 1748
imp 1749 86
imp 1740 1750
imp 1751 86
imp 762 412
imp 507 1753
all 1754
imp 1755 86
imp 632 1756
imp 1757 86
imp 1758 86
imp 503 1759
imp 1760 86
imp 1761 1734
imp 1752 1762
= 5 129
imp 1285 1764
= 256 758
imp 1766 86
all 1767
imp 1768 86
= 171 758
imp 1770 86
all 1771
imp 1772 86
+ 916 17
= 1774 272
imp 1775 86
all 1776
imp 1777 86
imp 1778 86
imp 1773 1779
imp 1780 86
imp 1769 1781
imp 1782 86
imp 1765 1783
imp 1784 86
imp 948 412
imp 503 1786
all 1787
imp 1788 86
imp 762 1789
imp 1790 86
imp 1791 86
imp 412 1792
imp 1793 86
imp 948 1753
all 1795
imp 1796 86
imp 632 1797
imp 1798 86
imp 1799 86
imp 762 1800
imp 1801 86
imp 1794 1802
imp 1785 1803
all 1804
= 758 0
imp 1806 692
= 256 944
imp 1808 86
all 1809
imp 1810 86
= 171 944
imp 1812 86
all 1813
imp 1814 86
* 944 1
+ 1816 17
= 1817 114
imp 1818 86
all 1819
imp 1820 86
imp 1821 86
imp 1815 1822
imp 1823 86
imp 1811 1824
imp 1825 86
imp 1807 1826
imp 1827 86
imp 978 412
imp 503 1829
all 1830
imp 1831 86
imp 948 1832
imp 1833 86
imp 1834 86
imp 412 1835
imp 1836 86
imp 978 517
all 1838
imp 1839 86
imp 503 1840
imp 1841 86
imp 1842 86
imp 948 1843
imp 1844 86
imp 1837 1845
imp 1828 1846
all 1847
all 1848
spec 726 114 814
spec 1849 17 1850
spec 1805 5 1851
spec 1763 1 1852
mp 713 1853 814
mp 649 1854 814
mp 721 1738 1855
intro 1856
mp 1737 814 1857
intro 1858
gen 1859
mp 1644 1726 1860
intro 1861
dne 1862
mp 1642 814 1863
intro 1864
gen 1865
mp 1637 1639 1866
intro 1867
dne 1868
mp 734 814 1869
intro 1870
subst 1611 0 5 1344 1615
mp 1597 1598 1872
intro 1873
mp 734 814 1874
intro 1875
mp 1089 1871 1876
intro 1877
dne 1878
intro 1879
gen 1880
gen 1881
intro 1882
gen 1883
mp 1581 1622 1884
mp 738 1572 1885
intro 1886
imp 632 1753
all 1888
imp 1889 86
imp 632 1890
imp 1891 86
imp 1892 86
imp 507 1893
imp 1894 86
imp 1895 1734
imp 762 508
all 1897
imp 1898 86
imp 412 1899
imp 1900 86
imp 1901 86
imp 632 1902
imp 1903 86
imp 503 1753
all 1905
imp 1906 86
imp 632 1907
imp 1908 86
imp 1909 86
imp 412 1910
imp 1911 86
imp 1904 1912
all 1913
spec 528 17 814
spec 1914 114 1915
spec 1896 1 1916
+ 129 562
= 571 1918
imp 1919 86
all 1920
imp 1921 86
imp 1922 86
all 1923
imp 1924 86
+ 129 1257
+ 272 916
= 1926 1927
imp 1928 86
all 1929
imp 1930 86
imp 1931 86
all 1932
imp 1933 86
imp 1761 1895
imp 1934 1935
* 944 5
+ 272 1937
+ 114 1816
= 1938 1939
imp 1940 86
all 1941
imp 1942 86
imp 1943 86
all 1944
imp 1945 86
imp 632 1786
all 1947
imp 1948 86
imp 762 1949
imp 1950 86
imp 1951 86
imp 507 1952
imp 1953 86
imp 1954 1794
imp 1946 1955
all 1956
* 974 5
+ 129 1958
* 974 1
+ 114 1960
= 1959 1961
imp 1962 86
all 1963
imp 1964 86
imp 1965 86
all 1966
imp 1967 86
imp 507 1829
all 1969
imp 1970 86
imp 948 1971
imp 1972 86
imp 1973 86
imp 503 1974
imp 1975 86
imp 1976 1837
imp 1968 1977
all 1978
all 1979
spec 654 114 814
spec 1980 5 1981
spec 1957 17 1982
spec 1936 1 1983
imp 803 455
+ 562 5
= 1986 129
imp 1987 86
all 1988
imp 1989 86
imp 1990 86
imp 308 1991
imp 1992 86
imp 822 1993
imp 1994 86
imp 1985 1995
imp 1996 86
+ 17 1257
= 1998 1927
imp 1999 86
all 2000
imp 2001 86
imp 2002 86
all 2003
imp 2004 86
imp 1997 2005
= 1 129
imp 328 2007
= 480 272
imp 2009 86
all 2010
imp 2011 86
imp 2012 86
imp 266 2013
imp 2014 86
imp 479 2015
imp 2016 86
imp 2008 2017
imp 2018 86
+ 758 383
= 548 2020
imp 2021 86
all 2022
imp 2023 86
imp 2024 86
all 2025
imp 2026 86
imp 2019 2027
all 2028
spec 689 17 814
spec 2029 114 2030
spec 2006 5 2031
mp 713 2032 814
mp 1925 1984 2033
mp 649 2034 814
mp 641 1917 2035
intro 2036
intro 2037
gen 2038
gen 2039
gen 2040
gen 2041
mp 727 1887 2042
intro 2043
imp 362 86
all 2045
= 373 272
imp 2047 86
imp 372 2048
imp 2049 86
imp 2050 86
all 2051
imp 2052 86
imp 479 2053
imp 2054 86
imp 656 2055
imp 2056 86
imp 2057 86
all 2058
imp 2059 86
spec 664 17 814
spec 2060 5 2061
+ 272 594
= 593 2063
imp 2064 86
all 2065
imp 2066 86
imp 2067 86
all 2068
imp 2069 86
spec 2068 1 814
+ 5 67
* 17 0
+ 114 2073
= 2072 2074
spec 681 0 814
= 548 1
+ 150 17
= 2078 1
* 114 0
+ 129 2080
= 1 2081
= 2081 1
+ 114 0
add0 114
law 2085
= 2081 130
mul0 17
law 2088
refl 2074
law 2090
subst 2087 2073 0 2089 2091
subst 2083 2084 114 2086 2092
subst 2082 2074 114 2093 2091
= 5 114
imp 233 2095
= 171 114
imp 2097 86
all 2098
imp 2099 86
+ 383 17
= 2101 129
imp 2102 86
all 2103
imp 2104 86
imp 2105 86
imp 2100 2106
imp 2107 86
imp 333 2108
imp 2109 86
imp 2096 2110
imp 2111 86
imp 691 328
= 149 272
imp 2114 86
imp 308 2115
imp 2116 86
imp 2117 86
all 2118
imp 2119 86
imp 697 2120
imp 2121 86
imp 2113 2122
imp 2123 86
imp 691 2007
+ 594 5
= 2126 272
imp 2127 86
all 2128
imp 2129 86
imp 2130 86
imp 337 2131
imp 2132 86
imp 697 2133
imp 2134 86
imp 2125 2135
imp 2136 86
imp 2137 352
imp 2124 2138
imp 803 328
+ 805 1
= 2141 758
imp 2142 86
imp 891 2143
imp 2144 86
imp 2145 86
all 2146
imp 2147 86
imp 822 2148
imp 2149 86
imp 2140 2150
imp 2151 86
imp 803 829
= 1986 758
imp 2154 86
all 2155
imp 2156 86
imp 2157 86
imp 308 2158
imp 2159 86
imp 822 2160
imp 2161 86
imp 2153 2162
imp 2163 86
imp 2164 311
imp 2152 2165
all 2166
= 338 944
imp 2168 86
imp 337 2169
imp 2170 86
imp 2171 86
all 2172
imp 2173 86
imp 333 2174
imp 2175 86
imp 329 2176
imp 2177 86
= 1 758
imp 233 2179
= 457 944
imp 2181 86
all 2182
imp 2183 86
imp 2184 86
imp 372 2185
imp 2186 86
imp 333 2187
imp 2188 86
imp 2180 2189
imp 2190 86
= 373 758
imp 2191 2192
imp 2178 2193
all 2194
all 2195
spec 677 114 814
spec 2196 17 2197
spec 2167 1 2198
spec 2139 5 2199
mp 362 2200 814
mp 2112 2201 814
subst 2079 114 2074 2094 2202
+ 921 5
= 1 2078
= 2078 42
refl 480
law 2207
subst 2206 67 921 926 2208
subst 2205 480 2204 2209 2208
+ 5 921
= 25 42
spec 15 5 814
spec 2212 921 2213
= 548 25
refl 2072
law 2216
subst 2215 67 921 926 2217
subst 2077 2211 2204 2214 2218
subst 2077 2204 480 2210 2219
subst 2077 480 2074 2203 2220
mp 2075 2076 2221
intro 2222
mp 683 2071 2223
intro 2224
mp 2070 814 2225
intro 2226
gen 2227
mp 2046 2062 2228
intro 2229
dne 2230
intro 2231
gen 2232
gen 2233
gen 2234
mp 690 2044 2235
intro 2236
imp 691 233
+ 299 1
= 2239 272
imp 2240 86
imp 308 2241
imp 2242 86
imp 2243 86
all 2244
imp 2245 86
imp 697 2246
imp 2247 86
imp 2238 2248
imp 2249 86
imp 2137 342
imp 2250 2251
imp 697 2252
imp 2164 314
imp 2152 2254
imp 822 2255
all 2256
imp 2192 86
imp 372 2258
imp 2259 86
imp 2191 2260
imp 2178 2261
imp 333 2262
all 2263
all 2264
spec 671 114 814
spec 2265 17 2266
spec 2257 5 2267
spec 2253 1 2268
mp 333 2269 1715
mp 349 2270 814
mp 468 2271 814
mp 374 814 814
intro 2273
intro 2274
mp 376 2272 2275
intro 2276
dne 2277
mp 374 814 2278
intro 2279
+ 235 5
= 2281 1
mp 456 814 814
intro 2283
intro 2284
mp 467 814 2285
intro 2286
dne 2287
mp 233 2288 814
spec 3 1 814
= 2281 13
= 235 1
* 0 5
spec 49 5 814
= 235 921
subst 2295 17 0 814 914
subst 2292 2293 0 2294 2296
refl 373
law 2298
subst 2291 66 0 2297 2299
subst 2282 2 1 2290 2300
subst 2282 1 114 2289 2301
mp 374 814 2302
intro 2303
mp 234 2280 2304
intro 2305
dne 2306
intro 2307
intro 2308
gen 2309
gen 2310
gen 2311
gen 2312
mp 678 2237 2313
intro 2314
mp 346 814 814
intro 2316
intro 2317
mp 348 814 2318
intro 2319
dne 2320
mp 333 2321 814
= 2281 129
imp 2323 86
imp 701 2324
imp 2325 86
= 702 272
imp 2327 86
all 2328
imp 2329 86
imp 2330 86
imp 701 2331
imp 2332 86
imp 298 2328
imp 2334 86
* 272 129
+ 2336 1
= 2337 758
imp 2338 86
imp 891 2339
imp 2340 86
= 114 1
imp 692 86
imp 2342 2343
= 171 272
imp 2345 86
all 2346
imp 2347 86
+ 299 5
= 2349 272
imp 2350 86
imp 2348 2351
imp 2352 86
= 294 758
imp 2354 86
all 2355
imp 2356 86
+ 2336 17
= 2358 758
imp 2359 86
imp 2357 2360
imp 2361 86
= 892 758
imp 2363 86
imp 891 2364
imp 2365 86
= 129 5
imp 2367 317
imp 2368 86
imp 2366 2369
imp 2362 2370
= 271 944
imp 2372 86
all 2373
imp 2374 86
* 758 272
+ 2376 114
= 2377 944
imp 2378 86
imp 2375 2379
imp 2380 86
= 7 944
imp 2382 86
all 2383
imp 2384 86
+ 1257 1
= 2386 944
imp 2387 86
imp 2385 2388
imp 2389 86
= 272 5
imp 2342 86
imp 2391 2392
imp 2393 86
imp 2390 2394
imp 2381 2395
all 2396
= 294 974
imp 2398 86
all 2399
imp 2400 86
* 944 758
+ 2402 17
= 2403 974
imp 2404 86
imp 2401 2405
imp 2406 86
= 7 974
imp 2408 86
all 2409
imp 2410 86
+ 1937 1
= 2412 974
imp 2413 86
imp 2411 2414
imp 2415 86
= 758 5
imp 2417 317
imp 2418 86
imp 2416 2419
imp 2407 2420
all 2421
all 2422
= 294 1005
imp 2424 86
all 2425
imp 2426 86
* 974 114
+ 2428 17
= 2429 1005
imp 2430 86
imp 2427 2431
imp 2432 86
= 7 1005
imp 2434 86
all 2435
imp 2436 86
+ 1958 1
= 2438 1005
imp 2439 86
imp 2437 2440
imp 2441 86
imp 2442 319
imp 2433 2443
all 2444
all 2445
all 2446
= 300 1033
imp 2448 86
imp 298 2449
imp 2450 86
= 310 1033
imp 2452 86
imp 308 2453
imp 2454 86
imp 2455 319
imp 2451 2456
all 2457
all 2458
all 2459
all 2460
spec 326 272 814
spec 2461 129 2462
spec 2447 114 2463
spec 2423 5 2464
spec 2397 1 2465
spec 2371 17 2466
mp 2353 2467 814
mp 2335 2468 814
mp 692 814 814
intro 2470
intro 2471
mp 2344 2469 2472
intro 2473
dne 2474
subst 2341 5 17 2475 814
intro 2476
mp 298 814 814
mp 2327 2478 814
intro 2479
mp 2335 2477 2480
mp 304 814 2481
intro 2482
gen 2483
mp 2329 814 2484
intro 2485
dne 2486
intro 2487
mp 2330 814 814
intro 2489
intro 2490
mp 2332 814 2491
intro 2492
dne 2493
mp 2330 2488 2494
intro 2495
mp 701 814 814
intro 2497
intro 2498
mp 2332 814 2499
intro 2500
dne 2501
mp 701 2496 2502
intro 2503
imp 691 1764
imp 697 2333
imp 2506 86
imp 2505 2507
mp 2506 814 814
intro 2509
intro 2510
mp 2508 814 2511
intro 2512
dne 2513
mp 697 2514 814
mp 2333 2504 2515
intro 2516
mp 339 814 814
intro 2518
intro 2519
mp 341 814 2520
intro 2521
dne 2522
mp 339 2517 2523
intro 2524
mp 337 814 814
intro 2526
intro 2527
mp 341 814 2528
intro 2529
dne 2530
mp 337 2525 2531
intro 2532
mp 342 2533 814
mp 2326 814 2534
intro 2535
gen 2536
mp 344 2322 2537
intro 2538
dne 2539
intro 2540
intro 2541
intro 2542
gen 2543
gen 2544
gen 2545
gen 2546
mp 672 2315 2547
intro 2548
= 373 129
imp 2550 86
imp 372 2551
imp 2552 86
imp 2553 86
all 2554
imp 2555 86
imp 2556 86
all 2557
imp 2558 86
imp 260 2559
spec 453 5 814
spec 2560 1 2561
spec 1705 1 1706
spec 104 1 814
mp 104 2563 2564
subst 193 0 1 814 1711
mp 193 814 2566
intro 2567
mp 824 2565 2568
mp 260 2562 2569
imp 2046 86
imp 314 86
all 2572
imp 2573 86
imp 697 2574
imp 2575 86
imp 869 2576
imp 2577 86
imp 2578 86
all 2579
imp 2580 86
spec 2579 5 814
imp 342 2250
imp 314 2152
all 2584
imp 2260 2178
all 2586
all 2587
spec 381 114 814
spec 2588 17 2589
spec 2585 5 2590
spec 2583 1 2591
mp 377 2592 814
mp 349 2582 2593
intro 2594
mp 2581 814 2595
intro 2596
gen 2597
mp 447 814 2598
intro 2599
dne 2600
mp 2571 814 2601
intro 2602
gen 2603
mp 450 2570 2604
intro 2605
dne 2606
mp 663 814 2607
intro 2608
= 0 0
imp 193 2610
* 5 0
+ 2612 1
= 2613 17
imp 2614 86
imp 266 2615
imp 2616 86
imp 2617 86
all 2618
imp 2619 86
imp 260 2620
imp 2621 86
imp 2611 2622
imp 2623 86
spec 661 0 814
intro 1711
mp 2611 814 2626
spec 825 1 826
mp 260 2628 814
refl 1
law 2630
subst 1623 1 0 814 2631
mp 823 2629 2632
intro 2633
dne 2634
intro 2635
mp 2621 2627 2636
intro 2637
mp 2624 2625 2638
intro 2639
mp 663 814 2640
intro 2641
mp 194 2609 2642
intro 2643
dne 2644
gen 2645
gen 2646
mp 665 2549 2647
intro 2648
+ 114 66
+ 0 67
= 2650 2651
imp 2652 86
all 2653
imp 2654 86
imp 2655 86
all 2656
imp 2657 86
spec 558 1 814
spec 557 5 2659
+ 129 66
= 2661 2651
imp 2662 86
all 2663
imp 2664 86
imp 2665 86
all 2666
imp 2667 86
+ 129 67
= 2650 2669
imp 2670 86
all 2671
imp 2672 86
imp 2673 86
all 2674
imp 2675 86
+ 129 150
+ 272 383
= 2677 2678
imp 2679 86
all 2680
imp 2681 86
imp 2682 86
all 2683
imp 2684 86
+ 272 150
+ 17 383
= 2686 2687
imp 2688 86
all 2689
imp 2690 86
imp 2691 86
all 2692
imp 2693 86
= 2677 2687
imp 2695 86
all 2696
imp 2697 86
imp 2698 86
all 2699
imp 2700 86
imp 2694 2701
imp 2685 2702
+ 272 309
= 2704 604
imp 2705 86
all 2706
imp 2707 86
imp 2708 86
all 2709
imp 2710 86
= 2704 595
imp 2712 86
all 2713
imp 2714 86
imp 2715 86
all 2716
imp 2717 86
imp 602 2718
imp 2711 2719
all 2720
spec 591 1 814
spec 590 5 2722
spec 2721 17 2723
spec 2703 0 2724
+ 114 67
= 2661 2726
imp 2727 86
all 2728
imp 2729 86
imp 2730 86
all 2731
imp 2732 86
= 548 2678
imp 2734 86
all 2735
imp 2736 86
imp 2737 86
all 2738
imp 2739 86
imp 2694 2740
spec 614 1 814
spec 613 17 2742
spec 2741 5 2743
= 67 272
imp 2745 86
all 2746
imp 2747 86
+ 272 1257
+ 17 916
= 2749 2750
imp 2751 86
all 2752
imp 2753 86
imp 2754 86
all 2755
imp 2756 86
imp 2757 2694
imp 2748 2758
= 383 758
imp 2760 86
all 2761
imp 2762 86
+ 114 1937
+ 17 1816
= 2764 2765
imp 2766 86
all 2767
imp 2768 86
imp 2769 86
all 2770
imp 2771 86
imp 2772 602
imp 2763 2773
all 2774
spec 624 1 814
spec 623 114 2776
spec 2775 17 2777
spec 2759 5 2778
mp 638 814 814
intro 2780
intro 2781
mp 640 814 2782
intro 2783
dne 2784
mp 507 814 814
intro 2786
intro 2787
mp 637 2785 2788
intro 2789
dne 2790
mp 507 2779 2791
mp 570 2792 814
mp 2733 2744 2793
mp 2676 2725 2794
spec 627 1 814
spec 626 17 2796
mp 503 814 814
intro 2798
intro 2799
mp 640 814 2800
intro 2801
dne 2802
mp 503 2797 2803
mp 2668 2795 2804
mp 2658 2660 2805
mp 412 814 2806
mp 507 814 2791
imp 762 503
imp 632 2809
all 2810
imp 2811 86
imp 2748 2812
= 67 129
imp 2814 86
all 2815
imp 2816 86
imp 2813 86
imp 2818 86
imp 2817 2819
mp 2818 814 814
intro 2821
intro 2822
mp 2820 814 2823
intro 2824
dne 2825
mp 2811 814 814
intro 2827
intro 2828
mp 2813 2826 2829
intro 2830
dne 2831
spec 2810 1 2832
+ 272 66
= 2834 2651
imp 2835 86
all 2836
imp 2837 86
imp 2838 86
all 2839
imp 2840 86
spec 557 114 2659
= 2834 2669
imp 2843 86
all 2844
imp 2845 86
imp 2846 86
all 2847
imp 2848 86
+ 758 150
= 2850 2678
imp 2851 86
all 2852
imp 2853 86
imp 2854 86
all 2855
imp 2856 86
= 2850 2687
imp 2858 86
all 2859
imp 2860 86
imp 2861 86
all 2862
imp 2863 86
imp 2694 2864
imp 2857 2865
+ 944 309
= 2867 604
imp 2868 86
all 2869
imp 2870 86
imp 2871 86
all 2872
imp 2873 86
= 2867 595
imp 2875 86
all 2876
imp 2877 86
imp 2878 86
all 2879
imp 2880 86
imp 602 2881
imp 2874 2882
all 2883
spec 590 114 2722
spec 2884 17 2885
spec 2866 0 2886
+ 272 67
= 2661 2888
imp 2889 86
all 2890
imp 2891 86
imp 2892 86
all 2893
imp 2894 86
spec 2741 114 2743
= 67 758
imp 2897 86
all 2898
imp 2899 86
= 1938 2765
imp 2901 86
all 2902
imp 2903 86
imp 2904 86
all 2905
imp 2906 86
imp 2907 2694
imp 2900 2908
+ 114 1958
+ 17 1960
= 2910 2911
imp 2912 86
all 2913
imp 2914 86
imp 2915 86
all 2916
imp 2917 86
imp 2918 602
imp 1004 2919
all 2920
spec 623 129 2776
spec 2921 17 2922
spec 2909 114 2923
mp 632 2924 814
+ 129 916
= 2749 2926
imp 2927 86
all 2928
imp 2929 86
imp 2930 86
all 2931
imp 2932 86
+ 758 1937
= 2934 2765
imp 2935 86
all 2936
imp 2937 86
imp 2938 86
all 2939
imp 2940 86
+ 17 1937
+ 758 1816
= 2942 2943
imp 2944 86
all 2945
imp 2946 86
imp 2947 86
all 2948
imp 2949 86
imp 2941 2950
+ 17 1958
= 2952 1961
imp 2953 86
all 2954
imp 2955 86
imp 2956 86
all 2957
imp 2958 86
imp 2918 2959
all 2960
spec 614 129 814
spec 2961 114 2962
spec 2951 17 2963
mp 2933 2964 814
mp 1934 2925 2965
mp 2895 2896 2966
mp 2849 2887 2967
mp 503 2797 814
mp 2668 2968 2969
mp 2841 2842 2970
mp 507 2833 2971
mp 632 2972 814
intro 2973
intro 2974
gen 2975
mp 643 2808 2976
intro 2977
mp 646 2807 2978
intro 2979
intro 2980
intro 2981
gen 2982
gen 2983
gen 2984
gen 2985
mp 655 2649 2986
intro 2987
+ 0 594
= 593 2989
imp 2990 86
all 2991
imp 2992 86
imp 2993 86
all 2994
imp 2995 86
+ 17 2080
= 2997 549
imp 2998 86
all 2999
imp 3000 86
spec 2994 0 814
+ 5 2073
= 3003 2651
spec 2999 1 814
= 2997 1
= 150 1
+ 0 150
= 1 3008
= 3008 1
+ 0 921
spec 3 921 814
= 3008 2
refl 2651
law 3014
subst 3013 67 921 926 3015
subst 3010 3011 921 3012 3016
subst 3009 2651 921 3017 3015
subst 3007 921 2651 3018 926
subst 922 67 5 814 928
subst 316 67 2651 3019 3020
+ 5 0
add0 5
law 3023
= 2997 25
refl 3003
law 3026
subst 3025 2073 0 2089 3027
subst 3006 3022 5 3024 3028
subst 3006 5 2651 3021 3029
mp 3004 3005 3030
intro 3031
mp 3001 3002 3032
intro 3033
mp 2996 814 3034
intro 3035
gen 3036
mp 243 814 3037
intro 3038
dne 3039
intro 3040
gen 3041
gen 3042
mp 628 2988 3043
intro 3044
+ 114 916
= 1926 3046
imp 3047 86
all 3048
imp 3049 86
imp 3050 86
all 3051
imp 3052 86
+ 129 1816
= 1938 3054
imp 3055 86
all 3056
imp 3057 86
imp 3058 86
all 3059
imp 3060 86
+ 758 1958
+ 272 1960
= 3062 3063
imp 3064 86
all 3065
imp 3066 86
imp 3067 86
all 3068
imp 3069 86
* 944 235
+ 272 3071
= 3072 3054
imp 3073 86
all 3074
imp 3075 86
spec 3068 66 814
* 758 66
+ 129 3078
* 758 67
+ 114 3080
= 3079 3081
spec 3074 67 814
= 3072 1
* 1255 5
+ 129 3085
* 944 114
* 3087 17
+ 272 3088
= 3089 1
+ 272 1255
= 3091 1
= 1926 1
+ 114 1256
* 3087 5
+ 129 3095
= 3096 1
* 1 958
+ 3098 114
* 944 150
+ 129 3100
= 1 3101
= 3101 1
+ 114 3098
+ 1 129
= 130 3105
spec 15 114 814
spec 3106 3098 3107
= 3101 130
= 3100 1
* 758 921
* 944 1137
= 3112 1
* 1 1255
* 5 3087
= 3115 56
* 1 944
= 1816 3117
spec 63 758 814
spec 3118 17 3119
refl 3114
law 3121
subst 3116 1255 958 3120 3122
* 1 758
* 3124 17
* 5 944
* 3126 1
* 5 1816
= 3127 3128
spec 82 758 1397
spec 3129 17 3130
* 916 17
* 1937 114
= 3133 923
spec 3118 1 3119
refl 3132
law 3136
subst 3134 916 3124 3135 3137
= 1 3133
* 1937 1
* 944 56
= 3140 3141
* 1958 1
* 974 56
= 3143 3144
all 3145
spec 83 758 814
spec 3146 1 3147
spec 3142 17 3148
subst 3139 3132 3111 3149 3137
subst 3113 3132 3125 3138 3150
subst 3113 3125 3114 3131 3151
subst 3113 3114 3098 3123 3152
= 3100 1816
refl 3080
law 3155
subst 3154 67 921 926 3156
subst 3110 3111 3098 3153 3157
refl 3081
law 3159
subst 3109 3080 3098 3158 3160
subst 3103 3104 3099 3108 3161
subst 3102 3081 3099 3162 3160
= 3096 130
= 3095 1
* 958 1
* 114 944
* 3167 5
= 3168 1
* 17 3124
* 114 3126
= 3171 1
* 921 758
spec 1432 758 1433
* 67 758
* 150 944
= 3176 3117
refl 3175
law 3178
subst 3177 67 921 926 3179
= 1 3176
spec 1444 758 1447
subst 3181 3175 3170 3182 3179
subst 3172 3175 3173 3180 3183
subst 3172 3173 3098 3174 3184
* 17 916
* 114 1937
= 3187 383
refl 3186
law 3189
subst 3188 916 3124 3135 3190
* 3167 1
* 114 1816
= 3192 3193
spec 1445 758 1446
spec 3194 1 3195
subst 3169 3186 3170 3191 3196
subst 3169 3170 3098 3185 3197
= 3095 61
refl 1256
law 3200
subst 3199 1255 958 3120 3201
subst 3165 3166 3098 3198 3202
refl 3094
law 3204
subst 3164 1256 3098 3203 3205
subst 3097 3104 3099 3108 3206
subst 3097 3099 3081 3163 3207
+ 129 61
= 1926 3209
= 1 3087
refl 1255
law 3212
subst 3211 1255 272 814 3213
refl 563
law 3215
subst 3210 272 1255 3214 3216
subst 3093 3094 3081 3208 3217
subst 3092 563 3081 3218 814
+ 272 921
= 3089 3220
refl 3086
law 3222
subst 3221 1255 272 814 3223
subst 3090 561 3081 3219 3224
* 5 958
+ 3226 129
= 1 3089
+ 129 3226
+ 272 1
+ 1 272
= 3230 3231
spec 15 129 814
spec 3232 3226 3233
= 3089 3230
= 3088 1
* 958 5
* 3167 17
= 3238 1
* 5 758
* 17 3240
* 114 988
= 3242 1
* 1339 758
= 1423 1452
all 1444
spec 83 5 814
spec 3246 17 3247
spec 3245 758 3248
* 66 758
* 235 944
= 3251 3117
spec 924 5 925
refl 3250
law 3254
subst 3252 66 1339 3253 3255
= 1 3251
= 236 1374
spec 1445 5 1446
spec 3258 758 3259
subst 3257 3250 3241 3260 3255
subst 3243 3250 3244 3256 3261
subst 3243 3244 3226 3249 3262
* 17 1257
* 944 17
* 114 3265
= 3266 383
spec 3118 5 3119
refl 3264
law 3269
subst 3267 1257 3240 3268 3270
spec 3194 5 3195
subst 3239 3264 3241 3271 3272
subst 3239 3241 3226 3263 3273
= 3088 921
refl 3085
law 3276
subst 3275 1255 958 3120 3277
subst 3236 3237 3226 3274 3278
subst 3235 3085 3226 3279 3223
subst 3090 3229 3227 3234 3280
subst 3228 3086 3227 3281 3223
= 3072 3230
= 3071 1
* 758 1339
* 944 782
= 3286 1
* 5 1255
* 17 3087
= 3289 67
refl 3288
law 3291
subst 3290 1255 958 3120 3292
* 3240 17
* 988 1
* 17 1816
= 3295 3296
spec 3246 758 3247
spec 3297 17 3298
* 1257 17
* 3265 114
= 3301 923
refl 3300
law 3303
subst 3302 1257 3240 3268 3304
= 1 3301
* 3265 1
* 944 67
= 3307 3308
spec 3146 5 3147
spec 3309 17 3310
subst 3306 3300 3285 3311 3304
subst 3287 3300 3294 3305 3312
subst 3287 3294 3288 3299 3313
subst 3287 3288 3226 3293 3314
= 3071 1816
refl 3078
law 3317
subst 3316 66 1339 3253 3318
subst 3284 3285 3226 3315 3319
refl 3079
law 3321
subst 3283 3078 3226 3320 3322
subst 3084 3229 3227 3234 3323
subst 3084 3227 3086 3282 3324
subst 3084 3086 3081 3225 3325
mp 3082 3083 3326
intro 3327
mp 3076 3077 3328
intro 3329
mp 3070 814 3330
intro 3331
gen 3332
mp 566 814 3333
intro 3334
dne 3335
mp 3061 814 3336
intro 3337
gen 3338
mp 569 814 3339
intro 3340
dne 3341
mp 3053 814 3342
intro 3343
gen 3344
mp 618 814 3345
intro 3346
dne 3347
intro 3348
intro 3349
gen 3350
gen 3351
gen 3352
gen 3353
mp 625 3045 3354
intro 3355
spec 1932 1 814
= 595 593
spec 1920 5 814
+ 129 805
= 1 3360
refl 593
law 3362
subst 3361 593 595 814 3363
mp 3358 3359 3364
intro 3365
mp 1922 3357 3366
intro 3367
mp 1934 814 3368
intro 3369
gen 3370
mp 598 814 3371
intro 3372
dne 3373
mp 1925 814 3374
intro 3375
gen 3376
mp 601 814 3377
intro 3378
dne 3379
intro 3380
gen 3381
gen 3382
gen 3383
mp 615 3356 3384
intro 3385
= 2749 3046
imp 3387 86
all 3388
imp 3389 86
imp 3390 86
all 3391
imp 3392 86
= 2934 3054
imp 3394 86
all 3395
imp 3396 86
imp 3397 86
all 3398
imp 3399 86
+ 944 1958
= 3401 3063
imp 3402 86
all 3403
imp 3404 86
imp 3405 86
all 3406
imp 3407 86
* 1005 5
+ 974 3409
* 1005 1
+ 758 3411
= 3410 3412
imp 3413 86
all 3414
imp 3415 86
imp 3416 86
all 3417
imp 3418 86
* 974 135
+ 944 3420
= 3421 3063
imp 3422 86
all 3423
imp 3424 86
spec 3417 137 814
* 944 137
+ 758 3427
* 944 25
+ 129 3429
= 3428 3430
spec 3423 25 814
= 3421 1
+ 758 3087
+ 3434 1937
* 974 129
+ 944 3436
* 974 17
+ 3437 3438
= 3439 1
+ 272 3265
+ 3441 1937
+ 758 2428
+ 3443 3438
= 3444 1
+ 1938 3265
+ 758 3438
+ 3447 2428
= 3448 1
+ 3054 3265
+ 272 1958
+ 3451 2428
= 3452 1
+ 988 129
+ 3117 3454
* 974 137
+ 272 3456
= 1 3457
= 3457 1
+ 3117 988
+ 129 3460
* 5 974
* 114 974
+ 3462 3463
+ 272 3464
= 3465 1
+ 129 988
+ 3117 3467
+ 272 3463
+ 3462 3469
+ 3462 1
= 3470 3471
spec 3232 988 3233
refl 3468
law 3474
subst 3472 3467 3454 3473 3475
+ 272 3471
+ 3462 3230
= 3477 3478
+ 758 8
+ 758 1
+ 5 3481
= 3480 3482
all 3483
spec 34 129 814
spec 3484 3117 3485
spec 3479 988 3486
subst 3466 3468 3455 3476 3487
= 3457 3230
= 3456 1
* 944 42
+ 5 114
* 974 3492
= 3493 1
+ 1816 3265
+ 1958 2428
= 3496 1
+ 3117 3265
+ 3462 2428
= 3499 3471
* 1 974
= 1960 3501
spec 63 944 814
spec 3502 17 3503
refl 3498
law 3505
subst 3500 3265 988 3504 3506
+ 1 2428
= 3496 3508
spec 3502 1 3503
refl 3495
law 3511
subst 3509 1816 3117 3510 3512
subst 3497 3498 3460 3507 3513
* 974 8
+ 1958 1960
= 3515 3516
* 1005 8
+ 3409 3411
= 3518 3519
all 3520
spec 71 944 814
spec 3521 1 3522
spec 3517 17 3523
subst 3494 3495 3460 3514 3524
= 3456 1960
+ 1 114
= 115 3527
spec 15 17 814
spec 3528 1 3529
refl 3429
law 3531
subst 3526 25 42 3530 3532
subst 3490 3491 3460 3525 3533
refl 3430
law 3535
subst 3489 3429 3460 3534 3536
subst 3459 3461 3455 3488 3537
subst 3458 3430 3455 3538 3536
+ 3117 129
+ 3540 988
+ 3462 272
+ 3542 3463
= 3543 1
+ 3542 1
= 3545 3478
+ 1046 5
+ 3547 1
+ 1046 8
= 3548 3549
all 3550
spec 23 3117 814
spec 3551 129 3552
spec 3546 988 3553
subst 3544 3468 3455 3476 3554
+ 3540 3265
+ 3542 2428
= 3557 3545
refl 3556
law 3559
subst 3558 3265 988 3504 3560
= 3452 3508
= 3451 1
+ 129 3117
spec 3232 3117 3233
= 3451 3230
refl 3054
law 3567
subst 3566 1816 3117 3510 3568
subst 3563 3564 3540 3565 3569
refl 3450
law 3571
subst 3562 3054 3540 3570 3572
subst 3453 3556 3541 3561 3573
subst 3453 3541 3455 3555 3574
subst 3453 3455 3430 3539 3575
= 3448 3508
refl 3446
law 3578
subst 3577 1938 3054 814 3579
subst 3449 3450 3430 3576 3580
+ 988 272
+ 3126 3582
= 1 3448
+ 3126 272
+ 3585 988
+ 1019 758
+ 3587 3463
= 3588 1
+ 272 988
+ 3126 3590
+ 758 3463
+ 1019 3592
+ 1019 1
= 3593 3594
+ 1 758
= 3481 3596
spec 15 272 814
spec 3597 988 3598
refl 3591
law 3600
subst 3595 3590 3582 3599 3601
+ 3587 1
+ 1019 3481
= 3603 3604
* 114 1005
+ 3606 5
+ 3607 1
+ 3606 8
= 3608 3609
all 3610
spec 23 3126 814
spec 3611 272 3612
spec 3605 988 3613
subst 3589 3591 3583 3602 3614
+ 3585 3265
+ 3587 2428
= 3617 3603
refl 3616
law 3619
subst 3618 3265 988 3504 3620
= 3447 1
+ 272 3126
spec 3597 3126 3598
= 3447 3481
spec 3502 5 3503
refl 1938
law 3627
subst 3625 1937 3126 3626 3628
subst 3622 3623 3585 3624 3629
subst 3577 1938 3585 3630 3579
subst 3449 3616 3586 3621 3631
subst 3449 3586 3583 3615 3632
subst 3584 3446 3583 3633 3579
+ 3582 3126
+ 3463 758
+ 3636 1019
= 3637 1
+ 988 3585
+ 3463 3594
+ 3463 1
+ 1019 3641
= 3640 3642
* 129 1005
+ 3644 8
+ 3644 1
+ 5 3646
= 3645 3647
all 3648
spec 34 988 814
spec 3649 3126 3650
spec 3643 272 3651
+ 988 3623
+ 758 1019
+ 3463 3654
= 3655 3641
refl 3653
law 3657
subst 3656 3623 3585 3624 3658
+ 3636 1
+ 3463 3481
= 3660 3661
+ 3644 5
+ 3663 1
= 3664 3645
all 3665
spec 23 988 814
spec 3666 272 3667
spec 3662 3126 3668
subst 3638 3653 3639 3659 3669
subst 3638 3639 3583 3652 3670
+ 3582 1937
+ 3636 3438
= 3673 3660
refl 3672
law 3675
subst 3674 1937 3126 3626 3676
+ 1 3438
= 3444 3678
= 3443 1
= 3443 3481
refl 3441
law 3682
subst 3681 3265 988 3504 3683
subst 3680 3590 3582 3599 3684
refl 3442
law 3686
subst 3679 3441 3582 3685 3687
subst 3445 3672 3635 3677 3688
subst 3445 3635 3583 3671 3689
subst 3445 3583 3446 3634 3690
subst 3445 3446 3430 3581 3691
= 3439 3678
refl 3435
law 3694
subst 3693 3434 3441 814 3695
subst 3440 3442 3430 3692 3696
+ 3167 758
+ 3126 3698
= 1 3439
+ 3698 3126
* 129 974
+ 3702 944
+ 3703 1019
= 3704 1
+ 3126 758
+ 3167 3706
+ 3702 3594
+ 3702 1
+ 1019 3709
= 3708 3710
* 272 1005
+ 3712 8
+ 3712 1
+ 5 3714
= 3713 3715
all 3716
spec 34 3167 814
spec 3717 3126 3718
spec 3711 758 3719
+ 758 3126
+ 3167 3721
+ 944 1019
+ 3702 3723
= 3724 3709
+ 944 1
+ 1 944
= 3726 3727
spec 15 758 814
spec 3728 3126 3729
refl 3722
law 3731
subst 3725 3721 3706 3730 3732
+ 3703 1
+ 3702 3726
= 3734 3735
+ 3712 5
+ 3737 1
= 3738 3713
all 3739
spec 23 3167 814
spec 3740 758 3741
spec 3736 3126 3742
subst 3705 3722 3707 3733 3743
subst 3705 3707 3699 3720 3744
+ 3698 1937
+ 3703 3438
= 3747 3734
refl 3746
law 3749
subst 3748 1937 3126 3626 3750
= 3437 1
+ 758 3167
spec 3728 3167 3729
= 3437 3726
spec 3502 114 3503
refl 3434
law 3757
subst 3755 3087 3167 3756 3758
subst 3752 3753 3698 3754 3759
subst 3693 3434 3698 3760 3695
subst 3440 3746 3701 3751 3761
subst 3440 3701 3699 3745 3762
subst 3700 3435 3699 3763 3695
+ 3126 3167
+ 758 3765
+ 1019 3702
+ 944 3767
= 3768 1
+ 3126 3753
+ 944 3702
+ 1019 3771
= 3772 3594
refl 3770
law 3774
subst 3773 3753 3698 3754 3775
+ 944 3594
+ 1019 3726
= 3777 3778
+ 974 8
+ 974 1
+ 5 3781
= 3780 3782
all 3783
spec 34 758 814
spec 3784 3126 3785
spec 3779 3167 3786
subst 3769 3770 3699 3776 3787
= 3421 3726
= 3420 1
* 944 3492
+ 17 129
* 974 3792
= 3793 1
+ 1937 3087
+ 3438 3436
= 3796 1
+ 3126 3087
+ 1019 3436
= 3799 3594
refl 3798
law 3801
subst 3800 3087 3167 3756 3802
+ 1 3436
= 3796 3804
refl 3795
law 3806
subst 3805 1937 3126 3626 3807
subst 3797 3798 3765 3803 3808
* 974 25
+ 3438 1960
= 3810 3811
spec 3521 5 3522
spec 3812 114 3813
subst 3794 3795 3765 3809 3814
= 3420 1960
spec 3106 5 3107
refl 3427
law 3818
subst 3816 137 3492 3817 3819
subst 3790 3791 3765 3815 3820
refl 3428
law 3822
subst 3789 3427 3765 3821 3823
subst 3433 3766 3699 3788 3824
subst 3433 3699 3435 3764 3825
subst 3433 3435 3430 3697 3826
mp 3431 3432 3827
intro 3828
mp 3425 3426 3829
intro 3830
mp 3419 814 3831
intro 3832
gen 3833
mp 3057 814 3834
intro 3835
dne 3836
mp 3408 814 3837
intro 3838
gen 3839
mp 3060 814 3840
intro 3841
dne 3842
mp 3400 814 3843
intro 3844
gen 3845
mp 566 814 3846
intro 3847
dne 3848
mp 3393 814 3849
intro 3850
gen 3851
mp 569 814 3852
intro 3853
dne 3854
intro 3855
intro 3856
gen 3857
gen 3858
gen 3859
gen 3860
mp 592 3386 3861
intro 3862
+ 114 148
= 594 3864
imp 3865 86
all 3866
imp 3867 86
= 594 148
imp 3869 86
all 3870
imp 3871 86
+ 129 5
= 562 3873
imp 3874 86
all 3875
imp 3876 86
= 562 129
imp 3878 86
all 3879
imp 3880 86
imp 3877 3881
imp 1197 3882
= 916 18
imp 3884 86
all 3885
imp 3886 86
= 916 17
imp 3888 86
all 3889
imp 3890 86
imp 3887 3891
imp 920 3892
all 3893
spec 546 114 814
spec 3894 17 3895
spec 3883 150 3896
= 150 150
spec 3870 5 814
refl 150
law 3900
mp 3898 3899 3901
intro 3902
mp 3872 3897 3903
= 383 548
spec 3866 1 814
= 309 1
= 1 3864
refl 548
law 3909
subst 3908 548 549 814 3910
+ 0 309
= 1 3912
= 3912 1
+ 0 923
spec 3 923 814
= 3912 2
refl 549
law 3918
subst 3917 383 923 1073 3919
subst 3914 3915 923 3916 3920
subst 3913 549 923 3921 3919
subst 3907 923 549 3922 1073
subst 3907 549 548 3911 3923
mp 3905 3906 3924
intro 3925
mp 3868 3904 3926
mp 619 814 3927
intro 3928
gen 3929
mp 552 814 3930
intro 3931
dne 3932
mp 387 814 3933
intro 3934
gen 3935
mp 555 814 3936
intro 3937
dne 3938
intro 3939
gen 3940
gen 3941
mp 559 3863 3942
intro 3943
+ 5 17
= 383 3945
imp 3946 86
all 3947
imp 3948 86
= 594 18
imp 3950 86
all 3951
imp 3952 86
imp 3953 1191
imp 1489 3954
= 562 18
imp 3956 86
all 3957
imp 3958 86
imp 3959 1197
imp 886 3960
all 3961
spec 541 17 814
spec 3962 1 3963
spec 3955 5 3964
mp 537 3965 814
spec 2212 1 2213
subst 1191 8 13 3967 814
mp 3949 3966 3968
intro 3969
intro 3970
gen 3971
gen 3972
gen 3973
mp 547 3944 3974
intro 3975
+ 114 17
= 594 3977
imp 3978 86
all 3979
+ 129 114
+ 3981 1
= 3982 129
imp 3983 86
all 3984
imp 3985 86
refl 17
law 3987
subst 455 17 0 814 3988
spec 94 129 814
subst 920 0 17 3989 3990
intro 3991
= 115 0
imp 3993 86
all 3994
imp 3995 86
spec 407 17 814
+ 114 129
+ 3998 1
+ 0 129
= 3999 4000
imp 4001 86
all 4002
imp 4003 86
+ 3873 1
+ 0 5
= 4005 4006
imp 4007 86
all 4008
imp 4009 86
= 130 0
imp 4011 86
all 4012
imp 4013 86
imp 4010 4014
+ 272 5
+ 4016 1
= 4017 18
imp 4018 86
all 4019
imp 4020 86
= 3230 17
imp 4022 86
all 4023
imp 4024 86
imp 4021 4025
all 4026
spec 168 17 814
spec 4027 0 4028
spec 4015 114 4029
= 3982 4000
imp 4031 86
all 4032
imp 4033 86
= 3999 3981
imp 4035 86
all 4036
imp 4037 86
+ 129 272
+ 4039 1
+ 272 129
= 4040 4041
imp 4042 86
all 4043
imp 4044 86
+ 4041 1
= 4046 5
imp 4047 86
all 4048
imp 4049 86
= 4040 5
imp 4051 86
all 4052
imp 4053 86
imp 4050 4054
imp 4045 4055
+ 0 114
+ 272 758
+ 4058 1
= 4059 17
imp 4060 86
all 4061
imp 4062 86
= 4059 5
imp 4064 86
all 4065
imp 4066 86
imp 110 4067
imp 4063 4068
all 4069
+ 17 114
spec 127 4071 814
spec 4070 3977 4072
spec 4056 4057 4073
= 4071 3977
= 3998 1
imp 4076 4054
spec 112 4071 814
spec 4077 3977 4078
= 1 3981
spec 3106 17 3107
refl 3977
law 4082
subst 4080 3977 4071 4081 4083
mp 4075 4079 4084
mp 4038 4074 4085
= 130 4000
imp 4087 86
all 4088
imp 4089 86
= 4046 272
imp 4091 86
all 4092
imp 4093 86
= 3230 5
imp 4095 86
all 4096
imp 4097 86
imp 4098 4050
imp 4094 4099
+ 758 272
+ 4101 1
= 4102 17
imp 4103 86
all 4104
imp 4105 86
= 4102 5
imp 4107 86
all 4108
imp 4109 86
imp 110 4110
imp 4106 4111
all 4112
spec 127 3977 814
spec 4113 114 4114
spec 4100 4057 4115
mp 3986 4116 814
= 114 4057
= 129 1
imp 4119 4098
spec 112 114 814
spec 4120 4057 4121
= 1 4000
spec 3 114 814
refl 4057
law 4125
subst 4123 4057 114 4124 4126
mp 4118 4122 4127
mp 4090 4117 4128
mp 4034 4086 4129
mp 4004 4030 4130
mp 3996 3997 4131
mp 233 3992 4132
intro 4133
= 892 129
imp 4135 86
all 4136
imp 4137 86
= 3982 560
imp 4139 86
all 4140
imp 4141 86
= 4046 1255
imp 4143 86
all 4144
imp 4145 86
+ 1255 1
= 4147 5
imp 4148 86
all 4149
imp 4150 86
imp 4151 4050
imp 4146 4152
spec 4113 594 4114
spec 4153 114 4154
= 3977 594
= 3981 1
imp 4157 4050
spec 112 3977 814
spec 4158 594 4159
= 1 560
refl 594
law 4162
subst 4161 594 3977 814 4163
mp 4156 4160 4164
mp 4142 4155 4165
= 2141 129
imp 4167 86
all 4168
imp 4169 86
= 892 805
imp 4171 86
all 4172
imp 4173 86
* 758 114
= 4147 4175
imp 4176 86
all 4177
imp 4178 86
+ 4175 1
= 4180 5
imp 4181 86
all 4182
imp 4183 86
imp 4184 4151
imp 4179 4185
+ 3087 1
= 4187 17
imp 4188 86
all 4189
imp 4190 86
= 4187 5
imp 4192 86
all 4193
imp 4194 86
imp 110 4195
imp 4191 4196
all 4197
spec 127 594 814
spec 4198 309 4199
spec 4186 114 4200
= 3230 272
imp 4202 86
all 4203
imp 4204 86
= 3481 758
imp 4206 86
all 4207
imp 4208 86
= 4147 1257
imp 4210 86
all 4211
imp 4212 86
imp 110 4213
imp 4209 4214
= 3726 944
imp 4216 86
all 4217
imp 4218 86
+ 3265 1
= 4220 1937
imp 4221 86
all 4222
imp 4223 86
imp 110 4224
imp 4219 4225
all 4226
= 3781 114
imp 4228 86
all 4229
imp 4230 86
+ 3438 1
= 4232 150
imp 4233 86
all 4234
imp 4235 86
imp 110 4236
imp 4231 4237
all 4238
all 4239
spec 159 129 814
spec 4240 129 4241
spec 4227 1 4242
spec 4215 5 4243
spec 99 129 814
mp 4205 4244 4245
imp 123 86
= 8 114
imp 4248 86
all 4249
imp 4250 86
imp 4247 4251
spec 208 5 814
spec 4252 1 4253
mp 202 4254 814
mp 206 4246 4255
mp 4174 4201 4256
= 309 114
= 805 1
imp 4259 4184
spec 112 309 814
spec 4260 114 4261
mp 4258 4262 814
mp 4170 4257 4263
mp 4138 4166 4264
mp 3986 4134 4265
mp 1493 814 4266
intro 4267
= 916 129
imp 4269 86
all 4270
imp 4271 86
spec 4270 1 814
= 1918 3981
+ 1 1257
= 4275 3105
= 1257 129
imp 4276 4277
+ 1 3265
= 4279 13
= 3265 5
imp 4280 4281
all 4282
spec 46 562 814
spec 4283 114 4284
spec 4278 129 4285
= 2749 1
+ 805 562
+ 4175 1257
= 4289 1
* 272 25
* 758 137
= 4292 1
= 4292 916
refl 4291
law 4295
subst 4294 25 5 814 4296
subst 4293 560 3981 814 4297
= 1 4292
* 758 115
+ 4175 916
= 4300 4301
* 944 8
+ 1937 1816
= 4303 4304
all 4305
spec 71 272 814
spec 4306 17 4307
spec 4302 1 4308
subst 4299 4291 4288 4309 4296
subst 4290 4291 3981 4298 4310
= 2749 4275
= 1 4175
refl 805
law 4314
subst 4313 805 129 814 4315
refl 1918
law 4317
subst 4312 129 805 4316 4318
subst 4287 4288 3981 4311 4319
mp 4274 4286 4320
mp 1490 4273 4321
intro 4322
mp 4272 814 4323
intro 4324
gen 4325
mp 109 814 4326
intro 4327
dne 4328
mp 1493 814 4329
intro 4330
mp 202 4268 4331
intro 4332
dne 4333
mp 1493 814 4334
intro 4335
gen 4336
mp 3980 814 4337
intro 4338
dne 4339
mp 1489 814 4340
intro 4341
gen 4342
mp 386 814 4343
intro 4344
dne 4345
intro 4346
intro 4347
gen 4348
gen 4349
gen 4350
mp 542 3976 4351
intro 4352
mp 513 814 814
intro 4354
intro 4355
mp 515 814 4356
intro 4357
dne 4358
mp 412 814 814
intro 4360
intro 4361
mp 512 4359 4362
intro 4363
dne 4364
mp 412 814 4365
mp 515 814 2800
intro 4367
dne 4368
mp 503 814 4369
imp 507 503
imp 632 4371
= 67 114
imp 4373 86
all 4374
imp 4375 86
all 4372
imp 4377 86
imp 4376 4378
imp 4379 86
imp 4380 86
imp 2817 4381
mp 4380 814 814
intro 4383
intro 4384
mp 4382 814 4385
intro 4386
dne 4387
mp 4377 814 814
intro 4389
intro 4390
mp 4379 4388 4391
intro 4392
dne 4393
spec 4372 1 4394
mp 507 4395 814
mp 503 4396 814
intro 4397
intro 4398
gen 4399
mp 519 4370 4400
intro 4401
mp 522 4366 4402
intro 4403
intro 4404
gen 4405
gen 4406
gen 4407
mp 529 4353 4408
intro 4409
+ 17 51
+ 4411 1
+ 5 51
= 4412 4413
imp 4414 86
all 4415
imp 4416 86
= 4005 18
imp 4418 86
all 4419
imp 4420 86
= 130 17
imp 4422 86
all 4423
imp 4424 86
imp 4421 4425
all 4426
spec 168 5 814
spec 4427 1 4428
spec 166 51 4429
= 171 4413
imp 4431 86
all 4432
imp 4433 86
= 4412 170
imp 4435 86
all 4436
imp 4437 86
+ 114 51
+ 4439 1
= 4440 293
imp 4441 86
all 4442
imp 4443 86
= 4440 5
imp 4445 86
all 4446
imp 4447 86
imp 1685 4448
imp 4444 4449
+ 1 51
+ 129 51
+ 4452 1
= 4453 17
imp 4454 86
all 4455
imp 4456 86
= 4453 5
imp 4458 86
all 4459
imp 4460 86
imp 110 4461
imp 4457 4462
all 4463
spec 127 4413 814
spec 4464 6 4465
spec 4450 4451 4466
= 4413 6
= 4411 1
imp 4469 4448
spec 112 4413 814
spec 4470 6 4471
+ 51 5
= 1 170
= 170 1
spec 2212 51 2213
= 1 4411
s 3022
+ 17 0
s 4479
= 4480 195
refl 4478
law 4482
subst 4481 3022 5 3024 4483
addS 5 0
law 4485
subst 4469 4478 6 4484 4486
refl 4413
law 4488
subst 4477 4413 6 4487 4489
subst 4475 4413 4473 4476 4490
refl 6
law 4492
subst 4474 6 4473 4491 4493
subst 4469 4473 6 4494 4476
mp 4468 4472 4495
mp 4438 4467 4496
= 7 4413
imp 4498 86
all 4499
imp 4500 86
= 294 170
imp 4502 86
all 4503
imp 4504 86
imp 188 1685
imp 4505 4506
= 271 17
imp 4508 86
all 4509
imp 4510 86
= 271 5
imp 4512 86
all 4513
imp 4514 86
imp 110 4515
imp 4511 4516
all 4517
spec 127 6 814
spec 4518 195 4519
spec 4507 4451 4520
mp 175 4521 814
= 195 4451
= 6 1
imp 4524 188
spec 112 195 814
spec 4525 4451 4526
= 1 4413
spec 15 1 814
spec 14 51 4529
refl 4451
law 4531
subst 4528 4451 256 4530 4532
= 4413 1
+ 1 0
s 4535
= 4478 195
add0 1
law 4538
refl 4536
law 4540
subst 4537 4535 1 4539 4541
addS 1 0
law 4543
subst 4534 4536 195 4542 4544
subst 4528 4451 195 4545 4532
subst 4524 4451 256 4530 4546
subst 4524 256 4451 4533 4547
mp 4523 4527 4548
mp 4501 4522 4549
mp 4434 4497 4550
mp 4417 4430 4551
intro 4552
gen 4553
gen 4554
mp 499 4410 4555
intro 4556
imp 468 86
all 4558
imp 4559 86
imp 2137 86
all 4561
imp 4562 86
spec 4561 1 814
imp 342 2137
imp 314 2164
all 4566
imp 2260 2191
all 4568
all 4569
spec 472 114 814
spec 4570 17 4571
spec 4567 5 4572
spec 4565 1 4573
mp 377 4574 814
mp 468 4564 4575
intro 4576
mp 4563 814 4577
intro 4578
gen 4579
mp 447 814 4580
intro 4581
dne 4582
mp 4560 814 4583
intro 4584
gen 4585
mp 450 2570 4586
intro 4587
dne 4588
mp 494 814 4589
intro 4590
= 5 5
imp 193 4592
+ 56 17
= 4594 17
imp 4595 86
all 4596
imp 4597 86
imp 4598 86
imp 188 4599
imp 4600 86
imp 260 4601
imp 4602 86
imp 4593 4603
imp 4604 86
spec 492 5 814
intro 1343
mp 4593 814 4607
mp 4602 4608 2636
intro 4609
mp 4605 4606 4610
intro 4611
mp 494 814 4612
intro 4613
mp 194 4591 4614
intro 4615
dne 4616
gen 4617
gen 4618
mp 496 4557 4619
intro 4620
spec 825 17 826
= 256 170
imp 4623 86
all 4624
imp 4625 86
imp 188 260
imp 4626 4627
imp 110 260
imp 479 4629
all 4630
spec 127 51 814
spec 4631 195 4632
spec 4628 17 4633
imp 104 426
spec 177 0 814
spec 4635 1 4636
mp 104 4637 2564
mp 426 4634 4638
mp 376 814 1719
intro 4640
dne 4641
mp 372 4639 4642
mp 333 4622 4643
mp 1698 4644 3989
intro 4645
dne 4646
intro 4647
mp 456 814 4648
mp 372 814 4642
spec 459 5 814
mp 376 814 2275
intro 4652
dne 4653
mp 374 4651 4654
intro 4655
mp 461 4650 4656
intro 4657
intro 4658
mp 465 4649 4659
intro 4660
intro 4661
gen 4662
gen 4663
gen 4664
gen 4665
mp 473 4621 4666
intro 4667
spec 261 1 814
mp 260 4669 814
imp 358 86
all 4671
imp 4672 86
imp 2053 86
all 4674
imp 4675 86
subst 474 5 195 814 1343
= 7 170
imp 4678 86
all 4679
imp 4680 86
* 170 1
+ 4682 5
= 4683 129
imp 4684 86
all 4685
imp 4686 86
imp 4687 86
imp 4681 4688
imp 4689 86
imp 4690 86
all 4691
spec 444 1 814
spec 443 17 4693
* 293 5
+ 4695 1
= 4696 272
imp 4697 86
imp 1665 4698
imp 4699 86
imp 4700 86
all 4701
imp 4702 86
imp 4703 86
all 4704
imp 4705 86
= 7 273
imp 4707 86
all 4708
imp 4709 86
+ 278 1
= 4711 758
imp 4712 86
imp 4710 4713
imp 4714 86
imp 4715 86
all 4716
imp 4717 86
imp 4718 86
all 4719
imp 4720 86
spec 4719 1 814
= 171 293
imp 4723 86
all 4724
imp 4725 86
imp 4726 4685
imp 4727 86
spec 4701 5 814
mp 4726 814 814
mp 4684 4730 814
intro 4731
mp 4728 4729 4732
intro 4733
mp 4703 4722 4734
intro 4735
mp 4721 814 4736
intro 4737
gen 4738
mp 4686 814 4739
intro 4740
dne 4741
intro 4742
mp 4687 814 814
intro 4744
intro 4745
mp 4689 814 4746
intro 4747
dne 4748
mp 4687 4743 4749
intro 4750
mp 4681 814 814
intro 4752
intro 4753
mp 4689 814 4754
intro 4755
dne 4756
mp 4681 4751 4757
intro 4758
mp 4690 4759 814
mp 4706 814 4760
intro 4761
gen 4762
mp 4692 4694 4763
intro 4764
dne 4765
subst 4676 195 5 4677 4766
mp 4673 814 4767
intro 4768
gen 4769
mp 198 4670 4770
intro 4771
dne 4772
intro 4773
gen 4774
gen 4775
mp 454 4668 4776
intro 4777
= 433 170
imp 4779 86
all 4780
imp 4781 86
imp 4782 86
imp 431 4783
imp 4784 86
imp 4785 86
all 4786
imp 4787 86
imp 443 4788
all 4789
= 4683 0
imp 4791 86
all 4792
imp 4793 86
imp 4794 86
imp 4681 4795
imp 4796 86
imp 4797 86
all 4798
imp 4799 86
ind 443
+ 55 0
= 4802 0
imp 4803 86
all 4804
imp 4805 86
imp 4806 86
imp 426 4807
imp 4808 86
spec 4798 0 814
spec 426 1 814
mp 426 814 4811
* 195 0
+ 4813 0
= 4814 0
spec 4804 0 814
* 6 0
+ 4817 0
= 4818 1
mul0 195
law 4820
add0 4813
law 4822
subst 4819 4813 0 4821 4823
mp 4815 4816 4824
intro 4825
mp 4806 4812 4826
intro 4827
mp 4809 4810 4828
intro 4829
mp 4800 4801 4830
+ 281 5
= 4832 293
imp 4833 86
all 4834
imp 4835 86
imp 4836 86
imp 1665 4837
imp 4838 86
imp 4839 86
all 4840
imp 4841 86
mp 437 814 814
intro 4843
intro 4844
mp 439 814 4845
intro 4846
dne 4847
* 273 1
+ 4849 5
= 4850 270
imp 4851 86
all 4852
imp 4853 86
imp 4854 86
imp 4710 4855
imp 4856 86
imp 4857 86
all 4858
imp 4859 86
= 6 293
imp 4861 86
s 170
+ 4863 1
= 4864 270
imp 4865 86
all 4866
imp 4867 86
+ 281 170
= 4869 293
imp 4870 86
all 4871
imp 4872 86
imp 4873 86
imp 4868 4874
imp 4875 86
spec 4858 6 814
= 171 270
imp 4878 86
all 4879
imp 4880 86
imp 4475 86
s 293
+ 4883 1
= 4884 5
imp 4885 86
all 4886
imp 4887 86
imp 4882 4888
imp 1685 4889
spec 212 6 814
spec 4890 293 4891
mp 4881 4892 814
mp 4862 4893 814
mp 4868 814 4894
+ 432 6
= 4896 170
spec 4871 1 814
+ 278 170
= 4899 1
s 433
+ 278 17
s 4902
= 4903 195
refl 4901
law 4905
subst 4904 433 17 814 4906
addS 432 5
law 4908
subst 4900 4901 170 4907 4909
mp 4897 4898 4910
intro 4911
mp 4873 4895 4912
intro 4913
mp 4876 4877 4914
intro 4915
mp 4860 814 4916
intro 4917
= 256 270
imp 4919 86
all 4920
imp 4921 86
+ 281 0
= 4923 293
imp 4924 86
all 4925
imp 4926 86
imp 4927 86
imp 4922 4928
imp 4929 86
spec 4858 0 814
spec 426 114 814
mp 4922 814 4932
* 293 195
+ 4934 0
= 4935 170
spec 4925 195 814
* 270 6
+ 4938 0
= 4939 1
+ 432 293
+ 278 270
= 4942 1
+ 61 1
+ 61 170
= 4944 4945
= 1 270
subst 4474 6 293 814 4493
refl 293
law 4949
subst 4947 293 6 4948 4950
+ 55 6
refl 4952
law 4953
subst 4946 6 293 4951 4954
subst 4943 4896 170 4910 4955
mulS 293 1
law 4957
add0 4934
law 4959
subst 4940 4934 4941 4958 4960
subst 4940 4941 170 4956 4961
mp 4936 4937 4962
intro 4963
mp 4927 4933 4964
intro 4965
mp 4930 4931 4966
intro 4967
mp 4860 814 4968
intro 4969
mp 4862 4918 4970
intro 4971
dne 4972
mp 4860 814 4973
intro 4974
gen 4975
mp 436 4848 4976
intro 4977
dne 4978
intro 4979
mp 431 814 814
intro 4981
intro 4982
mp 439 814 4983
intro 4984
dne 4985
mp 431 4980 4986
mp 4842 814 4987
intro 4988
gen 4989
mp 442 814 4990
intro 4991
dne 4992
intro 4993
gen 4994
mp 4790 4831 4995
gen 4996
mp 445 4778 4997
intro 4998
gen 4638
mp 427 4999 5000
intro 5001
mp 94 814 1350
spec 89 1 814
mp 89 814 5004
intro 814
intro 5006
gen 5007
mp 415 5005 5008
intro 5009
mp 418 5003 5010
intro 5011
gen 5012
mp 422 5002 5013
intro 5014
spec 216 1 814
spec 215 0 5016
mp 406 5017 814
mp 104 5018 2564
intro 5019
gen 5020
mp 408 5015 5021
intro 5022
= 150 17
= 148 1
= 148 594
= 310 114
imp 5027 86
imp 308 5028
imp 5029 86
imp 5030 86
all 5031
imp 5032 86
imp 697 5033
imp 5034 86
imp 869 5035
imp 5036 86
= 149 114
imp 5038 86
imp 308 5039
imp 5040 86
imp 5041 86
all 5042
imp 5043 86
imp 697 5044
imp 5045 86
imp 2113 5046
imp 5047 86
imp 803 233
* 272 114
+ 5050 1
= 5051 129
imp 5052 86
imp 891 5053
imp 5054 86
imp 5055 86
all 5056
imp 5057 86
imp 822 5058
imp 5059 86
imp 5049 5060
imp 5061 86
imp 891 4136
imp 5063 86
imp 5064 86
all 5065
imp 5066 86
imp 822 5067
imp 5068 86
imp 887 5069
imp 5070 86
imp 5071 316
imp 5062 5072
imp 1285 328
= 4147 272
imp 5075 86
imp 2385 5076
imp 5077 86
imp 5078 86
all 5079
imp 5080 86
imp 1769 5081
imp 5082 86
imp 5074 5083
imp 5084 86
imp 1285 193
= 2386 272
imp 5087 86
imp 2385 5088
imp 5089 86
imp 5090 86
all 5091
imp 5092 86
imp 1769 5093
imp 5094 86
imp 5086 5095
imp 5096 86
imp 5097 106
imp 5085 5098
all 5099
= 338 758
imp 5101 86
imp 337 5102
imp 5103 86
imp 5104 86
all 5105
imp 5106 86
imp 333 5107
imp 5108 86
imp 329 5109
imp 5110 86
= 351 758
imp 5112 86
imp 337 5113
imp 5114 86
imp 5115 86
all 5116
imp 5117 86
imp 333 5118
imp 5119 86
imp 350 5120
imp 5121 86
imp 5122 106
imp 5111 5123
all 5124
all 5125
spec 367 17 814
spec 5126 114 5127
spec 5100 5 5128
spec 5073 1 5129
mp 5048 5130 814
+ 383 0
= 5132 17
imp 5133 86
imp 697 5134
imp 5135 86
imp 891 4168
imp 5137 86
imp 5138 86
all 5139
imp 5140 86
imp 822 5141
imp 5142 86
imp 2140 5143
imp 5144 86
imp 5030 5145
imp 5064 5085
all 5147
imp 2050 5111
all 5149
all 5150
spec 381 17 814
spec 5151 114 5152
spec 5148 1 5153
spec 5146 0 5154
= 0 114
imp 5156 86
= 2 129
imp 5158 86
all 5159
imp 5160 86
spec 1705 114 1706
spec 104 114 814
mp 5161 5162 5163
subst 193 0 114 814 1711
mp 691 814 5165
intro 5166
mp 5157 5164 5167
mp 697 814 5168
+ 309 0
= 5170 1
subst 1294 383 923 1073 1296
+ 923 0
add0 923
law 5174
= 5170 4535
refl 5132
law 5177
subst 5176 383 923 1073 5178
subst 5171 5173 923 5175 5179
subst 5171 923 383 5172 5180
subst 5171 383 17 814 5181
mp 5133 5169 5182
intro 5183
mp 5136 5155 5184
mp 5037 5131 5185
subst 5026 5 1 5186 3901
subst 5025 383 17 814 5187
mp 5024 814 5188
intro 5189
* 0 17
= 5191 1
= 2293 1
= 2293 61
refl 114
law 5195
subst 2007 114 0 814 5196
refl 48
law 5198
subst 5194 0 114 5197 5199
subst 5193 383 17 814 5200
= 1 2293
spec 49 1 814
subst 5202 48 0 5203 5199
subst 5192 0 48 5204 2294
subst 5192 48 17 5201 5205
= 148 921
subst 5207 114 0 814 3901
subst 5025 2293 17 5206 5208
mp 5024 814 5209
intro 5210
mp 795 5190 5211
intro 5212
dne 5213
mp 5024 814 5214
intro 5215
gen 5216
mp 386 814 5217
intro 5218
dne 5219
intro 5220
intro 5221
gen 5222
gen 5223
gen 5224
mp 403 5023 5225
intro 5226
mp 329 814 4648
spec 343 1 814
mp 377 5229 814
intro 5230
intro 5231
mp 346 5228 5232
intro 5233
intro 5234
gen 5235
gen 5236
gen 5237
gen 5238
mp 382 5227 5239
intro 5240
mp 333 2321 1715
mp 2121 814 814
intro 5243
intro 5244
mp 2123 814 5245
intro 5246
dne 5247
mp 697 5248 5168
= 114 17
imp 5250 189
= 5051 758
imp 5252 86
imp 891 5253
imp 5254 86
= 129 114
imp 5256 317
imp 5257 86
imp 5255 5258
imp 2362 5259
spec 2397 17 2465
spec 5260 1 5261
mp 2353 5262 814
mp 2117 5263 814
mp 5250 814 814
intro 5265
intro 5266
mp 5251 5264 5267
intro 5268
dne 5269
intro 5270
mp 2114 814 814
intro 5272
intro 5273
mp 2116 814 5274
intro 5275
dne 5276
mp 2114 5271 5277
intro 5278
mp 308 814 814
intro 5280
intro 5281
mp 2116 814 5282
intro 5283
dne 5284
mp 308 5279 5285
intro 5286
mp 2117 5287 814
mp 5250 814 5288
intro 5289
gen 5290
mp 2119 5249 5291
intro 5292
dne 5293
intro 5294
mp 339 5295 2523
intro 5296
mp 337 5297 2531
intro 5298
mp 342 5299 814
mp 37 814 5300
intro 5301
gen 5302
mp 344 5242 5303
intro 5304
dne 5305
mp 106 814 5306
intro 5307
mp 350 814 814
intro 5309
intro 5310
mp 361 814 5311
intro 5312
dne 5313
mp 233 5314 814
subst 1623 1 0 5315 2631
mp 329 814 814
intro 5317
intro 5318
mp 348 814 5319
intro 5320
dne 5321
mp 233 5322 814
subst 316 0 1 5316 5323
mp 106 814 5324
intro 5325
mp 234 5308 5326
intro 5327
dne 5328
intro 5329
intro 5330
gen 5331
gen 5332
gen 5333
gen 5334
mp 368 5241 5335
intro 5336
= 272 195
imp 5338 86
all 5339
spec 261 129 814
= 256 293
imp 5342 86
all 5343
imp 5344 86
imp 4515 260
imp 4922 5346
spec 4631 170 4632
spec 5347 129 5348
spec 4635 17 4636
mp 1703 5350 1708
mp 5345 5349 5351
intro 2478
intro 5353
mp 303 814 5354
intro 5355
dne 5356
mp 298 5352 5357
mp 822 5341 5358
= 129 17
imp 315 86
imp 5360 5361
imp 5362 86
= 271 6
imp 5364 86
all 5365
imp 5366 86
* 195 129
+ 5368 114
= 5369 758
imp 5370 86
imp 5367 5371
imp 5372 86
* 195 17
+ 5374 5
= 5375 758
imp 5376 86
imp 175 5377
imp 5378 86
= 115 272
imp 5380 86
all 5381
imp 5382 86
= 3230 114
imp 5384 86
all 5385
imp 5386 86
= 3481 5
imp 5388 86
all 5389
imp 5390 86
= 8 758
imp 5392 86
all 5393
imp 5394 86
= 272 1
imp 5395 5396
imp 5391 5397
spec 216 129 814
spec 5398 17 5399
* 6 114
+ 5401 17
= 5402 944
+ 55 129
= 5404 944
imp 5405 1648
imp 5403 5406
imp 4505 5407
= 271 293
imp 5409 86
all 5410
imp 5411 86
* 170 5
+ 5413 114
= 5414 974
+ 4682 272
= 5416 974
imp 5417 206
imp 5415 5418
imp 5412 5419
all 5420
+ 273 1
= 5422 270
imp 5423 86
all 5424
imp 5425 86
+ 4695 129
= 5427 1005
+ 432 17
= 5429 1005
imp 5430 206
imp 5428 5431
imp 5426 5432
all 5433
all 5434
= 279 1033
= 282 1033
imp 5437 206
imp 5436 5438
imp 277 5439
all 5440
all 5441
all 5442
v n11
= 279 5444
= 282 5444
imp 5446 206
imp 5445 5447
imp 277 5448
all 5449
all 5450
all 5451
all 5452
spec 291 758 814
spec 5453 1 5454
spec 5443 5 5455
spec 5435 114 5456
spec 5421 17 5457
spec 5408 129 5458
mp 175 5459 814
mp 5376 5460 814
mp 5370 5461 814
mp 5387 5400 5462
= 5422 170
imp 5464 86
all 5465
imp 5466 86
* 6 272
+ 5468 129
= 5469 944
+ 55 17
= 5471 944
imp 5472 5395
imp 5470 5473
imp 5467 5474
s 758
+ 5476 1
= 5477 293
imp 5478 86
all 5479
imp 5480 86
+ 5413 272
= 5482 974
+ 4682 114
= 5484 974
imp 5485 206
imp 5483 5486
imp 5481 5487
all 5488
s 944
+ 5490 1
= 5491 270
imp 5492 86
all 5493
imp 5494 86
+ 4695 758
= 5496 1005
imp 5497 5431
imp 5495 5498
all 5499
all 5500
spec 5443 114 5455
spec 5501 5 5502
spec 5489 129 5503
spec 5475 17 5504
mp 5367 5505 814
mp 5370 5506 814
mp 5376 5507 814
mp 5383 5463 5508
mp 5360 814 5509
+ 5368 5
= 5369 5511
= 3105 42
imp 5513 5360
= 3231 13
imp 5515 2391
all 5516
spec 46 114 814
spec 5517 5 5518
spec 5514 5368 5519
= 5469 1
= 944 1
= 5402 5471
subst 829 129 17 5509 844
refl 5375
law 5525
subst 5523 17 129 5524 5526
= 1 5402
subst 5528 5375 758 814 5526
subst 5522 5375 5511 5527 5529
subst 5521 758 5511 5530 814
mp 5512 5520 5531
mp 315 5510 5532
intro 5533
intro 5534
mp 5376 814 814
intro 5536
intro 5537
mp 5378 814 5538
intro 5539
dne 5540
mp 5376 5535 5541
intro 5542
mp 175 814 814
intro 5544
intro 5545
mp 5378 814 5546
intro 5547
dne 5548
mp 175 5543 5549
intro 5550
+ 923 17
= 5552 944
imp 5553 86
imp 1685 5554
imp 5555 86
subst 5556 272 195 814 814
mp 5379 5551 5557
intro 5558
mp 5370 814 814
intro 5560
intro 5561
mp 5372 814 5562
intro 5563
dne 5564
mp 5370 5559 5565
intro 5566
mp 5367 814 814
intro 5568
intro 5569
mp 5372 814 5570
intro 5571
dne 5572
mp 5367 5567 5573
intro 5574
= 5422 5
imp 5576 86
all 5577
imp 5578 86
+ 1065 129
= 5580 944
imp 5581 86
imp 5579 5582
imp 5583 86
subst 5584 272 195 814 814
mp 5373 5575 5585
mp 5363 814 5586
intro 5587
gen 5588
mp 5340 5359 5589
intro 5590
dne 5591
intro 5592
intro 5593
gen 5594
gen 5595
gen 5596
gen 5597
gen 5598
gen 5599
mp 327 5337 5600
intro 5601
* 273 17
+ 5603 129
s 5604
+ 5605 1
= 5606 5604
imp 5607 86
all 5608
imp 5609 86
spec 183 279 814
* 273 5
+ 5612 114
+ 5613 1
= 5614 5604
imp 5615 86
all 5616
imp 5617 86
= 5606 5613
imp 5619 86
all 5620
imp 5621 86
* 5476 114
+ 5623 272
s 5624
+ 5625 1
* 5476 17
+ 5627 129
= 5626 5628
imp 5629 86
all 5630
imp 5631 86
+ 5628 1
= 5633 5
imp 5634 86
all 5635
imp 5636 86
= 5626 5
imp 5638 86
all 5639
imp 5640 86
imp 5637 5641
imp 5632 5642
* 5490 129
+ 5644 758
s 5645
+ 5646 1
= 5647 17
imp 5648 86
all 5649
imp 5650 86
= 5647 5
imp 5652 86
all 5653
imp 5654 86
imp 110 5655
imp 5651 5656
all 5657
s 279
spec 127 5659 814
spec 5658 282 5660
spec 5643 279 5661
+ 5603 273
+ 5663 1
= 5664 5613
imp 5665 86
all 5666
imp 5667 86
= 5606 5663
imp 5669 86
all 5670
imp 5671 86
+ 5623 5476
= 5626 5673
imp 5674 86
all 5675
imp 5676 86
+ 5673 1
= 5678 5
imp 5679 86
all 5680
imp 5681 86
imp 5682 5641
imp 5677 5683
spec 5658 4942 5660
spec 5684 282 5685
+ 5603 270
+ 5687 1
= 5688 5663
imp 5689 86
all 5690
imp 5691 86
= 5606 5687
imp 5693 86
all 5694
imp 5695 86
+ 5623 273
= 5626 5697
imp 5698 86
all 5699
imp 5700 86
+ 5697 1
= 5702 5
imp 5703 86
all 5704
imp 5705 86
imp 5706 5641
imp 5701 5707
+ 278 293
spec 5658 5709 5660
spec 5708 4942 5710
= 5659 5709
= 5605 1
imp 5713 5641
spec 112 5659 814
spec 5714 5709 5715
= 1 5687
addS 278 114
law 5718
refl 5709
law 5720
subst 5717 5709 5659 5719 5721
mp 5712 5716 5722
mp 5696 5711 5723
+ 5603 1
= 5725 5603
imp 5726 86
all 5727
imp 5728 86
+ 5623 1
= 5730 5623
imp 5731 86
all 5732
imp 5733 86
+ 5623 5
= 5702 5735
imp 5736 86
all 5737
imp 5738 86
imp 5579 5739
imp 5734 5740
+ 5644 1
= 5742 5644
imp 5743 86
all 5744
imp 5745 86
+ 5644 17
+ 5747 1
+ 5644 5
= 5748 5749
imp 5750 86
all 5751
imp 5752 86
imp 110 5753
imp 5746 5754
all 5755
s 974
* 5757 272
+ 5758 1
= 5759 114
imp 5760 86
all 5761
imp 5762 86
+ 5758 17
+ 5764 1
= 5765 137
imp 5766 86
all 5767
imp 5768 86
imp 110 5769
imp 5763 5770
all 5771
all 5772
spec 146 278 814
spec 5773 278 5774
spec 5756 293 5775
spec 5741 270 5776
spec 99 278 814
mp 5729 5777 5778
mp 277 5779 814
mp 5692 5724 5780
mp 5672 5686 5781
+ 5612 1
= 5783 5613
imp 5784 86
all 5785
imp 5786 86
= 5664 5612
imp 5788 86
all 5789
imp 5790 86
= 5678 5627
imp 5792 86
all 5793
imp 5794 86
+ 5627 1
= 5796 5
imp 5797 86
all 5798
imp 5799 86
imp 5800 5682
imp 5795 5801
+ 5644 5490
+ 5803 1
= 5804 17
imp 5805 86
all 5806
imp 5807 86
= 5804 5
imp 5809 86
all 5810
imp 5811 86
imp 110 5812
imp 5808 5813
all 5814
spec 127 4942 814
spec 5815 281 5816
spec 5802 282 5817
* 273 170
+ 5819 1
= 5820 5612
imp 5821 86
all 5822
imp 5823 86
= 5664 5819
imp 5825 86
all 5826
imp 5827 86
* 5476 293
= 5678 5829
imp 5830 86
all 5831
imp 5832 86
+ 5829 1
= 5834 5
imp 5835 86
all 5836
imp 5837 86
imp 5838 5682
imp 5833 5839
spec 5815 4938 5816
spec 5840 281 5841
= 4942 4938
= 5663 1
imp 5844 5682
spec 112 4942 814
spec 5845 4938 5846
= 1 5819
mulS 270 5
law 5849
refl 4938
law 5851
subst 5848 4938 4942 5850 5852
mp 5843 5847 5853
mp 5828 5842 5854
= 5422 273
imp 5856 86
all 5857
imp 5858 86
= 5477 5476
imp 5860 86
all 5861
imp 5862 86
* 5476 5
= 5834 5864
imp 5865 86
all 5866
imp 5867 86
imp 1685 5868
imp 5863 5869
= 5491 5490
imp 5871 86
all 5872
imp 5873 86
* 5490 17
+ 5875 1
* 5490 5
= 5876 5877
imp 5878 86
all 5879
imp 5880 86
imp 110 5881
imp 5874 5882
all 5883
+ 5757 1
= 5885 114
imp 5886 86
all 5887
imp 5888 86
* 5757 17
+ 5890 1
= 5891 150
imp 5892 86
all 5893
imp 5894 86
imp 110 5895
imp 5889 5896
all 5897
all 5898
spec 159 270 814
spec 5899 270 5900
spec 5884 6 5901
spec 5870 1 5902
spec 99 270 814
mp 5859 5903 5904
mp 188 5905 814
mp 5824 5855 5906
mp 5791 5818 5907
= 282 282
spec 5785 17 814
refl 282
law 5911
mp 5909 5910 5912
intro 5913
mp 5787 5908 5914
mp 5668 5782 5915
mp 5622 5662 5916
= 282 279
= 5613 1
imp 5919 5637
spec 112 282 814
spec 5920 279 5921
= 1 5604
refl 279
law 5924
subst 5923 279 272 814 5925
subst 5919 272 279 5926 814
mp 5918 5922 5927
mp 5618 5917 5928
mp 5610 5611 5929
intro 5930
imp 206 86
spec 268 1 814
spec 267 5 5933
mp 5932 5934 814
mp 188 5931 5935
intro 5936
dne 5937
intro 5938
intro 5939
intro 5940
gen 5941
gen 5942
gen 5943
gen 5944
gen 5945
gen 5946
mp 292 5602 5947
intro 5948
imp 1623 86
spec 212 1 814
spec 211 5 5951
mp 206 5952 4255
imp 316 123
spec 112 5 814
spec 5954 1 5955
subst 1623 1 5 814 2631
mp 106 5956 5957
mp 110 814 5958
intro 5959
mp 5950 5953 5960
intro 5961
gen 5962
gen 5963
mp 269 5949 5964
intro 5965
spec 200 1 814
mp 194 5967 2634
intro 5968
gen 5969
mp 262 5966 5970
intro 5971
subst 5202 48 5 814 5199
subst 316 48 0 5203 5973
mp 328 814 5974
intro 5975
gen 5976
mp 252 814 5977
intro 5978
dne 5979
intro 5980
gen 5981
mp 255 5972 5982
intro 5983
spec 385 1 814
= 129 195
imp 5986 86
all 5987
spec 200 114 814
mp 795 5989 814
* 150 195
= 5991 222
* 148 195
* 114 195
= 5993 5994
= 148 114
imp 5995 5996
* 5050 195
= 5998 223
= 5050 5
imp 5999 6000
all 6001
spec 231 150 814
spec 6002 17 6003
spec 5997 1 6004
* 148 1
= 6006 383
* 148 272
= 6008 1
* 2336 17
= 6010 1
spec 1066 17 1067
subst 6011 148 777 6012 814
* 5 1140
= 1 6010
* 1180 17
= 6016 1
* 129 772
= 6018 1
* 1137 129
* 777 1
* 17 594
= 6021 6022
spec 3246 114 3247
spec 6023 129 6024
= 6008 1065
spec 1063 5 1072
refl 1436
law 6028
subst 6026 150 1137 6027 6029
= 1 6008
* 129 67
= 6006 6032
spec 1412 5 1413
spec 6033 129 6034
subst 6031 1436 1427 6035 6029
subst 6019 1436 6020 6030 6036
subst 6019 6020 6014 6025 6037
* 129 805
= 6039 594
spec 1066 5 1067
refl 1453
law 6042
subst 6040 309 930 6041 6043
* 1180 1
* 129 562
= 6045 6046
spec 1412 129 1413
spec 6047 5 6048
subst 6017 1453 1427 6044 6049
subst 6017 1427 6014 6038 6050
= 6010 921
spec 1066 114 1067
refl 1372
law 6054
subst 6052 299 1140 6053 6055
subst 6011 1424 6014 6051 6056
subst 6015 1372 6014 6057 6055
subst 6009 6020 6014 6025 6030
subst 6009 6014 1372 6058 6059
subst 6009 1372 777 6013 6060
subst 6007 129 195 814 6061
mp 5992 6005 6062
mp 5024 814 6063
intro 6064
gen 6065
mp 5988 5990 6066
intro 6067
dne 6068
mp 241 5985 6069
intro 6070
mp 387 814 6071
intro 6072
gen 6073
mp 239 814 6074
intro 6075
dne 6076
intro 6077
intro 6078
gen 6079
gen 6080
gen 6081
mp 249 5984 6082
intro 6083
imp 119 86
= 223 222
= 115 129
imp 6087 86
all 6088
imp 6089 86
= 222 5994
imp 6091 1739
imp 6090 6092
= 5994 223
imp 6094 315
imp 4425 6095
all 6096
spec 228 5 814
spec 6097 17 6098
spec 6093 1 6099
imp 1675 86
imp 6101 1648
spec 208 17 814
spec 6102 5 6103
mp 6085 6104 814
mp 731 6100 6105
* 114 6
= 1 6107
refl 222
law 6109
subst 6108 222 223 814 6110
mp 6086 6106 6111
subst 474 5 17 6112 1343
mp 37 814 6113
intro 6114
= 5994 222
imp 6116 5250
imp 134 6117
* 129 195
= 6119 223
imp 6120 2367
imp 4025 6121
all 6122
spec 228 17 814
spec 6123 5 6124
spec 6118 1 6125
mp 119 6126 814
mp 224 6127 814
mp 37 814 6128
intro 6129
mp 6085 6115 6130
intro 6131
dne 6132
intro 6133
gen 6134
gen 6135
gen 6136
mp 232 6084 6137
intro 6138
* 1 6
= 6140 0
= 129 130
+ 129 0
= 1 6143
refl 2084
law 6145
subst 6144 2084 114 2086 6146
subst 6142 0 1 2632 6147
subst 4119 115 17 814 6148
intro 6149
= 4944 0
+ 1339 1
= 6152 0
imp 6153 193
spec 220 61 814
spec 6154 1 6155
+ 1339 5
= 6157 1
* 5 170
= 1 6159
mulS 1 5
law 6161
refl 6140
law 6163
subst 6160 6140 4944 6162 6164
subst 6158 6140 0 814 6165
mp 6151 6156 6166
mp 193 6150 6167
intro 6168
+ 6107 6140
+ 6107 0
= 6170 6171
+ 1 6159
= 6173 4535
= 6159 0
imp 6174 6175
* 17 293
+ 1 6177
= 6178 13
= 6177 5
imp 6179 6180
all 6181
spec 46 6140 814
spec 6182 0 6183
spec 6176 6107 6184
* 129 170
+ 6186 6159
= 6187 1
* 115 6
* 3873 170
= 6190 1
* 17 6
* 114 170
= 6193 1
+ 6186 0
= 1 6195
add0 6107
law 6197
refl 6171
law 6199
subst 6196 6171 6107 6198 6200
= 1 6186
refl 6107
law 6203
subst 6202 6107 6192 814 6204
subst 6194 6107 6171 6201 6205
* 1 170
= 6190 6207
refl 6189
law 6209
subst 6208 115 17 814 6210
subst 6191 6192 6171 6206 6211
+ 1137 114
+ 61 6213
+ 1 6214
= 1 6190
* 3527 4473
+ 5 129
+ 51 17
* 6218 6219
= 6220 1
+ 1 61
+ 6222 6213
+ 5 1339
+ 6224 1
+ 5 6152
= 6225 6226
spec 23 1 814
spec 22 61 6228
spec 6227 6213 6229
* 1 4473
* 114 4473
+ 6231 6232
* 5 6219
* 129 6219
+ 6234 6235
= 6236 1
+ 6222 6232
+ 6224 6235
= 6239 6225
= 6235 1
+ 114 1137
spec 3106 1137 3107
* 114 51
+ 6244 150
* 129 51
+ 6246 148
= 6247 1
+ 114 150
+ 129 148
= 6250 130
refl 6249
law 6252
subst 6251 150 1137 6027 6253
+ 1 148
= 6247 6255
spec 53 114 814
refl 6245
law 6258
subst 6256 6244 114 6257 6259
subst 6248 6249 6242 6254 6260
* 129 256
+ 6246 594
= 6262 6263
* 272 8
+ 560 562
= 6265 6266
all 6267
spec 71 114 814
spec 6268 51 6269
spec 6264 5 6270
subst 6241 6245 6242 6261 6271
subst 6241 6242 6213 6243 6272
refl 6238
law 6274
subst 6240 6232 6213 6273 6275
+ 1 6235
= 6236 6277
= 6234 1
+ 52 61
* 5 51
+ 6281 1339
+ 1 1339
= 6282 6283
spec 53 1 814
refl 6280
law 6286
subst 6284 52 1 6285 6287
* 5 256
+ 6281 56
= 6289 6290
spec 71 1 814
spec 70 51 6292
spec 6291 5 6293
subst 6279 6280 6222 6288 6294
refl 6233
law 6296
subst 6278 6231 6222 6295 6297
subst 6237 6238 6223 6276 6298
* 6218 1
+ 56 594
= 6300 6301
spec 77 1 814
spec 76 114 6303
spec 6302 4473 6304
subst 6221 6233 6223 6299 6305
subst 6221 6223 6215 6230 6306
* 3527 6
* 6218 170
= 6309 6300
refl 6308
law 6311
subst 6310 6 4473 4491 6312
spec 3106 1 3107
subst 6208 115 3527 6314 6210
subst 6191 6308 6217 6313 6315
subst 6191 6217 6215 6307 6316
subst 6216 6189 6215 6317 6210
+ 6213 6222
+ 777 129
+ 6320 6224
= 6321 1
+ 61 114
+ 1 6323
+ 1137 6324
+ 1339 129
+ 5 6326
+ 777 6327
= 6328 1
+ 1137 6323
+ 1 6330
+ 777 6326
+ 5 6332
= 6333 8
+ 777 6152
+ 777 1
+ 1339 6336
= 6335 6337
+ 1095 8
+ 1095 1
+ 5 6340
= 6339 6341
all 6342
spec 34 1137 814
spec 6343 61 6344
spec 6338 114 6345
refl 6331
law 6347
subst 6334 6330 6214 6346 6348
+ 777 8
+ 5 6336
= 6350 6351
spec 6343 1 6344
spec 6352 6323 6353
subst 6329 6331 6215 6349 6354
+ 114 6222
+ 1137 6356
+ 129 6224
+ 777 6358
= 6359 6336
= 6358 1
+ 114 61
+ 1 6362
+ 129 1339
+ 5 6364
= 6365 8
spec 3106 61 3107
refl 6363
law 6368
subst 6366 6362 6323 6367 6369
+ 129 8
+ 5 130
= 6371 6372
+ 272 8
+ 5 3230
= 6374 6375
all 6376
spec 34 114 814
spec 6377 1 6378
spec 6373 61 6379
subst 6361 6363 6324 6370 6380
refl 6357
law 6382
subst 6360 6356 6324 6381 6383
+ 6320 1
+ 777 130
= 6385 6386
+ 1095 5
+ 6388 1
= 6389 6339
all 6390
spec 23 1137 814
spec 6391 114 6392
spec 6387 6222 6393
subst 6322 6357 6325 6384 6394
subst 6322 6325 6215 6355 6395
+ 6213 6140
+ 6320 6159
= 6398 6385
= 6159 1
= 6159 56
subst 6401 6 4473 4491 6164
subst 6400 6231 6222 6295 6402
refl 6397
law 6404
subst 6399 6140 6222 6403 6405
= 6187 6173
= 6186 1
= 6186 594
subst 6409 6 4473 4491 6204
subst 6408 6232 6213 6273 6410
refl 6170
law 6412
subst 6407 6107 6213 6411 6413
subst 6188 6397 6319 6406 6414
subst 6188 6319 6215 6396 6415
subst 6188 6215 6189 6318 6416
subst 6188 6189 6171 6212 6417
mp 6172 6185 6418
mp 6141 6169 6419
mp 5250 814 6420
intro 6421
gen 6422
mp 118 814 6423
intro 6424
dne 6425
intro 6426
intro 6427
gen 6428
gen 6429
gen 6430
mp 229 6139 6431
intro 6432
+ 5 195
= 6434 0
= 195 0
imp 6435 6436
imp 219 6437
all 6438
= 4535 0
imp 6440 2610
ind 219
mp 6441 6442 2626
= 9 0
nz 8
law 6445
s 18
= 6447 1
+ 17 6
= 1 6449
addS 5 1
law 6451
refl 6434
law 6453
subst 6450 6434 9 6452 6454
subst 6448 6434 0 814 6455
mp 6444 6446 6456
intro 6457
dne 6458
intro 6459
intro 6460
gen 6461
mp 6439 6443 6462
gen 6463
mp 221 6433 6464
intro 6465
= 171 17
imp 6467 86
all 6468
imp 6469 86
spec 183 5 814
spec 4518 1 4519
spec 1687 5 6472
imp 317 1685
imp 123 6474
spec 212 5 814
spec 6475 1 6476
mp 110 6477 814
mp 189 6478 814
mp 188 6473 6479
mp 206 6480 814
mp 6470 6471 6481
intro 6482
dne 6483
intro 6484
intro 6485
gen 6486
gen 6487
mp 217 6466 6488
intro 6489
mp 194 5967 814
= 271 114
imp 6492 86
all 6493
imp 6494 86
spec 6493 1 814
+ 270 5
= 6497 1
= 1 135
refl 137
law 6500
subst 6499 137 17 814 6501
subst 455 17 137 6502 3988
= 6497 130
+ 51 3527
+ 114 195
+ 129 6
= 1 6507
= 6507 1
+ 114 256
+ 129 4473
= 6511 1
+ 51 115
+ 51 3873
= 6514 256
refl 6513
law 6516
subst 6515 115 3527 6314 6517
+ 129 256
+ 51 130
= 6519 6520
spec 6377 51 6378
spec 6521 1 6522
subst 6512 6513 6505 6518 6523
= 6507 130
refl 6506
law 6526
subst 6525 195 256 4547 6527
subst 6509 6510 6505 6524 6528
subst 6508 6506 6505 6529 6527
+ 51 114
+ 6531 1
+ 51 129
+ 6533 5
= 6534 1
+ 6533 1
= 6536 6520
+ 4473 1
+ 51 8
= 6538 6539
all 6540
spec 23 51 814
spec 6541 114 6542
spec 6537 1 6543
subst 6535 6513 6505 6518 6544
= 6497 13
= 270 1
spec 3106 51 3107
= 1 4452
= 4452 1
s 2084
s 6143
= 6552 195
refl 6551
law 6554
subst 6553 2084 114 2086 6555
addS 114 0
law 6557
subst 6550 6551 293 6556 6558
refl 4439
law 6560
subst 6549 4439 293 6559 6561
subst 6547 4439 6531 6548 6562
refl 294
law 6564
subst 6546 293 6531 6563 6565
subst 6498 6532 6505 6545 6566
subst 6498 6505 6506 6530 6567
subst 6504 195 5 4677 6568
subst 6498 137 17 6503 6569
mp 1678 6496 6570
intro 6571
mp 6495 814 6572
intro 6573
gen 6574
mp 198 6491 6575
intro 6576
dne 6577
mp 1681 814 6578
intro 6579
= 114 115
= 1 2084
add0 17
law 6583
refl 4479
law 6585
subst 6582 4479 17 6584 6586
subst 6581 0 1 2632 6587
subst 2342 25 5 814 6588
mp 37 814 6589
intro 6590
dne 6591
mp 1681 814 6592
intro 6593
mp 194 6580 6594
intro 6595
dne 6596
mp 1681 814 6597
intro 6598
gen 6599
mp 109 814 6600
intro 6601
dne 6602
intro 6603
intro 6604
gen 6605
gen 6606
mp 213 6490 6607
intro 6608
imp 188 86
= 8 170
imp 6611 86
all 6612
imp 6613 86
imp 6610 6614
all 6615
imp 208 6616
all 6617
imp 104 86
imp 6619 406
all 6620
ind 208
mp 104 814 2564
intro 6623
dne 6624
intro 6625
gen 6626
mp 6621 6622 6627
= 8 270
imp 6629 86
all 6630
imp 6631 86
spec 177 1 814
spec 176 17 6633
spec 6102 1 814
imp 1675 5367
spec 177 17 814
spec 6636 1 6637
mp 123 6638 814
subst 4515 195 5 4677 6639
mp 1681 814 6640
intro 6641
mp 4247 6635 6642
mp 4251 6634 6643
subst 6632 195 5 4677 6644
mp 1576 814 6645
intro 6646
gen 6647
mp 198 6491 6648
intro 6649
dne 6650
mp 6614 814 6651
intro 6652
= 8 293
imp 6654 86
all 6655
imp 6656 86
spec 104 6 814
subst 6657 0 1 2632 6658
mp 6614 814 6659
intro 6660
mp 194 6653 6661
intro 6662
dne 6663
intro 6664
gen 6665
intro 6666
gen 6667
mp 6618 6628 6668
mp 209 6609 6669
intro 6670
imp 6436 86
= 6 195
imp 6673 86
all 6674
imp 6675 86
imp 6672 6676
imp 200 6677
all 6678
imp 2610 86
= 0 195
imp 6681 86
all 6682
imp 6683 86
imp 6680 6684
ind 200
mp 2610 814 1711
intro 6687
dne 6688
intro 6689
mp 6685 6686 6690
= 195 195
spec 6674 1 814
refl 195
law 6694
mp 6692 6693 6695
intro 6696
intro 6697
intro 6698
gen 6699
mp 6679 6691 6700
mp 201 6671 6701
intro 6702
mp 188 6473 814
spec 112 1 814
spec 111 5 6705
subst 474 5 1 814 1343
mp 1623 6706 6707
mp 206 6704 6708
mp 6470 6471 6709
intro 6710
intro 6711
gen 6712
gen 6713
mp 192 6703 6714
intro 6715
nz 1
law 6717
= 6434 3022
+ 1 6
= 6720 4535
= 6 0
imp 6721 6722
+ 1 170
= 6724 13
= 170 5
imp 6725 6726
all 6727
spec 46 195 814
spec 6728 0 6729
spec 6723 5 6730
= 6449 1
+ 170 5
= 6733 1
= 1 4479
refl 3022
law 6736
subst 6735 3022 5 3024 6737
subst 6734 5 3022 6738 814
+ 51 13
= 1 6733
+ 6219 5
= 6742 1
+ 51 18
= 6744 256
refl 6539
law 6746
subst 6745 8 13 3967 6747
+ 6219 1
+ 51 25
= 6749 6750
spec 6541 5 6542
spec 6751 1 6752
subst 6743 6539 6740 6748 6753
= 6733 13
refl 7
law 6756
subst 6755 6 4473 4491 6757
subst 6734 6538 6740 6754 6758
subst 6741 7 6740 6759 6757
+ 5 256
+ 17 4473
= 6762 1
+ 17 256
= 6764 6750
+ 114 8
+ 5 115
= 6766 6767
all 6768
spec 34 5 814
spec 6769 51 6770
spec 6765 1 6771
subst 6763 6539 6740 6748 6772
= 6449 25
subst 6774 195 256 4547 6454
subst 6732 6761 6740 6773 6775
subst 6732 6740 7 6760 6776
subst 6732 7 3022 6739 6777
mp 6719 6731 6778
mp 6436 6718 6779
mp 86 814 6780
intro 6781
gen 6782
mp 181 814 6783
intro 6784
dne 6785
intro 6786
gen 6787
mp 184 6716 6788
intro 6789
spec 4503 1 814
+ 293 5
= 6792 195
= 1 137
refl 25
law 6795
subst 6794 25 5 814 6796
subst 474 5 25 6797 1343
= 6792 1
+ 51 42
s 25
s 137
= 1 6802
= 6802 1
+ 42 51
+ 3492 51
= 6806 1
+ 1 6219
= 6761 6539
spec 34 1 814
spec 33 51 6810
spec 6809 17 6811
+ 1 4411
+ 5 4439
= 6814 8
spec 3528 51 3529
refl 6813
law 6817
subst 6815 4411 6219 6816 6818
+ 3492 1
= 6820 6767
spec 22 17 6228
spec 6821 51 6822
subst 6807 6813 6808 6819 6823
subst 6807 6808 6800 6812 6824
s 42
= 1 6806
+ 42 0
s 6828
+ 3492 0
s 6830
= 6831 195
add0 42
law 6833
refl 6829
law 6835
subst 6832 6828 42 6834 6836
addS 42 0
law 6838
subst 6807 6829 6826 6837 6839
refl 6805
law 6841
subst 6827 6805 6826 6840 6842
= 6802 195
refl 6801
law 6845
subst 6844 25 42 3530 6846
subst 6804 6826 6805 6843 6847
subst 6804 6805 6800 6825 6848
subst 6803 6801 6800 6849 6846
+ 6531 5
= 6851 1
+ 51 137
= 6853 256
refl 6750
law 6855
subst 6854 25 42 3530 6856
= 6532 6513
spec 6541 17 6542
spec 6858 1 6859
subst 6852 6750 6800 6857 6860
= 6792 13
= 293 1
= 1 4439
= 4439 1
= 6551 195
refl 4480
law 6867
subst 6866 4479 17 6584 6868
addS 17 0
law 6870
subst 6865 4480 170 6869 6871
refl 4411
law 6873
subst 6864 4411 170 6872 6874
subst 6863 4411 6219 6816 6875
refl 171
law 6877
subst 6862 170 6219 6876 6878
subst 6799 6749 6800 6861 6879
subst 6799 6800 6801 6850 6880
subst 6793 25 5 6798 6881
mp 172 6791 6882
intro 6883
mp 4505 814 6884
intro 6885
gen 6886
mp 109 814 6887
intro 6888
dne 6889
intro 6890
gen 6891
gen 6892
mp 178 6790 6893
intro 6894
spec 132 1 814
+ 115 5
= 6897 18
= 4005 115
= 3873 114
imp 6899 6900
+ 272 17
+ 6902 1
= 6903 8
= 6902 5
imp 6904 6905
all 6906
spec 40 115 814
spec 6907 17 6908
spec 6901 5 6909
+ 3873 17
= 6911 1
+ 1 3492
+ 135 5
= 1 6914
= 6914 1
+ 3792 5
= 6917 1
+ 5 3527
spec 6769 1 6770
spec 32 114 6920
+ 17 3873
= 6922 25
refl 6767
law 6924
subst 6923 115 3527 6314 6925
+ 3792 1
+ 17 130
= 6927 6928
= 161 6766
all 6930
spec 23 5 814
spec 6931 114 6932
spec 6929 1 6933
subst 6918 6767 6919 6926 6934
subst 6918 6919 6913 6921 6935
= 6914 13
refl 161
law 6938
subst 6937 137 3492 3817 6939
subst 6916 6820 6913 6936 6940
subst 6915 161 6913 6941 6939
+ 3527 5
+ 6218 17
= 6944 1
+ 1 137
+ 5 135
= 6947 8
refl 6946
law 6949
subst 6948 137 3492 3817 6950
+ 6218 1
= 6952 6372
spec 22 114 6228
spec 6953 5 6954
subst 6945 6946 6913 6951 6955
= 6911 42
refl 6897
law 6958
subst 6957 115 3527 6314 6959
subst 6912 6943 6913 6956 6960
subst 6912 6913 161 6942 6961
subst 6912 161 18 814 6962
mp 6898 6910 6963
mp 116 6896 6964
intro 6965
mp 134 814 6966
intro 6967
gen 6968
mp 164 814 6969
intro 6970
dne 6971
intro 6972
gen 6973
gen 6974
gen 6975
mp 169 6895 6976
intro 6977
= 5051 148
imp 6979 86
all 6980
imp 6981 86
* 758 129
+ 6983 1
= 6984 5050
imp 6985 86
all 6986
imp 6987 86
+ 1137 594
+ 5050 6989
= 6990 148
spec 6986 6989 814
+ 777 61
+ 6983 6993
= 6994 923
+ 758 17
= 1 6996
refl 4016
law 6998
subst 6997 4016 129 814 6999
subst 829 129 4016 7000 844
* 6996 5
+ 777 7002
+ 6983 7003
* 6996 1
= 7004 7005
= 1 3873
refl 115
law 7008
subst 7007 115 17 814 7009
subst 455 17 115 7010 3988
= 7004 1
+ 1137 1095
+ 1065 7013
+ 61 7014
* 4016 115
* 6996 3873
= 1 7017
= 7017 1
+ 5 272
* 7020 3527
+ 17 758
* 7022 6218
= 7023 1
+ 61 1137
+ 1065 1095
+ 7025 7026
+ 1339 777
+ 3240 1105
+ 7028 7029
= 7030 1
+ 1137 7026
+ 61 7032
+ 777 7029
+ 1339 7034
= 7035 6152
+ 3240 1
+ 777 7037
+ 3240 6336
= 7038 7039
spec 6343 1065 6344
spec 7040 1095 7041
refl 7033
law 7043
subst 7036 7032 7014 7042 7044
+ 7028 1
= 7046 6337
+ 782 5
+ 7048 1
+ 782 8
= 7049 7050
all 7051
spec 23 61 814
spec 7052 1137 7053
spec 7047 7026 7054
subst 7031 7033 7015 7045 7055
* 5 3527
* 272 3527
+ 7057 7058
* 17 6218
* 758 6218
+ 7060 7061
= 7062 1
+ 7025 7058
+ 7028 7061
= 7065 7046
= 7061 1
+ 562 5050
+ 1257 6983
= 7069 1
+ 1065 5050
+ 3240 6983
= 7072 7037
= 916 3124
spec 63 272 814
spec 7074 114 7075
refl 7071
law 7077
subst 7073 5050 1095 7076 7078
+ 1 6983
= 7069 7080
spec 7074 1 7075
refl 7068
law 7083
subst 7081 562 1065 7082 7084
subst 7070 7071 7026 7079 7085
* 758 8
+ 1257 916
= 7087 7088
spec 4306 1 4307
spec 7089 114 7090
subst 7067 7068 7026 7086 7091
refl 7064
law 7093
subst 7066 7058 7026 7092 7094
+ 1 7061
= 7062 7096
= 7060 1
+ 56 1137
+ 66 777
+ 1 777
= 7100 7101
= 67 921
spec 63 5 814
spec 7103 1 7104
refl 7099
law 7106
subst 7102 56 61 7105 7107
* 114 8
+ 150 383
= 7109 7110
all 7111
spec 71 5 814
spec 7112 1 7113
spec 69 114 7114
subst 7098 7099 7025 7108 7115
refl 7059
law 7117
subst 7097 7057 7025 7116 7118
subst 7063 7064 7027 7095 7119
* 7022 1
+ 67 916
= 7121 7122
* 137 1
+ 383 56
= 7124 7125
all 7126
spec 77 5 814
spec 7127 272 7128
spec 7123 3527 7129
subst 7024 7059 7027 7120 7130
subst 7024 7027 7015 7056 7131
* 7020 115
* 7022 3873
= 7134 7121
refl 7133
law 7136
subst 7135 115 3527 6314 7137
* 1 3873
= 7017 7139
spec 3597 5 3598
refl 7016
law 7142
subst 7140 4016 7020 7141 7143
subst 7019 7133 7021 7138 7144
subst 7019 7021 7015 7132 7145
subst 7018 7016 7015 7146 7143
+ 1065 1137
+ 61 7148
+ 1095 7149
+ 3240 777
+ 1339 7151
+ 1105 7152
= 7153 1
+ 1095 7148
+ 61 7155
+ 1105 7151
+ 1339 7157
= 7158 6152
= 7157 1
+ 1095 1137
+ 1065 7161
+ 1105 777
+ 3240 7163
= 7164 7037
+ 1105 1
+ 1 1105
= 7166 7167
spec 15 1095 814
spec 7168 1137 7169
refl 7162
law 7171
subst 7165 7161 7013 7170 7172
+ 1105 7037
+ 3240 7166
= 7174 7175
+ 1212 8
+ 1212 1
+ 5 7178
= 7177 7179
all 7180
spec 34 1095 814
spec 7181 1065 7182
spec 7176 1137 7183
subst 7160 7162 7014 7173 7184
refl 7156
law 7186
subst 7159 7155 7014 7185 7187
+ 1105 6152
+ 1339 7166
= 7189 7190
spec 7181 61 7182
spec 7191 7148 7192
subst 7154 7156 7015 7188 7193
* 4016 1
+ 1137 7195
+ 1095 7196
+ 1105 7003
= 7198 7166
= 7003 1
+ 61 1065
+ 1137 7201
+ 1339 3240
+ 777 7203
= 7204 1
+ 1137 1065
+ 61 7206
+ 777 3240
+ 1339 7208
= 7209 6152
= 6336 7101
spec 15 1137 814
spec 7211 1065 7212
refl 7207
law 7214
subst 7210 7206 7148 7213 7215
spec 6338 1065 6345
subst 7205 7207 7149 7216 7217
= 7003 6336
= 7002 1
* 7020 1
* 7022 5
= 7222 1
+ 56 562
+ 66 1257
= 7225 1
+ 61 562
+ 1339 1257
= 7228 6152
refl 7227
law 7230
subst 7229 562 1065 7082 7231
= 7225 4275
refl 7224
law 7234
subst 7233 56 61 7105 7235
subst 7226 7227 7201 7232 7236
spec 7123 1 7129
subst 7223 7224 7201 7237 7238
= 7002 61
refl 7195
law 7241
subst 7240 4016 7020 7141 7242
subst 7220 7221 7201 7239 7243
refl 7196
law 7245
subst 7219 7195 7201 7244 7246
subst 7200 7202 7149 7218 7247
refl 7197
law 7249
subst 7199 7196 7149 7248 7250
+ 1 7003
= 7004 7252
+ 5050 7196
refl 7254
law 7255
subst 7253 5050 1095 7076 7256
subst 7012 7197 7150 7251 7257
subst 7012 7150 7015 7194 7258
subst 7012 7015 7016 7147 7259
subst 7006 115 17 7011 7260
subst 6995 4016 129 7001 7261
mp 6991 6992 7262
intro 7263
mp 6988 814 7264
intro 7265
gen 7266
mp 118 814 7267
intro 7268
dne 7269
mp 6982 814 7270
intro 7271
gen 7272
mp 133 814 7273
intro 7274
dne 7275
intro 7276
intro 7277
gen 7278
gen 7279
gen 7280
gen 7281
mp 160 6978 7282
intro 7283
+ 272 114
+ 7285 1
= 7286 135
imp 7287 86
all 7288
imp 7289 86
+ 758 129
+ 7291 1
= 7292 7285
imp 7293 86
all 7294
imp 7295 86
+ 7285 8
= 7297 135
spec 7294 8 814
+ 7291 18
= 7300 3527
+ 6996 1
= 7300 7302
= 7300 1
+ 114 272
+ 5 7305
+ 1 7306
+ 4016 115
+ 6996 3873
= 1 7309
= 7309 1
+ 7020 3527
+ 7022 6218
= 7313 1
+ 1 7305
+ 5 7315
spec 32 7305 6920
+ 272 3527
+ 5 7318
+ 758 6218
+ 17 7320
= 7321 25
= 7320 1
+ 1 7285
+ 5 7291
= 7325 8
spec 3597 114 3598
refl 7324
law 7328
subst 7326 7285 7305 7327 7329
+ 944 8
+ 5 3726
= 7331 7332
all 7333
spec 34 272 814
spec 7334 1 7335
spec 3483 114 7336
subst 7323 7324 7315 7330 7337
refl 7319
law 7339
subst 7322 7318 7315 7338 7340
+ 7022 1
+ 17 3481
= 7342 7343
spec 6931 272 6932
spec 7344 3527 7345
subst 7314 7319 7316 7341 7346
subst 7314 7316 7307 7317 7347
+ 7020 115
+ 7022 3873
= 7350 7342
refl 7349
law 7352
subst 7351 115 3527 6314 7353
+ 1 3873
= 7309 7355
refl 7308
law 7357
subst 7356 4016 7020 7141 7358
subst 7311 7349 7312 7354 7359
subst 7311 7312 7307 7348 7360
subst 7310 7308 7307 7361 7358
+ 7305 13
+ 129 758
+ 7364 3945
= 7365 1
+ 1 7020
+ 114 7367
+ 5 7022
+ 129 7369
= 7370 1
+ 114 7020
+ 1 7372
+ 129 7022
+ 5 7374
= 7375 8
+ 129 25
= 7377 6928
spec 6377 5 6378
spec 7378 272 7379
refl 7373
law 7381
subst 7376 7372 7306 7380 7382
spec 6373 7020 6379
subst 7371 7373 7307 7383 7384
+ 272 13
+ 114 7386
+ 758 3945
+ 129 7388
= 7389 130
= 7388 1
+ 1 4016
+ 5 6996
= 7393 8
refl 7392
law 7395
subst 7394 4016 7020 7141 7396
spec 3483 5 7336
subst 7391 7392 7367 7397 7398
refl 7387
law 7400
subst 7390 7386 7367 7399 7401
+ 7364 1
+ 129 3481
= 7403 7404
= 4017 6374
all 7406
spec 23 114 814
spec 7407 272 7408
spec 7405 13 7409
subst 7366 7387 7368 7402 7410
subst 7366 7368 7307 7385 7411
+ 7305 8
+ 7364 18
= 7414 7403
refl 7413
law 7416
subst 7415 8 13 3967 7417
+ 1 18
= 7300 7419
refl 7297
law 7421
subst 7420 7285 7305 7327 7422
subst 7304 7413 7363 7418 7423
subst 7304 7363 7307 7412 7424
subst 7304 7307 7308 7362 7425
subst 7303 115 17 7011 7426
subst 7301 4016 129 7001 7427
mp 7298 7299 7428
intro 7429
mp 7296 814 7430
intro 7431
gen 7432
mp 118 814 7433
intro 7434
dne 7435
mp 7290 814 7436
intro 7437
gen 7438
mp 133 814 7439
intro 7440
dne 7441
intro 7442
intro 7443
gen 7444
gen 7445
gen 7446
gen 7447
mp 147 7284 7448
intro 7449
= 6371 17
spec 5385 8 814
+ 272 18
= 7453 1
= 7453 13
= 1 6902
refl 3873
law 7457
subst 7456 3873 114 814 7458
subst 2007 114 3873 7459 5196
+ 1 6218
+ 6902 5
= 1 7462
= 7462 1
+ 17 272
+ 7465 5
= 7466 1
+ 5 3105
spec 32 129 6920
+ 17 4016
= 7470 25
spec 3232 1 3233
refl 6372
law 7473
subst 7471 130 3105 7472 7474
+ 7465 1
+ 17 3230
= 7476 7477
spec 6931 129 6932
spec 7478 1 7479
subst 7467 6372 7468 7475 7480
subst 7467 7468 7461 7469 7481
= 7462 13
spec 3232 5 3233
refl 4005
law 7485
subst 7483 3873 6218 7484 7486
subst 7464 6952 7461 7482 7487
subst 7463 4005 7461 7488 7486
+ 129 13
+ 272 3945
= 7491 1
+ 5 6902
= 7493 8
refl 7355
law 7495
subst 7494 3873 6218 7484 7496
spec 3484 1 3485
spec 6376 5 7498
subst 7492 7355 7461 7497 7499
= 7453 3230
refl 6371
law 7502
subst 7501 8 13 3967 7503
subst 7454 7490 7461 7500 7504
subst 7454 7461 4005 7489 7505
subst 7455 3873 114 7460 7506
subst 7454 115 17 7011 7507
mp 7451 7452 7508
intro 7509
mp 5387 814 7510
intro 7511
gen 7512
mp 118 814 7513
intro 7514
dne 7515
mp 4425 814 7516
intro 7517
gen 7518
mp 118 814 7519
intro 7520
dne 7521
intro 7522
intro 7523
gen 7524
gen 7525
gen 7526
mp 128 7450 7527
intro 7528
= 3022 1
spec 108 0 814
= 4479 1
subst 7532 5 1 814 3024
mp 7530 7531 7533
intro 7534
intro 7535
gen 7536
gen 7537
mp 113 7529 7538
intro 7539
spec 102 1 814
mp 3 7541 2290
intro 7542
gen 7543
mp 105 7540 7544
intro 7545
= 4535 1
spec 97 0 814
mp 7547 7548 4539
intro 7549
gen 7550
mp 100 7546 7551
intro 7552
* 1 0
= 7554 0
spec 92 0 814
mul0 1
law 7557
mp 7555 7556 7558
intro 7559
gen 7560
mp 95 7553 7561
intro 7562
spec 87 51 814
mp 53 7564 6285
intro 7565
gen 7566
mp 90 7563 7567
intro 7568
* 66 195
* 17 223
= 7570 7571
imp 81 7572
all 7573
* 56 0
* 5 7554
= 7575 7576
ind 81
* 66 0
= 7579 1
= 2073 67
= 1 2612
refl 7554
law 7583
subst 7582 7554 0 7558 7584
refl 2612
law 7586
subst 7581 0 7554 7585 7587
= 1 2073
mul0 5
law 7590
subst 7589 2612 0 7591 7587
subst 823 2612 7576 7588 7592
mul0 56
law 7594
subst 7580 0 7576 7593 7595
mp 7577 7578 7596
* 235 6
= 7598 1
+ 79 66
* 235 5
+ 7601 235
= 7602 1
+ 80 66
* 114 66
+ 7605 235
= 7606 1
+ 56 5
* 17 7608
+ 66 17
* 114 7610
= 7611 383
= 1 6192
mulS 5 1
law 7614
refl 223
law 7616
subst 7613 223 7608 7615 7617
refl 7609
law 7619
subst 7612 7608 223 7618 7620
= 1 7611
* 114 373
+ 7605 383
= 7623 7624
* 129 8
+ 309 594
= 7626 7627
all 7628
spec 71 17 814
spec 7629 56 7630
spec 7625 5 7631
subst 7622 7609 7604 7632 7620
subst 7607 7609 7571 7621 7633
+ 1 235
= 7602 7635
refl 7600
law 7637
subst 7636 79 80 814 7638
subst 7603 7604 7571 7634 7639
mulS 66 1
law 7641
subst 7599 7600 7571 7640 7642
intro 7643
gen 7644
mp 7574 7597 7645
gen 7646
gen 7647
mp 84 7569 7648
intro 7649
* 3977 5
= 7651 1
* 1 18
* 5 3977
= 7654 1
+ 921 61
+ 1137 1339
= 7657 1
+ 67 61
+ 150 1339
= 7660 351
spec 63 1 814
spec 62 5 7662
refl 7659
law 7664
subst 7661 61 56 7663 7665
= 7657 6283
spec 62 17 7662
refl 7656
law 7669
subst 7667 921 67 7668 7670
subst 7658 7659 74 7666 7671
* 5 115
+ 1137 56
= 7673 7674
spec 70 17 6292
spec 7675 5 7676
subst 7655 7656 74 7672 7677
* 3977 1
* 1 3977
= 7679 7680
spec 63 18 814
spec 7681 1 7682
subst 7652 7653 74 7678 7683
gen 7684
gen 7685
gen 7686
mp 78 7650 7687
intro 7688
* 17 6434
+ 66 222
= 7690 7691
imp 69 7692
all 7693
* 5 4535
+ 56 2612
= 7695 7696
ind 69
* 17 3022
= 7699 1
= 66 1
+ 56 0
+ 66 0
= 7703 373
refl 7702
law 7705
subst 7704 0 2612 7592 7706
= 1 7703
add0 56
law 7709
subst 7708 7702 56 7710 7706
subst 7701 7702 7696 7707 7711
= 7699 67
refl 7695
law 7714
subst 7713 4535 1 4539 7715
subst 7700 56 7696 7712 7716
mp 7697 7698 7717
* 114 6449
= 7719 1
* 17 9
* 114 6447
= 7722 1
+ 65 17
* 114 18
+ 7725 114
= 7726 1
+ 68 17
+ 235 150
+ 7729 114
= 7730 1
+ 67 17
+ 66 7732
+ 150 114
+ 235 7734
= 7735 338
mulS 17 1
law 7737
subst 6108 222 7732 7738 6110
refl 7733
law 7740
subst 7736 7732 222 7739 7741
+ 7729 1
+ 235 351
= 7743 7744
+ 2349 1
+ 299 8
= 7746 7747
all 7748
spec 23 66 814
spec 7749 67 7750
spec 7745 17 7751
subst 7731 7733 7691 7742 7752
= 7726 3527
refl 7724
law 7755
subst 7754 65 68 814 7756
subst 7727 7728 7691 7753 7757
mulS 17 8
law 7759
subst 7723 7724 7691 7758 7760
= 7719 383
refl 7690
law 7763
subst 7762 6434 9 6452 7764
subst 7720 7721 7691 7761 7765
intro 7766
gen 7767
mp 7694 7718 7768
gen 7769
gen 7770
mp 72 7689 7771
intro 7772
* 195 5
= 223 7774
imp 62 7775
all 7776
= 7554 48
ind 62
= 2612 1
subst 7780 0 48 5204 7558
mp 7778 7779 7781
= 6192 1
= 7610 1
+ 61 5
* 6 17
= 1 7786
spec 59 1 814
spec 58 5 7788
refl 7774
law 7790
subst 7787 7774 7785 7789 7791
= 7610 42
refl 7608
law 7794
subst 7793 56 61 814 7795
subst 7784 7785 7774 7792 7796
subst 7783 7608 7774 7797 7615
intro 7798
gen 7799
mp 7777 7782 7800
gen 7801
mp 64 7773 7802
intro 7803
* 6 195
+ 223 195
= 7805 7806
imp 58 7807
all 7808
+ 7554 0
= 4813 7810
ind 58
= 4817 1
+ 2612 0
= 1 7814
add0 7554
law 7816
refl 7810
law 7818
subst 7815 7810 7554 7817 7819
subst 823 7554 7810 7820 7585
subst 7813 0 7810 7821 4821
mp 7811 7812 7822
* 170 6
= 7824 1
+ 5413 170
= 7826 1
+ 57 6
+ 66 5
+ 7829 170
= 7830 1
+ 57 5
s 7832
+ 7829 17
s 7834
= 7835 1
+ 7608 1
s 7837
+ 7610 5
s 7839
= 7840 1
+ 7608 195
+ 7610 6
= 7843 6720
refl 7842
law 7845
subst 7844 7608 223 7618 7846
= 1 7843
addS 7608 1
law 7849
subst 7848 7842 7838 7850 7846
subst 7841 7842 7806 7847 7851
= 7835 195
+ 7829 1
+ 373 5
= 7854 7855
+ 2281 1
+ 338 5
= 7857 7858
all 7859
spec 29 56 814
spec 7860 1 7861
spec 7856 5 7862
refl 7833
law 7864
subst 7853 7832 7837 7863 7865
subst 7836 7838 7806 7852 7866
addS 57 5
law 7868
subst 7831 7833 7806 7867 7869
= 7826 6724
subst 7871 55 57 814 4954
subst 7827 7828 7806 7870 7872
mulS 6 1
law 7874
subst 7825 4952 7806 7873 7875
intro 7876
gen 7877
mp 7809 7823 7878
gen 7879
mp 60 7804 7880
intro 7881
= 6281 1
+ 7554 1
+ 2612 5
= 7885 1
= 7885 13
refl 7884
law 7888
subst 7887 7554 0 7558 7889
subst 7886 2 1 2290 7890
mulS 1 0
law 7892
subst 7883 7884 1 7891 7893
gen 7894
mp 54 7882 7895
intro 7896
* 0 195
= 7898 0
imp 49 7899
all 7900
* 0 0
= 7902 0
ind 49
mul0 0
law 7905
mp 7903 7904 7906
* 0 6
= 7908 1
+ 48 0
+ 2293 0
= 7911 1
add0 48
law 7913
subst 7912 48 0 814 7914
mulS 0 1
law 7916
subst 7909 7910 0 7915 7917
intro 7918
gen 7919
mp 7901 7907 7920
mp 50 7897 7921
intro 7922
= 115 25
imp 7924 5250
= 130 8
imp 7926 2367
all 7927
spec 40 17 814
spec 7928 5 7929
spec 7925 1 7930
= 137 1
= 3492 1
spec 14 5 4529
subst 7933 13 8 7934 814
subst 7932 42 8 7935 3530
mp 36 7931 7936
intro 7937
gen 7938
gen 7939
gen 7940
mp 47 7923 7941
intro 7942
+ 17 195
= 7944 6434
imp 7945 37
imp 38 7946
all 7947
= 3022 4535
imp 7949 106
ind 38
subst 7532 4535 1 4539 814
subst 316 3022 1 7952 6738
intro 7953
mp 7950 7951 7954
= 6801 9
inj 25 8
law 7957
+ 114 6
= 7959 1
subst 7960 6434 9 6452 814
= 1 7959
addS 17 1
law 7963
refl 7944
law 7965
subst 7962 7944 6801 7964 7966
subst 6804 7944 9 7961 7967
mp 7956 7958 7968
mp 36 814 7969
intro 7970
intro 7971
gen 7972
mp 7948 7955 7973
gen 7974
gen 7975
mp 41 7943 7976
intro 7977
+ 114 18
= 7979 1
+ 3977 5
= 7981 1
+ 3945 1
+ 4071 1
+ 17 115
= 7984 7985
spec 6931 17 6932
spec 7986 1 7987
= 7981 13
spec 3528 5 3529
refl 19
law 7991
subst 7989 18 3945 7990 7992
subst 7982 7983 31 7988 7993
= 1 7981
+ 3977 1
+ 114 25
= 7996 7997
= 4005 6371
all 7999
spec 23 17 814
spec 8000 5 8001
spec 7998 1 8002
subst 7995 19 20 8003 7992
subst 7980 19 31 7994 8004
gen 8005
gen 8006
gen 8007
mp 35 7978 8008
intro 8009
+ 17 13
+ 137 17
= 1 8012
spec 8000 1 8001
spec 6930 5 8014
refl 26
law 8016
subst 8013 26 8011 8015 8017
= 7979 115
refl 20
law 8020
subst 8019 8 13 3967 8021
subst 7980 8011 26 8018 8022
subst 7982 20 26 8023 8003
gen 8024
gen 8025
gen 8026
mp 30 8010 8027
intro 8028
+ 18 195
+ 17 6434
= 8030 8031
imp 21 8032
all 8033
+ 8 0
+ 5 4535
= 8035 8036
ind 21
+ 18 0
= 8039 1
= 18 25
= 1 3022
refl 4535
law 8043
subst 8042 4535 1 4539 8044
refl 8
law 8046
subst 8041 1 4535 8045 8047
add0 8
law 8049
subst 8040 8 8036 8048 8050
mp 8037 8038 8051
+ 3977 6
= 8053 1
s 19
s 7981
= 8056 1
s 20
s 7979
= 8059 1
+ 17 9
+ 114 6447
= 8062 115
refl 8061
law 8064
subst 8063 9 6434 6455 8065
= 1 8062
addS 17 8
law 8068
subst 8067 8061 8058 8069 8065
subst 8060 8061 8031 8066 8070
= 8056 195
refl 8055
law 8073
subst 8072 19 20 814 8074
subst 8057 8058 8031 8071 8075
addS 18 1
law 8077
subst 8054 8055 8031 8076 8078
intro 8079
gen 8080
mp 8034 8052 8081
gen 8082
gen 8083
mp 24 8029 8084
intro 8085
+ 195 5
= 6434 8087
imp 14 8088
all 8089
= 4535 2
ind 14
= 1 4006
refl 2
law 8094
subst 8093 2 1 2290 8095
subst 7530 1 2 8096 4539
mp 8091 8092 8097
s 13
+ 6 17
= 1 8100
spec 11 1 814
spec 10 5 8102
refl 8087
law 8104
subst 8101 8087 8099 8103 8105
= 6447 195
refl 9
law 8108
subst 8107 8 13 814 8109
subst 6448 8099 8087 8106 8110
subst 6732 9 8087 8111 6452
intro 8112
gen 8113
mp 8090 8098 8114
gen 8115
mp 16 8086 8116
intro 8117
+ 6 195
s 6434
= 8119 8120
imp 10 8121
all 8122
+ 195 0
= 8124 4536
ind 10
+ 6 0
= 8127 1
subst 6673 1 4535 8045 6695
add0 195
law 8130
subst 8128 195 4536 8129 8131
mp 8125 8126 8132
+ 170 6
= 8134 1
s 7
s 6733
= 8137 1
s 9
s 6447
= 8140 195
refl 8139
law 8142
subst 8141 9 6434 6455 8143
= 8137 195
refl 8136
law 8146
subst 8145 7 9 814 8147
subst 8138 8139 8120 8144 8148
addS 6 1
law 8150
subst 8135 8136 8120 8149 8151
intro 8152
gen 8153
mp 8123 8133 8154
gen 8155
mp 12 8118 8156
intro 8157
+ 0 195
= 8159 195
imp 3 8160
all 8161
+ 0 0
= 8163 0
ind 3
add0 0
law 8166
mp 8164 8165 8167
+ 0 6
= 8169 1
s 2
s 4006
= 8172 195
refl 8171
law 8174
subst 8173 2 1 814 8175
addS 0 1
law 8177
subst 8170 8171 195 8176 8178
intro 8179
gen 8180
mp 8162 8168 8181
mp 4 8158 8182"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 9
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 6 result4
    (link Peanis.Theory.pa target part4.rest 9 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n2 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n2 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → ((((n2 * n3) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((n0 * n5) = (n1 * n4)) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (((∃ n5 : Nat, ((n2 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n2 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n2))))))) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (((n2 * n3) + n5) = n0))))) → ((∃ n5 : Nat, ((n0 * n5) = (n1 * n4))) → (∃ n5 : Nat, ((n3 * n5) = n4))))))))))) :=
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
