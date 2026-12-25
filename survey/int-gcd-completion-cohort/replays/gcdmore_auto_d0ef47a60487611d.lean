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
  peanis_table% "v n2
v n0
* 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
= 2 9
imp 10 5
all 11
imp 12 5
v n1
* 14 1
v n5
= 15 16
imp 17 5
all 18
imp 19 5
= 15 3
imp 21 5
all 22
imp 23 5
= 15 9
imp 25 5
all 26
imp 27 5
imp 24 28
imp 20 29
all 30
imp 31 5
imp 13 32
imp 33 5
imp 34 5
imp 8 35
imp 36 5
v n6
= 15 38
imp 39 5
all 40
imp 41 5
= 15 0
imp 43 5
all 44
imp 45 5
imp 24 46
imp 42 47
all 48
imp 49 5
imp 28 50
imp 51 5
imp 52 5
imp 20 53
imp 54 5
imp 20 42
imp 42 20
imp 57 5
imp 56 58
imp 59 5
imp 24 60
all 61
= 14 1
imp 62 63
imp 55 64
imp 37 65
all 66
all 67
all 68
all 69
all 70"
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
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
* 122 17
+ 128 1
* 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
= 7 5
imp 141 89
all 142
imp 143 89
imp 144 89
all 145
= 1 0
imp 147 89
s 1
= 5 149
imp 150 89
all 151
imp 152 89
imp 148 153
all 154
imp 99 89
s 17
+ 157 1
= 158 5
imp 159 89
all 160
imp 161 89
imp 156 162
imp 103 163
all 164
all 165
= 8 17
imp 167 89
all 168
imp 169 89
imp 170 99
imp 103 171
all 172
all 173
+ 51 1
= 175 5
imp 176 89
all 177
imp 178 89
= 25 69
imp 180 89
all 181
imp 182 89
imp 179 183
all 184
all 185
= 70 5
imp 187 89
all 188
imp 189 89
imp 148 103
imp 190 191
all 192
all 193
= 48 5
imp 195 89
all 196
imp 197 89
imp 198 147
all 199
= 59 17
imp 201 89
all 202
imp 203 89
imp 204 99
imp 190 205
all 206
all 207
* 107 1
= 209 5
imp 210 89
all 211
imp 212 89
= 59 107
imp 214 89
all 215
imp 216 89
= 17 1
imp 217 218
imp 213 219
hyp
spec 207 5 221
spec 220 1 222
= 70 107
imp 224 89
all 225
imp 226 89
v n5
= 70 228
imp 229 89
all 230
imp 231 89
v n6
= 59 233
imp 234 89
all 235
imp 236 89
= 59 122
imp 238 89
all 239
imp 240 89
imp 241 204
imp 237 242
all 243
imp 244 89
imp 217 245
= 59 228
imp 247 89
all 248
imp 249 89
imp 246 89
imp 251 89
imp 250 252
mp 251 221 221
intro 254
intro 255
mp 253 221 256
intro 257
dne 258
mp 244 221 221
intro 260
intro 261
mp 246 259 262
intro 263
dne 264
spec 243 5 265
= 70 122
imp 267 89
all 268
imp 269 89
imp 270 232
imp 232 270
imp 272 89
imp 271 273
imp 250 237
imp 237 250
imp 276 89
imp 275 277
imp 278 89
imp 241 279
spec 280 5 221
imp 241 217
imp 250 282
all 283
imp 284 89
imp 227 285
imp 286 89
imp 287 89
imp 270 288
mp 287 221 221
intro 290
intro 291
mp 289 221 292
intro 293
dne 294
mp 227 221 221
intro 296
intro 297
mp 286 295 298
intro 299
dne 300
mp 227 281 301
mp 271 221 221
intro 303
intro 304
mp 274 302 305
intro 306
dne 307
mp 270 221 221
intro 309
intro 310
mp 289 221 311
intro 312
dne 313
mp 270 308 314
mp 232 266 315
mp 227 316 301
mp 190 223 317
mp 284 221 221
intro 319
intro 320
mp 286 295 321
intro 322
dne 323
spec 283 1 324
imp 241 250
imp 250 241
imp 327 89
imp 326 328
spec 280 1 221
mp 217 221 221
intro 331
intro 332
mp 246 259 333
intro 334
dne 335
mp 217 330 336
mp 327 221 221
intro 338
intro 339
mp 329 337 340
intro 341
dne 342
mp 250 221 221
intro 344
intro 345
mp 253 221 346
intro 347
dne 348
mp 250 343 349
mp 241 325 350
mp 217 351 336
mp 204 318 352
intro 353
intro 354
intro 355
gen 356
gen 357
gen 358
gen 359
gen 360
intro 361
= 5 0
imp 363 89
= 8 107
imp 365 89
all 366
imp 367 89
imp 368 218
imp 116 369
spec 173 5 221
spec 370 1 371
imp 148 116
imp 213 373
spec 193 5 221
spec 374 1 375
mp 190 376 221
mp 148 377 221
mp 103 372 378
spec 193 1 221
spec 192 5 380
mp 204 381 221
mp 364 382 221
mp 170 379 383
mp 99 221 384
intro 385
= 1 5
= 1 17
refl 5
law 389
subst 388 5 0 221 390
subst 99 0 5 391 221
intro 392
= 48 17
imp 394 89
all 395
imp 396 89
spec 199 5 221
subst 217 1 0 221 221
mp 397 398 399
mp 363 393 400
refl 1
law 402
subst 387 1 5 401 403
mp 99 221 404
intro 405
mp 148 386 406
intro 407
dne 408
mp 99 221 409
intro 410
subst 387 1 0 221 403
subst 218 0 1 412 221
intro 413
spec 199 1 221
subst 204 5 0 221 221
mp 198 415 416
mp 147 414 417
mp 99 221 418
intro 419
mp 364 411 420
intro 421
dne 422
intro 423
intro 424
gen 425
gen 426
mp 208 362 427
intro 428
spec 49 1 221
* 0 5
= 1 431
refl 48
law 433
subst 432 48 5 221 434
subst 218 48 0 430 435
mp 363 221 436
intro 437
gen 438
mp 197 221 439
intro 440
dne 441
intro 442
gen 443
mp 200 429 444
intro 445
+ 130 1
= 447 17
imp 448 89
all 449
imp 450 89
= 108 130
imp 452 89
all 453
imp 454 89
= 123 128
imp 456 89
all 457
imp 458 89
= 129 5
imp 460 89
all 461
imp 462 89
= 123 5
imp 464 89
all 465
imp 466 89
imp 463 467
imp 459 468
+ 228 1
= 470 17
imp 471 89
all 472
imp 473 89
= 470 5
imp 475 89
all 476
imp 477 89
imp 103 478
imp 474 479
all 480
spec 120 17 221
spec 481 70 482
spec 469 5 483
* 122 5
= 123 485
imp 486 89
all 487
imp 488 89
imp 179 489
spec 185 17 221
spec 490 1 491
= 0 1
imp 493 89
imp 494 179
imp 97 495
spec 165 0 221
spec 496 1 497
spec 97 1 221
mp 97 498 499
refl 0
law 501
subst 147 0 1 221 502
mp 147 221 503
intro 504
mp 494 500 505
mp 179 492 506
mp 455 484 507
= 130 1
imp 509 463
spec 105 70 221
spec 510 5 511
mp 187 512 221
mp 451 508 513
intro 514
* 17 0
mul0 17
law 517
= 130 209
refl 70
law 520
subst 519 1 0 221 521
subst 509 516 0 518 522
= 1 130
subst 524 70 5 221 521
subst 218 70 0 523 525
mp 363 221 526
intro 527
mp 148 515 528
mp 112 221 529
intro 530
gen 531
mp 189 221 532
intro 533
dne 534
intro 535
intro 536
gen 537
gen 538
mp 194 446 539
intro 540
* 17 51
+ 542 1
= 543 69
imp 544 89
all 545
imp 546 89
= 25 542
imp 548 89
all 549
imp 550 89
* 107 51
= 108 552
imp 553 89
all 554
imp 555 89
+ 552 1
= 557 5
imp 558 89
all 559
imp 560 89
imp 561 116
imp 556 562
= 123 17
imp 564 89
all 565
imp 566 89
imp 103 467
imp 567 568
all 569
* 5 51
spec 120 5 221
spec 570 571 572
spec 563 59 573
= 5 571
imp 218 116
spec 105 5 221
spec 576 571 577
= 1 542
spec 53 5 221
refl 571
law 581
subst 579 571 5 580 582
mp 575 578 583
mp 551 574 584
= 25 17
imp 586 89
all 587
imp 588 89
= 108 107
imp 590 89
all 591
imp 592 89
= 557 130
imp 594 89
all 595
imp 596 89
imp 179 597
imp 593 598
= 123 122
imp 600 89
all 601
imp 602 89
= 129 485
imp 604 89
all 605
imp 606 89
imp 103 607
imp 603 608
all 609
= 470 107
imp 611 89
all 612
imp 613 89
* 228 17
+ 615 1
= 616 130
imp 617 89
all 618
imp 619 89
imp 103 620
imp 614 621
all 622
all 623
spec 139 5 221
spec 624 5 625
spec 610 51 626
spec 599 1 627
spec 92 5 221
mp 589 628 629
mp 179 630 221
mp 547 585 631
intro 632
gen 633
gen 634
mp 186 541 635
intro 636
= 158 17
imp 638 89
all 639
imp 640 89
spec 145 5 221
s 107
+ 643 1
= 644 17
imp 645 89
all 646
imp 647 89
= 644 5
imp 649 89
all 650
imp 651 89
imp 103 652
imp 648 653
s 122
+ 655 1
= 656 17
imp 657 89
all 658
imp 659 89
= 656 5
imp 661 89
all 662
imp 663 89
imp 103 664
imp 660 665
all 666
spec 120 6 221
spec 667 1 668
spec 654 5 669
imp 218 89
imp 671 652
imp 116 672
spec 165 5 221
spec 673 1 674
mp 103 675 221
mp 156 676 221
mp 162 670 677
mp 170 678 221
mp 641 642 679
intro 680
dne 681
intro 682
intro 683
gen 684
gen 685
mp 174 637 686
intro 687
spec 154 1 221
mp 148 689 221
= 656 107
imp 691 89
all 692
imp 693 89
spec 692 1 221
+ 655 5
= 696 1
+ 107 5
= 1 107
+ 122 17
= 1 700
refl 698
law 702
subst 701 698 17 221 703
refl 17
law 705
subst 699 17 698 704 706
= 696 123
subst 388 5 149 221 390
+ 1 107
+ 51 710
+ 107 149
+ 122 6
= 1 713
= 713 1
+ 107 175
+ 51 5
+ 122 717
= 718 1
+ 51 108
+ 122 5
+ 51 721
= 722 175
+ 1 122
= 123 724
spec 15 107 221
spec 725 1 726
refl 720
law 728
subst 723 108 710 727 729
+ 122 175
+ 51 123
= 731 732
+ 228 8
+ 5 470
= 734 735
all 736
spec 34 107 221
spec 737 51 738
spec 733 1 739
subst 719 720 711 730 740
= 713 123
= 6 1
+ 1 51
spec 15 1 221
spec 14 51 745
+ 5 51
= 1 747
= 747 1
+ 1 0
s 750
+ 5 0
s 752
= 753 149
add0 1
law 755
refl 751
law 757
subst 754 750 1 756 758
addS 1 0
law 760
subst 749 751 149 759 761
refl 744
law 763
subst 748 744 149 762 764
subst 743 744 175 746 765
refl 712
law 767
subst 742 149 175 766 768
subst 715 716 711 741 769
subst 714 712 711 770 768
+ 51 107
+ 772 1
+ 51 122
+ 774 5
= 775 1
+ 774 1
= 777 732
+ 717 1
+ 51 8
= 779 780
all 781
spec 23 51 221
spec 782 107 783
spec 778 1 784
subst 776 720 711 730 785
= 696 13
= 655 1
+ 107 51
spec 725 51 726
+ 122 51
= 1 791
= 791 1
+ 107 0
s 794
+ 122 0
s 796
= 797 149
add0 107
law 799
refl 795
law 801
subst 798 794 107 800 802
addS 107 0
law 804
subst 793 795 643 803 805
refl 789
law 807
subst 792 789 643 806 808
subst 788 789 772 790 809
refl 644
law 811
subst 787 643 772 810 812
subst 697 773 711 786 813
subst 697 711 712 771 814
subst 708 149 5 709 815
subst 697 698 17 707 816
mp 645 695 817
intro 818
mp 694 221 819
intro 820
gen 821
mp 152 690 822
intro 823
dne 824
mp 648 221 825
intro 826
= 107 1
= 107 108
= 1 794
+ 17 0
add0 17
law 832
refl 831
law 834
subst 830 831 17 833 835
subst 829 0 1 412 836
subst 828 25 5 221 837
mp 37 221 838
intro 839
dne 840
mp 648 221 841
intro 842
mp 148 827 843
intro 844
dne 845
mp 648 221 846
intro 847
gen 848
mp 102 221 849
intro 850
dne 851
intro 852
intro 853
gen 854
gen 855
mp 166 688 856
intro 857
= 149 0
imp 859 89
= 6 149
imp 861 89
all 862
imp 863 89
imp 860 864
imp 154 865
all 866
= 0 0
imp 868 89
= 0 149
imp 870 89
all 871
imp 872 89
imp 869 873
ind 154
mp 868 221 502
intro 876
dne 877
intro 878
mp 874 875 879
= 149 149
spec 862 1 221
refl 149
law 883
mp 881 882 884
intro 885
intro 886
intro 887
gen 888
mp 867 880 889
mp 155 858 890
intro 891
nz 1
law 893
+ 5 149
= 895 752
+ 1 6
= 897 750
= 6 0
imp 898 899
+ 1 157
= 901 13
= 157 5
imp 902 903
all 904
spec 46 149 221
spec 905 0 906
spec 900 5 907
+ 17 6
= 909 1
+ 157 5
= 911 1
= 1 831
add0 5
law 914
refl 752
law 916
subst 913 752 5 915 917
subst 912 5 752 918 221
+ 51 13
= 1 911
+ 51 17
+ 922 5
= 923 1
+ 51 18
= 925 175
= 25 42
spec 15 5 221
spec 927 1 928
refl 780
law 930
subst 926 8 13 929 931
+ 922 1
+ 51 25
= 933 934
spec 782 5 783
spec 935 1 936
subst 924 780 920 932 937
= 911 13
= 157 1
spec 927 51 928
+ 17 51
= 1 942
= 942 1
s 831
= 945 149
refl 753
law 947
subst 946 752 5 915 948
addS 5 0
law 950
subst 944 753 6 949 951
refl 747
law 953
subst 943 747 6 952 954
subst 940 747 717 941 955
refl 7
law 957
subst 939 6 717 956 958
subst 912 779 920 938 959
subst 921 7 920 960 958
+ 5 175
+ 17 717
= 963 1
+ 17 175
= 965 934
+ 107 8
+ 5 108
= 967 968
all 969
spec 34 5 221
spec 970 51 971
spec 966 1 972
subst 964 780 920 932 973
= 909 25
refl 895
law 976
subst 975 149 175 766 977
subst 910 962 920 974 978
subst 910 920 7 961 979
subst 910 7 752 919 980
mp 896 908 981
mp 859 894 982
mp 89 221 983
intro 984
gen 985
mp 143 221 986
intro 987
dne 988
intro 989
gen 990
mp 146 892 991
intro 992
* 228 107
+ 994 1
= 995 128
imp 996 89
all 997
imp 998 89
* 233 122
+ 1000 1
= 1001 994
imp 1002 89
all 1003
imp 1004 89
* 5 107
* 122 1
+ 1006 1007
+ 994 1008
= 1009 128
spec 1003 1008 221
* 17 122
+ 1012 64
+ 1000 1013
* 1 107
= 1014 1015
+ 228 5
= 1 228
+ 233 17
= 1 1019
refl 1017
law 1021
subst 1020 1017 122 221 1022
refl 122
law 1024
subst 1018 122 1017 1023 1025
* 1019 5
+ 1012 1027
+ 1000 1028
* 1019 1
= 1029 1030
= 1 721
refl 108
law 1033
subst 1032 108 17 221 1034
subst 699 17 108 1035 706
= 1029 1
* 1 228
* 107 228
+ 1006 1039
+ 1038 1040
+ 64 1041
* 1017 108
* 1019 721
= 1 1044
= 1044 1
+ 5 228
* 1047 710
+ 17 233
+ 5 122
* 1049 1050
= 1051 1
+ 64 1006
+ 1038 1039
+ 1053 1054
* 5 17
+ 1056 1012
* 5 233
* 122 233
+ 1058 1059
+ 1057 1060
= 1061 1
+ 1006 1054
+ 64 1063
+ 1012 1060
+ 1056 1065
+ 1056 1
= 1066 1067
+ 1058 1
+ 1012 1069
+ 1012 1
+ 1058 1071
= 1070 1072
+ 1039 8
+ 1039 1
+ 5 1075
= 1074 1076
all 1077
spec 34 1006 221
spec 1078 1038 1079
spec 1073 1039 1080
refl 1064
law 1082
subst 1068 1063 1041 1081 1083
+ 1057 1
+ 1056 1071
= 1085 1086
* 17 107
+ 1088 5
+ 1089 1
+ 1088 8
= 1090 1091
all 1092
spec 23 64 221
spec 1093 1006 1094
spec 1087 1054 1095
subst 1062 1064 1042 1084 1096
* 5 710
* 228 710
+ 1098 1099
* 17 1050
* 233 1050
+ 1101 1102
= 1103 1
+ 1053 1099
+ 1057 1102
= 1106 1085
= 1102 1
* 228 1
+ 1109 994
* 233 5
+ 1111 1000
= 1112 1
+ 1038 994
+ 1058 1000
= 1115 1069
* 233 1
* 1 233
= 1117 1118
spec 66 228 221
spec 1119 107 1120
refl 1114
law 1122
subst 1116 994 1039 1121 1123
+ 1 1000
= 1112 1125
spec 1119 1 1120
refl 1110
law 1128
subst 1126 1109 1038 1127 1129
subst 1113 1114 1054 1124 1130
* 233 8
+ 1111 1117
= 1132 1133
v n7
* 1135 8
* 1135 5
* 1135 1
+ 1137 1138
= 1136 1139
all 1140
spec 74 228 221
spec 1141 1 1142
spec 1134 107 1143
subst 1108 1110 1054 1131 1144
refl 1105
law 1146
subst 1107 1099 1054 1145 1147
+ 1 1102
= 1103 1149
= 1101 1
+ 59 1006
+ 69 1012
+ 1 1012
= 1153 1154
* 1 17
= 70 1156
spec 66 5 221
spec 1157 1 1158
refl 1152
law 1160
subst 1155 59 64 1159 1161
* 107 8
+ 130 209
= 1163 1164
all 1165
spec 74 5 221
spec 1166 1 1167
spec 72 107 1168
subst 1151 1152 1053 1162 1169
refl 1100
law 1171
subst 1150 1098 1053 1170 1172
subst 1104 1105 1055 1148 1173
* 1049 1
+ 70 1117
= 1175 1176
* 698 1
+ 209 59
= 1178 1179
all 1180
spec 80 5 221
spec 1181 228 1182
spec 1177 710 1183
subst 1052 1100 1055 1174 1184
subst 1052 1055 1042 1097 1185
* 1047 108
* 1049 721
= 1188 1175
refl 1187
law 1190
subst 1189 108 710 727 1191
* 1 721
= 1044 1193
+ 233 1
+ 1 233
= 1195 1196
spec 15 228 221
spec 1197 5 1198
refl 1043
law 1200
subst 1194 1017 1047 1199 1201
subst 1046 1187 1048 1192 1202
subst 1046 1048 1042 1186 1203
subst 1045 1043 1042 1204 1201
+ 1038 1006
+ 64 1206
+ 1039 1207
+ 1058 1012
+ 1056 1209
+ 1059 1210
= 1211 1
+ 1039 1206
+ 64 1213
+ 1059 1209
+ 1056 1215
= 1216 1067
= 1215 1
+ 1039 1006
+ 1038 1219
+ 1059 1012
+ 1058 1221
= 1222 1069
+ 1059 1
+ 1 1059
= 1224 1225
spec 15 1039 221
spec 1226 1006 1227
refl 1220
law 1229
subst 1223 1219 1040 1228 1230
+ 1059 1069
+ 1058 1224
= 1232 1233
* 228 1135
+ 1235 8
+ 1235 1
+ 5 1237
= 1236 1238
all 1239
spec 34 1039 221
spec 1240 1038 1241
spec 1234 1006 1242
subst 1218 1220 1041 1231 1243
refl 1214
law 1245
subst 1217 1213 1041 1244 1246
+ 1059 1067
+ 1056 1224
= 1248 1249
spec 1240 64 1241
spec 1250 1206 1251
subst 1212 1214 1042 1247 1252
* 1017 1
+ 1006 1254
+ 1039 1255
+ 1059 1028
= 1257 1224
= 1028 1
+ 64 1038
+ 1006 1260
+ 1056 1058
+ 1012 1262
= 1263 1
+ 1006 1038
+ 64 1265
+ 1012 1058
+ 1056 1267
= 1268 1067
= 1071 1154
spec 15 1006 221
spec 1270 1038 1271
refl 1266
law 1273
subst 1269 1265 1206 1272 1274
+ 1012 1067
= 1276 1086
spec 1078 64 1079
spec 1277 1038 1278
subst 1264 1266 1207 1275 1279
= 1028 1071
= 1027 1
* 1047 1
* 1049 5
= 1284 1
+ 59 1109
+ 69 1111
= 1287 1
+ 64 1109
+ 1056 1111
= 1290 1067
refl 1289
law 1292
subst 1291 1109 1038 1127 1293
+ 1 1111
= 1287 1295
refl 1286
law 1297
subst 1296 59 64 1159 1298
subst 1288 1289 1260 1294 1299
spec 1177 1 1183
subst 1285 1286 1260 1300 1301
= 1027 64
refl 1254
law 1304
subst 1303 1017 1047 1199 1305
subst 1282 1283 1260 1302 1306
refl 1255
law 1308
subst 1281 1254 1260 1307 1309
subst 1259 1261 1207 1280 1310
refl 1256
law 1312
subst 1258 1255 1207 1311 1313
+ 1 1028
= 1029 1315
+ 994 1255
refl 1317
law 1318
subst 1316 994 1039 1121 1319
subst 1037 1256 1208 1314 1320
subst 1037 1208 1042 1253 1321
subst 1037 1042 1043 1205 1322
subst 1031 108 17 1036 1323
subst 1016 1017 122 1026 1324
mp 1010 1011 1325
intro 1326
mp 1005 221 1327
intro 1328
gen 1329
mp 111 221 1330
intro 1331
dne 1332
mp 999 221 1333
intro 1334
gen 1335
mp 126 221 1336
intro 1337
dne 1338
intro 1339
intro 1340
gen 1341
gen 1342
gen 1343
gen 1344
mp 140 993 1345
intro 1346
+ 122 8
= 1348 17
spec 612 8 221
+ 228 18
= 1351 1
= 1351 13
= 1 122
+ 228 17
= 1 1355
refl 721
law 1357
subst 1356 721 107 221 1358
refl 107
law 1360
subst 1354 107 721 1359 1361
+ 1 1050
+ 721 1
+ 1355 5
= 1 1365
= 1365 1
+ 1050 1
+ 17 228
+ 1369 5
= 1370 1
+ 5 724
spec 970 1 971
spec 32 122 1373
+ 5 123
+ 17 1017
= 1376 25
+ 1 228
= 470 1378
spec 15 122 221
spec 1379 1 1380
refl 1375
law 1382
subst 1377 123 724 1381 1383
+ 1369 1
+ 17 470
= 1385 1386
+ 698 1
= 1388 967
all 1389
spec 23 5 221
spec 1390 122 1391
spec 1387 1 1392
subst 1371 1375 1372 1384 1393
subst 1371 1372 1363 1374 1394
= 1365 13
spec 1379 5 1380
refl 1364
law 1398
subst 1396 721 1050 1397 1399
subst 1367 1368 1363 1395 1400
subst 1366 1364 1363 1401 1399
+ 122 13
+ 5 17
+ 228 1404
= 1405 1
+ 1 721
+ 5 1355
= 1408 8
refl 1407
law 1410
subst 1409 721 1050 1397 1411
+ 233 8
+ 5 1195
= 1413 1414
all 1415
spec 34 122 221
spec 1416 1 1417
spec 736 5 1418
subst 1406 1407 1363 1412 1419
= 1351 470
refl 1348
law 1422
subst 1421 8 13 929 1423
subst 1352 1403 1363 1420 1424
subst 1352 1363 1364 1402 1425
subst 1353 721 107 1362 1426
subst 1352 108 17 1036 1427
mp 1349 1350 1428
intro 1429
mp 614 221 1430
intro 1431
gen 1432
mp 111 221 1433
intro 1434
dne 1435
mp 567 221 1436
intro 1437
gen 1438
mp 111 221 1439
intro 1440
dne 1441
intro 1442
intro 1443
gen 1444
gen 1445
gen 1446
mp 121 1347 1447
intro 1448
= 752 1
spec 101 0 221
= 831 1
subst 1452 5 1 221 915
mp 1450 1451 1453
intro 1454
intro 1455
gen 1456
gen 1457
mp 106 1449 1458
intro 1459
spec 95 1 221
spec 3 1 221
mp 3 1461 1462
intro 1463
gen 1464
mp 98 1460 1465
intro 1466
= 750 1
spec 90 0 221
mp 1468 1469 756
intro 1470
gen 1471
mp 93 1467 1472
intro 1473
* 69 149
* 5 149
* 17 1476
= 1475 1477
imp 84 1478
all 1479
* 59 0
* 1 0
* 5 1482
= 1481 1483
ind 84
* 69 0
= 1486 1
* 5 0
= 516 70
= 1 1488
mul0 1
law 1491
refl 1482
law 1493
subst 1490 1482 0 1492 1494
refl 1488
law 1496
subst 1489 0 1482 1495 1497
= 1 516
mul0 5
law 1500
subst 1499 1488 0 1501 1497
subst 493 1488 1483 1498 1502
mul0 59
law 1504
subst 1487 0 1483 1503 1505
mp 1484 1485 1506
* 107 17
* 1508 6
= 1509 1
+ 82 69
* 1508 5
+ 1512 1508
= 1513 1
+ 83 69
* 107 69
+ 1516 1508
= 1517 1
+ 59 5
* 17 1519
+ 69 17
* 107 1521
= 1522 209
* 17 6
= 1 1524
mulS 5 1
law 1526
refl 1476
law 1528
subst 1525 1476 1519 1527 1529
refl 1520
law 1531
subst 1523 1519 1476 1530 1532
= 1 1522
+ 69 1
* 107 1535
+ 1516 209
= 1536 1537
* 122 8
+ 485 1007
= 1539 1540
all 1541
spec 74 17 221
spec 1542 59 1543
spec 1538 5 1544
subst 1534 1520 1515 1545 1532
subst 1518 1520 1477 1533 1546
+ 1 1508
= 1513 1548
refl 1511
law 1550
subst 1549 82 83 221 1551
subst 1514 1515 1477 1547 1552
mulS 69 1
law 1554
subst 1510 1511 1477 1553 1555
intro 1556
gen 1557
mp 1480 1507 1558
gen 1559
gen 1560
mp 87 1474 1561
intro 1562
+ 107 17
* 1564 5
= 1565 1
* 1 18
* 5 1564
= 1568 1
+ 1156 64
+ 1006 1056
= 1571 1
+ 70 64
+ 130 1056
= 1574 447
spec 66 1 221
spec 65 5 1576
refl 1573
law 1578
subst 1575 64 59 1577 1579
+ 1 1056
= 1571 1581
spec 65 17 1576
refl 1570
law 1584
subst 1582 1156 70 1583 1585
subst 1572 1573 77 1580 1586
* 5 108
+ 1006 59
= 1588 1589
spec 74 1 221
spec 73 17 1591
spec 1590 5 1592
subst 1569 1570 77 1587 1593
* 1564 1
* 1 1564
= 1595 1596
spec 66 18 221
spec 1597 1 1598
subst 1566 1567 77 1594 1599
gen 1600
gen 1601
gen 1602
mp 81 1563 1603
intro 1604
* 17 895
* 17 149
+ 69 1607
= 1606 1608
imp 72 1609
all 1610
* 5 750
+ 59 1488
= 1612 1613
ind 72
* 17 752
= 1616 1
= 69 1
+ 59 0
+ 69 0
= 1620 1535
refl 1619
law 1622
subst 1621 0 1488 1502 1623
= 1 1620
add0 59
law 1626
subst 1625 1619 59 1627 1623
subst 1618 1619 1613 1624 1628
= 1616 70
refl 1612
law 1631
subst 1630 750 1 756 1632
subst 1617 59 1613 1629 1633
mp 1614 1615 1634
* 107 909
= 1636 1
* 17 9
s 18
* 107 1639
= 1640 1
+ 68 17
* 107 18
+ 1643 107
= 1644 1
+ 71 17
+ 1508 130
+ 1647 107
= 1648 1
+ 70 17
+ 69 1650
+ 130 107
+ 1508 1652
+ 1508 1
= 1653 1654
* 107 6
= 1 1656
mulS 17 1
law 1658
refl 1607
law 1660
subst 1657 1607 1650 1659 1661
refl 1651
law 1663
subst 1655 1650 1607 1662 1664
+ 1647 1
+ 1508 447
= 1666 1667
* 122 107
+ 1669 5
+ 1670 1
+ 1669 8
= 1671 1672
all 1673
spec 23 69 221
spec 1674 70 1675
spec 1668 17 1676
subst 1649 1651 1608 1665 1677
= 1644 710
refl 1642
law 1680
subst 1679 68 71 221 1681
subst 1645 1646 1608 1678 1682
mulS 17 8
law 1684
subst 1641 1642 1608 1683 1685
= 1636 209
addS 5 1
law 1688
refl 1606
law 1690
subst 1687 895 9 1689 1691
subst 1637 1638 1608 1686 1692
intro 1693
gen 1694
mp 1611 1635 1695
gen 1696
gen 1697
mp 75 1605 1698
intro 1699
* 149 5
= 1476 1701
imp 65 1702
all 1703
= 1482 48
ind 65
= 1488 1
subst 432 48 0 430 434
subst 1707 0 48 1708 1492
mp 1705 1706 1709
= 1524 1
= 1521 1
+ 64 5
* 6 17
= 1 1714
spec 62 1 221
spec 61 5 1716
refl 1701
law 1718
subst 1715 1701 1713 1717 1719
= 1521 42
refl 1519
law 1722
subst 1721 59 64 221 1723
subst 1712 1713 1701 1720 1724
subst 1711 1519 1701 1725 1527
intro 1726
gen 1727
mp 1704 1710 1728
gen 1729
mp 67 1700 1730
intro 1731
* 6 149
+ 1476 149
= 1733 1734
imp 61 1735
all 1736
* 149 0
+ 1482 0
= 1738 1739
ind 61
* 6 0
= 1742 1
+ 1488 0
= 1 1744
add0 1482
law 1746
refl 1739
law 1748
subst 1745 1739 1482 1747 1749
subst 493 1482 1739 1750 1495
mul0 149
law 1752
subst 1743 0 1739 1751 1753
mp 1740 1741 1754
* 157 6
= 1756 1
+ 58 6
* 157 5
+ 1759 157
= 1760 1
+ 60 6
+ 69 5
+ 1763 157
= 1764 1
+ 60 5
s 1766
+ 1763 17
s 1768
= 1769 1
+ 1519 1
s 1771
+ 1521 5
s 1773
= 1774 1
+ 1519 149
+ 1521 6
= 1777 897
refl 1776
law 1779
subst 1778 1519 1476 1530 1780
= 1 1777
addS 1519 1
law 1783
subst 1782 1776 1772 1784 1780
subst 1775 1776 1734 1781 1785
= 1769 149
+ 1763 1
+ 1535 5
= 1788 1789
+ 1508 5
+ 1791 1
+ 1654 5
= 1792 1793
all 1794
spec 29 59 221
spec 1795 1 1796
spec 1790 5 1797
refl 1767
law 1799
subst 1787 1766 1771 1798 1800
subst 1770 1772 1734 1786 1801
addS 60 5
law 1803
subst 1765 1767 1734 1802 1804
= 1760 901
refl 1758
law 1807
subst 1806 58 60 221 1808
subst 1761 1762 1734 1805 1809
mulS 6 1
law 1811
subst 1757 1758 1734 1810 1812
intro 1813
gen 1814
mp 1737 1755 1815
gen 1816
mp 63 1732 1817
intro 1818
* 51 149
= 1820 149
imp 56 1821
all 1822
* 51 0
= 1824 0
ind 56
mul0 51
law 1827
mp 1825 1826 1828
* 51 6
= 1830 1
+ 55 51
* 51 5
+ 1833 51
= 1834 1
+ 55 0
s 1836
+ 1833 0
s 1838
= 1839 1
s 55
s 1833
= 1842 149
refl 1841
law 1844
subst 1843 55 1 221 1845
= 1839 149
add0 55
law 1848
refl 1837
law 1850
subst 1847 1836 55 1849 1851
subst 1840 1841 149 1846 1852
addS 55 0
law 1854
subst 1835 1837 149 1853 1855
mulS 51 1
law 1857
subst 1831 1832 149 1856 1858
intro 1859
gen 1860
mp 1823 1829 1861
mp 57 1819 1862
intro 1863
= 571 1
+ 1482 1
+ 1488 5
= 1867 1
= 1867 13
refl 1866
law 1870
subst 1869 1482 0 1492 1871
subst 1868 2 1 1462 1872
mulS 1 0
law 1874
subst 1865 1866 1 1873 1875
gen 1876
mp 54 1864 1877
intro 1878
* 0 149
= 1880 0
imp 49 1881
all 1882
* 0 0
= 1884 0
ind 49
mul0 0
law 1887
mp 1885 1886 1888
* 0 6
= 1890 1
+ 48 0
+ 431 0
= 1893 1
add0 48
law 1895
subst 1894 48 0 221 1896
mulS 0 1
law 1898
subst 1891 1892 0 1897 1899
intro 1900
gen 1901
mp 1883 1889 1902
mp 50 1879 1903
intro 1904
= 108 25
= 107 17
imp 1906 1907
= 123 8
= 122 5
imp 1909 1910
all 1911
spec 40 17 221
spec 1912 5 1913
spec 1908 1 1914
= 698 1
+ 5 107
= 1917 1
spec 14 5 745
subst 1918 13 8 1919 221
= 108 710
spec 15 17 221
spec 1921 1 1922
subst 1916 42 8 1920 1923
mp 36 1915 1924
intro 1925
gen 1926
gen 1927
gen 1928
mp 47 1905 1929
intro 1930
+ 17 149
= 1932 895
imp 1933 37
imp 38 1934
all 1935
= 752 750
imp 1937 99
ind 38
subst 1452 750 1 756 221
subst 218 752 1 1940 918
intro 1941
mp 1938 1939 1942
s 25
= 1944 9
inj 25 8
law 1946
s 698
= 1948 1
+ 107 6
= 1950 1
subst 1951 895 9 1689 221
= 1 1950
addS 17 1
law 1954
refl 1932
law 1956
subst 1953 1932 1944 1955 1957
subst 1949 1932 9 1952 1958
mp 1945 1947 1959
mp 36 221 1960
intro 1961
intro 1962
gen 1963
mp 1936 1943 1964
gen 1965
gen 1966
mp 41 1931 1967
intro 1968
+ 107 18
= 1970 1
+ 1564 5
= 1972 1
+ 1404 1
+ 17 107
+ 1975 1
+ 17 108
= 1976 1977
spec 1390 17 1391
spec 1978 1 1979
= 1972 13
spec 1921 5 1922
refl 19
law 1983
subst 1981 18 1404 1982 1984
subst 1973 1974 31 1980 1985
= 1 1972
+ 1564 1
+ 107 25
= 1988 1989
= 1364 1348
all 1991
spec 23 17 221
spec 1992 5 1993
spec 1990 1 1994
subst 1987 19 20 1995 1984
subst 1971 19 31 1986 1996
gen 1997
gen 1998
gen 1999
mp 35 1969 2000
intro 2001
+ 17 13
+ 698 17
= 1 2004
spec 1992 1 1993
spec 1389 5 2006
refl 26
law 2008
subst 2005 26 2003 2007 2009
= 1970 108
refl 20
law 2012
subst 2011 8 13 929 2013
subst 1971 2003 26 2010 2014
subst 1973 20 26 2015 1995
gen 2016
gen 2017
gen 2018
mp 30 2002 2019
intro 2020
+ 18 149
+ 17 895
= 2022 2023
imp 21 2024
all 2025
+ 8 0
+ 5 750
= 2027 2028
ind 21
+ 18 0
= 2031 1
= 18 25
= 1 752
refl 750
law 2035
subst 2034 750 1 756 2036
refl 8
law 2038
subst 2033 1 750 2037 2039
add0 8
law 2041
subst 2032 8 2028 2040 2042
mp 2029 2030 2043
+ 1564 6
= 2045 1
s 19
s 1972
= 2048 1
s 20
s 1970
= 2051 1
+ 17 9
+ 107 1639
= 2054 108
= 1 909
subst 2056 895 9 1689 977
refl 2053
law 2058
subst 2055 9 895 2057 2059
= 1 2054
addS 17 8
law 2062
subst 2061 2053 2050 2063 2059
subst 2052 2053 2023 2060 2064
= 2048 149
refl 2047
law 2067
subst 2066 19 20 221 2068
subst 2049 2050 2023 2065 2069
addS 18 1
law 2071
subst 2046 2047 2023 2070 2072
intro 2073
gen 2074
mp 2026 2044 2075
gen 2076
gen 2077
mp 24 2021 2078
intro 2079
+ 149 5
= 895 2081
imp 14 2082
all 2083
= 750 2
ind 14
+ 0 5
= 1 2087
refl 2
law 2089
subst 2088 2 1 1462 2090
subst 1450 1 2 2091 756
mp 2085 2086 2092
= 1639 1
s 13
+ 6 17
= 1 2096
spec 11 1 221
spec 10 5 2098
refl 2081
law 2100
subst 2097 2081 2095 2099 2101
= 1639 149
refl 9
law 2104
subst 2103 8 13 221 2105
subst 2094 2095 2081 2102 2106
subst 910 9 2081 2107 1689
intro 2108
gen 2109
mp 2084 2093 2110
gen 2111
mp 16 2080 2112
intro 2113
+ 6 149
s 895
= 2115 2116
imp 10 2117
all 2118
+ 149 0
= 2120 751
ind 10
+ 6 0
= 2123 1
subst 861 1 750 2037 884
add0 149
law 2126
subst 2124 149 751 2125 2127
mp 2121 2122 2128
+ 157 6
= 2130 1
s 7
s 911
= 2133 1
s 9
s 1639
= 2136 149
refl 2135
law 2138
subst 2137 9 895 2057 2139
= 2133 149
refl 2132
law 2142
subst 2141 7 9 221 2143
subst 2134 2135 2116 2140 2144
addS 6 1
law 2146
subst 2131 2132 2116 2145 2147
intro 2148
gen 2149
mp 2119 2129 2150
gen 2151
mp 12 2114 2152
intro 2153
+ 0 149
= 2155 149
imp 3 2156
all 2157
+ 0 0
= 2159 0
ind 3
add0 0
law 2162
mp 2160 2161 2163
+ 0 6
= 2165 1
s 2
s 2087
= 2168 149
refl 2167
law 2170
subst 2169 2 1 221 2171
addS 0 1
law 2173
subst 2166 2167 149 2172 2174
intro 2175
gen 2176
mp 2158 2164 2177
mp 4 2154 2178"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n3 * n5) = n1) → False)) → False) → (((((∀ n5 : Nat, (((n3 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False)) → ((((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False)) → False)) → False))) → (n3 = n4))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n3 * n5) = n1)) ∧ ((∃ n5 : Nat, ((n3 * n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → ((∃ n6 : Nat, ((n5 * n6) = n2)) → (∃ n6 : Nat, ((n5 * n6) = n3))))))) → (((∃ n5 : Nat, ((n4 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n4 * n5) = n2)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n2)) → (∃ n6 : Nat, ((n5 * n6) = n4))))))) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → (((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n0))) ∧ ((∃ n6 : Nat, ((n5 * n6) = n0)) → (∃ n6 : Nat, ((n5 * n6) = n1)))))) → (n3 = n4))))))))) :=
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
