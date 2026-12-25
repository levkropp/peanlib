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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
+ 0 0
= 1 1
s 1
v n0
+ 3 4
s 0
+ 0 6
= 5 7
bot
imp 8 9
all 10
imp 11 9
imp 12 2
imp 2 12
imp 14 9
imp 13 15
imp 16 9
+ 6 0
= 18 7
s 18
+ 20 4
= 21 7
imp 22 9
all 23
imp 24 9
= 18 1
imp 25 26
imp 26 25
imp 28 9
imp 27 29
imp 30 9
= 7 18
= 1 18
imp 25 33
imp 33 25
imp 35 9
imp 34 36
imp 37 9
s 4
s 39
+ 40 0
s 6
+ 42 4
+ 0 43
= 41 44
v n1
+ 42 46
+ 47 0
s 48
+ 49 4
= 50 7
imp 51 9
all 52
imp 53 9
= 41 1
imp 54 55
imp 55 54
imp 57 9
imp 56 58
imp 59 9
= 44 41
= 1 41
imp 54 62
imp 62 54
imp 64 9
imp 63 65
imp 66 9
imp 67 9
imp 61 68
imp 69 9
imp 70 9
imp 60 71
imp 72 9
imp 73 9
imp 45 74
imp 75 9
imp 76 9
imp 38 77
imp 78 9
imp 79 9
imp 32 80
imp 81 9
imp 82 9
imp 31 83
imp 84 9
imp 85 9
imp 19 86
imp 87 9
imp 88 9
imp 17 89
imp 90 9
imp 91 9
imp 2 92
imp 93 9
all 94"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 8 6
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
= 7 5
imp 72 44
all 73
imp 74 44
imp 75 44
all 76
s 17
+ 78 1
= 79 5
imp 80 44
all 81
imp 82 44
imp 49 44
imp 83 84
all 85
all 86
= 1 0
imp 88 44
s 1
= 5 90
imp 91 44
all 92
imp 93 44
imp 89 94
all 95
imp 84 83
imp 53 97
all 98
all 99
= 8 17
imp 101 44
all 102
imp 103 44
imp 104 49
imp 53 105
all 106
all 107
+ 0 0
s 109
+ 110 1
s 0
+ 0 112
= 111 113
imp 114 44
all 115
imp 116 44
= 109 109
imp 117 118
imp 118 117
imp 120 44
imp 119 121
imp 122 44
+ 112 0
= 124 113
s 124
+ 126 1
= 127 113
imp 128 44
all 129
imp 130 44
= 124 109
imp 131 132
imp 132 131
imp 134 44
imp 133 135
imp 136 44
= 113 124
= 109 124
imp 131 139
imp 139 131
imp 141 44
imp 140 142
imp 143 44
s 90
+ 145 0
s 112
+ 147 1
+ 0 148
= 146 149
+ 147 5
+ 151 0
s 152
+ 153 1
= 154 113
imp 155 44
all 156
imp 157 44
= 146 109
imp 158 159
imp 159 158
imp 161 44
imp 160 162
imp 163 44
= 149 146
= 109 146
imp 158 166
imp 166 158
imp 168 44
imp 167 169
imp 170 44
imp 171 44
imp 165 172
imp 173 44
imp 174 44
imp 164 175
imp 176 44
imp 177 44
imp 150 178
imp 179 44
imp 180 44
imp 144 181
imp 182 44
imp 183 44
imp 138 184
imp 185 44
imp 186 44
imp 137 187
imp 188 44
imp 189 44
imp 125 190
imp 191 44
imp 192 44
imp 123 193
imp 194 44
hyp
refl 109
law 197
mp 118 196 198
intro 198
mp 119 196 200
+ 110 0
= 202 113
spec 115 0 196
= 202 1
= 1 113
spec 3 112 196
refl 113
law 208
subst 206 113 112 207 209
add0 112
law 211
+ 1 0
= 202 213
= 110 90
add0 0
law 216
refl 110
law 218
subst 215 109 0 217 219
refl 202
law 221
subst 214 110 112 220 222
subst 205 124 112 212 223
subst 205 112 113 210 224
mp 203 204 225
intro 226
intro 227
mp 120 201 228
intro 229
mp 123 196 230
= 124 1
subst 232 112 113 210 212
mp 125 196 233
= 127 5
imp 235 44
all 236
imp 237 44
imp 232 44
imp 238 239
spec 86 124 196
spec 240 113 241
mp 131 242 196
+ 113 1
= 244 124
imp 245 44
all 246
imp 247 44
+ 124 1
= 249 113
imp 250 44
all 251
imp 252 44
= 249 5
imp 254 44
all 255
imp 256 44
= 8 124
imp 258 44
all 259
imp 260 44
imp 261 232
imp 257 262
spec 107 124 196
spec 263 113 264
= 249 126
imp 266 44
all 267
imp 268 44
imp 238 257
imp 269 270
= 249 17
imp 272 44
all 273
imp 274 44
imp 53 257
imp 275 276
all 277
spec 70 124 196
spec 278 126 279
spec 271 113 280
spec 47 124 196
mp 269 281 282
mp 131 283 196
mp 253 265 284
+ 113 0
= 286 124
spec 246 0 196
= 286 1
= 1 124
refl 124
law 291
subst 290 124 112 212 292
= 286 213
refl 286
law 295
subst 294 113 112 207 296
subst 289 124 112 212 297
subst 289 112 124 293 298
mp 287 288 299
intro 300
mp 248 285 301
mp 125 243 302
intro 303
mp 131 304 196
intro 305
dne 306
intro 307
mp 133 196 308
= 111 124
imp 310 44
all 311
imp 312 44
= 111 5
imp 314 44
all 315
imp 316 44
= 109 1
imp 318 44
imp 317 319
spec 86 109 196
spec 320 124 321
= 202 124
spec 311 0 196
subst 205 112 124 293 224
mp 323 324 325
intro 326
mp 313 322 327
subst 290 124 109 196 292
mp 139 328 329
intro 330
mp 132 331 196
intro 332
dne 333
intro 334
mp 134 309 335
intro 336
mp 137 196 337
= 113 1
subst 339 112 124 293 207
mp 138 196 340
mp 140 196 308
mp 139 328 196
intro 343
dne 344
intro 345
mp 141 342 346
intro 347
mp 144 196 348
s 6
+ 350 0
= 351 1
+ 112 1
+ 112 353
+ 0 151
= 1 355
= 355 1
+ 0 354
spec 3 354 196
= 355 2
= 151 1
+ 112 112
+ 362 1
= 363 354
+ 112 5
+ 365 1
+ 112 8
= 366 367
all 368
spec 23 112 196
spec 369 112 370
spec 364 1 371
= 151 13
= 1 362
= 362 1
= 126 90
refl 126
law 377
subst 376 124 112 212 378
addS 112 0
law 380
subst 375 126 147 379 381
refl 362
law 383
subst 374 362 147 382 384
refl 148
law 386
subst 373 147 362 385 387
subst 361 363 354 372 388
refl 149
law 390
subst 360 148 354 389 391
subst 357 358 354 359 392
subst 356 149 354 393 391
+ 354 0
add0 354
law 396
= 351 213
= 350 1
+ 353 112
+ 365 112
= 401 1
+ 1 112
+ 112 403
+ 5 112
+ 112 405
= 406 353
spec 15 1 196
spec 14 112 408
refl 404
law 410
subst 407 403 353 409 411
spec 369 1 370
spec 368 112 413
subst 402 404 354 412 414
s 353
= 1 401
+ 353 0
s 418
+ 365 0
s 420
= 421 90
add0 353
law 423
refl 419
law 425
subst 422 418 353 424 426
addS 353 0
law 428
subst 402 419 416 427 429
refl 400
law 431
subst 417 400 416 430 432
= 350 90
= 6 1
= 1 405
= 405 1
s 213
+ 5 0
s 439
= 440 90
add0 1
law 442
refl 438
law 444
subst 441 213 1 443 445
addS 1 0
law 447
subst 437 438 90 446 448
refl 403
law 450
subst 436 403 90 449 451
subst 435 403 353 409 452
refl 145
law 454
subst 434 90 353 453 455
subst 399 416 400 433 456
subst 399 400 354 415 457
refl 146
law 459
subst 398 145 354 458 460
subst 352 395 354 397 461
subst 352 354 149 394 462
mp 150 196 463
+ 148 0
= 465 113
+ 147 17
+ 467 0
s 468
+ 469 1
= 470 5
imp 471 44
all 472
imp 473 44
= 152 1
imp 475 44
imp 474 476
spec 86 465 196
spec 477 113 478
mp 158 479 196
= 244 152
imp 481 44
all 482
imp 483 44
+ 152 1
= 485 113
imp 486 44
all 487
imp 488 44
+ 468 1
= 490 5
imp 491 44
all 492
imp 493 44
= 8 468
imp 495 44
all 496
imp 497 44
imp 498 475
imp 494 499
spec 107 465 196
spec 500 113 501
= 485 153
imp 503 44
all 504
imp 505 44
= 490 469
imp 507 44
all 508
imp 509 44
imp 474 494
imp 510 511
+ 147 57
+ 513 0
+ 514 1
= 515 17
imp 516 44
all 517
imp 518 44
= 515 5
imp 520 44
all 521
imp 522 44
imp 53 523
imp 519 524
all 525
s 465
spec 70 465 196
spec 526 527 528
spec 512 113 529
spec 47 465 196
mp 506 530 531
mp 158 532 196
mp 489 502 533
+ 113 353
= 535 465
spec 482 353 196
+ 113 365
= 538 1
= 1 152
= 152 213
refl 465
law 542
subst 541 148 354 389 543
subst 475 395 354 397 544
subst 540 465 354 545 543
+ 1 365
= 538 547
refl 535
law 549
subst 548 113 112 207 550
subst 539 354 465 546 551
mp 536 537 552
intro 553
mp 484 534 554
mp 466 480 555
intro 556
mp 158 557 196
intro 558
dne 559
intro 560
mp 160 196 561
= 111 351
imp 563 44
all 564
imp 565 44
spec 320 146 321
+ 110 353
= 568 146
spec 564 353 196
+ 110 365
= 571 1
= 1 351
subst 573 146 354 462 460
= 571 547
refl 568
law 576
subst 575 110 112 220 577
subst 572 354 146 574 578
mp 569 570 579
intro 580
mp 566 567 581
subst 573 146 109 196 460
mp 166 582 583
intro 584
mp 159 585 196
intro 586
dne 587
intro 588
mp 161 562 589
intro 590
mp 164 196 591
subst 357 354 146 574 393
mp 165 196 593
mp 167 196 561
mp 166 582 196
intro 596
dne 597
intro 598
mp 168 595 599
intro 600
mp 171 594 601
intro 602
mp 174 592 603
intro 604
mp 177 464 605
intro 606
mp 180 349 607
intro 608
mp 183 341 609
intro 610
mp 186 338 611
intro 612
mp 189 234 613
intro 614
mp 192 231 615
intro 616
mp 195 199 617
intro 618
gen 619
intro 620
= 79 17
imp 622 44
all 623
imp 624 44
spec 76 5 196
s 57
+ 627 1
= 628 17
imp 629 44
all 630
imp 631 44
= 628 5
imp 633 44
all 634
imp 635 44
imp 53 636
imp 632 637
v n4
s 639
+ 640 1
= 641 17
imp 642 44
all 643
imp 644 44
= 641 5
imp 646 44
all 647
imp 648 44
imp 53 649
imp 645 650
all 651
spec 70 6 196
spec 652 1 653
spec 638 5 654
= 17 1
imp 656 44
imp 657 636
imp 66 658
spec 99 5 196
spec 659 1 660
mp 53 661 196
mp 84 662 196
mp 83 655 663
mp 104 664 196
mp 625 626 665
intro 666
dne 667
intro 668
intro 669
gen 670
gen 671
mp 108 621 672
intro 673
spec 95 1 196
mp 89 675 196
= 641 57
imp 677 44
all 678
imp 679 44
spec 678 1 196
+ 640 5
= 682 1
+ 57 5
= 1 57
+ 639 17
= 1 686
refl 684
law 688
subst 687 684 17 196 689
refl 17
law 691
subst 685 17 684 690 692
+ 639 1
= 682 694
= 1 17
refl 5
law 697
subst 696 5 90 196 698
+ 1 57
+ 112 700
+ 57 90
+ 639 6
= 1 703
= 703 1
+ 57 353
+ 639 365
= 707 1
+ 112 58
+ 639 5
+ 112 710
= 711 353
+ 1 639
= 694 713
spec 15 57 196
spec 714 1 715
refl 709
law 717
subst 712 58 700 716 718
+ 639 353
+ 112 694
= 720 721
v n5
+ 723 8
+ 723 1
+ 5 725
= 724 726
all 727
spec 29 57 196
spec 728 112 729
spec 722 1 730
subst 708 709 701 719 731
= 703 694
refl 702
law 734
subst 733 90 353 453 735
subst 705 706 701 732 736
subst 704 702 701 737 735
+ 112 57
+ 739 1
+ 112 639
+ 741 5
= 742 1
+ 741 1
= 744 721
spec 369 57 370
spec 745 1 746
subst 743 709 701 719 747
= 682 13
= 640 1
+ 57 112
spec 714 112 715
+ 639 112
= 1 753
= 753 1
+ 57 0
s 756
+ 639 0
s 758
= 759 90
add0 57
law 761
refl 757
law 763
subst 760 756 57 762 764
addS 57 0
law 766
subst 755 757 627 765 767
refl 751
law 769
subst 754 751 627 768 770
subst 750 751 739 752 771
refl 628
law 773
subst 749 627 739 772 774
subst 683 740 701 748 775
subst 683 701 702 738 776
subst 695 90 5 699 777
subst 683 684 17 693 778
mp 629 681 779
intro 780
mp 680 196 781
intro 782
gen 783
mp 93 676 784
intro 785
dne 786
mp 632 196 787
intro 788
= 57 1
= 57 58
= 1 5
refl 1
law 793
subst 792 1 0 196 794
= 1 756
+ 17 0
add0 17
law 798
refl 797
law 800
subst 796 797 17 799 801
subst 791 0 1 795 802
subst 790 25 5 196 803
mp 32 196 804
intro 805
dne 806
mp 632 196 807
intro 808
mp 89 789 809
intro 810
dne 811
mp 632 196 812
intro 813
gen 814
mp 52 196 815
intro 816
dne 817
intro 818
intro 819
gen 820
gen 821
mp 100 674 822
intro 823
= 90 0
imp 825 44
= 6 90
imp 827 44
all 828
imp 829 44
imp 826 830
imp 95 831
all 832
= 0 0
imp 834 44
= 0 90
imp 836 44
all 837
imp 838 44
imp 835 839
ind 95
refl 0
law 842
mp 834 196 843
intro 844
dne 845
intro 846
mp 840 841 847
= 90 90
spec 828 1 196
refl 90
law 851
mp 849 850 852
intro 853
intro 854
intro 855
gen 856
mp 833 848 857
mp 96 824 858
intro 859
mp 83 655 196
spec 55 1 196
spec 54 5 862
subst 696 5 1 196 698
mp 792 863 864
mp 104 861 865
mp 625 626 866
intro 867
intro 868
gen 869
gen 870
mp 87 860 871
intro 872
nz 1
law 874
+ 5 90
= 876 439
+ 1 6
= 878 213
= 6 0
imp 879 880
+ 1 78
= 882 13
= 78 5
imp 883 884
all 885
spec 41 90 196
spec 886 0 887
spec 881 5 888
+ 17 6
= 890 1
+ 78 5
= 892 1
= 1 797
add0 5
law 895
refl 439
law 897
subst 894 439 5 896 898
subst 893 5 439 899 196
+ 112 13
= 1 892
+ 112 17
+ 903 5
= 904 1
+ 112 18
= 906 353
= 25 37
spec 15 5 196
spec 908 1 909
refl 367
law 911
subst 907 8 13 910 912
+ 903 1
+ 112 25
= 914 915
spec 369 5 370
spec 916 1 917
subst 905 367 901 913 918
= 892 13
= 78 1
spec 908 112 909
+ 17 112
= 1 923
= 923 1
s 797
= 926 90
refl 440
law 928
subst 927 439 5 896 929
addS 5 0
law 931
subst 925 440 6 930 932
refl 405
law 934
subst 924 405 6 933 935
subst 921 405 365 922 936
refl 7
law 938
subst 920 6 365 937 939
subst 893 366 901 919 940
subst 902 7 901 941 939
+ 5 353
+ 17 365
= 944 1
+ 17 353
= 946 915
+ 57 8
+ 5 58
= 948 949
all 950
spec 29 5 196
spec 951 112 952
spec 947 1 953
subst 945 367 901 913 954
= 890 25
refl 876
law 957
subst 956 90 353 453 958
subst 891 943 901 955 959
subst 891 901 7 942 960
subst 891 7 439 900 961
mp 877 889 962
mp 825 875 963
mp 44 196 964
intro 965
gen 966
mp 74 196 967
intro 968
dne 969
intro 970
gen 971
mp 77 873 972
intro 973
= 694 17
imp 975 44
all 976
imp 977 44
= 725 57
imp 979 44
all 980
imp 981 44
+ 639 8
= 983 17
spec 980 8 196
+ 723 18
= 986 1
= 1 710
refl 58
law 989
subst 988 58 17 196 990
subst 685 17 58 991 692
= 986 13
= 1 639
+ 723 17
= 1 995
refl 710
law 997
subst 996 710 57 196 998
refl 57
law 1000
subst 994 57 710 999 1001
+ 5 639
+ 1 1003
+ 710 1
+ 995 5
= 1 1006
= 1006 1
+ 1003 1
+ 17 723
+ 1010 5
= 1011 1
+ 5 713
spec 951 1 952
spec 27 639 1014
+ 5 694
+ 723 5
+ 17 1017
= 1018 25
+ 1 723
= 725 1020
spec 15 639 196
spec 1021 1 1022
refl 1016
law 1024
subst 1019 694 713 1023 1025
+ 1010 1
+ 17 725
= 1027 1028
+ 684 1
= 1030 948
all 1031
spec 23 5 196
spec 1032 639 1033
spec 1029 1 1034
subst 1012 1016 1013 1026 1035
subst 1012 1013 1004 1015 1036
= 1006 13
spec 1021 5 1022
refl 1005
law 1040
subst 1038 710 1003 1039 1041
subst 1008 1009 1004 1037 1042
subst 1007 1005 1004 1043 1041
+ 639 13
+ 5 17
+ 723 1046
= 1047 1
+ 1 710
+ 5 995
= 1050 8
refl 1049
law 1052
subst 1051 710 1003 1039 1053
v n6
+ 1055 8
+ 1055 1
+ 5 1057
= 1056 1058
all 1059
spec 29 639 196
spec 1060 1 1061
spec 727 5 1062
subst 1048 1049 1004 1054 1063
= 986 725
refl 983
law 1066
subst 1065 8 13 910 1067
subst 987 1045 1004 1064 1068
subst 987 1004 1005 1044 1069
subst 993 710 57 1002 1070
subst 987 58 17 992 1071
mp 984 985 1072
intro 1073
mp 982 196 1074
intro 1075
gen 1076
mp 61 196 1077
intro 1078
dne 1079
mp 978 196 1080
intro 1081
gen 1082
mp 61 196 1083
intro 1084
dne 1085
intro 1086
intro 1087
gen 1088
gen 1089
gen 1090
mp 71 974 1091
intro 1092
= 439 1
spec 51 0 196
= 797 1
subst 1096 5 1 196 896
mp 1094 1095 1097
intro 1098
intro 1099
gen 1100
gen 1101
mp 56 1093 1102
intro 1103
= 403 90
spec 45 112 196
= 1 6
subst 1107 90 353 453 852
subst 437 353 90 1108 409
mp 1105 1106 1109
intro 1110
gen 1111
mp 48 1104 1112
intro 1113
= 58 25
= 57 17
imp 1115 1116
= 694 8
= 639 5
imp 1118 1119
all 1120
spec 35 17 196
spec 1121 5 1122
spec 1117 1 1123
= 684 1
+ 5 57
= 1126 1
spec 14 5 408
subst 1127 13 8 1128 196
= 58 700
spec 15 17 196
spec 1130 1 1131
subst 1125 37 8 1129 1132
mp 31 1124 1133
intro 1134
gen 1135
gen 1136
gen 1137
mp 42 1114 1138
intro 1139
+ 17 90
= 1141 876
imp 1142 32
imp 33 1143
all 1144
= 439 213
imp 1146 49
ind 33
subst 1096 213 1 443 196
subst 656 439 1 1149 899
intro 1150
mp 1147 1148 1151
s 25
= 1153 9
inj 25 8
law 1155
s 684
= 1157 1
+ 57 6
= 1159 1
addS 5 1
law 1161
subst 1160 876 9 1162 196
= 1 1159
addS 17 1
law 1165
refl 1141
law 1167
subst 1164 1141 1153 1166 1168
subst 1158 1141 9 1163 1169
mp 1154 1156 1170
mp 31 196 1171
intro 1172
intro 1173
gen 1174
mp 1145 1152 1175
gen 1176
gen 1177
mp 36 1140 1178
intro 1179
+ 57 18
= 1181 1
+ 57 17
+ 1183 5
= 1184 1
+ 1046 1
+ 17 57
+ 1187 1
+ 17 58
= 1188 1189
spec 1032 17 1033
spec 1190 1 1191
= 1184 13
spec 1130 5 1131
refl 19
law 1195
subst 1193 18 1046 1194 1196
subst 1185 1186 26 1192 1197
= 1 1184
+ 1183 1
+ 57 25
= 1200 1201
= 1005 983
all 1203
spec 23 17 196
spec 1204 5 1205
spec 1202 1 1206
subst 1199 19 20 1207 1196
subst 1182 19 26 1198 1208
gen 1209
gen 1210
gen 1211
mp 30 1180 1212
intro 1213
+ 18 90
+ 17 876
= 1215 1216
imp 21 1217
all 1218
+ 8 0
+ 5 213
= 1220 1221
ind 21
+ 18 0
= 1224 1
= 18 25
= 1 439
refl 213
law 1228
subst 1227 213 1 443 1229
refl 8
law 1231
subst 1226 1 213 1230 1232
add0 8
law 1234
subst 1225 8 1221 1233 1235
mp 1222 1223 1236
+ 1183 6
= 1238 1
s 19
s 1184
= 1241 1
s 20
s 1181
= 1244 1
+ 17 9
s 18
+ 57 1247
= 1248 58
= 1 890
subst 1250 876 9 1162 958
refl 1246
law 1252
subst 1249 9 876 1251 1253
= 1 1248
addS 17 8
law 1256
subst 1255 1246 1243 1257 1253
subst 1245 1246 1216 1254 1258
= 1241 90
refl 1240
law 1261
subst 1260 19 20 196 1262
subst 1242 1243 1216 1259 1263
addS 18 1
law 1265
subst 1239 1240 1216 1264 1266
intro 1267
gen 1268
mp 1219 1237 1269
gen 1270
gen 1271
mp 24 1214 1272
intro 1273
+ 90 5
= 876 1275
imp 14 1276
all 1277
= 213 2
ind 14
+ 0 5
= 1 1281
spec 3 1 196
refl 2
law 1284
subst 1282 2 1 1283 1285
subst 1094 1 2 1286 443
mp 1279 1280 1287
= 1247 1
s 13
+ 6 17
= 1 1291
spec 11 1 196
spec 10 5 1293
refl 1275
law 1295
subst 1292 1275 1290 1294 1296
= 1247 90
refl 9
law 1299
subst 1298 8 13 196 1300
subst 1289 1290 1275 1297 1301
subst 891 9 1275 1302 1162
intro 1303
gen 1304
mp 1278 1288 1305
gen 1306
mp 16 1274 1307
intro 1308
+ 6 90
s 876
= 1310 1311
imp 10 1312
all 1313
+ 90 0
= 1315 438
ind 10
+ 6 0
= 1318 1
subst 827 1 213 1230 852
add0 90
law 1321
subst 1319 90 438 1320 1322
mp 1316 1317 1323
+ 78 6
= 1325 1
s 7
s 892
= 1328 1
s 9
s 1247
= 1331 90
refl 1330
law 1333
subst 1332 9 876 1251 1334
= 1328 90
refl 1327
law 1337
subst 1336 7 9 196 1338
subst 1329 1330 1311 1335 1339
addS 6 1
law 1341
subst 1326 1327 1311 1340 1342
intro 1343
gen 1344
mp 1314 1324 1345
gen 1346
mp 12 1309 1347
intro 1348
+ 0 90
= 1350 90
imp 3 1351
all 1352
= 109 0
ind 3
mp 1354 1355 217
+ 0 6
= 1357 1
s 2
s 1281
= 1360 90
refl 1359
law 1362
subst 1361 2 1 196 1363
addS 0 1
law 1365
subst 1358 1359 90 1364 1366
intro 1367
gen 1368
mp 1353 1356 1369
mp 4 1349 1370"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((0 + 0) = (0 + 0)) → ((((((((∀ n1 : Nat, ((((Nat.succ (0 + 0)) + n1) = (0 + (Nat.succ 0))) → False)) → False) → ((0 + 0) = (0 + 0))) → ((((0 + 0) = (0 + 0)) → ((∀ n1 : Nat, ((((Nat.succ (0 + 0)) + n1) = (0 + (Nat.succ 0))) → False)) → False)) → False)) → False) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((((∀ n1 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n1) = (0 + (Nat.succ 0))) → False)) → False) → (((Nat.succ 0) + 0) = (0 + 0))) → (((((Nat.succ 0) + 0) = (0 + 0)) → ((∀ n1 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n1) = (0 + (Nat.succ 0))) → False)) → False)) → False)) → False) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((((((∀ n1 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n1) = (0 + (Nat.succ 0))) → False)) → False) → ((0 + 0) = ((Nat.succ 0) + 0))) → ((((0 + 0) = ((Nat.succ 0) + 0)) → ((∀ n1 : Nat, ((((Nat.succ ((Nat.succ 0) + 0)) + n1) = (0 + (Nat.succ 0))) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) → ((((((((∀ n1 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) + n0) + 0)) + n1) = (0 + (Nat.succ 0))) → False)) → False) → (((Nat.succ (Nat.succ n0)) + 0) = (0 + 0))) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + 0)) → ((∀ n1 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) + n0) + 0)) + n1) = (0 + (Nat.succ 0))) → False)) → False)) → False)) → False) → (((((0 + ((Nat.succ (Nat.succ 0)) + n0)) = ((Nat.succ (Nat.succ n0)) + 0)) → ((((((∀ n1 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) + n0) + 0)) + n1) = (0 + (Nat.succ 0))) → False)) → False) → ((0 + 0) = ((Nat.succ (Nat.succ n0)) + 0))) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + 0)) → ((∀ n1 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) + n0) + 0)) + n1) = (0 + (Nat.succ 0))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((0 + 0) = (0 + 0)) ∧ ((((∃ n1 : Nat, (((Nat.succ (0 + 0)) + n1) = (0 + (Nat.succ 0)))) → ((0 + 0) = (0 + 0))) ∧ (((0 + 0) = (0 + 0)) → (∃ n1 : Nat, (((Nat.succ (0 + 0)) + n1) = (0 + (Nat.succ 0)))))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((∃ n1 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n1) = (0 + (Nat.succ 0)))) → (((Nat.succ 0) + 0) = (0 + 0))) ∧ ((((Nat.succ 0) + 0) = (0 + 0)) → (∃ n1 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n1) = (0 + (Nat.succ 0)))))) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((((∃ n1 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n1) = (0 + (Nat.succ 0)))) → ((0 + 0) = ((Nat.succ 0) + 0))) ∧ (((0 + 0) = ((Nat.succ 0) + 0)) → (∃ n1 : Nat, (((Nat.succ ((Nat.succ 0) + 0)) + n1) = (0 + (Nat.succ 0)))))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) ∧ ((((∃ n1 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) + n0) + 0)) + n1) = (0 + (Nat.succ 0)))) → (((Nat.succ (Nat.succ n0)) + 0) = (0 + 0))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + 0)) → (∃ n1 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) + n0) + 0)) + n1) = (0 + (Nat.succ 0)))))) ∧ (((0 + ((Nat.succ (Nat.succ 0)) + n0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((∃ n1 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) + n0) + 0)) + n1) = (0 + (Nat.succ 0)))) → ((0 + 0) = ((Nat.succ (Nat.succ n0)) + 0))) ∧ (((0 + 0) = ((Nat.succ (Nat.succ n0)) + 0)) → (∃ n1 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) + n0) + 0)) + n1) = (0 + (Nat.succ 0)))))))))))))))) :=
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
