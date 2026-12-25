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
+ 1 0
= 3 3
imp 2 2
s 0
+ 6 0
+ 0 6
= 7 8
= 1 8
bot
imp 10 11
= 8 7
= 8 1
imp 14 11
v n0
s 16
s 17
+ 18 0
+ 6 16
s 20
+ 0 21
= 19 22
= 22 19
= 7 1
imp 25 11
+ 6 6
+ 27 0
s 6
+ 1 29
= 28 30
imp 9 9
= 27 1
imp 33 11
+ 6 18
+ 35 0
+ 29 16
s 37
+ 1 38
= 36 39
= 1 7
imp 41 11
= 1 27
imp 43 11
= 30 28
imp 13 13
= 39 36
v n1
s 48
s 49
+ 50 0
+ 6 48
s 52
+ 0 53
= 51 54
+ 50 6
+ 56 0
+ 29 48
s 58
+ 1 59
= 57 60
+ 50 18
+ 62 0
s 29
+ 64 48
+ 65 16
s 66
+ 1 67
= 63 68
= 54 51
= 60 57
= 68 63
imp 46 11
imp 24 73
imp 74 11
imp 75 11
imp 72 76
imp 77 11
imp 78 11
imp 24 79
imp 80 11
imp 81 11
imp 70 82
imp 83 11
imp 84 11
imp 24 85
imp 86 11
imp 87 11
imp 70 88
imp 89 11
imp 90 11
imp 44 91
imp 92 11
imp 93 11
imp 23 94
imp 95 11
imp 96 11
imp 70 97
imp 98 11
imp 99 11
imp 46 100
imp 101 11
imp 102 11
imp 13 103
imp 104 11
imp 105 11
imp 71 106
imp 107 11
imp 108 11
imp 13 109
imp 110 11
imp 111 11
imp 70 112
imp 113 11
imp 114 11
imp 13 115
imp 116 11
imp 117 11
imp 70 118
imp 119 11
imp 120 11
imp 44 121
imp 122 11
imp 123 11
imp 9 124
imp 125 11
imp 126 11
imp 70 127
imp 128 11
imp 129 11
imp 42 130
imp 131 11
imp 132 11
imp 2 133
imp 134 11
imp 135 11
imp 70 136
imp 137 11
imp 138 11
imp 34 139
imp 140 11
imp 141 11
imp 24 142
imp 143 11
imp 144 11
imp 55 145
imp 146 11
imp 147 11
imp 32 148
imp 149 11
imp 150 11
imp 23 151
imp 152 11
imp 153 11
imp 69 154
imp 155 11
imp 156 11
imp 23 157
imp 158 11
imp 159 11
imp 55 160
imp 161 11
imp 162 11
imp 23 163
imp 164 11
imp 165 11
imp 55 166
imp 167 11
imp 168 11
imp 34 169
imp 170 11
imp 171 11
imp 13 172
imp 173 11
imp 174 11
imp 55 175
imp 176 11
imp 177 11
imp 32 178
imp 179 11
imp 180 11
imp 9 181
imp 182 11
imp 183 11
imp 61 184
imp 185 11
imp 186 11
imp 9 187
imp 188 11
imp 189 11
imp 55 190
imp 191 11
imp 192 11
imp 9 193
imp 194 11
imp 195 11
imp 55 196
imp 197 11
imp 198 11
imp 26 199
imp 200 11
imp 201 11
imp 2 202
imp 203 11
imp 204 11
imp 55 205
imp 206 11
imp 207 11
imp 46 208
imp 209 11
imp 210 11
imp 24 211
imp 212 11
imp 213 11
imp 47 214
imp 215 11
imp 216 11
imp 24 217
imp 218 11
imp 219 11
imp 13 220
imp 221 11
imp 222 11
imp 24 223
imp 224 11
imp 225 11
imp 13 226
imp 227 11
imp 228 11
imp 44 229
imp 230 11
imp 231 11
imp 23 232
imp 233 11
imp 234 11
imp 13 235
imp 236 11
imp 237 11
imp 46 238
imp 239 11
imp 240 11
imp 13 241
imp 242 11
imp 243 11
imp 45 244
imp 245 11
imp 246 11
imp 13 247
imp 248 11
imp 249 11
imp 13 250
imp 251 11
imp 252 11
imp 13 253
imp 254 11
imp 255 11
imp 13 256
imp 257 11
imp 258 11
imp 44 259
imp 260 11
imp 261 11
imp 9 262
imp 263 11
imp 264 11
imp 13 265
imp 266 11
imp 267 11
imp 42 268
imp 269 11
imp 270 11
imp 2 271
imp 272 11
imp 273 11
imp 13 274
imp 275 11
imp 276 11
imp 34 277
imp 278 11
imp 279 11
imp 24 280
imp 281 11
imp 282 11
imp 9 283
imp 284 11
imp 285 11
imp 32 286
imp 287 11
imp 288 11
imp 23 289
imp 290 11
imp 291 11
imp 40 292
imp 293 11
imp 294 11
imp 23 295
imp 296 11
imp 297 11
imp 9 298
imp 299 11
imp 300 11
imp 23 301
imp 302 11
imp 303 11
imp 9 304
imp 305 11
imp 306 11
imp 34 307
imp 308 11
imp 309 11
imp 13 310
imp 311 11
imp 312 11
imp 9 313
imp 314 11
imp 315 11
imp 32 316
imp 317 11
imp 318 11
imp 9 319
imp 320 11
imp 321 11
imp 31 322
imp 323 11
imp 324 11
imp 9 325
imp 326 11
imp 327 11
imp 9 328
imp 329 11
imp 330 11
imp 9 331
imp 332 11
imp 333 11
imp 9 334
imp 335 11
imp 336 11
imp 26 337
imp 338 11
imp 339 11
imp 2 340
imp 341 11
imp 342 11
imp 9 343
imp 344 11
imp 345 11
imp 15 346
imp 347 11
imp 348 11
imp 24 349
imp 350 11
imp 351 11
imp 2 352
imp 353 11
imp 354 11
imp 12 355
imp 356 11
imp 357 11
imp 23 358
imp 359 11
imp 360 11
imp 2 361
imp 362 11
imp 363 11
imp 15 364
imp 365 11
imp 366 11
imp 13 367
imp 368 11
imp 369 11
imp 2 370
imp 371 11
imp 372 11
imp 12 373
imp 374 11
imp 375 11
imp 9 376
imp 377 11
imp 378 11
imp 2 379
imp 380 11
imp 381 11
imp 5 382
imp 383 11
imp 384 11
imp 2 385
imp 386 11
imp 387 11
imp 4 388
imp 389 11
imp 390 11
imp 2 391
imp 392 11
imp 393 11
imp 2 394
imp 395 11
imp 396 11
imp 2 397
imp 398 11
imp 399 11
imp 2 400
imp 401 11
all 402
all 403"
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
= 5 1
= 25 5
bot
imp 44 45
all 46
imp 47 45
imp 43 48
all 49
all 50
v n3
+ 52 1
= 53 17
imp 54 45
all 55
imp 56 45
= 53 5
imp 58 45
all 59
imp 60 45
imp 48 61
imp 57 62
all 63
all 64
all 65
= 7 5
imp 67 45
all 68
imp 69 45
imp 70 45
all 71
s 17
+ 73 1
= 74 5
imp 75 45
all 76
imp 77 45
imp 43 45
imp 78 79
all 80
all 81
+ 0 0
= 83 83
+ 83 0
= 85 85
imp 84 84
s 0
+ 88 0
+ 0 88
= 89 90
= 83 90
imp 92 45
= 90 89
= 90 83
imp 95 45
s 1
s 97
+ 98 0
+ 88 1
s 100
+ 0 101
= 99 102
= 102 99
= 89 83
imp 105 45
+ 88 88
+ 107 0
s 88
+ 83 109
= 108 110
imp 91 91
= 107 83
imp 113 45
+ 88 98
+ 115 0
+ 109 1
s 117
+ 83 118
= 116 119
= 83 89
imp 121 45
= 83 107
imp 123 45
= 110 108
imp 94 94
= 119 116
s 6
+ 128 0
+ 88 5
s 130
+ 0 131
= 129 132
+ 128 88
+ 134 0
+ 109 5
s 136
+ 83 137
= 135 138
+ 128 98
+ 140 0
s 109
+ 142 5
+ 143 1
s 144
+ 83 145
= 141 146
= 132 129
= 138 135
= 146 141
imp 126 45
imp 104 151
imp 152 45
imp 153 45
imp 150 154
imp 155 45
imp 156 45
imp 104 157
imp 158 45
imp 159 45
imp 148 160
imp 161 45
imp 162 45
imp 104 163
imp 164 45
imp 165 45
imp 148 166
imp 167 45
imp 168 45
imp 124 169
imp 170 45
imp 171 45
imp 103 172
imp 173 45
imp 174 45
imp 148 175
imp 176 45
imp 177 45
imp 126 178
imp 179 45
imp 180 45
imp 94 181
imp 182 45
imp 183 45
imp 149 184
imp 185 45
imp 186 45
imp 94 187
imp 188 45
imp 189 45
imp 148 190
imp 191 45
imp 192 45
imp 94 193
imp 194 45
imp 195 45
imp 148 196
imp 197 45
imp 198 45
imp 124 199
imp 200 45
imp 201 45
imp 91 202
imp 203 45
imp 204 45
imp 148 205
imp 206 45
imp 207 45
imp 122 208
imp 209 45
imp 210 45
imp 84 211
imp 212 45
imp 213 45
imp 148 214
imp 215 45
imp 216 45
imp 114 217
imp 218 45
imp 219 45
imp 104 220
imp 221 45
imp 222 45
imp 133 223
imp 224 45
imp 225 45
imp 112 226
imp 227 45
imp 228 45
imp 103 229
imp 230 45
imp 231 45
imp 147 232
imp 233 45
imp 234 45
imp 103 235
imp 236 45
imp 237 45
imp 133 238
imp 239 45
imp 240 45
imp 103 241
imp 242 45
imp 243 45
imp 133 244
imp 245 45
imp 246 45
imp 114 247
imp 248 45
imp 249 45
imp 94 250
imp 251 45
imp 252 45
imp 133 253
imp 254 45
imp 255 45
imp 112 256
imp 257 45
imp 258 45
imp 91 259
imp 260 45
imp 261 45
imp 139 262
imp 263 45
imp 264 45
imp 91 265
imp 266 45
imp 267 45
imp 133 268
imp 269 45
imp 270 45
imp 91 271
imp 272 45
imp 273 45
imp 133 274
imp 275 45
imp 276 45
imp 106 277
imp 278 45
imp 279 45
imp 84 280
imp 281 45
imp 282 45
imp 133 283
imp 284 45
imp 285 45
imp 126 286
imp 287 45
imp 288 45
imp 104 289
imp 290 45
imp 291 45
imp 127 292
imp 293 45
imp 294 45
imp 104 295
imp 296 45
imp 297 45
imp 94 298
imp 299 45
imp 300 45
imp 104 301
imp 302 45
imp 303 45
imp 94 304
imp 305 45
imp 306 45
imp 124 307
imp 308 45
imp 309 45
imp 103 310
imp 311 45
imp 312 45
imp 94 313
imp 314 45
imp 315 45
imp 126 316
imp 317 45
imp 318 45
imp 94 319
imp 320 45
imp 321 45
imp 125 322
imp 323 45
imp 324 45
imp 94 325
imp 326 45
imp 327 45
imp 94 328
imp 329 45
imp 330 45
imp 94 331
imp 332 45
imp 333 45
imp 94 334
imp 335 45
imp 336 45
imp 124 337
imp 338 45
imp 339 45
imp 91 340
imp 341 45
imp 342 45
imp 94 343
imp 344 45
imp 345 45
imp 122 346
imp 347 45
imp 348 45
imp 84 349
imp 350 45
imp 351 45
imp 94 352
imp 353 45
imp 354 45
imp 114 355
imp 356 45
imp 357 45
imp 104 358
imp 359 45
imp 360 45
imp 91 361
imp 362 45
imp 363 45
imp 112 364
imp 365 45
imp 366 45
imp 103 367
imp 368 45
imp 369 45
imp 120 370
imp 371 45
imp 372 45
imp 103 373
imp 374 45
imp 375 45
imp 91 376
imp 377 45
imp 378 45
imp 103 379
imp 380 45
imp 381 45
imp 91 382
imp 383 45
imp 384 45
imp 114 385
imp 386 45
imp 387 45
imp 94 388
imp 389 45
imp 390 45
imp 91 391
imp 392 45
imp 393 45
imp 112 394
imp 395 45
imp 396 45
imp 91 397
imp 398 45
imp 399 45
imp 111 400
imp 401 45
imp 402 45
imp 91 403
imp 404 45
imp 405 45
imp 91 406
imp 407 45
imp 408 45
imp 91 409
imp 410 45
imp 411 45
imp 91 412
imp 413 45
imp 414 45
imp 106 415
imp 416 45
imp 417 45
imp 84 418
imp 419 45
imp 420 45
imp 91 421
imp 422 45
imp 423 45
imp 96 424
imp 425 45
imp 426 45
imp 104 427
imp 428 45
imp 429 45
imp 84 430
imp 431 45
imp 432 45
imp 93 433
imp 434 45
imp 435 45
imp 103 436
imp 437 45
imp 438 45
imp 84 439
imp 440 45
imp 441 45
imp 96 442
imp 443 45
imp 444 45
imp 94 445
imp 446 45
imp 447 45
imp 84 448
imp 449 45
imp 450 45
imp 93 451
imp 452 45
imp 453 45
imp 91 454
imp 455 45
imp 456 45
imp 84 457
imp 458 45
imp 459 45
imp 87 460
imp 461 45
imp 462 45
imp 84 463
imp 464 45
imp 465 45
imp 86 466
imp 467 45
imp 468 45
imp 84 469
imp 470 45
imp 471 45
imp 84 472
imp 473 45
imp 474 45
imp 84 475
imp 476 45
hyp
refl 83
law 479
mp 84 478 480
refl 85
law 482
mp 86 478 483
intro 478
mp 87 478 485
= 89 1
= 1 90
spec 3 88 478
refl 90
law 490
subst 488 90 88 489 491
add0 88
law 493
subst 487 88 90 492 494
mp 91 478 495
s 83
+ 497 1
= 498 90
imp 499 45
all 500
imp 501 45
= 498 5
imp 503 45
all 504
imp 505 45
= 83 1
imp 507 45
imp 506 508
spec 81 83 478
spec 509 90 510
+ 497 0
= 512 90
spec 500 0 478
= 512 1
+ 1 0
= 512 516
= 497 97
add0 0
law 519
refl 497
law 521
subst 518 83 0 520 522
refl 512
law 524
subst 517 497 88 523 525
subst 515 89 88 494 526
subst 515 88 90 492 527
mp 513 514 528
intro 529
mp 502 511 530
mp 93 478 531
= 90 1
= 1 89
refl 89
law 535
subst 534 89 88 494 536
subst 533 88 89 537 489
mp 94 478 538
subst 488 90 83 478 491
mp 92 531 540
intro 541
mp 96 478 542
= 129 1
+ 88 100
= 1 132
= 132 1
+ 0 545
spec 3 545 478
= 132 2
= 131 1
+ 100 88
+ 130 88
= 553 1
+ 1 88
+ 88 555
+ 5 88
+ 88 557
= 558 100
spec 15 1 478
spec 14 88 560
refl 556
law 562
subst 559 555 100 561 563
+ 130 1
+ 88 8
= 565 566
all 567
spec 23 88 478
spec 568 1 569
spec 567 88 570
subst 554 556 545 564 571
= 1 553
+ 100 0
s 574
+ 130 0
s 576
= 577 97
add0 100
law 579
refl 575
law 581
subst 578 574 100 580 582
addS 100 0
law 584
subst 554 575 101 583 585
refl 552
law 587
subst 573 552 101 586 588
subst 551 552 545 572 589
refl 102
law 591
subst 550 101 545 590 592
subst 547 548 545 549 593
subst 546 102 545 594 592
+ 545 0
add0 545
law 597
= 129 516
= 128 1
= 128 97
= 6 1
= 1 557
= 557 1
s 516
+ 5 0
s 606
= 607 97
add0 1
law 609
refl 605
law 611
subst 608 516 1 610 612
addS 1 0
law 614
subst 604 605 97 613 615
refl 555
law 617
subst 603 555 97 616 618
subst 602 555 100 561 619
refl 98
law 621
subst 601 97 100 620 622
subst 600 101 552 589 623
subst 600 552 545 572 624
refl 99
law 626
subst 599 98 545 625 627
subst 544 596 545 598 628
subst 544 545 102 595 629
mp 103 478 630
= 1 129
subst 632 99 545 629 627
subst 547 545 99 633 594
mp 104 478 634
= 498 89
imp 636 45
all 637
imp 638 45
spec 509 89 510
= 512 89
spec 637 0 478
subst 515 88 89 537 527
mp 641 642 643
intro 644
mp 639 640 645
subst 534 89 83 478 536
mp 121 646 647
intro 648
mp 106 478 649
= 108 1
= 1 110
= 110 1
+ 0 107
spec 3 107 478
+ 0 109
= 656 2
= 1 107
= 107 1
s 89
= 660 97
refl 660
law 662
subst 661 89 88 494 663
addS 88 0
law 665
subst 659 660 109 664 666
refl 107
law 668
subst 658 107 109 667 669
refl 656
law 671
subst 657 109 107 670 672
+ 1 109
= 110 674
refl 110
law 676
subst 675 83 0 520 677
subst 653 656 654 673 678
subst 653 654 107 655 679
subst 652 110 107 680 677
add0 107
law 682
subst 651 107 110 681 683
mp 111 478 684
mp 112 478 485
= 498 107
imp 687 45
all 688
imp 689 45
spec 509 107 510
+ 497 88
= 692 107
spec 688 88 478
= 692 555
refl 692
law 696
subst 695 497 88 523 697
mp 693 694 698
intro 699
mp 690 691 700
subst 658 107 83 478 669
mp 123 701 702
intro 703
mp 114 478 704
+ 88 128
+ 706 0
= 707 1
+ 88 545
= 1 138
= 138 1
+ 0 709
spec 3 709 478
+ 0 118
+ 0 137
= 715 2
= 137 1
+ 545 88
+ 88 130
+ 719 88
= 720 1
+ 88 552
+ 88 553
= 723 100
refl 722
law 725
subst 724 552 545 572 726
+ 719 1
+ 88 565
= 728 729
spec 568 100 569
spec 730 88 731
subst 721 722 709 727 732
s 545
= 1 720
s 596
+ 719 0
s 737
= 738 97
refl 736
law 740
subst 739 596 545 598 741
addS 545 0
law 743
subst 721 736 734 742 744
refl 718
law 746
subst 735 718 734 745 747
= 137 97
= 136 1
+ 107 1
= 751 545
spec 568 88 569
spec 752 1 753
= 136 13
refl 117
law 756
subst 755 109 107 670 757
subst 750 751 545 754 758
refl 118
law 760
subst 749 117 545 759 761
subst 717 734 718 748 762
subst 717 718 709 733 763
refl 714
law 765
subst 716 118 709 764 766
+ 1 137
= 138 768
refl 119
law 770
subst 769 83 0 520 771
subst 711 714 712 767 772
subst 711 712 709 713 773
subst 710 119 709 774 771
+ 709 0
add0 709
law 777
= 707 516
= 706 100
refl 115
law 781
subst 780 98 545 625 782
refl 116
law 784
subst 779 115 709 783 785
subst 708 776 709 778 786
subst 708 709 119 775 787
mp 120 478 788
mp 122 478 646
mp 124 478 701
= 1 108
refl 108
law 793
subst 792 108 107 683 794
subst 653 107 108 795 680
mp 125 478 796
mp 126 478 485
= 1 707
subst 799 116 709 787 785
subst 711 709 116 800 774
mp 127 478 801
s 73
+ 803 0
= 804 1
+ 88 17
s 806
+ 0 807
= 1 808
= 808 1
+ 0 719
spec 3 719 478
= 808 2
= 807 1
+ 806 88
= 815 1
+ 17 88
+ 88 817
= 818 100
= 25 37
spec 15 5 478
spec 820 88 821
refl 558
law 823
subst 819 557 130 822 824
+ 806 1
+ 88 25
= 826 827
spec 568 5 569
spec 828 88 829
subst 816 558 719 825 830
= 1 815
+ 806 0
s 833
= 834 97
add0 130
law 836
refl 577
law 838
subst 835 576 130 837 839
addS 130 0
law 841
subst 816 577 131 840 842
refl 553
law 844
subst 832 553 131 843 845
subst 814 553 719 831 846
refl 132
law 848
subst 813 131 719 847 849
subst 810 811 719 812 850
subst 809 132 719 851 849
add0 719
law 853
= 804 516
= 803 1
= 803 97
= 73 1
= 1 817
= 817 1
+ 17 0
s 861
= 862 97
add0 5
law 864
refl 607
law 866
subst 863 606 5 865 867
addS 5 0
law 869
subst 860 607 6 868 870
refl 557
law 872
subst 859 557 6 871 873
subst 858 557 130 822 874
refl 128
law 876
subst 857 6 130 875 877
subst 856 131 553 846 878
subst 856 553 719 831 879
refl 129
law 881
subst 855 128 719 880 882
subst 805 737 719 854 883
subst 805 719 132 852 884
mp 133 478 885
+ 803 88
+ 887 0
= 888 1
+ 88 719
+ 109 17
s 891
+ 83 892
= 1 893
= 893 1
+ 0 890
spec 3 890 478
+ 0 892
= 898 2
= 892 1
+ 88 806
+ 901 88
= 902 1
+ 88 815
= 904 100
refl 723
law 906
subst 905 553 719 831 907
+ 901 1
+ 88 826
= 909 910
spec 568 130 569
spec 911 88 912
subst 903 723 890 908 913
s 719
= 1 902
+ 901 0
s 917
= 918 97
refl 738
law 920
subst 919 737 719 854 921
addS 719 0
law 923
subst 903 738 915 922 924
refl 720
law 926
subst 916 720 915 925 927
= 892 97
= 891 1
+ 107 5
spec 752 5 753
= 891 37
refl 136
law 934
subst 933 109 107 670 935
subst 930 931 719 932 936
refl 137
law 938
subst 929 136 719 937 939
subst 900 915 720 928 940
subst 900 720 890 914 941
refl 715
law 943
subst 899 137 890 942 944
+ 1 892
= 893 946
refl 138
law 948
subst 947 83 0 520 949
subst 895 715 896 945 950
subst 895 896 890 897 951
subst 894 138 890 952 949
+ 890 0
add0 890
law 955
= 888 516
= 887 1
= 887 555
refl 134
law 960
subst 959 128 719 880 961
subst 958 720 890 914 962
refl 135
law 964
subst 957 134 890 963 965
subst 889 954 890 956 966
subst 889 890 138 953 967
mp 139 478 968
+ 803 128
+ 970 0
= 971 1
+ 88 13
+ 88 973
+ 88 974
+ 88 975
+ 142 17
+ 977 5
s 978
+ 83 979
= 1 980
= 980 1
+ 0 976
spec 3 976 478
+ 0 145
+ 0 979
= 986 2
= 979 1
+ 975 88
+ 5 17
+ 88 990
+ 88 991
+ 88 992
+ 993 88
= 994 1
+ 974 88
+ 88 996
+ 992 88
+ 88 998
= 999 100
= 998 1
+ 973 88
+ 88 1002
+ 991 88
+ 88 1004
= 1005 100
= 1004 1
+ 13 88
+ 88 1008
+ 990 88
+ 88 1010
= 1011 100
= 1010 1
+ 1 130
+ 5 100
= 1015 566
spec 29 1 478
spec 28 88 1017
spec 1016 5 1018
+ 1 557
+ 5 817
= 1021 8
refl 1020
law 1023
subst 1022 557 130 822 1024
+ 990 1
= 1026 26
spec 23 1 478
spec 22 5 1028
spec 1027 88 1029
subst 1013 1020 1014 1025 1030
subst 1013 1014 973 1019 1031
refl 1009
law 1033
subst 1012 1008 973 1032 1034
+ 991 1
+ 88 1026
= 1036 1037
spec 568 13 569
spec 1038 88 1039
subst 1007 1009 974 1035 1040
refl 1003
law 1042
subst 1006 1002 974 1041 1043
+ 992 1
+ 88 1036
= 1045 1046
spec 568 973 569
spec 1047 88 1048
subst 1001 1003 975 1044 1049
refl 997
law 1051
subst 1000 996 975 1050 1052
+ 993 1
+ 88 1045
= 1054 1055
spec 568 974 569
spec 1056 88 1057
subst 995 997 976 1053 1058
s 975
= 1 994
+ 975 0
s 1062
+ 993 0
s 1064
= 1065 97
add0 975
law 1067
refl 1063
law 1069
subst 1066 1062 975 1068 1070
addS 975 0
law 1072
subst 995 1063 1060 1071 1073
refl 989
law 1075
subst 1061 989 1060 1074 1076
= 979 97
= 978 1
+ 890 1
+ 88 901
+ 1081 5
= 1082 1
+ 88 728
+ 901 5
+ 88 1085
= 1086 100
= 1085 1
+ 806 5
+ 88 1089
= 1090 100
= 1089 1
+ 88 18
= 1093 100
spec 820 1 821
refl 566
law 1096
subst 1094 8 13 1095 1097
spec 828 1 829
subst 1092 566 973 1098 1099
refl 729
law 1101
subst 1091 565 973 1100 1102
spec 911 1 912
subst 1088 729 974 1103 1104
refl 1084
law 1106
subst 1087 728 974 1105 1107
+ 1081 1
+ 88 909
= 1109 1110
spec 568 719 569
spec 1111 1 1112
subst 1083 1084 975 1108 1113
= 978 13
= 977 1
+ 88 107
+ 1117 5
+ 1117 17
= 1119 1
+ 88 931
+ 107 17
+ 88 1122
= 1123 100
refl 1121
law 1125
subst 1124 931 719 932 1126
+ 1117 1
+ 88 751
= 1128 1129
spec 568 107 569
spec 1130 5 1131
subst 1120 1121 890 1127 1132
= 977 37
= 142 1
+ 107 88
spec 752 88 753
s 107
= 1 1136
= 1136 1
s 108
= 1141 97
refl 1141
law 1143
subst 1142 108 107 683 1144
addS 107 0
law 1146
subst 1140 1141 1138 1145 1147
refl 1136
law 1149
subst 1139 1136 1138 1148 1150
= 142 97
refl 142
law 1153
subst 1152 109 107 670 1154
subst 1135 1138 1136 1151 1155
subst 1135 1136 1117 1137 1156
refl 143
law 1158
subst 1134 142 1117 1157 1159
subst 1116 1118 890 1133 1160
refl 144
law 1162
subst 1115 143 890 1161 1163
subst 1079 1080 975 1114 1164
refl 145
law 1166
subst 1078 144 975 1165 1167
subst 988 1060 989 1077 1168
subst 988 989 976 1059 1169
refl 985
law 1171
subst 987 145 976 1170 1172
+ 1 979
= 980 1174
refl 146
law 1176
subst 1175 83 0 520 1177
subst 982 985 983 1173 1178
subst 982 983 976 984 1179
subst 981 146 976 1180 1177
+ 976 0
add0 976
law 1183
= 971 516
= 970 1
+ 719 545
+ 901 719
= 1188 1
+ 130 545
+ 88 1190
+ 806 719
+ 88 1192
= 1193 100
= 1192 1
+ 5 545
+ 88 1196
+ 17 719
+ 88 1198
= 1199 100
= 1198 1
+ 88 1015
+ 17 130
+ 88 1203
= 1204 100
= 1203 1
+ 17 100
= 1207 827
+ 52 8
+ 5 53
= 1209 1210
all 1211
spec 29 5 478
spec 1212 88 1213
spec 1208 1 1214
subst 1206 566 973 1098 1215
refl 1202
law 1217
subst 1205 1015 973 1216 1218
spec 1208 100 1214
subst 1201 1202 974 1219 1220
refl 1197
law 1222
subst 1200 1196 974 1221 1223
spec 828 545 829
subst 1195 1197 975 1224 1225
refl 1191
law 1227
subst 1194 1190 975 1226 1228
spec 911 545 912
subst 1189 1191 976 1229 1230
+ 719 98
+ 901 128
= 1233 909
refl 1232
law 1235
subst 1234 98 545 625 1236
+ 1 128
= 970 1238
refl 140
law 1240
subst 1239 128 719 880 1241
subst 1186 1232 1187 1237 1242
subst 1186 1187 976 1231 1243
refl 141
law 1245
subst 1185 140 976 1244 1246
subst 972 1182 976 1184 1247
subst 972 976 146 1181 1248
mp 147 478 1249
= 1 804
subst 1251 129 719 884 882
subst 810 719 129 1252 851
mp 148 478 1253
= 1 888
subst 1255 135 890 967 965
subst 895 890 135 1256 952
mp 149 478 1257
= 1 971
subst 1259 141 976 1248 1246
subst 982 976 141 1260 1180
mp 150 478 1261
mp 126 635 485
intro 1263
mp 153 1262 1264
intro 1265
mp 156 635 1266
intro 1267
mp 159 1254 1268
intro 1269
mp 162 635 1270
intro 1271
mp 165 1254 1272
intro 1273
mp 168 791 1274
intro 1275
mp 171 631 1276
intro 1277
mp 174 1254 1278
intro 1279
mp 177 798 1280
intro 1281
mp 180 539 1282
intro 1283
mp 183 1258 1284
intro 1285
mp 186 539 1286
intro 1287
mp 189 1254 1288
intro 1289
mp 192 539 1290
intro 1291
mp 195 1254 1292
intro 1293
mp 198 791 1294
intro 1295
mp 201 496 1296
intro 1297
mp 204 1254 1298
intro 1299
mp 207 790 1300
intro 1301
mp 210 481 1302
intro 1303
mp 213 1254 1304
intro 1305
mp 216 705 1306
intro 1307
mp 219 635 1308
intro 1309
mp 222 886 1310
intro 1311
mp 225 686 1312
intro 1313
mp 228 631 1314
intro 1315
mp 231 1250 1316
intro 1317
mp 234 631 1318
intro 1319
mp 237 886 1320
intro 1321
mp 240 631 1322
intro 1323
mp 243 886 1324
intro 1325
mp 246 705 1326
intro 1327
mp 249 539 1328
intro 1329
mp 252 886 1330
intro 1331
mp 255 686 1332
intro 1333
mp 258 496 1334
intro 1335
mp 261 969 1336
intro 1337
mp 264 496 1338
intro 1339
mp 267 886 1340
intro 1341
mp 270 496 1342
intro 1343
mp 273 886 1344
intro 1345
mp 276 650 1346
intro 1347
mp 279 481 1348
intro 1349
mp 282 886 1350
intro 1351
mp 285 798 1352
intro 1353
mp 288 635 1354
intro 1355
mp 291 802 1356
intro 1357
mp 294 635 1358
intro 1359
mp 297 539 1360
intro 1361
mp 300 635 1362
intro 1363
mp 303 539 1364
intro 1365
mp 306 791 1366
intro 1367
mp 309 631 1368
intro 1369
mp 312 539 1370
intro 1371
mp 315 798 1372
intro 1373
mp 318 539 1374
intro 1375
mp 321 797 1376
intro 1377
mp 324 539 1378
intro 1379
mp 327 539 1380
intro 1381
mp 330 539 1382
intro 1383
mp 333 539 1384
intro 1385
mp 336 791 1386
intro 1387
mp 339 496 1388
intro 1389
mp 342 539 1390
intro 1391
mp 345 790 1392
intro 1393
mp 348 481 1394
intro 1395
mp 351 539 1396
intro 1397
mp 354 705 1398
intro 1399
mp 357 635 1400
intro 1401
mp 360 496 1402
intro 1403
mp 363 686 1404
intro 1405
mp 366 631 1406
intro 1407
mp 369 789 1408
intro 1409
mp 372 631 1410
intro 1411
mp 375 496 1412
intro 1413
mp 378 631 1414
intro 1415
mp 381 496 1416
intro 1417
mp 384 705 1418
intro 1419
mp 387 539 1420
intro 1421
mp 390 496 1422
intro 1423
mp 393 686 1424
intro 1425
mp 396 496 1426
intro 1427
mp 399 685 1428
intro 1429
mp 402 496 1430
intro 1431
mp 405 496 1432
intro 1433
mp 408 496 1434
intro 1435
mp 411 496 1436
intro 1437
mp 414 650 1438
intro 1439
mp 417 481 1440
intro 1441
mp 420 496 1442
intro 1443
mp 423 543 1444
intro 1445
mp 426 635 1446
intro 1447
mp 429 481 1448
intro 1449
mp 432 532 1450
intro 1451
mp 435 631 1452
intro 1453
mp 438 481 1454
intro 1455
mp 441 543 1456
intro 1457
mp 444 539 1458
intro 1459
mp 447 481 1460
intro 1461
mp 450 532 1462
intro 1463
mp 453 496 1464
intro 1465
mp 456 481 1466
intro 1467
mp 459 486 1468
intro 1469
mp 462 481 1470
intro 1471
mp 465 484 1472
intro 1473
mp 468 481 1474
intro 1475
mp 471 481 1476
intro 1477
mp 474 481 1478
intro 1479
mp 477 481 1480
intro 1481
gen 1482
gen 1483
intro 1484
= 74 17
imp 1486 45
all 1487
imp 1488 45
spec 71 5 478
= 8 17
imp 1491 45
all 1492
imp 1493 45
s 52
+ 1495 1
= 1496 17
imp 1497 45
all 1498
imp 1499 45
= 1496 5
imp 1501 45
all 1502
imp 1503 45
imp 48 1504
imp 1500 1505
v n4
s 1507
+ 1508 1
= 1509 17
imp 1510 45
all 1511
imp 1512 45
= 1509 5
imp 1514 45
all 1515
imp 1516 45
imp 48 1517
imp 1513 1518
all 1519
spec 65 6 478
spec 1520 1 1521
spec 1506 5 1522
mp 78 1523 478
= 1 5
spec 50 1 478
spec 49 5 1526
= 1 17
refl 5
law 1529
subst 1528 5 1 478 1530
mp 1525 1527 1531
mp 1494 1524 1532
mp 1489 1490 1533
intro 1534
intro 1535
gen 1536
gen 1537
mp 82 1485 1538
intro 1539
= 97 0
nz 1
law 1542
+ 5 97
= 1544 606
+ 1 6
= 1546 516
= 6 0
imp 1547 1548
+ 1 73
= 1550 13
= 73 5
imp 1551 1552
all 1553
spec 41 97 478
spec 1554 0 1555
spec 1549 5 1556
+ 17 6
= 1558 1
+ 73 5
= 1560 1
= 1 861
refl 606
law 1563
subst 1562 606 5 865 1564
subst 1561 5 606 1565 478
= 1 1560
= 1560 13
refl 7
law 1569
subst 1568 6 130 875 1570
subst 1561 565 973 1100 1571
subst 1567 7 973 1572 1570
= 1558 25
refl 1544
law 1575
subst 1574 97 100 620 1576
subst 1559 1015 973 1216 1577
subst 1559 973 7 1573 1578
subst 1559 7 606 1566 1579
mp 1545 1557 1580
mp 1541 1543 1581
mp 45 478 1582
intro 1583
gen 1584
mp 69 478 1585
intro 1586
dne 1587
intro 1588
gen 1589
mp 72 1540 1590
intro 1591
+ 1507 1
= 1593 17
imp 1594 45
all 1595
imp 1596 45
v n5
+ 1598 1
= 1599 52
imp 1600 45
all 1601
imp 1602 45
+ 1507 8
= 1604 17
spec 1601 8 478
+ 1598 18
= 1607 1
= 1 52
+ 1507 5
= 1 1610
refl 53
law 1612
subst 1611 53 17 478 1613
refl 17
law 1615
subst 1609 17 53 1614 1616
= 1607 13
= 1 1507
+ 1598 17
= 1 1620
refl 1610
law 1622
subst 1621 1610 52 478 1623
refl 52
law 1625
subst 1619 52 1610 1624 1626
+ 5 1507
+ 1 1628
+ 1610 1
+ 1620 5
= 1 1631
= 1631 1
+ 1628 1
+ 17 1598
+ 1635 5
= 1636 1
+ 1 1507
+ 5 1638
spec 1212 1 1213
spec 27 1507 1640
+ 5 1593
+ 1598 5
+ 17 1643
= 1644 25
+ 1 1598
= 1599 1646
spec 15 1507 478
spec 1647 1 1648
refl 1642
law 1650
subst 1645 1593 1638 1649 1651
+ 1635 1
+ 17 1599
= 1653 1654
+ 52 5
+ 1656 1
= 1657 1209
all 1658
spec 23 5 478
spec 1659 1507 1660
spec 1655 1 1661
subst 1637 1642 1639 1652 1662
subst 1637 1639 1629 1641 1663
= 1631 13
spec 1647 5 1648
refl 1630
law 1667
subst 1665 1610 1628 1666 1668
subst 1633 1634 1629 1664 1669
subst 1632 1630 1629 1670 1668
+ 1507 13
+ 1598 990
= 1673 1
+ 1 1610
+ 5 1620
= 1676 8
refl 1675
law 1678
subst 1677 1610 1628 1666 1679
+ 1598 8
+ 5 1599
= 1681 1682
v n6
+ 1684 8
+ 1684 1
+ 5 1686
= 1685 1687
all 1688
spec 29 1507 478
spec 1689 1 1690
spec 1683 5 1691
subst 1674 1675 1629 1680 1692
= 1607 1599
refl 1604
law 1695
subst 1694 8 13 1095 1696
subst 1608 1672 1629 1693 1697
subst 1608 1629 1630 1671 1698
subst 1618 1610 52 1627 1699
subst 1608 53 17 1617 1700
mp 1605 1606 1701
intro 1702
mp 1603 478 1703
intro 1704
gen 1705
mp 56 478 1706
intro 1707
dne 1708
mp 1597 478 1709
intro 1710
gen 1711
mp 56 478 1712
intro 1713
dne 1714
intro 1715
intro 1716
gen 1717
gen 1718
gen 1719
mp 66 1592 1720
intro 1721
= 606 1
spec 46 0 478
= 861 1
subst 1725 5 1 478 865
mp 1723 1724 1726
intro 1727
intro 1728
gen 1729
gen 1730
mp 51 1722 1731
intro 1732
= 53 25
= 52 17
imp 1734 1735
= 1593 8
= 1507 5
imp 1737 1738
all 1739
spec 35 17 478
spec 1740 5 1741
spec 1736 1 1742
= 1656 1
+ 5 52
= 1745 1
spec 14 5 560
subst 1746 13 8 1747 478
+ 1 52
= 53 1749
spec 15 17 478
spec 1750 1 1751
subst 1744 37 8 1748 1752
mp 31 1743 1753
intro 1754
gen 1755
gen 1756
gen 1757
mp 42 1733 1758
intro 1759
+ 17 97
= 1761 1544
imp 1762 32
imp 33 1763
all 1764
= 606 516
imp 1766 43
ind 33
= 17 1
subst 1725 516 1 610 478
subst 1769 606 1 1770 1565
intro 1771
mp 1767 1768 1772
s 25
= 1774 9
inj 25 8
law 1776
s 1656
= 1778 1
+ 52 6
= 1780 1
addS 5 1
law 1782
subst 1781 1544 9 1783 478
= 1 1780
addS 17 1
law 1786
refl 1761
law 1788
subst 1785 1761 1774 1787 1789
subst 1779 1761 9 1784 1790
mp 1775 1777 1791
mp 31 478 1792
intro 1793
intro 1794
gen 1795
mp 1765 1773 1796
gen 1797
gen 1798
mp 36 1760 1799
intro 1800
+ 52 18
= 1802 1
+ 52 17
+ 1804 5
= 1805 1
+ 17 52
+ 1807 1
+ 17 53
= 1808 1809
spec 1659 17 1660
spec 1810 1 1811
= 1805 13
spec 1750 5 1751
refl 19
law 1815
subst 1813 18 990 1814 1816
subst 1806 1026 26 1812 1817
= 1 1805
+ 1804 1
+ 52 25
= 1820 1821
= 1630 1604
all 1823
spec 23 17 478
spec 1824 5 1825
spec 1822 1 1826
subst 1819 19 20 1827 1816
subst 1803 19 26 1818 1828
gen 1829
gen 1830
gen 1831
mp 30 1801 1832
intro 1833
+ 18 97
+ 17 1544
= 1835 1836
imp 21 1837
all 1838
+ 8 0
+ 5 516
= 1840 1841
ind 21
+ 18 0
= 1844 1
= 18 25
= 1 606
refl 516
law 1848
subst 1847 516 1 610 1849
refl 8
law 1851
subst 1846 1 516 1850 1852
add0 8
law 1854
subst 1845 8 1841 1853 1855
mp 1842 1843 1856
+ 1804 6
= 1858 1
s 19
s 1805
= 1861 1
s 20
s 1802
= 1864 1
+ 17 9
s 18
+ 52 1867
= 1868 53
= 1 1558
subst 1870 1544 9 1783 1576
refl 1866
law 1872
subst 1869 9 1544 1871 1873
= 1 1868
addS 17 8
law 1876
subst 1875 1866 1863 1877 1873
subst 1865 1866 1836 1874 1878
= 1861 97
refl 1860
law 1881
subst 1880 19 20 478 1882
subst 1862 1863 1836 1879 1883
addS 18 1
law 1885
subst 1859 1860 1836 1884 1886
intro 1887
gen 1888
mp 1839 1857 1889
gen 1890
gen 1891
mp 24 1834 1892
intro 1893
+ 97 5
= 1544 1895
imp 14 1896
all 1897
= 516 2
ind 14
+ 0 5
= 1 1901
spec 3 1 478
refl 2
law 1904
subst 1902 2 1 1903 1905
subst 1723 1 2 1906 610
mp 1899 1900 1907
= 1867 1
s 13
+ 6 17
= 1 1911
spec 11 1 478
spec 10 5 1913
refl 1895
law 1915
subst 1912 1895 1910 1914 1916
= 1867 97
refl 9
law 1919
subst 1918 8 13 478 1920
subst 1909 1910 1895 1917 1921
subst 1559 9 1895 1922 1783
intro 1923
gen 1924
mp 1898 1908 1925
gen 1926
mp 16 1894 1927
intro 1928
+ 6 97
s 1544
= 1930 1931
imp 10 1932
all 1933
+ 97 0
= 1935 605
ind 10
+ 6 0
= 1938 1
= 6 97
refl 97
law 1941
subst 1940 1 516 1850 1942
add0 97
law 1944
subst 1939 97 605 1943 1945
mp 1936 1937 1946
+ 73 6
= 1948 1
s 7
s 1560
= 1951 1
s 9
s 1867
= 1954 97
refl 1953
law 1956
subst 1955 9 1544 1871 1957
= 1951 97
refl 1950
law 1960
subst 1959 7 9 478 1961
subst 1952 1953 1931 1958 1962
addS 6 1
law 1964
subst 1949 1950 1931 1963 1965
intro 1966
gen 1967
mp 1934 1947 1968
gen 1969
mp 12 1929 1970
intro 1971
+ 0 97
= 1973 97
imp 3 1974
all 1975
= 83 0
ind 3
mp 1977 1978 520
+ 0 6
= 1980 1
s 2
s 1901
= 1983 97
refl 1982
law 1985
subst 1984 2 1 478 1986
addS 0 1
law 1988
subst 1981 1982 97 1987 1989
intro 1990
gen 1991
mp 1976 1979 1992
mp 4 1972 1993"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((0 + 0) = (0 + 0)) → (((((0 + 0) = (0 + 0)) → (((((0 + 0) = (0 + 0)) → (((((0 + 0) = (0 + 0)) → ((((((0 + 0) + 0) = ((0 + 0) + 0)) → (((((0 + 0) = (0 + 0)) → ((((((0 + 0) = (0 + 0)) → ((0 + 0) = (0 + 0))) → (((((0 + 0) = (0 + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((0 + 0) = (0 + (Nat.succ 0))) → False) → (((((0 + 0) = (0 + 0)) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((((0 + (Nat.succ 0)) = (0 + 0)) → False) → (((((0 + 0) = (0 + 0)) → ((((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) → ((((((0 + 0) = (0 + (Nat.succ 0))) → False) → (((((0 + 0) = (0 + 0)) → (((((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) → ((((((0 + (Nat.succ 0)) = (0 + 0)) → False) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((((0 + 0) = (0 + 0)) → (((((((Nat.succ 0) + 0) = (0 + 0)) → False) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((((((Nat.succ 0) + (Nat.succ 0)) + 0) = ((0 + 0) + (Nat.succ (Nat.succ 0)))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) → (((((((Nat.succ 0) + (Nat.succ (Nat.succ n1))) + 0) = ((0 + 0) + (Nat.succ ((Nat.succ (Nat.succ 0)) + n1)))) → ((((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) → (((((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((0 + 0) = (0 + 0)) → ((((((0 + 0) = ((Nat.succ 0) + 0)) → False) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((((0 + 0) + (Nat.succ (Nat.succ 0))) = (((Nat.succ 0) + (Nat.succ 0)) + 0)) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) → ((((((0 + 0) + (Nat.succ ((Nat.succ (Nat.succ 0)) + n1))) = (((Nat.succ 0) + (Nat.succ (Nat.succ n1))) + 0)) → (((((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) → ((((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) → (((((0 + 0) = (0 + 0)) → (((((((Nat.succ 0) + 0) = (0 + 0)) → False) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) + 0) = ((0 + 0) + (Nat.succ ((Nat.succ (Nat.succ 0)) + n0)))) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) → ((((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) → ((((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) → (((((((Nat.succ (Nat.succ n0)) + (Nat.succ (Nat.succ n1))) + 0) = ((0 + 0) + (Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) + n0) + n1)))) → ((((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) → (((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) → (((((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) → (((((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False) → (((((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) → (((((0 + 0) = (0 + 0)) → ((((((0 + 0) = ((Nat.succ 0) + 0)) → False) → (((((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → (((((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → (((((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((((0 + 0) + (Nat.succ ((Nat.succ (Nat.succ 0)) + n0))) = (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) + 0)) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → (((((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) → ((((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) → ((((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → (((((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) → (((((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) → (((((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) → (((((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) → ((((((0 + 0) + (Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) + n0) + n1))) = (((Nat.succ (Nat.succ n0)) + (Nat.succ (Nat.succ n1))) + 0)) → (((((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) → ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((0 + 0) = (0 + 0)) ∧ (((0 + 0) = (0 + 0)) ∧ (((0 + 0) = (0 + 0)) ∧ (((0 + 0) = (0 + 0)) ∧ ((((0 + 0) + 0) = ((0 + 0) + 0)) ∧ (((0 + 0) = (0 + 0)) ∧ ((((0 + 0) = (0 + 0)) → ((0 + 0) = (0 + 0))) ∧ (((0 + 0) = (0 + 0)) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((0 + 0) = (0 + (Nat.succ 0))) → False) ∧ (((0 + 0) = (0 + 0)) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((((0 + (Nat.succ 0)) = (0 + 0)) → False) ∧ (((0 + 0) = (0 + 0)) ∧ ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) ∧ ((((0 + 0) = (0 + (Nat.succ 0))) → False) ∧ (((0 + 0) = (0 + 0)) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) ∧ ((((0 + (Nat.succ 0)) = (0 + 0)) → False) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((0 + 0) = (0 + 0)) ∧ (((((Nat.succ 0) + 0) = (0 + 0)) → False) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((((Nat.succ 0) + (Nat.succ 0)) + 0) = ((0 + 0) + (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) ∧ (((((Nat.succ 0) + (Nat.succ (Nat.succ n1))) + 0) = ((0 + 0) + (Nat.succ ((Nat.succ (Nat.succ 0)) + n1)))) ∧ ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) ∧ (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) ∧ (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((0 + 0) = (0 + 0)) ∧ ((((0 + 0) = ((Nat.succ 0) + 0)) → False) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((((0 + 0) + (Nat.succ (Nat.succ 0))) = (((Nat.succ 0) + (Nat.succ 0)) + 0)) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) ∧ ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) ∧ ((((0 + 0) + (Nat.succ ((Nat.succ (Nat.succ 0)) + n1))) = (((Nat.succ 0) + (Nat.succ (Nat.succ n1))) + 0)) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) ∧ ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) ∧ (((0 + 0) = (0 + 0)) ∧ (((((Nat.succ 0) + 0) = (0 + 0)) → False) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) + 0) = ((0 + 0) + (Nat.succ ((Nat.succ (Nat.succ 0)) + n0)))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) ∧ ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) ∧ ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) ∧ (((((Nat.succ (Nat.succ n0)) + (Nat.succ (Nat.succ n1))) + 0) = ((0 + 0) + (Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) + n0) + n1)))) ∧ ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) ∧ (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → (((Nat.succ 0) + 0) = (0 + (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n0)))) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) ∧ (((((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)) → False) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((0 + 0) = (0 + 0)) ∧ ((((0 + 0) = ((Nat.succ 0) + 0)) → False) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((((0 + 0) + (Nat.succ ((Nat.succ (Nat.succ 0)) + n0))) = (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) + 0)) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ ((((Nat.succ (Nat.succ n1)) + 0) = (0 + (Nat.succ ((Nat.succ 0) + n1)))) ∧ ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n0))) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) ∧ ((((0 + 0) + (Nat.succ (((Nat.succ (Nat.succ (Nat.succ 0))) + n0) + n1))) = (((Nat.succ (Nat.succ n0)) + (Nat.succ (Nat.succ n1))) + 0)) ∧ (((0 + (Nat.succ ((Nat.succ 0) + n1))) = ((Nat.succ (Nat.succ n1)) + 0)) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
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
