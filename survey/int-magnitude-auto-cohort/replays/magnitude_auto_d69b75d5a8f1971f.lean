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
v n0
+ 1 3
s 0
+ 0 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
imp 2 8
= 1 6
imp 13 8
= 6 1
imp 14 15
imp 12 16
imp 11 17
imp 17 11
imp 19 8
imp 18 20
imp 21 8
+ 5 0
= 23 6
+ 23 3
= 25 6
imp 26 8
all 27
imp 28 8
= 23 1
imp 30 8
imp 24 8
+ 5 5
= 33 1
imp 32 34
imp 31 35
imp 29 36
imp 36 29
imp 38 8
imp 37 39
imp 40 8
= 6 23
= 1 23
imp 43 8
= 1 33
imp 45 8
imp 46 42
imp 44 47
imp 29 48
imp 48 29
imp 50 8
imp 49 51
imp 52 8
s 3
s 54
+ 55 0
s 5
+ 57 3
+ 0 58
= 56 59
v n1
+ 57 61
+ 62 0
+ 63 3
= 64 6
imp 65 8
all 66
imp 67 8
= 56 1
imp 69 8
= 56 6
imp 71 8
+ 55 5
= 73 1
imp 72 74
imp 70 75
imp 68 76
imp 76 68
imp 78 8
imp 77 79
imp 80 8
= 59 56
= 1 56
imp 83 8
= 1 73
imp 85 8
= 6 56
imp 86 87
imp 84 88
imp 68 89
imp 89 68
imp 91 8
imp 90 92
imp 93 8
imp 94 8
imp 82 95
imp 96 8
imp 97 8
imp 81 98
imp 99 8
imp 100 8
imp 60 101
imp 102 8
imp 103 8
imp 53 104
imp 105 8
imp 106 8
imp 42 107
imp 108 8
imp 109 8
imp 41 110
imp 111 8
imp 112 8
imp 24 113
imp 114 8
imp 115 8
imp 22 116
imp 117 8
imp 118 8
imp 2 119
imp 120 8
all 121"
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
+ 109 1
s 0
+ 0 111
= 110 112
imp 113 44
all 114
imp 115 44
= 109 109
imp 117 44
= 109 112
imp 119 44
= 112 109
imp 120 121
imp 118 122
imp 116 123
imp 123 116
imp 125 44
imp 124 126
imp 127 44
+ 111 0
= 129 112
+ 129 1
= 131 112
imp 132 44
all 133
imp 134 44
= 129 109
imp 136 44
imp 130 44
+ 111 111
= 139 109
imp 138 140
imp 137 141
imp 135 142
imp 142 135
imp 144 44
imp 143 145
imp 146 44
= 112 129
= 109 129
imp 149 44
= 109 139
imp 151 44
imp 152 148
imp 150 153
imp 135 154
imp 154 135
imp 156 44
imp 155 157
imp 158 44
s 90
+ 160 0
s 111
+ 162 1
+ 0 163
= 161 164
+ 162 5
+ 166 0
+ 167 1
= 168 112
imp 169 44
all 170
imp 171 44
= 161 109
imp 173 44
= 161 112
imp 175 44
+ 160 111
= 177 109
imp 176 178
imp 174 179
imp 172 180
imp 180 172
imp 182 44
imp 181 183
imp 184 44
= 164 161
= 109 161
imp 187 44
= 109 177
imp 189 44
= 112 161
imp 190 191
imp 188 192
imp 172 193
imp 193 172
imp 195 44
imp 194 196
imp 197 44
imp 198 44
imp 186 199
imp 200 44
imp 201 44
imp 185 202
imp 203 44
imp 204 44
imp 165 205
imp 206 44
imp 207 44
imp 159 208
imp 209 44
imp 210 44
imp 148 211
imp 212 44
imp 213 44
imp 147 214
imp 215 44
imp 216 44
imp 130 217
imp 218 44
imp 219 44
imp 128 220
imp 221 44
hyp
refl 109
law 224
mp 117 223 225
intro 223
mp 44 227 226
intro 228
mp 118 229 223
intro 230
dne 231
intro 232
intro 233
mp 124 223 234
+ 109 111
= 236 112
spec 114 111 223
= 236 1
= 1 112
spec 3 111 223
refl 112
law 242
subst 240 112 111 241 243
+ 1 111
= 236 245
add0 0
law 247
refl 236
law 249
subst 246 109 0 248 250
subst 239 112 111 241 251
subst 239 111 112 244 252
mp 237 238 253
intro 254
intro 255
mp 125 235 256
intro 257
mp 128 223 258
= 129 1
add0 111
law 261
subst 260 111 112 244 262
mp 130 223 263
mp 44 227 264
intro 265
mp 138 266 223
intro 267
dne 268
intro 269
intro 270
intro 271
mp 143 223 272
+ 129 0
= 274 112
spec 133 0 223
= 274 1
+ 1 0
= 274 278
refl 274
law 280
subst 279 129 111 262 281
subst 277 129 111 262 282
subst 277 111 112 244 283
mp 275 276 284
intro 285
intro 286
mp 144 273 287
intro 288
mp 147 223 289
= 112 1
= 1 129
refl 129
law 293
subst 292 129 111 262 294
subst 291 111 129 295 241
mp 148 223 296
intro 296
intro 298
intro 299
mp 155 223 300
mp 156 301 287
intro 302
mp 159 223 303
s 6
+ 305 0
= 306 1
+ 111 1
+ 111 308
+ 0 166
= 1 310
= 310 1
+ 0 309
spec 3 309 223
= 310 2
= 166 1
+ 139 1
= 317 309
+ 111 5
+ 319 1
+ 111 8
= 320 321
all 322
spec 23 111 223
spec 323 111 324
spec 318 1 325
= 166 13
= 1 139
= 139 1
s 129
= 330 90
refl 330
law 332
subst 331 129 111 262 333
addS 111 0
law 335
subst 329 330 162 334 336
refl 139
law 338
subst 328 139 162 337 339
refl 163
law 341
subst 327 162 139 340 342
subst 316 317 309 326 343
refl 164
law 345
subst 315 163 309 344 346
subst 312 313 309 314 347
subst 311 164 309 348 346
+ 309 0
add0 309
law 351
= 306 278
= 305 1
+ 308 111
+ 319 111
= 356 1
+ 111 245
+ 5 111
+ 111 359
= 360 308
spec 15 1 223
spec 14 111 362
refl 358
law 364
subst 361 245 308 363 365
spec 323 1 324
spec 322 111 367
subst 357 358 309 366 368
s 308
= 1 356
+ 308 0
s 372
+ 319 0
s 374
= 375 90
add0 308
law 377
refl 373
law 379
subst 376 372 308 378 380
addS 308 0
law 382
subst 357 373 370 381 383
refl 355
law 385
subst 371 355 370 384 386
= 305 90
= 6 1
= 1 359
= 359 1
s 278
+ 5 0
s 393
= 394 90
add0 1
law 396
refl 392
law 398
subst 395 278 1 397 399
addS 1 0
law 401
subst 391 392 90 400 402
refl 245
law 404
subst 390 245 90 403 405
subst 389 245 308 363 406
refl 160
law 408
subst 388 90 308 407 409
subst 354 370 355 387 410
subst 354 355 309 369 411
refl 161
law 413
subst 353 160 309 412 414
subst 307 350 309 352 415
subst 307 309 164 349 416
mp 165 223 417
+ 163 0
= 112 419
s 112
+ 421 1
= 422 167
imp 423 44
all 424
imp 425 44
= 422 5
imp 427 44
all 428
imp 429 44
imp 291 44
imp 430 431
spec 86 112 223
spec 432 419 433
= 422 419
spec 424 1 223
+ 421 5
= 437 1
= 1 167
= 167 1
= 167 278
refl 419
law 442
subst 441 163 309 344 443
subst 440 350 309 352 444
subst 439 419 309 445 443
= 437 13
= 421 1
= 421 90
refl 421
law 450
subst 449 112 111 241 451
subst 448 162 139 340 452
refl 422
law 454
subst 447 421 139 453 455
subst 438 317 309 326 456
subst 438 309 419 446 457
mp 435 436 458
intro 459
mp 426 434 460
+ 112 1
= 462 167
imp 463 44
all 464
imp 465 44
= 462 5
imp 467 44
all 468
imp 469 44
= 8 112
imp 471 44
all 472
imp 473 44
imp 474 291
imp 470 475
spec 107 112 223
spec 476 419 477
= 462 421
imp 479 44
all 480
imp 481 44
imp 430 470
imp 482 483
= 462 17
imp 485 44
all 486
imp 487 44
imp 53 470
imp 488 489
all 490
spec 70 112 223
spec 491 421 492
spec 484 419 493
spec 47 112 223
mp 482 494 495
mp 426 496 460
mp 466 478 497
mp 172 498 223
mp 420 461 499
intro 500
mp 172 501 223
intro 502
dne 503
intro 504
mp 181 223 505
s 109
+ 507 1
+ 305 111
= 508 509
imp 510 44
all 511
imp 512 44
= 508 5
imp 514 44
all 515
imp 516 44
= 109 1
imp 518 44
imp 517 519
spec 86 109 223
spec 520 177 521
+ 507 163
= 523 177
spec 511 163 223
+ 507 166
= 526 1
+ 111 309
= 1 509
= 509 1
+ 309 111
+ 111 319
+ 532 111
= 533 1
+ 111 355
+ 111 356
= 536 308
refl 535
law 538
subst 537 355 309 369 539
+ 532 1
+ 111 320
= 541 542
spec 323 308 324
spec 543 111 544
subst 534 535 528 540 545
= 509 245
refl 177
law 548
subst 547 160 309 412 549
subst 530 531 528 546 550
subst 529 177 528 551 549
+ 111 163
+ 111 166
= 554 308
refl 553
law 556
subst 555 163 309 344 557
+ 1 166
= 526 559
= 507 90
refl 507
law 562
subst 561 109 0 248 563
refl 523
law 565
subst 560 507 111 564 566
subst 527 553 528 558 567
subst 527 528 177 552 568
mp 524 525 569
intro 570
mp 513 522 571
subst 529 177 109 223 549
mp 189 572 573
intro 574
= 422 306
imp 576 44
all 577
imp 578 44
spec 432 161 433
= 422 161
spec 577 1 223
= 1 306
subst 583 161 309 416 414
subst 438 309 161 584 457
mp 581 582 585
intro 586
mp 579 580 587
subst 583 161 112 223 414
mp 191 588 589
intro 590
mp 175 591 223
intro 592
dne 593
intro 594
mp 176 223 595
mp 178 575 596
intro 597
= 508 306
imp 599 44
all 600
imp 601 44
spec 520 161 521
+ 507 308
= 604 161
spec 600 308 223
+ 507 319
= 607 1
+ 1 319
= 607 609
refl 604
law 611
subst 610 507 111 564 612
subst 608 309 161 584 613
mp 605 606 614
intro 615
mp 602 603 616
subst 583 161 109 223 414
mp 187 617 618
intro 619
mp 173 620 223
intro 621
dne 622
intro 623
mp 174 223 624
mp 179 598 625
intro 626
mp 180 627 223
intro 628
dne 629
intro 630
mp 182 506 631
intro 632
mp 185 223 633
subst 312 309 161 584 348
mp 186 223 635
mp 194 223 505
mp 189 572 223
intro 638
dne 639
intro 640
mp 190 223 641
mp 191 588 642
intro 643
mp 187 617 223
intro 645
dne 646
intro 647
mp 188 223 648
mp 192 644 649
intro 650
mp 193 651 223
intro 652
dne 653
intro 654
mp 195 637 655
intro 656
mp 198 636 657
intro 658
mp 201 634 659
intro 660
mp 204 418 661
intro 662
mp 207 304 663
intro 664
mp 210 297 665
intro 666
mp 213 290 667
intro 668
mp 216 264 669
intro 670
mp 219 259 671
intro 672
mp 222 226 673
intro 674
gen 675
intro 676
= 79 17
imp 678 44
all 679
imp 680 44
spec 76 5 223
s 57
+ 683 1
= 684 17
imp 685 44
all 686
imp 687 44
= 684 5
imp 689 44
all 690
imp 691 44
imp 53 692
imp 688 693
v n4
s 695
+ 696 1
= 697 17
imp 698 44
all 699
imp 700 44
= 697 5
imp 702 44
all 703
imp 704 44
imp 53 705
imp 701 706
all 707
spec 70 6 223
spec 708 1 709
spec 694 5 710
= 17 1
imp 712 44
imp 713 692
imp 66 714
spec 99 5 223
spec 715 1 716
mp 53 717 223
mp 84 718 223
mp 83 711 719
mp 104 720 223
mp 681 682 721
intro 722
dne 723
intro 724
intro 725
gen 726
gen 727
mp 108 677 728
intro 729
spec 95 1 223
mp 89 731 223
= 697 57
imp 733 44
all 734
imp 735 44
spec 734 1 223
+ 696 5
= 738 1
+ 57 5
= 1 57
+ 695 17
= 1 742
refl 740
law 744
subst 743 740 17 223 745
refl 17
law 747
subst 741 17 740 746 748
+ 695 1
= 738 750
= 1 17
refl 5
law 753
subst 752 5 90 223 754
+ 1 57
+ 111 756
+ 57 90
+ 695 6
= 1 759
= 759 1
+ 57 308
+ 695 319
= 763 1
+ 111 58
+ 695 5
+ 111 766
= 767 308
+ 1 695
= 750 769
spec 15 57 223
spec 770 1 771
refl 765
law 773
subst 768 58 756 772 774
+ 695 308
+ 111 750
= 776 777
v n5
+ 779 8
+ 779 1
+ 5 781
= 780 782
all 783
spec 29 57 223
spec 784 111 785
spec 778 1 786
subst 764 765 757 775 787
= 759 750
refl 758
law 790
subst 789 90 308 407 791
subst 761 762 757 788 792
subst 760 758 757 793 791
+ 111 57
+ 795 1
+ 111 695
+ 797 5
= 798 1
+ 797 1
= 800 777
spec 323 57 324
spec 801 1 802
subst 799 765 757 775 803
= 738 13
= 696 1
+ 57 111
spec 770 111 771
+ 695 111
= 1 809
= 809 1
+ 57 0
s 812
+ 695 0
s 814
= 815 90
add0 57
law 817
refl 813
law 819
subst 816 812 57 818 820
addS 57 0
law 822
subst 811 813 683 821 823
refl 807
law 825
subst 810 807 683 824 826
subst 806 807 795 808 827
refl 684
law 829
subst 805 683 795 828 830
subst 739 796 757 804 831
subst 739 757 758 794 832
subst 751 90 5 755 833
subst 739 740 17 749 834
mp 685 737 835
intro 836
mp 736 223 837
intro 838
gen 839
mp 93 732 840
intro 841
dne 842
mp 688 223 843
intro 844
= 57 1
= 57 58
= 1 5
refl 1
law 849
subst 848 1 0 223 850
= 1 812
+ 17 0
add0 17
law 854
refl 853
law 856
subst 852 853 17 855 857
subst 847 0 1 851 858
subst 846 25 5 223 859
mp 32 223 860
intro 861
dne 862
mp 688 223 863
intro 864
mp 89 845 865
intro 866
dne 867
mp 688 223 868
intro 869
gen 870
mp 52 223 871
intro 872
dne 873
intro 874
intro 875
gen 876
gen 877
mp 100 730 878
intro 879
= 90 0
imp 881 44
= 6 90
imp 883 44
all 884
imp 885 44
imp 882 886
imp 95 887
all 888
= 0 0
imp 890 44
= 0 90
imp 892 44
all 893
imp 894 44
imp 891 895
ind 95
refl 0
law 898
mp 890 223 899
intro 900
dne 901
intro 902
mp 896 897 903
= 90 90
spec 884 1 223
refl 90
law 907
mp 905 906 908
intro 909
intro 910
intro 911
gen 912
mp 889 904 913
mp 96 880 914
intro 915
mp 83 711 223
spec 55 1 223
spec 54 5 918
subst 752 5 1 223 754
mp 848 919 920
mp 104 917 921
mp 681 682 922
intro 923
intro 924
gen 925
gen 926
mp 87 916 927
intro 928
nz 1
law 930
+ 5 90
= 932 393
+ 1 6
= 934 278
= 6 0
imp 935 936
+ 1 78
= 938 13
= 78 5
imp 939 940
all 941
spec 41 90 223
spec 942 0 943
spec 937 5 944
+ 17 6
= 946 1
+ 78 5
= 948 1
= 1 853
add0 5
law 951
refl 393
law 953
subst 950 393 5 952 954
subst 949 5 393 955 223
+ 111 13
= 1 948
+ 111 17
+ 959 5
= 960 1
+ 111 18
= 962 308
= 25 37
spec 15 5 223
spec 964 1 965
refl 321
law 967
subst 963 8 13 966 968
+ 959 1
+ 111 25
= 970 971
spec 323 5 324
spec 972 1 973
subst 961 321 957 969 974
= 948 13
= 78 1
spec 964 111 965
+ 17 111
= 1 979
= 979 1
s 853
= 982 90
refl 394
law 984
subst 983 393 5 952 985
addS 5 0
law 987
subst 981 394 6 986 988
refl 359
law 990
subst 980 359 6 989 991
subst 977 359 319 978 992
refl 7
law 994
subst 976 6 319 993 995
subst 949 320 957 975 996
subst 958 7 957 997 995
+ 5 308
+ 17 319
= 1000 1
+ 17 308
= 1002 971
+ 57 8
+ 5 58
= 1004 1005
all 1006
spec 29 5 223
spec 1007 111 1008
spec 1003 1 1009
subst 1001 321 957 969 1010
= 946 25
refl 932
law 1013
subst 1012 90 308 407 1014
subst 947 999 957 1011 1015
subst 947 957 7 998 1016
subst 947 7 393 956 1017
mp 933 945 1018
mp 881 931 1019
mp 44 223 1020
intro 1021
gen 1022
mp 74 223 1023
intro 1024
dne 1025
intro 1026
gen 1027
mp 77 929 1028
intro 1029
= 750 17
imp 1031 44
all 1032
imp 1033 44
= 781 57
imp 1035 44
all 1036
imp 1037 44
+ 695 8
= 1039 17
spec 1036 8 223
+ 779 18
= 1042 1
= 1 766
refl 58
law 1045
subst 1044 58 17 223 1046
subst 741 17 58 1047 748
= 1042 13
= 1 695
+ 779 17
= 1 1051
refl 766
law 1053
subst 1052 766 57 223 1054
refl 57
law 1056
subst 1050 57 766 1055 1057
+ 5 695
+ 1 1059
+ 766 1
+ 1051 5
= 1 1062
= 1062 1
+ 1059 1
+ 17 779
+ 1066 5
= 1067 1
+ 5 769
spec 1007 1 1008
spec 27 695 1070
+ 5 750
+ 779 5
+ 17 1073
= 1074 25
+ 1 779
= 781 1076
spec 15 695 223
spec 1077 1 1078
refl 1072
law 1080
subst 1075 750 769 1079 1081
+ 1066 1
+ 17 781
= 1083 1084
+ 740 1
= 1086 1004
all 1087
spec 23 5 223
spec 1088 695 1089
spec 1085 1 1090
subst 1068 1072 1069 1082 1091
subst 1068 1069 1060 1071 1092
= 1062 13
spec 1077 5 1078
refl 1061
law 1096
subst 1094 766 1059 1095 1097
subst 1064 1065 1060 1093 1098
subst 1063 1061 1060 1099 1097
+ 695 13
+ 5 17
+ 779 1102
= 1103 1
+ 1 766
+ 5 1051
= 1106 8
refl 1105
law 1108
subst 1107 766 1059 1095 1109
v n6
+ 1111 8
+ 1111 1
+ 5 1113
= 1112 1114
all 1115
spec 29 695 223
spec 1116 1 1117
spec 783 5 1118
subst 1104 1105 1060 1110 1119
= 1042 781
refl 1039
law 1122
subst 1121 8 13 966 1123
subst 1043 1101 1060 1120 1124
subst 1043 1060 1061 1100 1125
subst 1049 766 57 1058 1126
subst 1043 58 17 1048 1127
mp 1040 1041 1128
intro 1129
mp 1038 223 1130
intro 1131
gen 1132
mp 61 223 1133
intro 1134
dne 1135
mp 1034 223 1136
intro 1137
gen 1138
mp 61 223 1139
intro 1140
dne 1141
intro 1142
intro 1143
gen 1144
gen 1145
gen 1146
mp 71 1030 1147
intro 1148
= 393 1
spec 51 0 223
= 853 1
subst 1152 5 1 223 952
mp 1150 1151 1153
intro 1154
intro 1155
gen 1156
gen 1157
mp 56 1149 1158
intro 1159
= 245 90
spec 45 111 223
= 1 6
subst 1163 90 308 407 908
subst 391 308 90 1164 363
mp 1161 1162 1165
intro 1166
gen 1167
mp 48 1160 1168
intro 1169
= 58 25
= 57 17
imp 1171 1172
= 750 8
= 695 5
imp 1174 1175
all 1176
spec 35 17 223
spec 1177 5 1178
spec 1173 1 1179
= 740 1
+ 5 57
= 1182 1
spec 14 5 362
subst 1183 13 8 1184 223
= 58 756
spec 15 17 223
spec 1186 1 1187
subst 1181 37 8 1185 1188
mp 31 1180 1189
intro 1190
gen 1191
gen 1192
gen 1193
mp 42 1170 1194
intro 1195
+ 17 90
= 1197 932
imp 1198 32
imp 33 1199
all 1200
= 393 278
imp 1202 49
ind 33
subst 1152 278 1 397 223
subst 712 393 1 1205 955
intro 1206
mp 1203 1204 1207
s 25
= 1209 9
inj 25 8
law 1211
s 740
= 1213 1
+ 57 6
= 1215 1
addS 5 1
law 1217
subst 1216 932 9 1218 223
= 1 1215
addS 17 1
law 1221
refl 1197
law 1223
subst 1220 1197 1209 1222 1224
subst 1214 1197 9 1219 1225
mp 1210 1212 1226
mp 31 223 1227
intro 1228
intro 1229
gen 1230
mp 1201 1208 1231
gen 1232
gen 1233
mp 36 1196 1234
intro 1235
+ 57 18
= 1237 1
+ 57 17
+ 1239 5
= 1240 1
+ 1102 1
+ 17 57
+ 1243 1
+ 17 58
= 1244 1245
spec 1088 17 1089
spec 1246 1 1247
= 1240 13
spec 1186 5 1187
refl 19
law 1251
subst 1249 18 1102 1250 1252
subst 1241 1242 26 1248 1253
= 1 1240
+ 1239 1
+ 57 25
= 1256 1257
= 1061 1039
all 1259
spec 23 17 223
spec 1260 5 1261
spec 1258 1 1262
subst 1255 19 20 1263 1252
subst 1238 19 26 1254 1264
gen 1265
gen 1266
gen 1267
mp 30 1236 1268
intro 1269
+ 18 90
+ 17 932
= 1271 1272
imp 21 1273
all 1274
+ 8 0
+ 5 278
= 1276 1277
ind 21
+ 18 0
= 1280 1
= 18 25
= 1 393
refl 278
law 1284
subst 1283 278 1 397 1285
refl 8
law 1287
subst 1282 1 278 1286 1288
add0 8
law 1290
subst 1281 8 1277 1289 1291
mp 1278 1279 1292
+ 1239 6
= 1294 1
s 19
s 1240
= 1297 1
s 20
s 1237
= 1300 1
+ 17 9
s 18
+ 57 1303
= 1304 58
= 1 946
subst 1306 932 9 1218 1014
refl 1302
law 1308
subst 1305 9 932 1307 1309
= 1 1304
addS 17 8
law 1312
subst 1311 1302 1299 1313 1309
subst 1301 1302 1272 1310 1314
= 1297 90
refl 1296
law 1317
subst 1316 19 20 223 1318
subst 1298 1299 1272 1315 1319
addS 18 1
law 1321
subst 1295 1296 1272 1320 1322
intro 1323
gen 1324
mp 1275 1293 1325
gen 1326
gen 1327
mp 24 1270 1328
intro 1329
+ 90 5
= 932 1331
imp 14 1332
all 1333
= 278 2
ind 14
+ 0 5
= 1 1337
spec 3 1 223
refl 2
law 1340
subst 1338 2 1 1339 1341
subst 1150 1 2 1342 397
mp 1335 1336 1343
= 1303 1
s 13
+ 6 17
= 1 1347
spec 11 1 223
spec 10 5 1349
refl 1331
law 1351
subst 1348 1331 1346 1350 1352
= 1303 90
refl 9
law 1355
subst 1354 8 13 223 1356
subst 1345 1346 1331 1353 1357
subst 947 9 1331 1358 1218
intro 1359
gen 1360
mp 1334 1344 1361
gen 1362
mp 16 1330 1363
intro 1364
+ 6 90
s 932
= 1366 1367
imp 10 1368
all 1369
+ 90 0
= 1371 392
ind 10
+ 6 0
= 1374 1
subst 883 1 278 1286 908
add0 90
law 1377
subst 1375 90 392 1376 1378
mp 1372 1373 1379
+ 78 6
= 1381 1
s 7
s 948
= 1384 1
s 9
s 1303
= 1387 90
refl 1386
law 1389
subst 1388 9 932 1307 1390
= 1384 90
refl 1383
law 1393
subst 1392 7 9 223 1394
subst 1385 1386 1367 1391 1395
addS 6 1
law 1397
subst 1382 1383 1367 1396 1398
intro 1399
gen 1400
mp 1370 1380 1401
gen 1402
mp 12 1365 1403
intro 1404
+ 0 90
= 1406 90
imp 3 1407
all 1408
= 109 0
ind 3
mp 1410 1411 248
+ 0 6
= 1413 1
s 2
s 1337
= 1416 90
refl 1415
law 1418
subst 1417 2 1 223 1419
addS 0 1
law 1421
subst 1414 1415 90 1420 1422
intro 1423
gen 1424
mp 1409 1412 1425
mp 4 1405 1426"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((0 + 0) = (0 + 0)) → ((((((((∀ n1 : Nat, ((((0 + 0) + n1) = (0 + (Nat.succ 0))) → False)) → False) → ((((0 + 0) = (0 + 0)) → False) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0))))) → ((((((0 + 0) = (0 + 0)) → False) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) → ((∀ n1 : Nat, ((((0 + 0) + n1) = (0 + (Nat.succ 0))) → False)) → False)) → False)) → False) → ((((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → ((((((((∀ n1 : Nat, (((((Nat.succ 0) + 0) + n1) = (0 + (Nat.succ 0))) → False)) → False) → (((((Nat.succ 0) + 0) = (0 + 0)) → False) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))))) → (((((((Nat.succ 0) + 0) = (0 + 0)) → False) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → ((∀ n1 : Nat, (((((Nat.succ 0) + 0) + n1) = (0 + (Nat.succ 0))) → False)) → False)) → False)) → False) → (((((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) → ((((((((∀ n1 : Nat, (((((Nat.succ 0) + 0) + n1) = (0 + (Nat.succ 0))) → False)) → False) → ((((0 + 0) = ((Nat.succ 0) + 0)) → False) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))))) → ((((((0 + 0) = ((Nat.succ 0) + 0)) → False) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → ((∀ n1 : Nat, (((((Nat.succ 0) + 0) + n1) = (0 + (Nat.succ 0))) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) → ((((((((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) + n0) + 0) + n1) = (0 + (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + 0)) → False) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0))))) → (((((((Nat.succ (Nat.succ n0)) + 0) = (0 + 0)) → False) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) → ((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) + n0) + 0) + n1) = (0 + (Nat.succ 0))) → False)) → False)) → False)) → False) → (((((0 + ((Nat.succ (Nat.succ 0)) + n0)) = ((Nat.succ (Nat.succ n0)) + 0)) → ((((((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) + n0) + 0) + n1) = (0 + (Nat.succ 0))) → False)) → False) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + 0)) → False) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0))))) → ((((((0 + 0) = ((Nat.succ (Nat.succ n0)) + 0)) → False) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) → ((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) + n0) + 0) + n1) = (0 + (Nat.succ 0))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((0 + 0) = (0 + 0)) ∧ ((((∃ n1 : Nat, (((0 + 0) + n1) = (0 + (Nat.succ 0)))) → ((((0 + 0) = (0 + 0)) → False) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0))))) ∧ (((((0 + 0) = (0 + 0)) → False) → ((((0 + 0) = (0 + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = (0 + 0)))) → (∃ n1 : Nat, (((0 + 0) + n1) = (0 + (Nat.succ 0)))))) ∧ ((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) ∧ ((((∃ n1 : Nat, ((((Nat.succ 0) + 0) + n1) = (0 + (Nat.succ 0)))) → (((((Nat.succ 0) + 0) = (0 + 0)) → False) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((Nat.succ 0) + 0) = (0 + 0)) → False) → (((((Nat.succ 0) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ 0) + (Nat.succ 0)) = (0 + 0)))) → (∃ n1 : Nat, ((((Nat.succ 0) + 0) + n1) = (0 + (Nat.succ 0)))))) ∧ (((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)) ∧ ((((∃ n1 : Nat, ((((Nat.succ 0) + 0) + n1) = (0 + (Nat.succ 0)))) → ((((0 + 0) = ((Nat.succ 0) + 0)) → False) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0))))) ∧ (((((0 + 0) = ((Nat.succ 0) + 0)) → False) → ((((0 + 0) = ((Nat.succ 0) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ 0) + 0)))) → (∃ n1 : Nat, ((((Nat.succ 0) + 0) + n1) = (0 + (Nat.succ 0)))))) ∧ ((((Nat.succ (Nat.succ n0)) + 0) = (0 + ((Nat.succ (Nat.succ 0)) + n0))) ∧ ((((∃ n1 : Nat, (((((Nat.succ (Nat.succ 0)) + n0) + 0) + n1) = (0 + (Nat.succ 0)))) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + 0)) → False) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0))))) ∧ ((((((Nat.succ (Nat.succ n0)) + 0) = (0 + 0)) → False) → (((((Nat.succ (Nat.succ n0)) + 0) = (0 + (Nat.succ 0))) → False) → (((Nat.succ (Nat.succ n0)) + (Nat.succ 0)) = (0 + 0)))) → (∃ n1 : Nat, (((((Nat.succ (Nat.succ 0)) + n0) + 0) + n1) = (0 + (Nat.succ 0)))))) ∧ (((0 + ((Nat.succ (Nat.succ 0)) + n0)) = ((Nat.succ (Nat.succ n0)) + 0)) ∧ (((∃ n1 : Nat, (((((Nat.succ (Nat.succ 0)) + n0) + 0) + n1) = (0 + (Nat.succ 0)))) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + 0)) → False) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0))))) ∧ (((((0 + 0) = ((Nat.succ (Nat.succ n0)) + 0)) → False) → ((((0 + 0) = ((Nat.succ (Nat.succ n0)) + (Nat.succ 0))) → False) → ((0 + (Nat.succ 0)) = ((Nat.succ (Nat.succ n0)) + 0)))) → (∃ n1 : Nat, (((((Nat.succ (Nat.succ 0)) + n0) + 0) + n1) = (0 + (Nat.succ 0)))))))))))))))) :=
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
