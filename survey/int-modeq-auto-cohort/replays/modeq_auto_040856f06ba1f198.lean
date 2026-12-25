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
  peanis_table% "v n5
v n2
v n7
+ 1 2
v n6
v n1
* 4 5
v n0
* 2 7
+ 6 8
+ 3 9
+ 0 10
v n4
v n3
+ 13 4
* 2 5
* 4 7
+ 15 16
+ 14 17
+ 12 18
= 11 19
bot
imp 20 21
all 22
imp 23 21
imp 24 21
all 25
imp 26 21
+ 1 9
+ 0 28
+ 13 17
+ 12 30
= 29 31
imp 32 21
all 33
imp 34 21
imp 35 21
all 36
imp 37 21
imp 27 38
imp 38 27
imp 40 21
imp 39 41
imp 42 21
all 43
all 44
all 45
all 46
all 47
all 48"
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
* 0 1
= 42 0
all 43
s 0
* 1 45
= 46 1
all 47
* 6 1
* 5 1
+ 50 1
= 49 51
all 52
all 53
* 1 5
= 50 55
all 56
all 57
* 17 8
* 17 5
* 17 1
+ 60 61
= 59 62
all 63
all 64
all 65
* 18 1
+ 61 50
= 67 68
all 69
all 70
all 71
v n5
v n6
* 74 5
v n7
* 76 1
+ 75 77
+ 17 78
+ 73 79
v n4
v n3
* 76 5
* 74 1
+ 83 84
+ 82 85
+ 81 86
= 80 87
bot
imp 88 89
all 90
imp 91 89
imp 92 89
all 93
imp 94 89
+ 17 76
+ 96 78
+ 73 97
+ 82 74
+ 99 85
+ 81 100
= 98 101
imp 102 89
all 103
imp 104 89
imp 105 89
all 106
imp 107 89
imp 95 108
imp 108 95
hyp
v n8
* 112 1
+ 83 113
+ 82 114
+ 74 115
* 112 5
+ 117 77
+ 81 118
+ 73 119
= 116 120
imp 121 89
all 122
imp 123 89
imp 124 89
all 125
imp 126 89
v n9
* 128 1
+ 117 129
+ 81 130
+ 76 131
* 128 5
+ 133 113
+ 73 134
+ 74 135
= 132 136
imp 137 89
all 138
imp 139 89
imp 140 89
all 141
imp 142 89
* 76 17
+ 144 113
+ 82 145
+ 74 146
* 112 17
+ 148 77
+ 81 149
+ 73 150
= 147 151
imp 152 89
all 153
imp 154 89
spec 141 5 111
+ 45 1
* 76 157
+ 75 158
+ 17 159
+ 73 160
* 74 157
+ 83 162
+ 82 163
+ 81 164
= 161 165
spec 153 157 111
* 98 45
* 101 0
+ 168 169
* 101 45
* 98 0
+ 171 172
= 170 173
+ 161 173
+ 165 173
= 175 176
+ 45 5
* 112 178
+ 144 179
+ 82 180
+ 74 181
+ 182 1
* 76 178
+ 148 184
+ 81 185
+ 73 186
+ 187 1
= 183 188
= 182 187
imp 189 190
* 112 82
+ 45 17
* 128 193
+ 192 194
+ 81 195
+ 76 196
+ 197 1
= 198 8
= 197 5
imp 199 200
all 201
spec 40 161 111
spec 202 165 203
spec 191 173 204
mp 177 205 111
intro 206
+ 81 76
+ 148 83
+ 208 209
+ 73 210
* 211 45
+ 82 112
+ 144 117
+ 213 214
+ 74 215
* 216 0
+ 212 217
+ 182 218
= 219 1
+ 165 170
+ 187 218
= 188 222
* 216 45
* 211 0
+ 224 225
= 1 226
refl 170
law 228
subst 227 170 173 111 229
refl 176
law 231
subst 223 173 170 230 232
* 1 74
* 1 76
* 5 74
* 5 76
+ 74 76
+ 73 238
+ 81 239
+ 82 240
+ 17 241
+ 237 242
+ 236 243
+ 235 244
+ 234 245
+ 187 226
= 1 247
= 247 1
+ 81 74
+ 82 250
+ 237 251
+ 234 252
+ 73 76
+ 17 254
+ 236 255
+ 235 256
+ 253 257
* 17 112
+ 81 254
+ 259 260
+ 237 261
* 5 112
* 17 76
+ 74 112
+ 82 265
+ 264 266
+ 263 267
+ 262 268
= 269 1
+ 252 257
+ 234 271
+ 261 268
+ 237 273
+ 237 1
= 274 275
= 273 1
+ 236 242
+ 235 278
+ 237 279
+ 76 112
+ 74 281
+ 73 282
+ 81 283
+ 82 284
+ 264 285
+ 263 286
+ 259 287
= 288 1
+ 237 278
+ 235 290
+ 259 286
+ 263 292
+ 263 1
= 293 294
+ 264 1
+ 259 296
+ 259 1
+ 264 298
= 297 299
* 82 128
+ 301 8
+ 301 1
+ 5 303
= 302 304
all 305
spec 34 237 111
spec 306 236 307
spec 300 242 308
refl 291
law 310
subst 295 290 244 309 311
+ 259 294
+ 263 298
= 313 314
spec 306 235 307
spec 315 278 316
subst 289 291 245 312 317
+ 251 257
+ 237 319
+ 260 268
+ 259 321
= 322 298
= 321 1
+ 17 240
+ 236 325
+ 235 326
+ 82 327
+ 82 283
+ 264 329
+ 263 330
+ 81 331
= 332 1
+ 82 326
+ 235 334
+ 81 330
+ 263 336
= 337 294
= 336 1
+ 82 325
+ 236 340
+ 81 329
+ 264 342
= 343 296
+ 82 1
+ 81 345
+ 81 1
+ 82 347
= 346 348
+ 73 8
+ 73 1
+ 5 351
= 350 352
all 353
spec 34 82 111
spec 354 17 355
spec 349 240 356
refl 341
law 358
subst 344 340 242 357 359
+ 81 296
+ 264 347
= 361 362
spec 354 236 355
spec 363 325 364
subst 339 341 278 360 365
refl 335
law 367
subst 338 334 278 366 368
+ 81 294
+ 263 347
= 370 371
spec 354 235 355
spec 372 326 373
subst 333 335 279 369 374
+ 250 257
+ 82 376
+ 254 268
+ 81 378
= 379 347
= 378 1
+ 17 239
+ 236 382
+ 235 383
+ 81 384
+ 82 282
+ 264 386
+ 263 387
+ 73 388
= 389 1
+ 81 383
+ 235 391
+ 73 387
+ 263 393
= 394 294
= 393 1
+ 81 382
+ 236 397
+ 73 386
+ 264 399
= 400 296
+ 73 345
+ 82 351
= 402 403
+ 74 8
+ 74 1
+ 5 406
= 405 407
all 408
spec 34 81 111
spec 409 17 410
spec 404 239 411
refl 398
law 413
subst 401 397 325 412 414
+ 73 296
+ 264 351
= 416 417
spec 409 236 410
spec 418 382 419
subst 396 398 326 415 420
refl 392
law 422
subst 395 391 326 421 423
+ 73 294
+ 263 351
= 425 426
spec 409 235 410
spec 427 383 428
subst 390 392 327 424 429
+ 74 257
+ 81 431
+ 76 268
+ 73 433
= 434 351
= 433 1
+ 74 256
+ 235 437
+ 76 267
+ 263 439
= 440 294
= 439 1
+ 74 255
+ 236 443
+ 76 266
+ 264 445
= 446 296
= 445 1
+ 74 254
+ 17 449
+ 76 265
+ 82 451
= 452 345
+ 76 406
+ 76 1
+ 74 455
= 454 456
+ 112 8
+ 112 1
+ 5 459
= 458 460
all 461
spec 34 74 111
spec 462 73 463
spec 457 76 464
refl 450
law 466
subst 453 449 239 465 467
+ 76 345
+ 82 455
= 469 470
spec 462 17 463
spec 471 254 472
subst 448 450 382 468 473
refl 444
law 475
subst 447 443 382 474 476
+ 76 296
+ 264 455
= 478 479
spec 462 236 463
spec 480 255 481
subst 442 444 383 477 482
refl 438
law 484
subst 441 437 383 483 485
+ 76 294
+ 263 455
= 487 488
spec 462 235 463
spec 489 256 490
subst 436 438 384 486 491
refl 432
law 493
subst 435 431 384 492 494
+ 254 1
+ 73 455
= 496 497
+ 74 5
+ 499 1
= 500 405
all 501
spec 23 81 111
spec 502 74 503
spec 498 257 504
subst 381 432 385 495 505
subst 381 385 327 430 506
refl 377
law 508
subst 380 376 327 507 509
+ 260 1
+ 81 496
= 511 512
+ 73 5
+ 514 1
= 515 350
all 516
spec 23 82 111
spec 517 250 518
spec 513 257 519
subst 324 377 328 510 520
subst 324 328 279 375 521
refl 320
law 523
subst 323 319 279 522 524
+ 261 1
+ 259 511
= 526 527
+ 301 5
+ 529 1
= 530 302
all 531
spec 23 237 111
spec 532 251 533
spec 528 257 534
subst 277 320 280 525 535
subst 277 280 245 318 536
refl 272
law 538
subst 276 271 245 537 539
+ 262 1
+ 237 526
= 541 542
+ 259 5
+ 544 1
+ 259 8
= 545 546
all 547
spec 23 234 111
spec 548 252 549
spec 543 257 550
subst 270 272 246 540 551
+ 253 170
+ 262 226
= 554 541
= 226 1
+ 257 0
add0 257
law 558
+ 257 169
+ 268 225
+ 268 1
= 561 562
= 225 1
* 253 0
mul0 253
law 566
* 1 0
= 225 568
= 211 1
+ 237 99
+ 234 571
+ 81 572
+ 259 208
+ 237 574
+ 73 575
= 576 1
+ 81 571
+ 234 578
+ 73 574
+ 237 580
= 581 275
= 580 1
+ 81 99
+ 237 584
+ 73 208
+ 259 586
= 587 298
+ 73 347
+ 81 351
= 589 590
spec 409 82 410
spec 591 74 592
refl 585
law 594
subst 588 584 251 593 595
+ 73 298
+ 259 351
= 597 598
spec 409 237 410
spec 599 99 600
subst 583 585 252 596 601
refl 579
law 603
subst 582 578 252 602 604
+ 73 275
+ 237 351
= 606 607
spec 409 234 410
spec 608 571 609
subst 577 579 253 605 610
= 211 351
= 210 1
+ 234 237
+ 99 614
+ 237 259
+ 208 616
= 617 1
+ 237 74
+ 234 619
+ 82 620
+ 259 76
+ 237 622
+ 81 623
= 624 1
+ 82 619
+ 234 626
+ 81 622
+ 237 628
= 629 275
+ 81 298
+ 259 347
= 631 632
spec 354 237 355
spec 633 74 634
refl 627
law 636
subst 630 626 571 635 637
+ 81 275
+ 237 347
= 639 640
spec 354 234 355
spec 641 619 642
subst 625 627 572 638 643
+ 74 614
+ 82 645
+ 76 616
+ 81 647
= 648 347
= 647 1
+ 74 237
+ 234 651
+ 76 259
+ 237 653
= 654 275
+ 1 76
= 455 656
spec 15 74 111
spec 657 237 658
refl 652
law 660
subst 655 651 619 659 661
+ 76 275
+ 237 455
= 663 664
spec 462 234 463
spec 665 237 666
subst 650 652 620 662 667
refl 646
law 669
subst 649 645 620 668 670
+ 208 1
+ 81 455
= 672 673
spec 517 74 518
spec 674 614 675
subst 618 646 621 671 676
subst 618 621 572 644 677
= 210 672
= 209 1
+ 237 234
+ 1 259
= 298 682
spec 15 237 111
spec 683 234 684
+ 237 84
+ 259 83
= 687 298
= 77 235
spec 57 74 111
spec 689 1 690
refl 686
law 692
subst 688 84 234 691 693
+ 1 83
= 209 695
* 1 112
= 113 697
spec 57 76 111
spec 698 5 699
refl 85
law 701
subst 696 83 237 700 702
subst 680 686 681 694 703
subst 680 681 614 685 704
refl 100
law 706
subst 679 85 614 705 707
subst 613 615 572 678 708
refl 101
law 710
subst 612 100 572 709 711
subst 570 573 253 611 712
refl 169
law 714
subst 569 101 253 713 715
subst 564 565 0 567 716
refl 560
law 718
subst 563 169 0 717 719
+ 1 225
= 226 721
= 224 1
* 257 45
* 268 45
= 725 1
* 235 45
* 256 45
+ 727 728
* 263 45
* 267 45
+ 730 731
= 732 1
+ 235 728
+ 263 731
= 735 294
= 731 1
* 236 45
* 255 45
+ 738 739
* 264 45
* 266 45
+ 741 742
= 743 1
+ 236 739
+ 264 742
= 746 296
= 742 1
* 17 45
* 254 45
+ 749 750
* 82 45
* 265 45
+ 752 753
= 754 1
+ 17 750
+ 82 753
= 757 345
= 753 1
* 73 45
* 76 45
+ 760 761
* 74 45
* 112 45
+ 763 764
= 765 1
+ 73 761
+ 74 764
= 768 406
spec 47 76 111
refl 767
law 771
subst 769 761 76 770 772
+ 1 764
= 765 774
spec 47 73 111
refl 762
law 777
subst 775 760 73 776 778
subst 766 767 254 773 779
* 265 1
+ 84 113
= 781 782
+ 76 5
* 784 1
+ 77 50
= 785 786
all 787
spec 71 73 111
spec 788 76 789
spec 783 45 790
subst 759 762 254 780 791
refl 756
law 793
subst 758 750 254 792 794
+ 1 753
= 754 796
spec 47 17 111
refl 751
law 799
subst 797 749 17 798 800
subst 755 756 255 795 801
* 266 1
* 82 1
+ 804 781
= 803 805
+ 81 5
* 807 1
* 81 1
+ 809 50
= 808 810
all 811
spec 71 17 111
spec 812 254 813
spec 806 45 814
subst 748 751 255 802 815
refl 745
law 817
subst 747 739 255 816 818
+ 1 742
= 743 820
spec 47 236 111
refl 740
law 823
subst 821 738 236 822 824
subst 744 745 256 819 825
* 267 1
* 264 1
+ 828 803
= 827 829
* 82 112
+ 831 5
* 832 1
* 831 1
+ 834 50
= 833 835
all 836
spec 71 236 111
spec 837 255 838
spec 830 45 839
subst 737 740 256 826 840
refl 734
law 842
subst 736 728 256 841 843
+ 1 731
= 732 845
spec 47 235 111
refl 729
law 848
subst 846 727 235 847 849
subst 733 734 257 844 850
* 268 1
* 263 1
+ 853 827
= 852 854
* 17 128
+ 856 5
* 857 1
* 856 1
+ 859 50
= 858 860
all 861
spec 71 235 111
spec 862 256 863
spec 855 45 864
subst 726 729 257 851 865
= 224 46
= 216 1
+ 236 96
+ 235 869
+ 73 870
+ 264 213
+ 263 872
+ 74 873
= 874 1
+ 73 869
+ 235 876
+ 74 872
+ 263 878
= 879 294
= 878 1
+ 73 96
+ 236 882
+ 74 213
+ 264 884
= 885 296
+ 74 345
+ 82 406
= 887 888
+ 76 8
+ 5 455
= 890 891
all 892
spec 34 73 111
spec 893 17 894
spec 889 76 895
refl 883
law 897
subst 886 882 255 896 898
+ 74 296
+ 264 406
= 900 901
spec 893 236 894
spec 902 96 903
subst 881 883 256 899 904
refl 877
law 906
subst 880 876 256 905 907
+ 74 294
+ 263 406
= 909 910
spec 893 235 894
spec 911 869 912
subst 875 877 257 908 913
= 216 406
= 215 1
+ 235 236
+ 96 917
+ 263 264
+ 213 919
= 920 1
+ 236 76
+ 235 922
+ 17 923
+ 264 112
+ 263 925
+ 82 926
= 927 1
+ 17 922
+ 235 929
+ 82 925
+ 263 931
= 932 294
+ 82 296
+ 264 345
= 934 935
+ 81 8
+ 5 347
= 937 938
all 939
spec 34 17 111
spec 940 236 941
spec 936 76 942
refl 930
law 944
subst 933 929 869 943 945
+ 82 294
+ 263 345
= 947 948
spec 940 235 941
spec 949 922 950
subst 928 930 870 946 951
+ 76 917
+ 17 953
+ 112 919
+ 82 955
= 956 345
= 955 1
+ 76 236
+ 235 959
+ 112 264
+ 263 961
= 962 294
+ 1 112
= 459 964
spec 15 76 111
spec 965 236 966
refl 960
law 968
subst 963 959 922 967 969
+ 112 294
+ 263 459
= 971 972
+ 128 8
+ 128 1
+ 5 975
= 974 976
all 977
spec 34 76 111
spec 978 235 979
spec 973 236 980
subst 958 960 923 970 981
refl 954
law 983
subst 957 953 923 982 984
+ 213 1
+ 82 459
= 986 987
+ 807 1
= 989 937
all 990
spec 23 17 111
spec 991 76 992
spec 988 917 993
subst 921 954 924 985 994
subst 921 924 870 952 995
= 215 986
= 214 1
+ 236 235
+ 1 264
= 296 1000
spec 15 236 111
spec 1001 235 1002
+ 236 77
+ 264 117
= 1005 296
spec 698 1 699
refl 1004
law 1008
subst 1006 77 235 1007 1009
+ 1 117
= 214 1011
spec 689 5 690
refl 78
law 1014
subst 1012 75 236 1013 1015
subst 998 1004 999 1010 1016
subst 998 999 917 1003 1017
refl 97
law 1019
subst 997 78 917 1018 1020
subst 916 918 870 996 1021
refl 98
law 1023
subst 915 97 870 1022 1024
subst 868 871 257 914 1025
refl 168
law 1027
subst 867 98 257 1026 1028
subst 723 724 257 866 1029
subst 722 168 257 1030 229
subst 556 560 557 720 1031
subst 556 557 257 559 1032
refl 553
law 1034
subst 555 170 257 1033 1035
+ 1 226
= 247 1037
= 187 1
= 187 351
= 186 1
= 186 347
= 185 1
+ 234 74
+ 237 1044
+ 259 275
+ 237 298
= 1046 1047
spec 306 234 307
spec 1048 74 1049
+ 237 162
+ 259 184
= 1052 298
= 184 1
+ 74 234
spec 657 234 658
+ 763 84
+ 761 83
= 1058 1
+ 74 84
+ 76 83
= 1061 455
refl 1060
law 1063
subst 1062 84 234 691 1064
= 1058 695
spec 47 74 111
refl 1057
law 1068
subst 1066 763 74 1067 1069
subst 1059 1060 1055 1065 1070
+ 761 77
= 158 1072
* 112 8
+ 117 113
= 1074 1075
all 1076
spec 65 74 111
spec 1077 45 1078
spec 1073 1 1079
subst 1054 1057 1055 1071 1080
subst 1054 1055 1044 1056 1081
refl 1051
law 1083
subst 1053 162 1044 1082 1084
+ 1 184
= 185 1086
refl 163
law 1088
subst 1087 83 237 700 1089
subst 1043 1051 1045 1085 1090
subst 1043 1045 620 1050 1091
refl 164
law 1093
subst 1042 163 620 1092 1094
subst 1041 621 572 644 1095
refl 165
law 1097
subst 1040 164 572 1096 1098
subst 1039 573 253 611 1099
refl 221
law 1101
subst 1038 165 253 1100 1102
subst 249 553 258 1036 1103
subst 249 258 246 552 1104
subst 248 221 246 1105 1102
+ 257 253
+ 268 262
= 1108 1
+ 234 244
+ 235 1110
+ 263 275
+ 237 294
= 1112 1113
+ 856 8
+ 856 1
+ 5 1116
= 1115 1117
all 1118
spec 34 235 111
spec 1119 234 1120
spec 1114 244 1121
+ 256 253
+ 235 1123
+ 267 262
+ 263 1125
= 1126 294
= 1125 1
+ 234 243
+ 236 1129
+ 264 275
+ 237 296
= 1131 1132
+ 831 8
+ 831 1
+ 5 1135
= 1134 1136
all 1137
spec 34 236 111
spec 1138 234 1139
spec 1133 243 1140
+ 255 253
+ 236 1142
+ 266 262
+ 264 1144
= 1145 296
= 1144 1
+ 237 241
+ 234 1148
+ 17 1149
+ 259 284
+ 237 1151
+ 82 1152
= 1153 1
+ 17 1148
+ 234 1155
+ 82 1151
+ 237 1157
= 1158 275
+ 82 298
+ 259 345
= 1160 1161
spec 940 237 941
spec 1162 241 1163
refl 1156
law 1165
subst 1159 1155 243 1164 1166
+ 82 275
+ 237 345
= 1168 1169
spec 940 234 941
spec 1170 1148 1171
subst 1154 1156 1129 1167 1172
+ 254 253
+ 17 1174
+ 265 262
+ 82 1176
= 1177 345
= 1176 1
+ 81 238
+ 82 1180
+ 237 1181
+ 234 1182
+ 73 1183
+ 73 281
+ 81 1185
+ 259 1186
+ 237 1187
+ 74 1188
= 1189 1
+ 73 1182
+ 234 1191
+ 74 1187
+ 237 1193
= 1194 275
= 1193 1
+ 73 1181
+ 237 1197
+ 74 1186
+ 259 1199
= 1200 298
= 1199 1
+ 73 1180
+ 82 1203
+ 74 1185
+ 81 1205
= 1206 347
+ 74 351
+ 73 406
= 1208 1209
spec 893 81 894
spec 1210 238 1211
refl 1204
law 1213
subst 1207 1203 240 1212 1214
+ 74 347
+ 81 406
= 1216 1217
spec 893 82 894
spec 1218 1180 1219
subst 1202 1204 241 1215 1220
refl 1198
law 1222
subst 1201 1197 241 1221 1223
+ 74 298
+ 259 406
= 1225 1226
spec 893 237 894
spec 1227 1181 1228
subst 1196 1198 1148 1224 1229
refl 1192
law 1231
subst 1195 1191 1148 1230 1232
+ 74 275
+ 237 406
= 1234 1235
spec 893 234 894
spec 1236 1182 1237
subst 1190 1192 1149 1233 1238
+ 76 253
+ 73 1240
+ 112 262
+ 74 1242
= 1243 406
= 1242 1
+ 76 252
+ 234 1246
+ 112 261
+ 237 1248
= 1249 275
= 1248 1
+ 76 251
+ 237 1252
+ 112 260
+ 259 1254
= 1255 298
= 1254 1
+ 76 250
+ 82 1258
+ 112 254
+ 81 1260
= 1261 347
= 1260 1
+ 76 74
+ 81 1264
+ 112 76
+ 73 1266
= 1267 351
spec 965 74 966
refl 1265
law 1270
subst 1268 1264 238 1269 1271
+ 112 351
+ 73 459
= 1273 1274
spec 978 81 979
spec 1275 74 1276
subst 1263 1265 1180 1272 1277
refl 1259
law 1279
subst 1262 1258 1180 1278 1280
+ 112 347
+ 81 459
= 1282 1283
spec 978 82 979
spec 1284 250 1285
subst 1257 1259 1181 1281 1286
refl 1253
law 1288
subst 1256 1252 1181 1287 1289
+ 112 298
+ 259 459
= 1291 1292
spec 978 237 979
spec 1293 251 1294
subst 1251 1253 1182 1290 1295
refl 1247
law 1297
subst 1250 1246 1182 1296 1298
+ 112 275
+ 237 459
= 1300 1301
spec 978 234 979
spec 1302 252 1303
subst 1245 1247 1183 1299 1304
refl 1241
law 1306
subst 1244 1240 1183 1305 1307
+ 265 1
+ 74 459
= 1309 1310
+ 784 1
= 1312 890
all 1313
spec 23 73 111
spec 1314 76 1315
spec 1311 253 1316
subst 1179 1241 1184 1308 1317
subst 1179 1184 1149 1239 1318
refl 1175
law 1320
subst 1178 1174 1149 1319 1321
+ 266 1
+ 82 1309
= 1323 1324
spec 991 254 992
spec 1325 253 1326
subst 1147 1175 1150 1322 1327
subst 1147 1150 1129 1173 1328
refl 1143
law 1330
subst 1146 1142 1129 1329 1331
+ 267 1
+ 264 1323
= 1333 1334
+ 832 1
= 1336 1134
all 1337
spec 23 236 111
spec 1338 255 1339
spec 1335 253 1340
subst 1128 1143 1130 1332 1341
subst 1128 1130 1110 1141 1342
refl 1124
law 1344
subst 1127 1123 1110 1343 1345
+ 263 1333
= 562 1347
+ 857 1
= 1349 1115
all 1350
spec 23 235 111
spec 1351 256 1352
spec 1348 253 1353
subst 1109 1124 1111 1346 1354
subst 1109 1111 246 1122 1355
+ 257 173
+ 268 218
= 1358 562
= 218 1
+ 253 0
add0 253
law 1362
+ 253 172
+ 262 217
= 1365 541
= 217 1
* 257 0
mul0 257
law 1369
= 217 568
refl 172
law 1372
subst 1371 98 257 1026 1373
subst 1367 1368 0 1370 1374
refl 1364
law 1376
subst 1366 172 0 1375 1377
+ 1 217
= 218 1379
= 212 1
* 253 45
* 262 45
= 1383 1
* 234 45
* 252 45
+ 1385 1386
* 237 45
* 261 45
+ 1388 1389
= 1390 1
+ 234 1386
+ 237 1389
= 1393 275
= 1389 1
* 251 45
+ 1388 1396
* 259 45
* 260 45
+ 1398 1399
= 1400 1
+ 237 1396
+ 259 1399
= 1403 298
= 1399 1
* 250 45
+ 752 1406
* 81 45
+ 1408 750
= 1409 1
+ 82 1406
+ 81 750
= 1412 347
= 750 1
+ 1408 763
= 762 1
+ 81 763
= 767 351
refl 1417
law 1419
subst 1418 763 74 1067 1420
+ 1 761
= 762 1422
spec 47 81 111
refl 1415
law 1425
subst 1423 1408 81 1424 1426
subst 1416 1417 250 1421 1427
* 254 1
* 73 1
+ 1430 77
= 1429 1431
* 499 1
+ 84 50
= 1433 1434
all 1435
spec 71 81 111
spec 1436 74 1437
spec 1432 45 1438
subst 1414 1415 250 1428 1439
refl 1411
law 1441
subst 1413 1406 250 1440 1442
+ 1 750
= 1409 1444
spec 47 82 111
refl 1407
law 1447
subst 1445 752 82 1446 1448
subst 1410 1411 251 1443 1449
* 260 1
+ 809 1429
= 1451 1452
* 514 1
+ 1430 50
= 1454 1455
all 1456
spec 71 82 111
spec 1457 250 1458
spec 1453 45 1459
subst 1405 1407 251 1450 1460
refl 1402
law 1462
subst 1404 1396 251 1461 1463
+ 1 1399
= 1400 1465
spec 47 237 111
refl 1397
law 1468
subst 1466 1388 237 1467 1469
subst 1401 1402 252 1464 1470
* 261 1
* 259 1
+ 1473 1451
= 1472 1474
* 529 1
* 301 1
+ 1477 50
= 1476 1478
all 1479
spec 71 237 111
spec 1480 251 1481
spec 1475 45 1482
subst 1395 1397 252 1471 1483
refl 1392
law 1485
subst 1394 1386 252 1484 1486
+ 1 1389
= 1390 1488
spec 47 234 111
refl 1387
law 1491
subst 1489 1385 234 1490 1492
subst 1391 1392 253 1487 1493
* 262 1
* 237 1
+ 1496 1472
= 1495 1497
* 544 1
+ 1473 50
= 1499 1500
all 1501
spec 71 234 111
spec 1502 252 1503
spec 1498 45 1504
subst 1384 1387 253 1494 1505
= 212 46
refl 171
law 1508
subst 1507 101 253 713 1509
subst 1381 1382 253 1506 1510
refl 173
law 1512
subst 1380 171 253 1511 1513
subst 1360 1364 1361 1378 1514
subst 1360 1361 253 1363 1515
refl 1357
law 1517
subst 1359 173 253 1516 1518
+ 1 218
= 219 1520
= 182 1
= 182 406
= 181 1
= 181 345
= 180 1
+ 235 76
+ 236 1527
+ 264 294
+ 263 296
= 1529 1530
spec 1138 235 1139
spec 1531 76 1532
+ 236 158
+ 264 179
= 1535 296
= 179 1
+ 76 235
spec 965 235 966
+ 764 117
= 1540 1
+ 76 77
+ 112 117
= 1543 459
refl 1542
law 1545
subst 1544 77 235 1007 1546
= 1540 1011
refl 1072
law 1549
subst 1548 761 76 770 1550
subst 1541 1542 1538 1547 1551
* 112 157
+ 764 113
= 1553 1554
* 128 8
+ 133 129
= 1556 1557
all 1558
spec 65 76 111
spec 1559 45 1560
spec 1555 1 1561
subst 1537 1072 1538 1552 1562
subst 1537 1538 1527 1539 1563
refl 1534
law 1565
subst 1536 158 1527 1564 1566
+ 1 179
= 180 1568
refl 159
law 1570
subst 1569 75 236 1013 1571
subst 1526 1534 1528 1567 1572
subst 1526 1528 923 1533 1573
refl 160
law 1575
subst 1525 159 923 1574 1576
subst 1524 924 870 952 1577
refl 161
law 1579
subst 1523 160 870 1578 1580
subst 1522 871 257 914 1581
refl 175
law 1583
subst 1521 161 257 1582 1584
subst 220 1357 1107 1519 1585
subst 220 1107 246 1356 1586
subst 220 246 221 1106 1587
subst 220 221 176 233 1588
mp 177 207 1589
intro 1590
+ 46 225
+ 212 568
= 1592 1593
= 1 216
subst 1595 98 101 111 1024
+ 171 169
refl 1597
law 1598
subst 1594 101 98 1596 1599
mp 174 1591 1600
mp 166 167 1601
intro 1602
mp 155 156 1603
intro 1604
mp 143 111 1605
intro 1606
gen 1607
mp 104 111 1608
intro 1609
dne 1610
mp 127 111 1611
intro 1612
gen 1613
mp 107 111 1614
intro 1615
dne 1616
intro 1617
mp 110 111 1618
+ 213 114
+ 74 1620
+ 208 118
+ 73 1622
= 1621 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
+ 81 128
+ 1631 130
+ 76 1632
+ 73 112
+ 1634 134
+ 74 1635
= 1633 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
* 76 193
+ 1644 113
+ 213 1645
+ 74 1646
* 112 193
+ 1648 77
+ 208 1649
+ 73 1650
= 1647 1651
imp 1652 89
all 1653
imp 1654 89
spec 1641 178 111
* 74 178
+ 1657 77
+ 96 1658
+ 73 1659
+ 184 84
+ 99 1661
+ 81 1662
= 1660 1663
spec 1653 1 111
* 80 45
* 87 0
+ 1666 1667
* 87 45
* 80 0
+ 1669 1670
= 1668 1671
+ 1660 1671
+ 1663 1671
= 1673 1674
+ 1644 117
+ 213 1676
+ 74 1677
+ 1678 1
+ 1648 83
+ 208 1680
+ 73 1681
+ 1682 1
= 1679 1683
= 1678 1682
imp 1684 1685
+ 45 82
* 112 1687
* 128 17
+ 1688 1689
+ 1631 1690
+ 76 1691
+ 1692 1
= 1693 8
= 1692 5
imp 1694 1695
all 1696
spec 40 1660 111
spec 1697 1663 1698
spec 1686 1671 1699
mp 1675 1700 111
intro 1701
+ 81 209
+ 73 1703
* 1704 45
+ 82 214
+ 74 1706
* 1707 0
+ 1705 1708
+ 1678 1709
= 1710 1
+ 1663 1668
+ 1682 1709
= 1683 1713
* 1707 45
* 1704 0
+ 1715 1716
= 1 1717
refl 1668
law 1719
subst 1718 1668 1671 111 1720
refl 1674
law 1722
subst 1714 1671 1668 1721 1723
+ 1682 1717
= 1 1725
= 1725 1
+ 17 73
+ 236 1728
+ 235 1729
+ 1183 1730
+ 264 99
+ 263 1732
+ 1188 1733
= 1734 1
+ 1182 1730
+ 234 1736
+ 1187 1733
+ 237 1738
= 1739 275
= 1738 1
+ 1181 1730
+ 237 1742
+ 1186 1733
+ 259 1744
= 1745 298
= 1744 1
+ 1180 1730
+ 82 1748
+ 1185 1733
+ 81 1750
= 1751 347
= 1750 1
+ 238 1730
+ 81 1754
+ 281 1733
+ 73 1756
= 1757 351
= 1756 1
+ 76 1730
+ 74 1760
+ 112 1733
+ 76 1762
= 1763 455
= 1762 1
+ 76 1729
+ 235 1766
+ 112 1732
+ 263 1768
= 1769 294
= 1768 1
+ 76 1728
+ 236 1772
+ 112 99
+ 264 1774
= 1775 296
= 1774 1
+ 76 73
+ 17 1778
+ 112 74
+ 82 1780
= 1781 345
spec 965 73 966
refl 1779
law 1784
subst 1782 1778 254 1783 1785
+ 112 345
= 1787 987
spec 978 17 979
spec 1788 73 1789
subst 1777 1779 255 1786 1790
refl 1773
law 1792
subst 1776 1772 255 1791 1793
+ 112 296
+ 264 459
= 1795 1796
spec 978 236 979
spec 1797 1728 1798
subst 1771 1773 256 1794 1799
refl 1767
law 1801
subst 1770 1766 256 1800 1802
spec 973 1729 980
subst 1765 1767 257 1803 1804
refl 1761
law 1806
subst 1764 1760 257 1805 1807
+ 281 1
+ 76 459
= 1809 1810
+ 112 5
+ 1812 1
= 1813 458
all 1814
spec 23 74 111
spec 1815 76 1816
spec 1811 1730 1817
subst 1759 1761 431 1808 1818
subst 1759 431 384 492 1819
refl 1755
law 1821
subst 1758 1754 384 1820 1822
+ 1185 1
+ 73 1809
= 1824 1825
spec 502 238 503
spec 1826 1730 1827
subst 1753 1755 385 1823 1828
subst 1753 385 327 430 1829
refl 1749
law 1831
subst 1752 1748 327 1830 1832
+ 1186 1
+ 81 1824
= 1834 1835
spec 517 1180 518
spec 1836 1730 1837
subst 1747 1749 328 1833 1838
subst 1747 328 279 375 1839
refl 1743
law 1841
subst 1746 1742 279 1840 1842
+ 1187 1
+ 259 1834
= 1844 1845
spec 532 1181 533
spec 1846 1730 1847
subst 1741 1743 280 1843 1848
subst 1741 280 245 318 1849
refl 1737
law 1851
subst 1740 1736 245 1850 1852
+ 1188 1
+ 237 1844
= 1854 1855
spec 548 1182 549
spec 1856 1730 1857
subst 1735 1737 246 1853 1858
+ 1183 1668
+ 1188 1717
= 1861 1854
= 1717 1
+ 1730 0
add0 1730
law 1865
+ 1730 1667
+ 1733 1716
+ 1733 1
= 1868 1869
= 1716 1
+ 82 81
+ 237 1872
+ 234 1873
* 1874 0
mul0 1874
law 1876
= 1716 568
= 1704 1
+ 237 82
+ 234 1880
+ 81 1881
+ 259 81
+ 237 1883
+ 73 1884
= 1885 1
+ 81 1880
+ 234 1887
+ 73 1883
+ 237 1889
= 1890 275
= 1889 1
+ 81 82
+ 237 1893
+ 73 81
+ 259 1895
= 1896 298
+ 1 73
= 351 1898
spec 15 81 111
spec 1899 82 1900
refl 1894
law 1902
subst 1897 1893 1872 1901 1903
spec 599 82 600
subst 1892 1894 1873 1904 1905
refl 1888
law 1907
subst 1891 1887 1873 1906 1908
spec 608 1880 609
subst 1886 1888 1874 1909 1910
= 1704 351
= 1703 1
+ 82 614
+ 81 616
= 1915 1
+ 82 237
+ 234 1917
+ 81 259
+ 237 1919
= 1920 275
+ 1 81
= 347 1922
spec 15 82 111
spec 1923 237 1924
refl 1918
law 1926
subst 1921 1917 1880 1925 1927
spec 641 237 642
subst 1916 1918 1881 1928 1929
= 1703 347
refl 86
law 1932
subst 1931 85 614 705 1933
subst 1913 1914 1881 1930 1934
refl 87
law 1936
subst 1912 86 1881 1935 1937
subst 1879 1882 1874 1911 1938
refl 1667
law 1940
subst 1878 87 1874 1939 1941
subst 1871 1875 0 1877 1942
refl 1867
law 1944
subst 1870 1667 0 1943 1945
+ 1 1716
= 1717 1947
= 1715 1
* 1730 45
* 1733 45
= 1951 1
* 1729 45
+ 727 1953
* 1732 45
+ 730 1955
= 1956 1
+ 235 1953
+ 263 1955
= 1959 294
= 1955 1
* 1728 45
+ 738 1962
* 99 45
+ 741 1964
= 1965 1
+ 236 1962
+ 264 1964
= 1968 296
= 1964 1
+ 749 760
+ 752 763
= 1972 1
+ 17 760
+ 82 763
= 1975 345
refl 1974
law 1977
subst 1976 760 73 776 1978
+ 1 763
= 1972 1980
refl 1971
law 1982
subst 1981 749 17 798 1983
subst 1973 1974 1728 1979 1984
* 99 1
+ 804 84
= 1986 1987
spec 812 73 813
spec 1988 45 1989
subst 1970 1971 1728 1985 1990
refl 1967
law 1992
subst 1969 1962 1728 1991 1993
+ 1 1964
= 1965 1995
refl 1963
law 1997
subst 1996 738 236 822 1998
subst 1966 1967 1729 1994 1999
* 1732 1
+ 828 1986
= 2001 2002
spec 837 1728 838
spec 2003 45 2004
subst 1961 1963 1729 2000 2005
refl 1958
law 2007
subst 1960 1953 1729 2006 2008
+ 1 1955
= 1956 2010
refl 1954
law 2012
subst 2011 727 235 847 2013
subst 1957 1958 1730 2009 2014
* 1733 1
+ 853 2001
= 2016 2017
spec 862 1729 863
spec 2018 45 2019
subst 1952 1954 1730 2015 2020
= 1715 46
= 1707 1
+ 236 17
+ 235 2024
+ 73 2025
+ 264 82
+ 263 2027
+ 74 2028
= 2029 1
+ 73 2024
+ 235 2031
+ 74 2027
+ 263 2033
= 2034 294
= 2033 1
+ 73 17
+ 236 2037
+ 74 82
+ 264 2039
= 2040 296
+ 1 74
= 406 2042
spec 15 73 111
spec 2043 17 2044
refl 2038
law 2046
subst 2041 2037 1728 2045 2047
spec 902 17 903
subst 2036 2038 1729 2048 2049
refl 2032
law 2051
subst 2035 2031 1729 2050 2052
spec 911 2024 912
subst 2030 2032 1730 2053 2054
= 1707 406
= 1706 1
+ 17 917
+ 82 919
= 2059 1
+ 17 236
+ 235 2061
+ 82 264
+ 263 2063
= 2064 294
+ 1 82
= 345 2066
spec 15 17 111
spec 2067 236 2068
refl 2062
law 2070
subst 2065 2061 2024 2069 2071
spec 949 236 950
subst 2060 2062 2025 2072 2073
= 1706 345
refl 79
law 2076
subst 2075 78 917 1018 2077
subst 2057 2058 2025 2074 2078
refl 80
law 2080
subst 2056 79 2025 2079 2081
subst 2023 2026 1730 2055 2082
refl 1666
law 2084
subst 2022 80 1730 2083 2085
subst 1949 1950 1730 2021 2086
subst 1948 1666 1730 2087 1720
subst 1863 1867 1864 1946 2088
subst 1863 1864 1730 1866 2089
refl 1860
law 2091
subst 1862 1668 1730 2090 2092
+ 1 1717
= 1725 2094
= 1682 1
+ 82 238
+ 237 2097
+ 234 2098
+ 81 2099
+ 81 281
+ 259 2101
+ 237 2102
+ 73 2103
= 2104 1
+ 81 2098
+ 234 2106
+ 73 2102
+ 237 2108
= 2109 275
= 2108 1
+ 81 2097
+ 237 2112
+ 73 2101
+ 259 2114
= 2115 298
spec 591 238 592
refl 2113
law 2118
subst 2116 2112 1181 2117 2119
spec 599 2097 600
subst 2111 2113 1182 2120 2121
refl 2107
law 2123
subst 2110 2106 1182 2122 2124
spec 608 2098 609
subst 2105 2107 1183 2125 2126
= 1682 351
= 1681 1
+ 237 76
+ 234 2130
+ 99 2131
+ 259 112
+ 237 2133
+ 208 2134
= 2135 1
+ 237 238
+ 234 2137
+ 82 2138
+ 259 281
+ 237 2140
+ 81 2141
= 2142 1
+ 82 2137
+ 234 2144
+ 81 2140
+ 237 2146
= 2147 275
spec 633 238 634
refl 2145
law 2150
subst 2148 2144 2098 2149 2151
spec 641 2137 642
subst 2143 2145 2099 2152 2153
+ 74 2131
+ 82 2155
+ 76 2134
+ 81 2157
= 2158 347
= 2157 1
+ 74 2130
+ 234 2161
+ 76 2133
+ 237 2163
= 2164 275
+ 76 298
+ 259 455
= 2166 2167
spec 462 237 463
spec 2168 76 2169
refl 2162
law 2171
subst 2165 2161 2137 2170 2172
spec 665 2130 666
subst 2160 2162 2138 2173 2174
refl 2156
law 2176
subst 2159 2155 2138 2175 2177
spec 674 2131 675
subst 2136 2156 2139 2178 2179
subst 2136 2139 2099 2154 2180
= 1681 672
= 1680 1
+ 2130 234
+ 2133 237
= 2185 1
+ 234 76
+ 237 2187
spec 1048 76 1049
+ 76 234
+ 237 2190
+ 112 237
+ 259 2192
= 2193 298
spec 965 234 966
refl 2191
law 2196
subst 2194 2190 2187 2195 2197
+ 2133 1
= 2199 1292
spec 532 76 533
spec 2200 234 2201
subst 2186 2191 2188 2198 2202
subst 2186 2188 2131 2189 2203
+ 2130 84
+ 2133 83
= 2206 2199
refl 2205
law 2208
subst 2207 84 234 691 2209
= 1680 695
= 1648 1
+ 76 237
spec 965 237 966
+ 764 148
= 2215 1
+ 112 148
= 2217 459
refl 1061
law 2219
subst 2218 83 237 700 2220
+ 1 148
= 2215 2222
refl 1058
law 2224
subst 2223 761 76 770 2225
subst 2216 1061 2213 2221 2226
spec 1555 5 1561
subst 2212 1058 2213 2227 2228
subst 2212 2213 2130 2214 2229
refl 1661
law 2231
subst 2211 184 2130 2230 2232
subst 2183 2205 2184 2210 2233
subst 2183 2184 2131 2204 2234
refl 1662
law 2236
subst 2182 1661 2131 2235 2237
subst 2129 2132 2099 2181 2238
refl 1663
law 2240
subst 2128 1662 2099 2239 2241
subst 2096 2100 1183 2127 2242
refl 1712
law 2244
subst 2095 1663 1183 2243 2245
subst 1727 1860 1731 2093 2246
subst 1727 1731 246 1859 2247
subst 1726 1712 246 2248 2245
+ 384 1874
+ 81 73
+ 259 2251
+ 237 2252
+ 388 2253
= 2254 1
+ 383 1874
+ 235 2256
+ 387 2253
+ 263 2258
= 2259 294
= 2258 1
+ 382 1874
+ 236 2262
+ 386 2253
+ 264 2264
= 2265 296
= 2264 1
+ 239 1874
+ 17 2268
+ 282 2253
+ 82 2270
= 2271 345
= 2270 1
+ 238 1874
+ 73 2274
+ 281 2253
+ 74 2276
= 2277 406
= 2276 1
+ 82 208
+ 237 2280
+ 234 2281
+ 74 2282
+ 81 1634
+ 259 2284
+ 237 2285
+ 76 2286
= 2287 1
+ 74 2281
+ 234 2289
+ 76 2285
+ 237 2291
= 2292 275
= 2291 1
+ 74 2280
+ 237 2295
+ 76 2284
+ 259 2297
= 2298 298
= 2297 1
+ 74 208
+ 82 2301
+ 76 1634
+ 81 2303
= 2304 347
+ 76 351
= 2306 497
spec 462 81 463
spec 2307 76 2308
refl 2302
law 2310
subst 2305 2301 1180 2309 2311
+ 76 347
= 2313 673
spec 462 82 463
spec 2314 208 2315
subst 2300 2302 1181 2312 2316
refl 2296
law 2318
subst 2299 2295 1181 2317 2319
spec 2168 2280 2169
subst 2294 2296 1182 2320 2321
refl 2290
law 2323
subst 2293 2289 1182 2322 2324
spec 665 2281 666
subst 2288 2290 1183 2325 2326
+ 76 1874
+ 74 2328
+ 112 2253
+ 76 2330
= 2331 455
= 2330 1
+ 76 1873
+ 234 2334
+ 112 2252
+ 237 2336
= 2337 275
= 2336 1
+ 76 1872
+ 237 2340
+ 112 2251
+ 259 2342
= 2343 298
= 2342 1
+ 76 81
+ 82 2346
+ 112 73
+ 81 2348
= 2349 347
spec 965 81 966
refl 2347
law 2352
subst 2350 2346 208 2351 2353
spec 1284 81 1285
subst 2345 2347 2280 2354 2355
refl 2341
law 2357
subst 2344 2340 2280 2356 2358
spec 1293 1872 1294
subst 2339 2341 2281 2359 2360
refl 2335
law 2362
subst 2338 2334 2281 2361 2363
spec 1302 1873 1303
subst 2333 2335 2282 2364 2365
refl 2329
law 2367
subst 2332 2328 2282 2366 2368
spec 1811 1874 1817
subst 2279 2329 2283 2369 2370
subst 2279 2283 1183 2327 2371
refl 2275
law 2373
subst 2278 2274 1183 2372 2374
+ 282 1
+ 74 1809
= 2376 2377
spec 1314 238 1315
spec 2378 1874 2379
subst 2273 2275 1184 2375 2380
subst 2273 1184 1149 1239 2381
refl 2269
law 2383
subst 2272 2268 1149 2382 2384
+ 386 1
+ 82 2376
= 2386 2387
spec 991 239 992
spec 2388 1874 2389
subst 2267 2269 1150 2385 2390
subst 2267 1150 1129 1173 2391
refl 2263
law 2393
subst 2266 2262 1129 2392 2394
+ 387 1
+ 264 2386
= 2396 2397
spec 1338 382 1339
spec 2398 1874 2399
subst 2261 2263 1130 2395 2400
subst 2261 1130 1110 1141 2401
refl 2257
law 2403
subst 2260 2256 1110 2402 2404
+ 388 1
+ 263 2396
= 2406 2407
spec 1351 383 1352
spec 2408 1874 2409
subst 2255 2257 1111 2405 2410
subst 2255 1111 246 1122 2411
+ 384 1671
+ 388 1709
= 2414 2406
= 1709 1
+ 1874 0
add0 1874
law 2418
+ 1874 1670
+ 2253 1708
+ 2253 1
= 2421 2422
= 1708 1
* 1730 0
mul0 1730
law 2426
= 1708 568
refl 1670
law 2429
subst 2428 80 1730 2083 2430
subst 2424 2425 0 2427 2431
refl 2420
law 2433
subst 2423 1670 0 2432 2434
+ 1 1708
= 1709 2436
= 1705 1
* 1874 45
* 2253 45
= 2440 1
* 1873 45
+ 1385 2442
* 2252 45
+ 1388 2444
= 2445 1
+ 234 2442
+ 237 2444
= 2448 275
= 2444 1
* 1872 45
+ 1388 2451
* 2251 45
+ 1398 2453
= 2454 1
+ 237 2451
+ 259 2453
= 2457 298
= 2453 1
+ 752 1408
+ 1408 760
= 2461 1
+ 82 1408
+ 81 760
= 2464 347
refl 2463
law 2466
subst 2465 1408 81 1424 2467
+ 1 760
= 2461 2469
refl 2460
law 2471
subst 2470 752 82 1446 2472
subst 2462 2463 1872 2468 2473
* 2251 1
+ 809 1430
= 2475 2476
spec 1457 81 1458
spec 2477 45 2478
subst 2459 2460 1872 2474 2479
refl 2456
law 2481
subst 2458 2451 1872 2480 2482
+ 1 2453
= 2454 2484
refl 2452
law 2486
subst 2485 1388 237 1467 2487
subst 2455 2456 1873 2483 2488
* 2252 1
+ 1473 2475
= 2490 2491
spec 1480 1872 1481
spec 2492 45 2493
subst 2450 2452 1873 2489 2494
refl 2447
law 2496
subst 2449 2442 1873 2495 2497
+ 1 2444
= 2445 2499
refl 2443
law 2501
subst 2500 1385 234 1490 2502
subst 2446 2447 1874 2498 2503
* 2253 1
+ 1496 2490
= 2505 2506
spec 1502 1873 1503
spec 2507 45 2508
subst 2441 2443 1874 2504 2509
= 1705 46
refl 1669
law 2512
subst 2511 87 1874 1939 2513
subst 2438 2439 1874 2510 2514
refl 1671
law 2516
subst 2437 1669 1874 2515 2517
subst 2416 2420 2417 2435 2518
subst 2416 2417 1874 2419 2519
refl 2413
law 2521
subst 2415 1671 1874 2520 2522
+ 1 1709
= 1710 2524
= 1678 1
+ 17 238
+ 236 2527
+ 235 2528
+ 73 2529
+ 82 281
+ 264 2531
+ 263 2532
+ 74 2533
= 2534 1
+ 73 2528
+ 235 2536
+ 74 2532
+ 263 2538
= 2539 294
= 2538 1
+ 73 2527
+ 236 2542
+ 74 2531
+ 264 2544
= 2545 296
spec 889 238 895
refl 2543
law 2548
subst 2546 2542 382 2547 2549
spec 902 2527 903
subst 2541 2543 383 2550 2551
refl 2537
law 2553
subst 2540 2536 383 2552 2554
spec 911 2528 912
subst 2535 2537 384 2555 2556
= 1678 406
= 1677 1
+ 236 74
+ 235 2560
+ 96 2561
+ 264 76
+ 263 2563
+ 213 2564
= 2565 1
+ 236 238
+ 235 2567
+ 17 2568
+ 264 281
+ 263 2570
+ 82 2571
= 2572 1
+ 17 2567
+ 235 2574
+ 82 2570
+ 263 2576
= 2577 294
spec 936 238 942
refl 2575
law 2580
subst 2578 2574 2528 2579 2581
spec 949 2567 950
subst 2573 2575 2529 2582 2583
+ 76 2561
+ 17 2585
+ 112 2564
+ 82 2587
= 2588 345
= 2587 1
+ 76 2560
+ 235 2591
+ 112 2563
+ 263 2593
= 2594 294
= 2593 1
+ 236 1264
+ 264 1266
= 2598 296
refl 2597
law 2600
subst 2599 1264 238 1269 2601
spec 1797 74 1798
subst 2596 2597 2567 2602 2603
refl 2592
law 2605
subst 2595 2591 2567 2604 2606
spec 973 2560 980
subst 2590 2592 2568 2607 2608
refl 2586
law 2610
subst 2589 2585 2568 2609 2611
spec 988 2561 993
subst 2566 2586 2569 2612 2613
subst 2566 2569 2529 2584 2614
= 1677 986
= 1676 1
+ 2560 235
+ 2563 263
= 2619 1
+ 235 74
+ 236 2621
spec 1531 74 1532
+ 74 235
+ 236 2624
+ 76 263
+ 264 2626
= 2627 296
spec 657 235 658
refl 2625
law 2630
subst 2628 2624 2621 2629 2631
+ 2563 1
= 2633 479
spec 1338 74 1339
spec 2634 235 2635
subst 2620 2625 2622 2632 2636
subst 2620 2622 2561 2623 2637
+ 2560 77
+ 2563 117
= 2640 2633
refl 2639
law 2642
subst 2641 77 235 1007 2643
= 1676 1011
= 1644 1
+ 74 236
spec 657 236 658
+ 763 75
+ 761 144
= 2650 1
+ 74 75
+ 76 144
= 2653 455
refl 2652
law 2655
subst 2654 75 236 1013 2656
+ 1 144
= 2650 2658
refl 2649
law 2660
subst 2659 763 74 1067 2661
subst 2651 2652 2647 2657 2662
spec 1073 5 1079
subst 2646 2649 2647 2663 2664
subst 2646 2647 2560 2648 2665
refl 1658
law 2667
subst 2645 1657 2560 2666 2668
subst 2617 2639 2618 2644 2669
subst 2617 2618 2561 2638 2670
refl 1659
law 2672
subst 2616 1658 2561 2671 2673
subst 2559 2562 2529 2615 2674
refl 1660
law 2676
subst 2558 1659 2529 2675 2677
subst 2526 2530 384 2557 2678
refl 1673
law 2680
subst 2525 1660 384 2679 2681
subst 1711 2413 2250 2523 2682
subst 1711 2250 246 2412 2683
subst 1711 246 1712 2249 2684
subst 1711 1712 1674 1724 2685
mp 1675 1702 2686
intro 2687
+ 46 1716
+ 1705 568
= 2689 2690
= 1 1707
subst 2692 80 87 111 2081
+ 1669 1667
refl 2694
law 2695
subst 2691 87 80 2693 2696
mp 1672 2688 2697
mp 1664 1665 2698
intro 2699
mp 1655 1656 2700
intro 2701
mp 1643 111 2702
intro 2703
gen 2704
mp 91 111 2705
intro 2706
dne 2707
mp 1630 111 2708
intro 2709
gen 2710
mp 94 111 2711
intro 2712
dne 2713
intro 2714
mp 109 1619 2715
intro 2716
gen 2717
gen 2718
gen 2719
gen 2720
gen 2721
gen 2722
intro 2723
+ 82 17
* 2725 5
= 2726 1
* 1 18
* 5 2725
= 2729 1
* 1 17
+ 2731 55
* 5 82
* 5 17
+ 2733 2734
= 2735 1
+ 61 55
* 82 5
+ 2738 2734
+ 2738 1
= 2739 2740
spec 57 1 111
spec 56 5 2742
refl 2737
law 2744
subst 2741 55 50 2743 2745
+ 1 2734
= 2735 2747
spec 56 17 2742
refl 2732
law 2750
subst 2748 2731 61 2749 2751
subst 2736 2737 68 2746 2752
* 5 345
+ 2733 50
= 2754 2755
spec 65 1 111
spec 64 17 2757
spec 2756 5 2758
subst 2730 2732 68 2753 2759
* 2725 1
* 1 2725
= 2761 2762
spec 57 18 111
spec 2763 1 2764
subst 2727 2728 68 2760 2765
gen 2766
gen 2767
gen 2768
mp 72 2724 2769
intro 2770
s 1
+ 5 2772
* 17 2773
* 17 2772
+ 60 2775
= 2774 2776
imp 63 2777
all 2778
+ 1 0
* 5 2780
* 5 0
+ 50 2782
= 2781 2783
ind 63
+ 5 0
* 17 2786
= 2787 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 2791 2792
* 17 0
= 1 2794
mul0 5
law 2796
refl 2782
law 2798
subst 2795 2782 0 2797 2799
refl 2790
law 2801
subst 2793 0 2782 2800 2802
= 1 2791
add0 50
law 2805
subst 2804 2790 50 2806 2802
subst 2789 2790 2783 2803 2807
= 2787 61
add0 1
law 2810
refl 2781
law 2812
subst 2809 2780 1 2811 2813
subst 2788 50 2783 2808 2814
mp 2784 2785 2815
+ 17 6
* 82 2817
= 2818 1
* 17 9
s 18
* 82 2821
= 2822 1
+ 59 17
* 82 18
+ 2825 82
= 2826 1
+ 62 17
* 82 17
+ 2829 2738
+ 2830 82
= 2831 1
+ 61 17
+ 60 2833
+ 2738 82
+ 2829 2835
+ 2829 1
= 2836 2837
* 82 6
= 1 2839
mulS 17 1
law 2841
refl 2775
law 2843
subst 2840 2775 2833 2842 2844
refl 2834
law 2846
subst 2838 2833 2775 2845 2847
+ 2830 1
+ 2829 2740
= 2849 2850
* 81 82
+ 2852 5
+ 2853 1
+ 2852 8
= 2854 2855
all 2856
spec 23 60 111
spec 2857 61 2858
spec 2851 17 2859
subst 2832 2834 2776 2848 2860
= 2826 2066
refl 2824
law 2863
subst 2862 59 62 111 2864
subst 2827 2828 2776 2861 2865
mulS 17 8
law 2867
subst 2823 2824 2776 2866 2868
= 2818 804
addS 5 1
law 2871
refl 2774
law 2873
subst 2870 2773 9 2872 2874
subst 2819 2820 2776 2869 2875
intro 2876
gen 2877
mp 2779 2816 2878
gen 2879
gen 2880
mp 66 2771 2881
intro 2882
* 5 2772
* 2772 5
= 2884 2885
imp 56 2886
all 2887
= 568 42
ind 56
= 2782 1
* 0 5
= 1 2892
spec 43 1 111
refl 42
law 2895
subst 2893 42 0 2894 2896
mul0 1
law 2898
subst 2891 0 42 2897 2899
mp 2889 2890 2900
* 17 6
= 2902 1
+ 50 5
+ 60 17
= 2905 1
+ 55 5
* 6 17
= 1 2908
spec 53 1 111
spec 52 5 2910
refl 2885
law 2912
subst 2909 2885 2907 2911 2913
+ 1 17
= 2905 2915
refl 2904
law 2917
subst 2916 50 55 111 2918
subst 2906 2907 2885 2914 2919
mulS 5 1
law 2921
subst 2903 2904 2885 2920 2922
intro 2923
gen 2924
mp 2888 2901 2925
gen 2926
mp 58 2883 2927
intro 2928
* 6 2772
+ 2884 2772
= 2930 2931
imp 52 2932
all 2933
* 2772 0
+ 568 0
= 2935 2936
ind 52
* 6 0
= 2939 1
= 0 1
+ 2782 0
= 1 2942
add0 568
law 2944
refl 2936
law 2946
subst 2943 2936 568 2945 2947
= 1 2782
refl 568
law 2950
subst 2949 568 0 2899 2951
subst 2941 568 2936 2948 2952
mul0 2772
law 2954
subst 2940 0 2936 2953 2955
mp 2937 2938 2956
s 17
* 2958 6
= 2959 1
+ 49 6
* 2958 5
+ 2962 2958
= 2963 1
+ 51 6
+ 60 5
+ 2966 2958
= 2967 1
+ 51 5
s 2969
+ 2966 17
s 2971
= 2972 1
+ 2904 1
s 2974
+ 2905 5
s 2976
= 2977 1
+ 2904 2772
+ 2905 6
+ 1 6
= 2980 2981
= 1 2902
refl 2884
law 2984
subst 2983 2884 2904 2922 2985
refl 2979
law 2987
subst 2982 2904 2884 2986 2988
= 1 2980
addS 2904 1
law 2991
subst 2990 2979 2975 2992 2988
subst 2978 2979 2931 2989 2993
= 2972 2772
+ 2966 1
+ 2792 5
= 2996 2997
+ 2829 5
+ 2999 1
+ 2837 5
= 3000 3001
all 3002
spec 29 50 111
spec 3003 1 3004
spec 2998 5 3005
refl 2970
law 3007
subst 2995 2969 2974 3006 3008
subst 2973 2975 2931 2994 3009
addS 51 5
law 3011
subst 2968 2970 2931 3010 3012
+ 1 2958
= 2963 3014
refl 2961
law 3016
subst 3015 49 51 111 3017
subst 2964 2965 2931 3013 3018
mulS 6 1
law 3020
subst 2960 2961 2931 3019 3021
intro 3022
gen 3023
mp 2934 2957 3024
gen 3025
mp 54 2929 3026
intro 3027
* 5 45
= 3029 1
+ 568 1
+ 2782 5
= 3032 1
spec 3 1 111
= 3032 13
refl 3031
law 3036
subst 3035 568 0 2899 3037
subst 3033 2 1 3034 3038
mulS 1 0
law 3040
subst 3030 3031 1 3039 3041
gen 3042
mp 48 3028 3043
intro 3044
* 0 2772
= 3046 0
imp 43 3047
all 3048
* 0 0
= 3050 0
ind 43
mul0 0
law 3053
mp 3051 3052 3054
* 0 6
= 3056 1
+ 42 0
+ 2892 0
= 3059 1
add0 42
law 3061
subst 3060 42 0 111 3062
mulS 0 1
law 3064
subst 3057 3058 0 3063 3065
intro 3066
gen 3067
mp 3049 3055 3068
mp 44 3045 3069
intro 3070
+ 17 2772
= 3072 2773
imp 3073 37
imp 38 3074
all 3075
= 2786 2780
= 5 1
imp 3077 3078
ind 38
= 17 1
+ 17 0
= 3082 1
subst 3083 2780 1 2811 111
= 1 3082
add0 5
law 3086
refl 2786
law 3088
subst 3085 2786 5 3087 3089
subst 3081 2786 1 3084 3090
intro 3091
mp 3079 3080 3092
s 25
= 3094 9
inj 25 8
law 3096
+ 82 5
s 3098
= 3099 1
+ 82 6
= 3101 1
subst 3102 2773 9 2872 111
= 1 3101
addS 17 1
law 3105
refl 3072
law 3107
subst 3104 3072 3094 3106 3108
subst 3100 3072 9 3103 3109
mp 3095 3097 3110
mp 36 111 3111
intro 3112
intro 3113
gen 3114
mp 3076 3093 3115
gen 3116
gen 3117
mp 41 3071 3118
intro 3119
+ 82 18
= 3121 1
+ 2725 5
= 3123 1
+ 5 17
+ 3125 1
+ 17 82
+ 3127 1
+ 17 345
= 3128 3129
+ 3098 1
+ 82 8
= 3131 3132
all 3133
spec 23 5 111
spec 3134 17 3135
spec 3130 1 3136
= 3123 13
spec 2067 5 2068
refl 19
law 3140
subst 3138 18 3125 3139 3141
subst 3124 3126 31 3137 3142
= 1 3123
+ 2725 1
+ 82 25
= 3145 3146
spec 991 5 992
spec 3147 1 3148
subst 3144 19 20 3149 3141
subst 3122 19 31 3143 3150
gen 3151
gen 3152
gen 3153
mp 35 3120 3154
intro 3155
+ 17 13
+ 3098 17
= 1 3158
spec 991 1 992
spec 3133 5 3160
refl 26
law 3162
subst 3159 26 3157 3161 3163
= 3121 345
= 25 2915
spec 15 5 111
spec 3166 1 3167
refl 20
law 3169
subst 3165 8 13 3168 3170
subst 3122 3157 26 3164 3171
subst 3124 20 26 3172 3149
gen 3173
gen 3174
gen 3175
mp 30 3156 3176
intro 3177
+ 18 2772
+ 17 2773
= 3179 3180
imp 21 3181
all 3182
+ 8 0
+ 5 2780
= 3184 3185
ind 21
+ 18 0
= 3188 1
= 18 25
= 1 2786
refl 2780
law 3192
subst 3191 2780 1 2811 3193
refl 8
law 3195
subst 3190 1 2780 3194 3196
add0 8
law 3198
subst 3189 8 3185 3197 3199
mp 3186 3187 3200
+ 2725 6
= 3202 1
s 19
s 3123
= 3205 1
s 20
s 3121
= 3208 1
+ 17 9
+ 82 2821
= 3211 345
= 1 2817
refl 2773
law 3214
subst 3213 2773 9 2872 3215
refl 3210
law 3217
subst 3212 9 2773 3216 3218
= 1 3211
addS 17 8
law 3221
subst 3220 3210 3207 3222 3218
subst 3209 3210 3180 3219 3223
= 3205 2772
refl 3204
law 3226
subst 3225 19 20 111 3227
subst 3206 3207 3180 3224 3228
addS 18 1
law 3230
subst 3203 3204 3180 3229 3231
intro 3232
gen 3233
mp 3183 3201 3234
gen 3235
gen 3236
mp 24 3178 3237
intro 3238
+ 2772 5
= 2773 3240
imp 14 3241
all 3242
= 2780 2
ind 14
= 2786 1
+ 0 5
= 1 3247
refl 2
law 3249
subst 3248 2 1 3034 3250
subst 3246 1 2 3251 2811
mp 3244 3245 3252
= 2817 1
= 2821 1
s 13
+ 6 17
= 1 3257
spec 11 1 111
spec 10 5 3259
refl 3240
law 3261
subst 3258 3240 3256 3260 3262
= 2821 2772
refl 9
law 3265
subst 3264 8 13 111 3266
subst 3255 3256 3240 3263 3267
subst 3254 9 3240 3268 2872
intro 3269
gen 3270
mp 3243 3253 3271
gen 3272
mp 16 3239 3273
intro 3274
+ 6 2772
s 2773
= 3276 3277
imp 10 3278
all 3279
+ 2772 0
s 2780
= 3281 3282
ind 10
+ 6 0
= 3285 1
= 6 2772
refl 2772
law 3288
subst 3287 1 2780 3194 3289
add0 2772
law 3291
subst 3286 2772 3282 3290 3292
mp 3283 3284 3293
+ 2958 6
= 3295 1
s 7
+ 2958 5
s 3298
= 3299 1
s 9
s 2821
= 3302 2772
refl 3301
law 3304
subst 3303 9 2773 3216 3305
= 3299 2772
refl 3297
law 3308
subst 3307 7 9 111 3309
subst 3300 3301 3277 3306 3310
addS 6 1
law 3312
subst 3296 3297 3277 3311 3313
intro 3314
gen 3315
mp 3280 3294 3316
gen 3317
mp 12 3275 3318
intro 3319
+ 0 2772
= 3321 2772
imp 3 3322
all 3323
+ 0 0
= 3325 0
ind 3
add0 0
law 3328
mp 3326 3327 3329
+ 0 6
= 3331 1
s 2
s 3247
= 3334 2772
refl 3333
law 3336
subst 3335 2 1 111 3337
addS 0 1
law 3339
subst 3332 3333 2772 3338 3340
intro 3341
gen 3342
mp 3324 3330 3343
mp 4 3320 3344"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + ((n5 + n0) + ((n1 * n6) + (n0 * n7)))) = (n3 + ((n4 + n1) + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + ((n5 + n0) + ((n1 * n6) + (n0 * n7)))) = (n3 + ((n4 + n1) + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + ((n5 + n0) + ((n1 * n6) + (n0 * n7)))) = (n3 + ((n4 + n1) + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + ((n5 + n0) + ((n1 * n6) + (n0 * n7)))) = (n3 + ((n4 + n1) + ((n0 * n6) + (n1 * n7))))))))))))))) :=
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
