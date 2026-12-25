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
v n6
v n1
* 2 3
v n7
v n0
* 5 6
+ 4 7
+ 1 8
+ 0 9
v n4
v n3
* 5 3
* 2 6
+ 13 14
+ 12 15
+ 11 16
= 10 17
bot
imp 18 19
all 20
imp 21 19
imp 22 19
all 23
imp 24 19
+ 12 11
z
+ 27 8
+ 26 28
+ 1 0
+ 27 15
+ 30 31
= 29 32
imp 33 19
all 34
imp 35 19
imp 36 19
all 37
imp 38 19
imp 25 39
imp 39 25
imp 41 19
imp 40 42
imp 43 19
all 44
all 45
all 46
all 47
all 48
all 49"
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
v n3
v n4
+ 73 74
v n6
* 76 5
v n7
* 78 1
+ 77 79
+ 0 80
+ 75 81
v n5
+ 17 83
* 78 5
* 76 1
+ 85 86
+ 0 87
+ 84 88
= 82 89
bot
imp 90 91
all 92
imp 93 91
imp 94 91
all 95
imp 96 91
+ 17 80
+ 83 98
+ 73 87
+ 74 100
= 99 101
imp 102 91
all 103
imp 104 91
imp 105 91
all 106
imp 107 91
imp 97 108
imp 108 97
hyp
+ 74 83
v n8
* 113 1
+ 85 114
+ 0 115
+ 112 116
+ 73 76
* 113 5
+ 119 79
+ 0 120
+ 118 121
= 117 122
imp 123 91
all 124
imp 125 91
imp 126 91
all 127
imp 128 91
+ 83 76
v n9
* 131 1
+ 119 132
+ 0 133
+ 130 134
+ 74 78
* 131 5
+ 137 114
+ 0 138
+ 136 139
= 135 140
imp 141 91
all 142
imp 143 91
imp 144 91
all 145
imp 146 91
spec 145 1 111
+ 86 85
+ 0 149
+ 75 150
+ 79 77
+ 0 152
+ 84 153
= 151 154
spec 124 5 111
* 99 0
* 101 45
+ 157 158
* 101 0
* 99 45
+ 160 161
= 159 162
+ 151 162
+ 154 162
= 164 165
* 113 17
+ 85 167
+ 0 168
+ 112 169
+ 170 1
* 78 17
+ 119 172
+ 0 173
+ 118 174
+ 175 1
= 171 176
= 170 175
imp 177 178
* 131 73
+ 167 180
+ 0 181
+ 130 182
+ 183 1
= 184 8
= 183 5
imp 185 186
all 187
spec 40 151 111
spec 188 154 189
spec 179 162 190
mp 166 191 111
intro 192
+ 167 85
+ 74 194
+ 83 195
* 196 0
+ 172 119
+ 73 198
+ 76 199
* 200 45
+ 197 201
+ 170 202
= 203 1
+ 154 159
+ 175 202
= 176 206
* 200 0
* 196 45
+ 208 209
= 1 210
refl 159
law 212
subst 211 159 162 111 213
refl 165
law 215
subst 207 162 159 214 216
* 1 76
* 1 78
* 5 76
* 5 78
+ 73 112
+ 17 222
+ 221 223
+ 220 224
+ 219 225
+ 218 226
+ 175 210
= 1 228
= 228 1
+ 220 84
+ 219 231
+ 221 75
+ 218 233
+ 232 234
* 5 113
* 17 78
+ 237 118
+ 236 238
* 17 113
+ 240 112
+ 221 241
+ 239 242
= 243 1
+ 218 225
+ 219 245
+ 221 1
+ 236 247
+ 236 1
+ 221 249
= 248 250
* 17 131
+ 252 8
+ 252 1
+ 5 254
= 253 255
all 256
spec 34 219 111
spec 257 218 258
spec 251 225 259
+ 231 234
+ 219 261
+ 238 242
+ 236 263
= 264 249
= 263 1
+ 218 224
+ 220 267
+ 237 247
+ 237 1
+ 221 270
= 269 271
* 73 113
+ 273 8
+ 273 1
+ 5 275
= 274 276
all 277
spec 34 220 111
spec 278 218 279
spec 272 224 280
+ 84 234
+ 220 282
+ 118 242
+ 237 284
= 285 270
= 284 1
+ 221 222
+ 218 288
+ 17 289
+ 74 130
+ 240 291
+ 221 292
+ 73 293
= 294 1
+ 17 288
+ 218 296
+ 73 292
+ 221 298
= 299 247
+ 240 1
+ 73 301
+ 73 1
+ 240 303
= 302 304
+ 74 8
+ 74 1
+ 5 307
= 306 308
all 309
spec 34 17 111
spec 310 221 311
spec 305 222 312
refl 297
law 314
subst 300 296 224 313 315
+ 73 247
+ 221 303
= 317 318
spec 310 218 311
spec 319 288 320
subst 295 297 267 316 321
+ 83 234
+ 17 323
+ 76 242
+ 73 325
= 326 303
= 325 1
+ 83 233
+ 218 329
+ 76 241
+ 221 331
= 332 247
= 331 1
+ 83 75
+ 221 335
+ 76 112
+ 240 337
= 338 301
= 337 1
+ 83 74
+ 73 341
+ 76 83
+ 74 343
= 344 307
+ 76 1
+ 1 76
= 346 347
spec 15 83 111
spec 348 74 349
refl 342
law 351
subst 345 341 112 350 352
+ 76 307
+ 74 346
= 354 355
+ 78 8
+ 78 1
+ 5 358
= 357 359
all 360
spec 34 83 111
spec 361 73 362
spec 356 74 363
subst 340 342 222 353 364
refl 336
law 366
subst 339 335 222 365 367
+ 76 301
+ 240 346
= 369 370
spec 361 221 362
spec 371 75 372
subst 334 336 288 368 373
refl 330
law 375
subst 333 329 288 374 376
+ 76 247
+ 221 346
= 378 379
spec 361 218 362
spec 380 233 381
subst 328 330 289 377 382
refl 324
law 384
subst 327 323 289 383 385
+ 118 1
+ 73 346
= 387 388
+ 74 5
+ 390 1
= 391 306
all 392
spec 23 17 111
spec 393 83 394
spec 389 234 395
subst 287 324 290 386 396
subst 287 290 267 322 397
refl 283
law 399
subst 286 282 267 398 400
+ 238 1
+ 237 387
= 402 403
+ 273 5
+ 405 1
= 406 274
all 407
spec 23 220 111
spec 408 84 409
spec 404 234 410
subst 266 283 268 401 411
subst 266 268 245 281 412
refl 262
law 414
subst 265 261 245 413 415
+ 239 1
+ 236 402
= 417 418
+ 252 5
+ 420 1
= 421 253
all 422
spec 23 219 111
spec 423 231 424
spec 419 234 425
subst 244 262 246 416 426
subst 244 246 227 260 427
+ 232 159
+ 239 210
= 430 417
= 210 1
+ 0 234
spec 3 234 111
+ 0 158
+ 0 209
= 436 2
= 209 1
* 234 45
* 242 45
= 440 1
* 218 45
* 233 45
+ 442 443
* 221 45
* 241 45
+ 445 446
= 447 1
+ 218 443
+ 221 446
= 450 247
= 446 1
* 75 45
+ 445 453
* 240 45
* 112 45
+ 455 456
= 457 1
+ 221 453
+ 240 456
= 460 301
= 456 1
* 73 45
* 74 45
+ 463 464
* 83 45
+ 464 466
= 467 1
+ 73 464
+ 74 466
= 470 307
spec 47 74 111
refl 469
law 473
subst 471 464 74 472 474
+ 1 466
= 467 476
spec 47 73 111
refl 465
law 479
subst 477 463 73 478 480
subst 468 469 75 475 481
* 112 1
* 74 1
* 83 1
+ 484 485
= 483 486
+ 83 5
* 488 1
+ 485 50
= 489 490
all 491
spec 71 73 111
spec 492 74 493
spec 487 45 494
subst 462 465 75 482 495
refl 459
law 497
subst 461 453 75 496 498
+ 1 456
= 457 500
spec 47 221 111
refl 454
law 503
subst 501 445 221 502 504
subst 458 459 233 499 505
* 241 1
* 240 1
+ 508 483
= 507 509
* 73 131
+ 511 5
* 512 1
* 511 1
+ 514 50
= 513 515
all 516
spec 71 221 111
spec 517 75 518
spec 510 45 519
subst 452 454 233 506 520
refl 449
law 522
subst 451 443 233 521 523
+ 1 446
= 447 525
spec 47 218 111
refl 444
law 528
subst 526 442 218 527 529
subst 448 449 234 524 530
* 242 1
* 221 1
+ 533 507
= 532 534
+ 240 5
* 536 1
+ 508 50
= 537 538
all 539
spec 71 218 111
spec 540 233 541
spec 535 45 542
subst 441 444 234 531 543
= 209 46
= 196 1
+ 221 73
+ 218 547
+ 74 548
+ 240 74
+ 221 550
+ 83 551
= 552 1
+ 74 547
+ 218 554
+ 83 550
+ 221 556
= 557 247
= 556 1
+ 74 73
+ 221 560
+ 240 341
= 562 301
+ 83 1
+ 1 83
= 564 565
spec 15 74 111
spec 566 73 567
refl 561
law 569
subst 563 560 75 568 570
+ 83 301
+ 240 564
= 572 573
+ 76 8
+ 5 346
= 575 576
all 577
spec 34 74 111
spec 578 221 579
spec 574 73 580
subst 559 561 233 571 581
refl 555
law 583
subst 558 554 233 582 584
+ 83 247
+ 221 564
= 586 587
spec 578 218 579
spec 588 547 589
subst 553 555 234 585 590
= 196 564
= 195 1
+ 218 221
+ 73 594
+ 221 240
+ 74 596
= 597 1
+ 73 221
+ 218 599
+ 74 240
+ 221 601
= 602 247
+ 1 74
= 307 604
spec 15 73 111
spec 605 221 606
refl 600
law 608
subst 603 599 547 607 609
+ 74 247
+ 221 307
= 611 612
+ 83 8
+ 5 564
= 614 615
all 616
spec 34 73 111
spec 617 218 618
spec 613 221 619
subst 598 600 548 610 620
= 195 307
= 194 1
+ 221 218
+ 1 240
= 301 625
spec 15 221 111
spec 626 218 627
+ 221 86
+ 240 85
= 630 301
= 79 219
spec 57 76 111
spec 632 1 633
refl 629
law 635
subst 631 86 218 634 636
+ 1 85
= 194 638
* 1 113
= 114 640
spec 57 78 111
spec 641 5 642
refl 87
law 644
subst 639 85 221 643 645
subst 623 629 624 637 646
subst 623 624 594 628 647
refl 100
law 649
subst 622 87 594 648 650
subst 593 595 548 621 651
refl 101
law 653
subst 592 100 548 652 654
subst 546 549 234 591 655
refl 158
law 657
subst 545 101 234 656 658
subst 438 439 234 544 659
refl 435
law 661
subst 437 158 234 660 662
+ 1 209
= 210 664
= 208 1
* 232 0
mul0 232
law 668
* 1 0
= 208 670
= 200 1
+ 220 17
+ 219 673
+ 83 674
+ 237 73
+ 236 676
+ 76 677
= 678 1
+ 83 673
+ 219 680
+ 76 676
+ 236 682
= 683 249
= 682 1
+ 83 17
+ 220 686
+ 76 73
+ 237 688
= 689 270
spec 348 17 349
refl 687
law 692
subst 690 686 84 691 693
+ 76 270
+ 237 346
= 695 696
spec 361 220 362
spec 697 17 698
subst 685 687 231 694 699
refl 681
law 701
subst 684 680 231 700 702
+ 76 249
+ 236 346
= 704 705
spec 361 219 362
spec 706 673 707
subst 679 681 232 703 708
= 200 346
= 199 1
+ 219 220
+ 17 712
+ 236 237
+ 73 714
= 715 1
+ 17 220
+ 219 717
+ 73 237
+ 236 719
= 720 249
+ 1 73
= 303 722
spec 15 17 111
spec 723 220 724
refl 718
law 726
subst 721 717 673 725 727
+ 73 249
+ 236 303
= 729 730
spec 310 219 311
spec 731 220 732
subst 716 718 674 728 733
= 199 303
= 198 1
+ 220 219
+ 1 237
= 270 738
spec 15 220 111
spec 739 219 740
+ 220 79
+ 237 119
= 743 270
spec 641 1 642
refl 742
law 746
subst 744 79 219 745 747
+ 1 119
= 198 749
spec 632 5 633
refl 80
law 752
subst 750 77 220 751 753
subst 736 742 737 748 754
subst 736 737 712 741 755
refl 98
law 757
subst 735 80 712 756 758
subst 711 713 674 734 759
refl 99
law 761
subst 710 98 674 760 762
subst 672 675 232 709 763
refl 157
law 765
subst 671 99 232 764 766
subst 666 667 0 669 767
subst 665 157 0 768 213
subst 432 435 433 663 769
subst 432 433 234 434 770
refl 429
law 772
subst 431 159 234 771 773
+ 1 210
= 228 775
= 175 1
+ 84 712
+ 118 714
= 779 1
+ 220 83
+ 219 781
+ 17 782
+ 237 76
+ 236 784
+ 73 785
= 786 1
+ 17 781
+ 219 788
+ 73 784
+ 236 790
= 791 249
+ 73 270
+ 237 303
= 793 794
spec 310 220 311
spec 795 83 796
refl 789
law 798
subst 792 788 231 797 799
spec 731 781 732
subst 787 789 232 800 801
+ 83 712
+ 17 803
+ 76 714
+ 73 805
= 806 303
= 805 1
+ 83 220
+ 219 809
+ 76 237
+ 236 811
= 812 249
spec 348 220 349
refl 810
law 815
subst 813 809 781 814 816
spec 706 220 707
subst 808 810 782 817 818
refl 804
law 820
subst 807 803 782 819 821
spec 389 712 395
subst 780 804 783 822 823
subst 780 783 232 802 824
= 175 387
= 174 1
+ 0 712
spec 3 712 111
= 174 2
= 173 1
+ 219 77
+ 236 172
= 833 249
refl 832
law 835
subst 834 77 220 751 836
+ 1 172
= 173 838
refl 152
law 840
subst 839 79 219 745 841
subst 831 832 712 837 842
refl 153
law 844
subst 830 152 712 843 845
subst 827 828 712 829 846
refl 154
law 848
subst 826 153 712 847 849
subst 777 778 232 825 850
refl 205
law 852
subst 776 154 232 851 853
subst 230 429 235 774 854
subst 230 235 227 428 855
subst 229 205 227 856 853
+ 234 232
+ 242 239
= 859 1
+ 233 232
+ 218 861
+ 241 239
+ 221 863
= 864 247
= 863 1
+ 220 223
+ 219 867
+ 221 868
+ 73 291
+ 237 870
+ 236 871
+ 240 872
= 873 1
+ 221 867
+ 219 875
+ 240 871
+ 236 877
= 878 249
+ 240 270
+ 237 301
= 880 881
+ 511 8
+ 511 1
+ 5 884
= 883 885
all 886
spec 34 221 111
spec 887 220 888
spec 882 223 889
refl 876
law 891
subst 879 875 225 890 892
+ 240 249
+ 236 301
= 894 895
spec 887 219 888
spec 896 867 897
subst 874 876 226 893 898
+ 75 232
+ 221 900
+ 112 239
+ 240 902
= 903 301
= 902 1
+ 17 112
+ 220 906
+ 219 907
+ 73 908
+ 73 130
+ 237 910
+ 236 911
+ 74 912
= 913 1
+ 73 907
+ 219 915
+ 74 911
+ 236 917
= 918 249
= 917 1
+ 73 906
+ 220 921
+ 74 910
+ 237 923
= 924 270
+ 74 303
+ 73 307
= 926 927
spec 617 17 618
spec 928 112 929
refl 922
law 931
subst 925 921 223 930 932
+ 74 270
+ 237 307
= 934 935
spec 617 220 618
spec 936 906 937
subst 920 922 867 933 938
refl 916
law 940
subst 919 915 867 939 941
+ 74 249
+ 236 307
= 943 944
spec 617 219 618
spec 945 907 946
subst 914 916 868 942 947
+ 74 232
+ 73 949
+ 83 239
+ 74 951
= 952 307
= 951 1
+ 74 231
+ 219 955
+ 83 238
+ 236 957
= 958 249
= 957 1
+ 74 84
+ 220 961
+ 83 118
+ 237 963
= 964 270
+ 83 303
+ 73 564
= 966 967
spec 578 17 579
spec 968 83 969
refl 962
law 971
subst 965 961 906 970 972
+ 83 270
+ 237 564
= 974 975
spec 578 220 579
spec 976 84 977
subst 960 962 907 973 978
refl 956
law 980
subst 959 955 907 979 981
+ 83 249
+ 236 564
= 983 984
spec 578 219 579
spec 985 231 986
subst 954 956 908 982 987
refl 950
law 989
subst 953 949 908 988 990
+ 112 1
+ 74 564
= 992 993
+ 488 1
= 995 614
all 996
spec 23 73 111
spec 997 74 998
spec 994 232 999
subst 905 950 909 991 1000
subst 905 909 868 948 1001
refl 901
law 1003
subst 904 900 868 1002 1004
+ 241 1
+ 240 992
= 1006 1007
+ 512 1
= 1009 883
all 1010
spec 23 221 111
spec 1011 75 1012
spec 1008 232 1013
subst 866 901 869 1005 1014
subst 866 869 226 899 1015
refl 862
law 1017
subst 865 861 226 1016 1018
+ 242 1
+ 221 1006
= 1020 1021
+ 536 1
+ 240 8
= 1023 1024
all 1025
spec 23 218 111
spec 1026 233 1027
spec 1022 232 1028
subst 860 862 227 1019 1029
+ 234 162
+ 242 202
= 1032 1020
= 202 1
+ 0 232
spec 3 232 111
+ 0 161
+ 0 201
= 1038 2
= 201 1
* 232 45
* 239 45
= 1042 1
* 219 45
* 231 45
+ 1044 1045
* 236 45
* 238 45
+ 1047 1048
= 1049 1
+ 219 1045
+ 236 1048
= 1052 249
= 1048 1
* 220 45
* 84 45
+ 1055 1056
* 237 45
* 118 45
+ 1058 1059
= 1060 1
+ 220 1056
+ 237 1059
= 1063 270
= 1059 1
* 17 45
+ 1066 466
* 76 45
+ 463 1068
= 1069 1
+ 17 466
+ 73 1068
= 1072 303
spec 47 83 111
refl 1071
law 1075
subst 1073 466 83 1074 1076
+ 1 1068
= 1069 1078
spec 47 17 111
refl 1067
law 1081
subst 1079 1066 17 1080 1082
subst 1070 1071 84 1077 1083
* 118 1
* 73 1
+ 1086 86
= 1085 1087
* 390 1
+ 484 50
= 1089 1090
all 1091
spec 71 17 111
spec 1092 83 1093
spec 1088 45 1094
subst 1065 1067 84 1084 1095
refl 1062
law 1097
subst 1064 1056 84 1096 1098
+ 1 1059
= 1060 1100
spec 47 220 111
refl 1057
law 1103
subst 1101 1055 220 1102 1104
subst 1061 1062 231 1099 1105
* 238 1
* 237 1
+ 1108 1085
= 1107 1109
* 405 1
* 273 1
+ 1112 50
= 1111 1113
all 1114
spec 71 220 111
spec 1115 84 1116
spec 1110 45 1117
subst 1054 1057 231 1106 1118
refl 1051
law 1120
subst 1053 1045 231 1119 1121
+ 1 1048
= 1049 1123
spec 47 219 111
refl 1046
law 1126
subst 1124 1044 219 1125 1127
subst 1050 1051 232 1122 1128
* 239 1
* 236 1
+ 1131 1107
= 1130 1132
* 420 1
* 252 1
+ 1135 50
= 1134 1136
all 1137
spec 71 219 111
spec 1138 231 1139
spec 1133 45 1140
subst 1043 1046 232 1129 1141
= 201 46
refl 161
law 1144
subst 1143 99 232 764 1145
subst 1040 1041 232 1142 1146
refl 1037
law 1148
subst 1039 161 232 1147 1149
+ 1 201
= 202 1151
= 197 1
* 234 0
mul0 234
law 1155
= 197 670
refl 160
law 1158
subst 1157 101 234 656 1159
subst 1153 1154 0 1156 1160
refl 162
law 1162
subst 1152 160 0 1161 1163
subst 1034 1037 1035 1150 1164
subst 1034 1035 232 1036 1165
refl 1031
law 1167
subst 1033 162 232 1166 1168
+ 1 202
= 203 1170
= 170 1
+ 75 594
+ 112 596
= 1174 1
+ 221 74
+ 218 1176
+ 73 1177
+ 240 83
+ 221 1179
+ 74 1180
= 1181 1
+ 73 1176
+ 218 1183
+ 74 1179
+ 221 1185
= 1186 247
+ 74 301
+ 240 307
= 1188 1189
spec 617 221 618
spec 1190 74 1191
refl 1184
law 1193
subst 1187 1183 233 1192 1194
spec 613 1176 619
subst 1182 1184 234 1195 1196
+ 74 594
+ 73 1198
+ 83 596
+ 74 1200
= 1201 307
= 1200 1
+ 74 221
+ 218 1204
+ 83 240
+ 221 1206
= 1207 247
spec 566 221 567
refl 1205
law 1210
subst 1208 1204 1176 1209 1211
spec 588 221 589
subst 1203 1205 1177 1212 1213
refl 1199
law 1215
subst 1202 1198 1177 1214 1216
spec 994 594 999
subst 1175 1199 1178 1217 1218
subst 1175 1178 234 1197 1219
= 170 992
= 169 1
+ 0 594
spec 3 594 111
= 169 2
= 168 1
+ 218 85
+ 221 167
= 1228 247
refl 1227
law 1230
subst 1229 85 221 643 1231
+ 1 167
= 168 1233
refl 149
law 1235
subst 1234 86 218 634 1236
subst 1226 1227 594 1232 1237
refl 150
law 1239
subst 1225 149 594 1238 1240
subst 1222 1223 594 1224 1241
refl 151
law 1243
subst 1221 150 594 1242 1244
subst 1172 1173 234 1220 1245
refl 164
law 1247
subst 1171 151 234 1246 1248
subst 204 1031 858 1169 1249
subst 204 858 227 1030 1250
subst 204 227 205 857 1251
subst 204 205 165 217 1252
mp 166 193 1253
intro 1254
+ 670 209
+ 197 46
= 1256 1257
= 1 200
subst 1259 99 101 111 762
+ 160 158
refl 1261
law 1262
subst 1258 101 99 1260 1263
mp 163 1255 1264
mp 155 156 1265
intro 1266
mp 126 148 1267
intro 1268
mp 147 111 1269
intro 1270
gen 1271
mp 104 111 1272
intro 1273
dne 1274
mp 129 111 1275
intro 1276
gen 1277
mp 107 111 1278
intro 1279
dne 1280
intro 1281
mp 110 111 1282
+ 73 115
+ 76 1284
+ 74 120
+ 83 1286
= 1285 1287
imp 1288 91
all 1289
imp 1290 91
imp 1291 91
all 1292
imp 1293 91
+ 74 133
+ 78 1295
+ 83 138
+ 76 1297
= 1296 1298
imp 1299 91
all 1300
imp 1301 91
imp 1302 91
all 1303
imp 1304 91
spec 1303 1 111
+ 17 149
+ 83 1307
+ 73 152
+ 74 1309
= 1308 1310
spec 1289 5 111
* 82 0
* 89 45
+ 1313 1314
* 89 0
* 82 45
+ 1316 1317
= 1315 1318
+ 1308 1318
+ 1310 1318
= 1320 1321
+ 73 168
+ 76 1323
+ 1324 1
+ 74 173
+ 83 1326
+ 1327 1
= 1325 1328
= 1324 1327
imp 1329 1330
+ 74 181
+ 78 1332
+ 1333 1
= 1334 8
= 1333 5
imp 1335 1336
all 1337
spec 40 1308 111
spec 1338 1310 1339
spec 1331 1318 1340
mp 1322 1341 111
intro 1342
+ 0 194
+ 118 1344
* 1345 0
+ 0 198
+ 112 1347
* 1348 45
+ 1346 1349
+ 1324 1350
= 1351 1
+ 1310 1315
+ 1327 1350
= 1328 1354
* 1348 0
* 1345 45
+ 1356 1357
= 1 1358
refl 1315
law 1360
subst 1359 1315 1318 111 1361
refl 1321
law 1363
subst 1355 1318 1315 1362 1364
+ 1327 1358
= 1 1366
= 1366 1
+ 220 75
+ 219 1369
+ 221 84
+ 218 1371
+ 1370 1372
+ 237 112
+ 236 1374
+ 240 118
+ 221 1376
+ 1375 1377
= 1378 1
+ 1369 1372
+ 219 1380
+ 1374 1377
+ 236 1382
= 1383 249
= 1382 1
+ 75 1372
+ 220 1386
+ 112 1377
+ 237 1388
= 1389 270
= 1388 1
+ 221 906
+ 218 1392
+ 73 1393
+ 240 910
+ 221 1395
+ 74 1396
= 1397 1
+ 73 1392
+ 218 1399
+ 74 1395
+ 221 1401
= 1402 247
= 1401 1
+ 221 921
+ 240 923
= 1406 301
refl 1405
law 1408
subst 1407 921 223 930 1409
spec 1190 906 1191
subst 1404 1405 224 1410 1411
refl 1400
law 1413
subst 1403 1399 224 1412 1414
spec 613 1392 619
subst 1398 1400 267 1415 1416
+ 74 1372
+ 73 1418
+ 83 1377
+ 74 1420
= 1421 307
= 1420 1
+ 74 1371
+ 218 1424
+ 83 1376
+ 221 1426
= 1427 247
= 1426 1
+ 221 961
+ 240 963
= 1431 301
refl 1430
law 1433
subst 1432 961 906 970 1434
spec 574 84 580
subst 1429 1430 1392 1435 1436
refl 1425
law 1438
subst 1428 1424 1392 1437 1439
spec 588 1371 589
subst 1423 1425 1393 1440 1441
refl 1419
law 1443
subst 1422 1418 1393 1442 1444
spec 994 1372 999
subst 1391 1419 1394 1445 1446
subst 1391 1394 267 1417 1447
refl 1387
law 1449
subst 1390 1386 267 1448 1450
+ 1374 1
+ 237 992
= 1452 1453
spec 408 75 409
spec 1454 1372 1455
subst 1385 1387 268 1451 1456
subst 1385 268 245 281 1457
refl 1381
law 1459
subst 1384 1380 245 1458 1460
+ 1375 1
+ 236 1452
= 1462 1463
spec 423 1369 424
spec 1464 1372 1465
subst 1379 1381 246 1461 1466
subst 1379 246 227 260 1467
+ 1370 1315
+ 1375 1358
= 1470 1462
= 1358 1
+ 0 1372
spec 3 1372 111
+ 0 1314
+ 0 1357
= 1476 2
= 1357 1
* 1372 45
* 1377 45
= 1480 1
* 1371 45
+ 442 1482
* 1376 45
+ 445 1484
= 1485 1
+ 218 1482
+ 221 1484
= 1488 247
= 1484 1
+ 445 1056
+ 455 1059
= 1492 1
+ 221 1056
+ 240 1059
= 1495 301
refl 1494
law 1497
subst 1496 1056 84 1096 1498
= 1492 1100
refl 1491
law 1501
subst 1500 445 221 502 1502
subst 1493 1494 1371 1499 1503
* 1376 1
+ 508 1085
= 1505 1506
spec 517 84 518
spec 1507 45 1508
subst 1490 1491 1371 1504 1509
refl 1487
law 1511
subst 1489 1482 1371 1510 1512
+ 1 1484
= 1485 1514
refl 1483
law 1516
subst 1515 442 218 527 1517
subst 1486 1487 1372 1513 1518
* 1377 1
+ 533 1505
= 1520 1521
spec 540 1371 541
spec 1522 45 1523
subst 1481 1483 1372 1519 1524
= 1357 46
= 1345 1
+ 84 594
+ 118 596
= 1529 1
+ 221 83
+ 218 1531
+ 17 1532
+ 240 76
+ 221 1534
+ 73 1535
= 1536 1
+ 17 1531
+ 218 1538
+ 73 1534
+ 221 1540
= 1541 247
spec 305 83 312
refl 1539
law 1544
subst 1542 1538 1371 1543 1545
spec 319 1531 320
subst 1537 1539 1372 1546 1547
+ 83 594
+ 17 1549
+ 76 596
+ 73 1551
= 1552 303
= 1551 1
+ 83 221
+ 218 1555
+ 76 240
+ 221 1557
= 1558 247
spec 348 221 349
refl 1556
law 1561
subst 1559 1555 1531 1560 1562
spec 380 221 381
subst 1554 1556 1532 1563 1564
refl 1550
law 1566
subst 1553 1549 1532 1565 1567
spec 389 594 395
subst 1530 1550 1533 1568 1569
subst 1530 1533 1372 1548 1570
= 1345 387
= 1344 1
= 1344 2
refl 88
law 1575
subst 1574 87 594 648 1576
subst 1573 1223 594 1224 1577
refl 89
law 1579
subst 1572 88 594 1578 1580
subst 1527 1528 1372 1571 1581
refl 1314
law 1583
subst 1526 89 1372 1582 1584
subst 1478 1479 1372 1525 1585
refl 1475
law 1587
subst 1477 1314 1372 1586 1588
+ 1 1357
= 1358 1590
= 1356 1
* 1370 0
mul0 1370
law 1594
= 1356 670
= 1348 1
+ 75 712
+ 112 714
= 1599 1
+ 220 74
+ 219 1601
+ 73 1602
+ 237 83
+ 236 1604
+ 74 1605
= 1606 1
+ 73 1601
+ 219 1608
+ 74 1604
+ 236 1610
= 1611 249
spec 936 74 937
refl 1609
law 1614
subst 1612 1608 1369 1613 1615
spec 945 1601 946
subst 1607 1609 1370 1616 1617
+ 74 712
+ 73 1619
+ 83 714
+ 74 1621
= 1622 307
= 1621 1
+ 74 220
+ 219 1625
+ 83 237
+ 236 1627
= 1628 249
spec 566 220 567
refl 1626
law 1631
subst 1629 1625 1601 1630 1632
spec 985 220 986
subst 1624 1626 1602 1633 1634
refl 1620
law 1636
subst 1623 1619 1602 1635 1637
spec 994 712 999
subst 1600 1620 1603 1638 1639
subst 1600 1603 1370 1618 1640
= 1348 992
= 1347 1
= 1347 2
refl 81
law 1645
subst 1644 80 712 756 1646
subst 1643 828 712 829 1647
refl 82
law 1649
subst 1642 81 712 1648 1650
subst 1597 1598 1370 1641 1651
refl 1313
law 1653
subst 1596 82 1370 1652 1654
subst 1592 1593 0 1595 1655
subst 1591 1313 0 1656 1361
subst 1472 1475 1473 1589 1657
subst 1472 1473 1372 1474 1658
refl 1469
law 1660
subst 1471 1315 1372 1659 1661
+ 1 1358
= 1366 1663
= 1327 1
+ 220 73
+ 219 1666
+ 74 1667
+ 237 74
+ 236 1669
+ 83 1670
= 1671 1
+ 74 1666
+ 219 1673
+ 83 1669
+ 236 1675
= 1676 249
= 1675 1
+ 220 560
+ 237 341
= 1680 270
refl 1679
law 1682
subst 1681 560 75 568 1683
spec 976 73 977
subst 1678 1679 1369 1684 1685
refl 1674
law 1687
subst 1677 1673 1369 1686 1688
spec 985 1666 986
subst 1672 1674 1370 1689 1690
= 1327 564
= 1326 1
+ 73 712
+ 74 714
= 1695 1
+ 73 220
+ 219 1697
+ 74 237
+ 236 1699
= 1700 249
spec 605 220 606
refl 1698
law 1703
subst 1701 1697 1666 1702 1704
spec 945 220 946
subst 1696 1698 1667 1705 1706
= 1326 307
refl 1309
law 1709
subst 1708 152 712 843 1710
subst 1693 1694 1667 1707 1711
refl 1310
law 1713
subst 1692 1309 1667 1712 1714
subst 1665 1668 1370 1691 1715
refl 1353
law 1717
subst 1664 1310 1370 1716 1718
subst 1368 1469 1373 1662 1719
subst 1368 1373 227 1468 1720
subst 1367 1353 227 1721 1718
+ 1372 1370
+ 1377 1375
= 1724 1
+ 1371 1370
+ 218 1726
+ 1376 1375
+ 221 1728
= 1729 247
= 1728 1
+ 84 1370
+ 221 1732
+ 118 1375
+ 240 1734
= 1735 301
= 1734 1
+ 220 222
+ 219 1738
+ 17 1739
+ 237 291
+ 236 1741
+ 73 1742
= 1743 1
+ 17 1738
+ 219 1745
+ 73 1741
+ 236 1747
= 1748 249
spec 795 222 796
refl 1746
law 1751
subst 1749 1745 867 1750 1752
spec 731 1738 732
subst 1744 1746 868 1753 1754
+ 83 1370
+ 17 1756
+ 76 1375
+ 73 1758
= 1759 303
= 1758 1
+ 83 1369
+ 219 1762
+ 76 1374
+ 236 1764
= 1765 249
= 1764 1
+ 220 335
+ 237 337
= 1769 270
refl 1768
law 1771
subst 1770 335 222 365 1772
spec 697 75 698
subst 1767 1768 1738 1773 1774
refl 1763
law 1776
subst 1766 1762 1738 1775 1777
spec 706 1369 707
subst 1761 1763 1739 1778 1779
refl 1757
law 1781
subst 1760 1756 1739 1780 1782
spec 389 1370 395
subst 1737 1757 1740 1783 1784
subst 1737 1740 868 1755 1785
refl 1733
law 1787
subst 1736 1732 868 1786 1788
+ 1376 1
+ 240 387
= 1790 1791
spec 1011 84 1012
spec 1792 1370 1793
subst 1731 1733 869 1789 1794
subst 1731 869 226 899 1795
refl 1727
law 1797
subst 1730 1726 226 1796 1798
+ 1377 1
+ 221 1790
= 1800 1801
spec 1026 1371 1027
spec 1802 1370 1803
subst 1725 1727 227 1799 1804
+ 1372 1318
+ 1377 1350
= 1807 1800
= 1350 1
+ 0 1370
spec 3 1370 111
+ 0 1317
+ 0 1349
= 1813 2
= 1349 1
* 1370 45
* 1375 45
= 1817 1
* 1369 45
+ 1044 1819
* 1374 45
+ 1047 1821
= 1822 1
+ 219 1819
+ 236 1821
= 1825 249
= 1821 1
+ 1055 453
+ 1058 456
= 1829 1
+ 220 453
+ 237 456
= 1832 270
refl 1831
law 1834
subst 1833 453 75 496 1835
= 1829 500
refl 1828
law 1838
subst 1837 1055 220 1102 1839
subst 1830 1831 1369 1836 1840
* 1374 1
+ 1108 483
= 1842 1843
spec 1115 75 1116
spec 1844 45 1845
subst 1827 1828 1369 1841 1846
refl 1824
law 1848
subst 1826 1819 1369 1847 1849
+ 1 1821
= 1822 1851
refl 1820
law 1853
subst 1852 1044 219 1125 1854
subst 1823 1824 1370 1850 1855
* 1375 1
+ 1131 1842
= 1857 1858
spec 1138 1369 1139
spec 1859 45 1860
subst 1818 1820 1370 1856 1861
= 1349 46
refl 1317
law 1864
subst 1863 82 1370 1652 1865
subst 1815 1816 1370 1862 1866
refl 1812
law 1868
subst 1814 1317 1370 1867 1869
+ 1 1349
= 1350 1871
= 1346 1
* 1372 0
mul0 1372
law 1875
= 1346 670
refl 1316
law 1878
subst 1877 89 1372 1582 1879
subst 1873 1874 0 1876 1880
refl 1318
law 1882
subst 1872 1316 0 1881 1883
subst 1809 1812 1810 1870 1884
subst 1809 1810 1370 1811 1885
refl 1806
law 1887
subst 1808 1318 1370 1886 1888
+ 1 1350
= 1351 1890
= 1324 1
+ 221 17
+ 218 1893
+ 83 1894
+ 240 73
+ 221 1896
+ 76 1897
= 1898 1
+ 83 1893
+ 218 1900
+ 76 1896
+ 221 1902
= 1903 247
= 1902 1
+ 221 686
+ 240 688
= 1907 301
refl 1906
law 1909
subst 1908 686 84 691 1910
spec 371 17 372
subst 1905 1906 1371 1911 1912
refl 1901
law 1914
subst 1904 1900 1371 1913 1915
spec 380 1893 381
subst 1899 1901 1372 1916 1917
= 1324 346
= 1323 1
+ 17 594
+ 73 596
= 1922 1
+ 17 221
+ 218 1924
+ 73 240
+ 221 1926
= 1927 247
spec 723 221 724
refl 1925
law 1930
subst 1928 1924 1893 1929 1931
spec 319 221 320
subst 1923 1925 1894 1932 1933
= 1323 303
refl 1307
law 1936
subst 1935 149 594 1238 1937
subst 1920 1921 1894 1934 1938
refl 1308
law 1940
subst 1919 1307 1894 1939 1941
subst 1892 1895 1372 1918 1942
refl 1320
law 1944
subst 1891 1308 1372 1943 1945
subst 1352 1806 1723 1889 1946
subst 1352 1723 227 1805 1947
subst 1352 227 1353 1722 1948
subst 1352 1353 1321 1365 1949
mp 1322 1343 1950
intro 1951
+ 670 1357
+ 1346 46
= 1953 1954
= 1 1348
subst 1956 82 89 111 1650
+ 1316 1314
refl 1958
law 1959
subst 1955 89 82 1957 1960
mp 1319 1952 1961
mp 1311 1312 1962
intro 1963
mp 1291 1306 1964
intro 1965
mp 1305 111 1966
intro 1967
gen 1968
mp 93 111 1969
intro 1970
dne 1971
mp 1294 111 1972
intro 1973
gen 1974
mp 96 111 1975
intro 1976
dne 1977
intro 1978
mp 109 1283 1979
intro 1980
gen 1981
gen 1982
gen 1983
gen 1984
gen 1985
gen 1986
intro 1987
+ 73 17
* 1989 5
= 1990 1
* 1 18
* 5 1989
= 1993 1
* 1 17
+ 1995 55
* 5 73
* 5 17
+ 1997 1998
= 1999 1
+ 61 55
* 73 5
+ 2002 1998
+ 2002 1
= 2003 2004
spec 57 1 111
spec 56 5 2006
refl 2001
law 2008
subst 2005 55 50 2007 2009
+ 1 1998
= 1999 2011
spec 56 17 2006
refl 1996
law 2014
subst 2012 1995 61 2013 2015
subst 2000 2001 68 2010 2016
* 5 303
+ 1997 50
= 2018 2019
spec 65 1 111
spec 64 17 2021
spec 2020 5 2022
subst 1994 1996 68 2017 2023
* 1989 1
* 1 1989
= 2025 2026
spec 57 18 111
spec 2027 1 2028
subst 1991 1992 68 2024 2029
gen 2030
gen 2031
gen 2032
mp 72 1988 2033
intro 2034
s 1
+ 5 2036
* 17 2037
* 17 2036
+ 60 2039
= 2038 2040
imp 63 2041
all 2042
+ 1 0
* 5 2044
* 5 0
+ 50 2046
= 2045 2047
ind 63
+ 5 0
* 17 2050
= 2051 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 2055 2056
* 17 0
= 1 2058
mul0 5
law 2060
refl 2046
law 2062
subst 2059 2046 0 2061 2063
refl 2054
law 2065
subst 2057 0 2046 2064 2066
= 1 2055
add0 50
law 2069
subst 2068 2054 50 2070 2066
subst 2053 2054 2047 2067 2071
= 2051 61
add0 1
law 2074
refl 2045
law 2076
subst 2073 2044 1 2075 2077
subst 2052 50 2047 2072 2078
mp 2048 2049 2079
+ 17 6
* 73 2081
= 2082 1
* 17 9
s 18
* 73 2085
= 2086 1
+ 59 17
* 73 18
+ 2089 73
= 2090 1
+ 62 17
* 73 17
+ 2093 2002
+ 2094 73
= 2095 1
+ 61 17
+ 60 2097
+ 2002 73
+ 2093 2099
+ 2093 1
= 2100 2101
* 73 6
= 1 2103
mulS 17 1
law 2105
refl 2039
law 2107
subst 2104 2039 2097 2106 2108
refl 2098
law 2110
subst 2102 2097 2039 2109 2111
+ 2094 1
+ 2093 2004
= 2113 2114
* 74 73
+ 2116 5
+ 2117 1
+ 2116 8
= 2118 2119
all 2120
spec 23 60 111
spec 2121 61 2122
spec 2115 17 2123
subst 2096 2098 2040 2112 2124
= 2090 722
refl 2088
law 2127
subst 2126 59 62 111 2128
subst 2091 2092 2040 2125 2129
mulS 17 8
law 2131
subst 2087 2088 2040 2130 2132
= 2082 1086
addS 5 1
law 2135
refl 2038
law 2137
subst 2134 2037 9 2136 2138
subst 2083 2084 2040 2133 2139
intro 2140
gen 2141
mp 2043 2080 2142
gen 2143
gen 2144
mp 66 2035 2145
intro 2146
* 5 2036
* 2036 5
= 2148 2149
imp 56 2150
all 2151
= 670 42
ind 56
= 2046 1
* 0 5
= 1 2156
spec 43 1 111
refl 42
law 2159
subst 2157 42 0 2158 2160
mul0 1
law 2162
subst 2155 0 42 2161 2163
mp 2153 2154 2164
* 17 6
= 2166 1
+ 50 5
+ 60 17
= 2169 1
+ 55 5
* 6 17
= 1 2172
spec 53 1 111
spec 52 5 2174
refl 2149
law 2176
subst 2173 2149 2171 2175 2177
+ 1 17
= 2169 2179
refl 2168
law 2181
subst 2180 50 55 111 2182
subst 2170 2171 2149 2178 2183
mulS 5 1
law 2185
subst 2167 2168 2149 2184 2186
intro 2187
gen 2188
mp 2152 2165 2189
gen 2190
mp 58 2147 2191
intro 2192
* 6 2036
+ 2148 2036
= 2194 2195
imp 52 2196
all 2197
* 2036 0
+ 670 0
= 2199 2200
ind 52
* 6 0
= 2203 1
= 0 1
+ 2046 0
= 1 2206
add0 670
law 2208
refl 2200
law 2210
subst 2207 2200 670 2209 2211
= 1 2046
refl 670
law 2214
subst 2213 670 0 2163 2215
subst 2205 670 2200 2212 2216
mul0 2036
law 2218
subst 2204 0 2200 2217 2219
mp 2201 2202 2220
s 17
* 2222 6
= 2223 1
+ 49 6
* 2222 5
+ 2226 2222
= 2227 1
+ 51 6
+ 60 5
+ 2230 2222
= 2231 1
+ 51 5
s 2233
+ 2230 17
s 2235
= 2236 1
+ 2168 1
s 2238
+ 2169 5
s 2240
= 2241 1
+ 2168 2036
+ 2169 6
+ 1 6
= 2244 2245
= 1 2166
refl 2148
law 2248
subst 2247 2148 2168 2186 2249
refl 2243
law 2251
subst 2246 2168 2148 2250 2252
= 1 2244
addS 2168 1
law 2255
subst 2254 2243 2239 2256 2252
subst 2242 2243 2195 2253 2257
= 2236 2036
+ 2230 1
+ 2056 5
= 2260 2261
+ 2093 5
+ 2263 1
+ 2101 5
= 2264 2265
all 2266
spec 29 50 111
spec 2267 1 2268
spec 2262 5 2269
refl 2234
law 2271
subst 2259 2233 2238 2270 2272
subst 2237 2239 2195 2258 2273
addS 51 5
law 2275
subst 2232 2234 2195 2274 2276
+ 1 2222
= 2227 2278
refl 2225
law 2280
subst 2279 49 51 111 2281
subst 2228 2229 2195 2277 2282
mulS 6 1
law 2284
subst 2224 2225 2195 2283 2285
intro 2286
gen 2287
mp 2198 2221 2288
gen 2289
mp 54 2193 2290
intro 2291
* 5 45
= 2293 1
+ 670 1
+ 2046 5
= 2296 1
spec 3 1 111
= 2296 13
refl 2295
law 2300
subst 2299 670 0 2163 2301
subst 2297 2 1 2298 2302
mulS 1 0
law 2304
subst 2294 2295 1 2303 2305
gen 2306
mp 48 2292 2307
intro 2308
* 0 2036
= 2310 0
imp 43 2311
all 2312
* 0 0
= 2314 0
ind 43
mul0 0
law 2317
mp 2315 2316 2318
* 0 6
= 2320 1
+ 42 0
+ 2156 0
= 2323 1
add0 42
law 2325
subst 2324 42 0 111 2326
mulS 0 1
law 2328
subst 2321 2322 0 2327 2329
intro 2330
gen 2331
mp 2313 2319 2332
mp 44 2309 2333
intro 2334
+ 17 2036
= 2336 2037
imp 2337 37
imp 38 2338
all 2339
= 2050 2044
= 5 1
imp 2341 2342
ind 38
= 17 1
+ 17 0
= 2346 1
subst 2347 2044 1 2075 111
= 1 2346
add0 5
law 2350
refl 2050
law 2352
subst 2349 2050 5 2351 2353
subst 2345 2050 1 2348 2354
intro 2355
mp 2343 2344 2356
s 25
= 2358 9
inj 25 8
law 2360
+ 73 5
s 2362
= 2363 1
+ 73 6
= 2365 1
subst 2366 2037 9 2136 111
= 1 2365
addS 17 1
law 2369
refl 2336
law 2371
subst 2368 2336 2358 2370 2372
subst 2364 2336 9 2367 2373
mp 2359 2361 2374
mp 36 111 2375
intro 2376
intro 2377
gen 2378
mp 2340 2357 2379
gen 2380
gen 2381
mp 41 2335 2382
intro 2383
+ 73 18
= 2385 1
+ 1989 5
= 2387 1
+ 5 17
+ 2389 1
+ 17 73
+ 2391 1
+ 17 303
= 2392 2393
+ 2362 1
+ 73 8
= 2395 2396
all 2397
spec 23 5 111
spec 2398 17 2399
spec 2394 1 2400
= 2387 13
spec 723 5 724
refl 19
law 2404
subst 2402 18 2389 2403 2405
subst 2388 2390 31 2401 2406
= 1 2387
+ 1989 1
+ 73 25
= 2409 2410
spec 393 5 394
spec 2411 1 2412
subst 2408 19 20 2413 2405
subst 2386 19 31 2407 2414
gen 2415
gen 2416
gen 2417
mp 35 2384 2418
intro 2419
+ 17 13
+ 2362 17
= 1 2422
spec 393 1 394
spec 2397 5 2424
refl 26
law 2426
subst 2423 26 2421 2425 2427
= 2385 303
= 25 2179
spec 15 5 111
spec 2430 1 2431
refl 20
law 2433
subst 2429 8 13 2432 2434
subst 2386 2421 26 2428 2435
subst 2388 20 26 2436 2413
gen 2437
gen 2438
gen 2439
mp 30 2420 2440
intro 2441
+ 18 2036
+ 17 2037
= 2443 2444
imp 21 2445
all 2446
+ 8 0
+ 5 2044
= 2448 2449
ind 21
+ 18 0
= 2452 1
= 18 25
= 1 2050
refl 2044
law 2456
subst 2455 2044 1 2075 2457
refl 8
law 2459
subst 2454 1 2044 2458 2460
add0 8
law 2462
subst 2453 8 2449 2461 2463
mp 2450 2451 2464
+ 1989 6
= 2466 1
s 19
s 2387
= 2469 1
s 20
s 2385
= 2472 1
+ 17 9
+ 73 2085
= 2475 303
= 1 2081
refl 2037
law 2478
subst 2477 2037 9 2136 2479
refl 2474
law 2481
subst 2476 9 2037 2480 2482
= 1 2475
addS 17 8
law 2485
subst 2484 2474 2471 2486 2482
subst 2473 2474 2444 2483 2487
= 2469 2036
refl 2468
law 2490
subst 2489 19 20 111 2491
subst 2470 2471 2444 2488 2492
addS 18 1
law 2494
subst 2467 2468 2444 2493 2495
intro 2496
gen 2497
mp 2447 2465 2498
gen 2499
gen 2500
mp 24 2442 2501
intro 2502
+ 2036 5
= 2037 2504
imp 14 2505
all 2506
= 2044 2
ind 14
= 2050 1
+ 0 5
= 1 2511
refl 2
law 2513
subst 2512 2 1 2298 2514
subst 2510 1 2 2515 2075
mp 2508 2509 2516
= 2081 1
= 2085 1
s 13
+ 6 17
= 1 2521
spec 11 1 111
spec 10 5 2523
refl 2504
law 2525
subst 2522 2504 2520 2524 2526
= 2085 2036
refl 9
law 2529
subst 2528 8 13 111 2530
subst 2519 2520 2504 2527 2531
subst 2518 9 2504 2532 2136
intro 2533
gen 2534
mp 2507 2517 2535
gen 2536
mp 16 2503 2537
intro 2538
+ 6 2036
s 2037
= 2540 2541
imp 10 2542
all 2543
+ 2036 0
s 2044
= 2545 2546
ind 10
+ 6 0
= 2549 1
= 6 2036
refl 2036
law 2552
subst 2551 1 2044 2458 2553
add0 2036
law 2555
subst 2550 2036 2546 2554 2556
mp 2547 2548 2557
+ 2222 6
= 2559 1
s 7
+ 2222 5
s 2562
= 2563 1
s 9
s 2085
= 2566 2036
refl 2565
law 2568
subst 2567 9 2037 2480 2569
= 2563 2036
refl 2561
law 2572
subst 2571 7 9 111 2573
subst 2564 2565 2541 2570 2574
addS 6 1
law 2576
subst 2560 2561 2541 2575 2577
intro 2578
gen 2579
mp 2544 2558 2580
gen 2581
mp 12 2539 2582
intro 2583
+ 0 2036
= 2585 2036
imp 3 2586
all 2587
+ 0 0
= 2589 0
ind 3
add0 0
law 2592
mp 2590 2591 2593
+ 0 6
= 2595 1
s 2
s 2511
= 2598 2036
refl 2597
law 2600
subst 2599 2 1 111 2601
addS 0 1
law 2603
subst 2596 2597 2036 2602 2604
intro 2605
gen 2606
mp 2588 2594 2607
mp 4 2584 2608"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((n4 + n3) + (0 + ((n1 * n6) + (n0 * n7)))) = ((n5 + n2) + (0 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, ((((n4 + n3) + (0 + ((n1 * n6) + (n0 * n7)))) = ((n5 + n2) + (0 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, (((n4 + n3) + (0 + ((n1 * n6) + (n0 * n7)))) = ((n5 + n2) + (0 + ((n0 * n6) + (n1 * n7)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((n4 + n3) + (0 + ((n1 * n6) + (n0 * n7)))) = ((n5 + n2) + (0 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))))))))))))) :=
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
