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
+ 11 8
+ 12 26
+ 0 15
+ 1 28
= 27 29
imp 30 19
all 31
imp 32 19
imp 33 19
all 34
imp 35 19
imp 25 36
imp 36 25
imp 38 19
imp 37 39
imp 40 19
all 41
all 42
all 43
all 44
all 45
all 46"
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
v n6
* 75 5
v n7
* 77 1
+ 76 78
+ 74 79
+ 73 80
v n5
* 77 5
* 75 1
+ 83 84
+ 82 85
+ 17 86
= 81 87
bot
imp 88 89
all 90
imp 91 89
imp 92 89
all 93
imp 94 89
+ 17 79
+ 82 96
+ 73 85
+ 74 98
= 97 99
imp 100 89
all 101
imp 102 89
imp 103 89
all 104
imp 105 89
imp 95 106
imp 106 95
hyp
v n8
* 110 1
+ 83 111
+ 82 112
+ 74 113
* 110 5
+ 115 78
+ 75 116
+ 73 117
= 114 118
imp 119 89
all 120
imp 121 89
imp 122 89
all 123
imp 124 89
v n9
* 126 1
+ 115 127
+ 75 128
+ 82 129
* 126 5
+ 131 111
+ 77 132
+ 74 133
= 130 134
imp 135 89
all 136
imp 137 89
imp 138 89
all 139
imp 140 89
spec 139 1 109
+ 84 83
+ 74 143
+ 73 144
+ 78 76
+ 82 146
+ 17 147
= 145 148
spec 120 5 109
* 97 0
* 99 45
+ 151 152
* 99 0
* 97 45
+ 154 155
= 153 156
+ 145 156
+ 148 156
= 158 159
* 110 17
+ 83 161
+ 82 162
+ 74 163
+ 164 1
* 77 17
+ 115 166
+ 75 167
+ 73 168
+ 169 1
= 165 170
= 164 169
imp 171 172
* 126 73
+ 161 174
+ 75 175
+ 82 176
+ 177 1
= 178 8
= 177 5
imp 179 180
all 181
spec 40 145 109
spec 182 148 183
spec 173 156 184
mp 160 185 109
intro 186
+ 161 83
+ 74 188
+ 82 189
* 190 0
+ 166 115
+ 73 192
+ 75 193
* 194 45
+ 191 195
+ 164 196
= 197 1
+ 148 153
+ 169 196
= 170 200
* 194 0
* 190 45
+ 202 203
= 1 204
refl 153
law 206
subst 205 153 156 109 207
refl 159
law 209
subst 201 156 153 208 210
* 1 75
* 1 77
* 5 75
* 5 77
+ 74 82
+ 73 216
+ 17 217
+ 215 218
+ 214 219
+ 213 220
+ 212 221
+ 169 204
= 1 223
= 223 1
+ 17 82
+ 214 226
+ 213 227
+ 73 74
+ 215 229
+ 212 230
+ 228 231
* 5 110
* 17 77
+ 73 75
+ 234 235
+ 233 236
* 17 110
+ 238 216
+ 215 239
+ 237 240
= 241 1
+ 212 220
+ 213 243
+ 215 1
+ 233 245
+ 233 1
+ 215 247
= 246 248
* 17 126
+ 250 8
+ 250 1
+ 5 252
= 251 253
all 254
spec 34 213 109
spec 255 212 256
spec 249 220 257
+ 227 231
+ 213 259
+ 236 240
+ 233 261
= 262 247
= 261 1
+ 212 219
+ 214 265
+ 234 245
+ 234 1
+ 215 268
= 267 269
* 73 110
+ 271 8
+ 271 1
+ 5 273
= 272 274
all 275
spec 34 214 109
spec 276 212 277
spec 270 219 278
+ 226 231
+ 214 280
+ 235 240
+ 234 282
= 283 268
= 282 1
+ 215 217
+ 212 286
+ 17 287
+ 82 75
+ 74 289
+ 238 290
+ 215 291
+ 73 292
= 293 1
+ 17 286
+ 212 295
+ 73 291
+ 215 297
= 298 245
+ 238 1
+ 73 300
+ 73 1
+ 238 302
= 301 303
+ 74 8
+ 74 1
+ 5 306
= 305 307
all 308
spec 34 17 109
spec 309 215 310
spec 304 217 311
refl 296
law 313
subst 299 295 219 312 314
+ 73 245
+ 215 302
= 316 317
spec 309 212 310
spec 318 286 319
subst 294 296 265 315 320
+ 82 231
+ 17 322
+ 75 240
+ 73 324
= 325 302
= 324 1
+ 82 230
+ 212 328
+ 75 239
+ 215 330
= 331 245
= 330 1
+ 82 229
+ 215 334
+ 75 216
+ 238 336
= 337 300
= 336 1
+ 82 74
+ 73 340
+ 75 82
+ 74 342
= 343 306
+ 75 1
+ 1 75
= 345 346
spec 15 82 109
spec 347 74 348
refl 341
law 350
subst 344 340 216 349 351
+ 75 306
+ 74 345
= 353 354
+ 77 8
+ 77 1
+ 5 357
= 356 358
all 359
spec 34 82 109
spec 360 73 361
spec 355 74 362
subst 339 341 217 352 363
refl 335
law 365
subst 338 334 217 364 366
+ 75 300
+ 238 345
= 368 369
spec 360 215 361
spec 370 229 371
subst 333 335 286 367 372
refl 329
law 374
subst 332 328 286 373 375
+ 75 245
+ 215 345
= 377 378
spec 360 212 361
spec 379 230 380
subst 327 329 287 376 381
refl 323
law 383
subst 326 322 287 382 384
+ 235 1
+ 73 345
= 386 387
+ 74 5
+ 389 1
= 390 305
all 391
spec 23 17 109
spec 392 82 393
spec 388 231 394
subst 285 323 288 385 395
subst 285 288 265 321 396
refl 281
law 398
subst 284 280 265 397 399
+ 236 1
+ 234 386
= 401 402
+ 271 5
+ 404 1
= 405 272
all 406
spec 23 214 109
spec 407 226 408
spec 403 231 409
subst 264 281 266 400 410
subst 264 266 243 279 411
refl 260
law 413
subst 263 259 243 412 414
+ 237 1
+ 233 401
= 416 417
+ 250 5
+ 419 1
= 420 251
all 421
spec 23 213 109
spec 422 227 423
spec 418 231 424
subst 242 260 244 415 425
subst 242 244 222 258 426
+ 228 153
+ 237 204
= 429 416
= 204 1
+ 0 231
spec 3 231 109
+ 0 152
+ 0 203
= 435 2
= 203 1
* 231 45
* 240 45
= 439 1
* 212 45
* 230 45
+ 441 442
* 215 45
* 239 45
+ 444 445
= 446 1
+ 212 442
+ 215 445
= 449 245
= 445 1
* 229 45
+ 444 452
* 238 45
* 216 45
+ 454 455
= 456 1
+ 215 452
+ 238 455
= 459 300
= 455 1
* 73 45
* 74 45
+ 462 463
* 82 45
+ 463 465
= 466 1
+ 73 463
+ 74 465
= 469 306
spec 47 74 109
refl 468
law 472
subst 470 463 74 471 473
+ 1 465
= 466 475
spec 47 73 109
refl 464
law 478
subst 476 462 73 477 479
subst 467 468 229 474 480
* 216 1
* 74 1
* 82 1
+ 483 484
= 482 485
+ 82 5
* 487 1
+ 484 50
= 488 489
all 490
spec 71 73 109
spec 491 74 492
spec 486 45 493
subst 461 464 229 481 494
refl 458
law 496
subst 460 452 229 495 497
+ 1 455
= 456 499
spec 47 215 109
refl 453
law 502
subst 500 444 215 501 503
subst 457 458 230 498 504
* 239 1
* 238 1
+ 507 482
= 506 508
* 73 126
+ 510 5
* 511 1
* 510 1
+ 513 50
= 512 514
all 515
spec 71 215 109
spec 516 229 517
spec 509 45 518
subst 451 453 230 505 519
refl 448
law 521
subst 450 442 230 520 522
+ 1 445
= 446 524
spec 47 212 109
refl 443
law 527
subst 525 441 212 526 528
subst 447 448 231 523 529
* 240 1
* 215 1
+ 532 506
= 531 533
+ 238 5
* 535 1
+ 507 50
= 536 537
all 538
spec 71 212 109
spec 539 230 540
spec 534 45 541
subst 440 443 231 530 542
= 203 46
= 190 1
+ 215 73
+ 212 546
+ 74 547
+ 238 74
+ 215 549
+ 82 550
= 551 1
+ 74 546
+ 212 553
+ 82 549
+ 215 555
= 556 245
= 555 1
+ 74 73
+ 215 559
+ 238 340
= 561 300
+ 82 1
+ 1 82
= 563 564
spec 15 74 109
spec 565 73 566
refl 560
law 568
subst 562 559 229 567 569
+ 82 300
+ 238 563
= 571 572
+ 75 8
+ 5 345
= 574 575
all 576
spec 34 74 109
spec 577 215 578
spec 573 73 579
subst 558 560 230 570 580
refl 554
law 582
subst 557 553 230 581 583
+ 82 245
+ 215 563
= 585 586
spec 577 212 578
spec 587 546 588
subst 552 554 231 584 589
= 190 563
= 189 1
+ 212 215
+ 73 593
+ 215 238
+ 74 595
= 596 1
+ 73 215
+ 212 598
+ 74 238
+ 215 600
= 601 245
+ 1 74
= 306 603
spec 15 73 109
spec 604 215 605
refl 599
law 607
subst 602 598 546 606 608
+ 74 245
+ 215 306
= 610 611
+ 82 8
+ 5 563
= 613 614
all 615
spec 34 73 109
spec 616 212 617
spec 612 215 618
subst 597 599 547 609 619
= 189 306
= 188 1
+ 215 212
+ 1 238
= 300 624
spec 15 215 109
spec 625 212 626
+ 215 84
+ 238 83
= 629 300
= 78 213
spec 57 75 109
spec 631 1 632
refl 628
law 634
subst 630 84 212 633 635
+ 1 83
= 188 637
* 1 110
= 111 639
spec 57 77 109
spec 640 5 641
refl 85
law 643
subst 638 83 215 642 644
subst 622 628 623 636 645
subst 622 623 593 627 646
refl 98
law 648
subst 621 85 593 647 649
subst 592 594 547 620 650
refl 99
law 652
subst 591 98 547 651 653
subst 545 548 231 590 654
refl 152
law 656
subst 544 99 231 655 657
subst 437 438 231 543 658
refl 434
law 660
subst 436 152 231 659 661
+ 1 203
= 204 663
= 202 1
* 228 0
mul0 228
law 667
* 1 0
= 202 669
= 194 1
+ 214 17
+ 213 672
+ 82 673
+ 234 73
+ 233 675
+ 75 676
= 677 1
+ 82 672
+ 213 679
+ 75 675
+ 233 681
= 682 247
= 681 1
+ 82 17
+ 214 685
+ 75 73
+ 234 687
= 688 268
spec 347 17 348
refl 686
law 691
subst 689 685 226 690 692
+ 75 268
+ 234 345
= 694 695
spec 360 214 361
spec 696 17 697
subst 684 686 227 693 698
refl 680
law 700
subst 683 679 227 699 701
+ 75 247
+ 233 345
= 703 704
spec 360 213 361
spec 705 672 706
subst 678 680 228 702 707
= 194 345
= 193 1
+ 213 214
+ 17 711
+ 233 234
+ 73 713
= 714 1
+ 17 214
+ 213 716
+ 73 234
+ 233 718
= 719 247
+ 1 73
= 302 721
spec 15 17 109
spec 722 214 723
refl 717
law 725
subst 720 716 672 724 726
+ 73 247
+ 233 302
= 728 729
spec 309 213 310
spec 730 214 731
subst 715 717 673 727 732
= 193 302
= 192 1
+ 214 213
+ 1 234
= 268 737
spec 15 214 109
spec 738 213 739
+ 214 78
+ 234 115
= 742 268
spec 640 1 641
refl 741
law 745
subst 743 78 213 744 746
+ 1 115
= 192 748
spec 631 5 632
refl 79
law 751
subst 749 76 214 750 752
subst 735 741 736 747 753
subst 735 736 711 740 754
refl 96
law 756
subst 734 79 711 755 757
subst 710 712 673 733 758
refl 97
law 760
subst 709 96 673 759 761
subst 671 674 228 708 762
refl 151
law 764
subst 670 97 228 763 765
subst 665 666 0 668 766
subst 664 151 0 767 207
subst 431 434 432 662 768
subst 431 432 231 433 769
refl 428
law 771
subst 430 153 231 770 772
+ 1 204
= 223 774
= 169 1
+ 214 82
+ 213 777
+ 17 778
+ 234 75
+ 233 780
+ 73 781
= 782 1
+ 17 777
+ 213 784
+ 73 780
+ 233 786
= 787 247
+ 73 268
+ 234 302
= 789 790
spec 309 214 310
spec 791 82 792
refl 785
law 794
subst 788 784 227 793 795
spec 730 777 731
subst 783 785 228 796 797
= 169 302
= 168 1
+ 82 711
+ 75 713
= 802 1
+ 82 214
+ 213 804
+ 75 234
+ 233 806
= 807 247
spec 347 214 348
refl 805
law 810
subst 808 804 777 809 811
spec 705 214 706
subst 803 805 778 812 813
= 168 345
= 167 1
+ 213 76
+ 233 166
= 818 247
refl 817
law 820
subst 819 76 214 750 821
+ 1 166
= 167 823
refl 146
law 825
subst 824 78 213 744 826
subst 816 817 711 822 827
refl 147
law 829
subst 815 146 711 828 830
subst 800 801 778 814 831
refl 148
law 833
subst 799 147 778 832 834
subst 776 779 228 798 835
refl 199
law 837
subst 775 148 228 836 838
subst 225 428 232 773 839
subst 225 232 222 427 840
subst 224 199 222 841 838
+ 231 228
+ 240 237
= 844 1
+ 230 228
+ 212 846
+ 239 237
+ 215 848
= 849 245
= 848 1
+ 214 218
+ 213 852
+ 215 853
+ 73 290
+ 234 855
+ 233 856
+ 238 857
= 858 1
+ 215 852
+ 213 860
+ 238 856
+ 233 862
= 863 247
+ 238 268
+ 234 300
= 865 866
+ 510 8
+ 510 1
+ 5 869
= 868 870
all 871
spec 34 215 109
spec 872 214 873
spec 867 218 874
refl 861
law 876
subst 864 860 220 875 877
+ 238 247
+ 233 300
= 879 880
spec 872 213 873
spec 881 852 882
subst 859 861 221 878 883
+ 229 228
+ 215 885
+ 216 237
+ 238 887
= 888 300
= 887 1
+ 17 216
+ 214 891
+ 213 892
+ 73 893
+ 73 289
+ 234 895
+ 233 896
+ 74 897
= 898 1
+ 73 892
+ 213 900
+ 74 896
+ 233 902
= 903 247
= 902 1
+ 73 891
+ 214 906
+ 74 895
+ 234 908
= 909 268
+ 74 302
+ 73 306
= 911 912
spec 616 17 617
spec 913 216 914
refl 907
law 916
subst 910 906 218 915 917
+ 74 268
+ 234 306
= 919 920
spec 616 214 617
spec 921 891 922
subst 905 907 852 918 923
refl 901
law 925
subst 904 900 852 924 926
+ 74 247
+ 233 306
= 928 929
spec 616 213 617
spec 930 892 931
subst 899 901 853 927 932
+ 74 228
+ 73 934
+ 82 237
+ 74 936
= 937 306
= 936 1
+ 74 227
+ 213 940
+ 82 236
+ 233 942
= 943 247
= 942 1
+ 74 226
+ 214 946
+ 82 235
+ 234 948
= 949 268
+ 82 302
+ 73 563
= 951 952
spec 577 17 578
spec 953 82 954
refl 947
law 956
subst 950 946 891 955 957
+ 82 268
+ 234 563
= 959 960
spec 577 214 578
spec 961 226 962
subst 945 947 892 958 963
refl 941
law 965
subst 944 940 892 964 966
+ 82 247
+ 233 563
= 968 969
spec 577 213 578
spec 970 227 971
subst 939 941 893 967 972
refl 935
law 974
subst 938 934 893 973 975
+ 216 1
+ 74 563
= 977 978
+ 487 1
= 980 613
all 981
spec 23 73 109
spec 982 74 983
spec 979 228 984
subst 890 935 894 976 985
subst 890 894 853 933 986
refl 886
law 988
subst 889 885 853 987 989
+ 239 1
+ 238 977
= 991 992
+ 511 1
= 994 868
all 995
spec 23 215 109
spec 996 229 997
spec 993 228 998
subst 851 886 854 990 999
subst 851 854 221 884 1000
refl 847
law 1002
subst 850 846 221 1001 1003
+ 240 1
+ 215 991
= 1005 1006
+ 535 1
+ 238 8
= 1008 1009
all 1010
spec 23 212 109
spec 1011 230 1012
spec 1007 228 1013
subst 845 847 222 1004 1014
+ 231 156
+ 240 196
= 1017 1005
= 196 1
+ 0 228
spec 3 228 109
+ 0 155
+ 0 195
= 1023 2
= 195 1
* 228 45
* 237 45
= 1027 1
* 213 45
* 227 45
+ 1029 1030
* 233 45
* 236 45
+ 1032 1033
= 1034 1
+ 213 1030
+ 233 1033
= 1037 247
= 1033 1
* 214 45
* 226 45
+ 1040 1041
* 234 45
* 235 45
+ 1043 1044
= 1045 1
+ 214 1041
+ 234 1044
= 1048 268
= 1044 1
* 17 45
+ 1051 465
* 75 45
+ 462 1053
= 1054 1
+ 17 465
+ 73 1053
= 1057 302
spec 47 82 109
refl 1056
law 1060
subst 1058 465 82 1059 1061
+ 1 1053
= 1054 1063
spec 47 17 109
refl 1052
law 1066
subst 1064 1051 17 1065 1067
subst 1055 1056 226 1062 1068
* 235 1
* 73 1
+ 1071 84
= 1070 1072
* 389 1
+ 483 50
= 1074 1075
all 1076
spec 71 17 109
spec 1077 82 1078
spec 1073 45 1079
subst 1050 1052 226 1069 1080
refl 1047
law 1082
subst 1049 1041 226 1081 1083
+ 1 1044
= 1045 1085
spec 47 214 109
refl 1042
law 1088
subst 1086 1040 214 1087 1089
subst 1046 1047 227 1084 1090
* 236 1
* 234 1
+ 1093 1070
= 1092 1094
* 404 1
* 271 1
+ 1097 50
= 1096 1098
all 1099
spec 71 214 109
spec 1100 226 1101
spec 1095 45 1102
subst 1039 1042 227 1091 1103
refl 1036
law 1105
subst 1038 1030 227 1104 1106
+ 1 1033
= 1034 1108
spec 47 213 109
refl 1031
law 1111
subst 1109 1029 213 1110 1112
subst 1035 1036 228 1107 1113
* 237 1
* 233 1
+ 1116 1092
= 1115 1117
* 419 1
* 250 1
+ 1120 50
= 1119 1121
all 1122
spec 71 213 109
spec 1123 227 1124
spec 1118 45 1125
subst 1028 1031 228 1114 1126
= 195 46
refl 155
law 1129
subst 1128 97 228 763 1130
subst 1025 1026 228 1127 1131
refl 1022
law 1133
subst 1024 155 228 1132 1134
+ 1 195
= 196 1136
= 191 1
* 231 0
mul0 231
law 1140
= 191 669
refl 154
law 1143
subst 1142 99 231 655 1144
subst 1138 1139 0 1141 1145
refl 156
law 1147
subst 1137 154 0 1146 1148
subst 1019 1022 1020 1135 1149
subst 1019 1020 228 1021 1150
refl 1016
law 1152
subst 1018 156 228 1151 1153
+ 1 196
= 197 1155
= 164 1
+ 215 74
+ 212 1158
+ 73 1159
+ 238 82
+ 215 1161
+ 74 1162
= 1163 1
+ 73 1158
+ 212 1165
+ 74 1161
+ 215 1167
= 1168 245
+ 74 300
+ 238 306
= 1170 1171
spec 616 215 617
spec 1172 74 1173
refl 1166
law 1175
subst 1169 1165 230 1174 1176
spec 612 1158 618
subst 1164 1166 231 1177 1178
= 164 306
= 163 1
+ 74 593
+ 82 595
= 1183 1
+ 74 215
+ 212 1185
+ 82 238
+ 215 1187
= 1188 245
spec 565 215 566
refl 1186
law 1191
subst 1189 1185 1158 1190 1192
spec 587 215 588
subst 1184 1186 1159 1193 1194
= 163 563
= 162 1
+ 212 83
+ 215 161
= 1199 245
refl 1198
law 1201
subst 1200 83 215 642 1202
+ 1 161
= 162 1204
refl 143
law 1206
subst 1205 84 212 633 1207
subst 1197 1198 593 1203 1208
refl 144
law 1210
subst 1196 143 593 1209 1211
subst 1181 1182 1159 1195 1212
refl 145
law 1214
subst 1180 144 1159 1213 1215
subst 1157 1160 231 1179 1216
refl 158
law 1218
subst 1156 145 231 1217 1219
subst 198 1016 843 1154 1220
subst 198 843 222 1015 1221
subst 198 222 199 842 1222
subst 198 199 159 211 1223
mp 160 187 1224
intro 1225
+ 669 203
+ 191 46
= 1227 1228
= 1 194
subst 1230 97 99 109 761
+ 154 152
refl 1232
law 1233
subst 1229 99 97 1231 1234
mp 157 1226 1235
mp 149 150 1236
intro 1237
mp 122 142 1238
intro 1239
mp 141 109 1240
intro 1241
gen 1242
mp 102 109 1243
intro 1244
dne 1245
mp 125 109 1246
intro 1247
gen 1248
mp 105 109 1249
intro 1250
dne 1251
intro 1252
mp 108 109 1253
+ 73 112
+ 75 1255
+ 74 116
+ 82 1257
= 1256 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
+ 74 128
+ 77 1266
+ 82 132
+ 75 1268
= 1267 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
spec 1274 1 109
+ 17 143
+ 82 1278
+ 73 146
+ 74 1280
= 1279 1281
spec 1260 5 109
* 81 0
* 87 45
+ 1284 1285
* 87 0
* 81 45
+ 1287 1288
= 1286 1289
+ 1279 1289
+ 1281 1289
= 1291 1292
+ 73 162
+ 75 1294
+ 1295 1
+ 74 167
+ 82 1297
+ 1298 1
= 1296 1299
= 1295 1298
imp 1300 1301
+ 74 175
+ 77 1303
+ 1304 1
= 1305 8
= 1304 5
imp 1306 1307
all 1308
spec 40 1279 109
spec 1309 1281 1310
spec 1302 1289 1311
mp 1293 1312 109
intro 1313
+ 75 188
+ 73 1315
* 1316 0
+ 82 192
+ 74 1318
* 1319 45
+ 1317 1320
+ 1295 1321
= 1322 1
+ 1281 1286
+ 1298 1321
= 1299 1325
* 1319 0
* 1316 45
+ 1327 1328
= 1 1329
refl 1286
law 1331
subst 1330 1286 1289 109 1332
refl 1292
law 1334
subst 1326 1289 1286 1333 1335
+ 1298 1329
= 1 1337
= 1337 1
+ 214 229
+ 213 1340
+ 215 226
+ 212 1342
+ 1341 1343
+ 234 216
+ 233 1345
+ 238 235
+ 215 1347
+ 1346 1348
= 1349 1
+ 1340 1343
+ 213 1351
+ 1345 1348
+ 233 1353
= 1354 247
= 1353 1
+ 229 1343
+ 214 1357
+ 216 1348
+ 234 1359
= 1360 268
= 1359 1
+ 215 891
+ 212 1363
+ 73 1364
+ 238 895
+ 215 1366
+ 74 1367
= 1368 1
+ 73 1363
+ 212 1370
+ 74 1366
+ 215 1372
= 1373 245
= 1372 1
+ 215 906
+ 238 908
= 1377 300
refl 1376
law 1379
subst 1378 906 218 915 1380
spec 1172 891 1173
subst 1375 1376 219 1381 1382
refl 1371
law 1384
subst 1374 1370 219 1383 1385
spec 612 1363 618
subst 1369 1371 265 1386 1387
+ 74 1343
+ 73 1389
+ 82 1348
+ 74 1391
= 1392 306
= 1391 1
+ 74 1342
+ 212 1395
+ 82 1347
+ 215 1397
= 1398 245
= 1397 1
+ 215 946
+ 238 948
= 1402 300
refl 1401
law 1404
subst 1403 946 891 955 1405
spec 573 226 579
subst 1400 1401 1363 1406 1407
refl 1396
law 1409
subst 1399 1395 1363 1408 1410
spec 587 1342 588
subst 1394 1396 1364 1411 1412
refl 1390
law 1414
subst 1393 1389 1364 1413 1415
spec 979 1343 984
subst 1362 1390 1365 1416 1417
subst 1362 1365 265 1388 1418
refl 1358
law 1420
subst 1361 1357 265 1419 1421
+ 1345 1
+ 234 977
= 1423 1424
spec 407 229 408
spec 1425 1343 1426
subst 1356 1358 266 1422 1427
subst 1356 266 243 279 1428
refl 1352
law 1430
subst 1355 1351 243 1429 1431
+ 1346 1
+ 233 1423
= 1433 1434
spec 422 1340 423
spec 1435 1343 1436
subst 1350 1352 244 1432 1437
subst 1350 244 222 258 1438
+ 1341 1286
+ 1346 1329
= 1441 1433
= 1329 1
+ 0 1343
spec 3 1343 109
+ 0 1285
+ 0 1328
= 1447 2
= 1328 1
* 1343 45
* 1348 45
= 1451 1
* 1342 45
+ 441 1453
* 1347 45
+ 444 1455
= 1456 1
+ 212 1453
+ 215 1455
= 1459 245
= 1455 1
+ 444 1041
+ 454 1044
= 1463 1
+ 215 1041
+ 238 1044
= 1466 300
refl 1465
law 1468
subst 1467 1041 226 1081 1469
= 1463 1085
refl 1462
law 1472
subst 1471 444 215 501 1473
subst 1464 1465 1342 1470 1474
* 1347 1
+ 507 1070
= 1476 1477
spec 516 226 517
spec 1478 45 1479
subst 1461 1462 1342 1475 1480
refl 1458
law 1482
subst 1460 1453 1342 1481 1483
+ 1 1455
= 1456 1485
refl 1454
law 1487
subst 1486 441 212 526 1488
subst 1457 1458 1343 1484 1489
* 1348 1
+ 532 1476
= 1491 1492
spec 539 1342 540
spec 1493 45 1494
subst 1452 1454 1343 1490 1495
= 1328 46
= 1316 1
+ 215 82
+ 212 1499
+ 17 1500
+ 238 75
+ 215 1502
+ 73 1503
= 1504 1
+ 17 1499
+ 212 1506
+ 73 1502
+ 215 1508
= 1509 245
spec 304 82 311
refl 1507
law 1512
subst 1510 1506 1342 1511 1513
spec 318 1499 319
subst 1505 1507 1343 1514 1515
= 1316 302
= 1315 1
+ 82 593
+ 75 595
= 1520 1
+ 82 215
+ 212 1522
+ 75 238
+ 215 1524
= 1525 245
spec 347 215 348
refl 1523
law 1528
subst 1526 1522 1499 1527 1529
spec 379 215 380
subst 1521 1523 1500 1530 1531
= 1315 345
refl 86
law 1534
subst 1533 85 593 647 1535
subst 1518 1519 1500 1532 1536
refl 87
law 1538
subst 1517 86 1500 1537 1539
subst 1498 1501 1343 1516 1540
refl 1285
law 1542
subst 1497 87 1343 1541 1543
subst 1449 1450 1343 1496 1544
refl 1446
law 1546
subst 1448 1285 1343 1545 1547
+ 1 1328
= 1329 1549
= 1327 1
* 1341 0
mul0 1341
law 1553
= 1327 669
= 1319 1
+ 214 74
+ 213 1557
+ 73 1558
+ 234 82
+ 233 1560
+ 74 1561
= 1562 1
+ 73 1557
+ 213 1564
+ 74 1560
+ 233 1566
= 1567 247
spec 921 74 922
refl 1565
law 1570
subst 1568 1564 1340 1569 1571
spec 930 1557 931
subst 1563 1565 1341 1572 1573
= 1319 306
= 1318 1
+ 74 711
+ 82 713
= 1578 1
+ 74 214
+ 213 1580
+ 82 234
+ 233 1582
= 1583 247
spec 565 214 566
refl 1581
law 1586
subst 1584 1580 1557 1585 1587
spec 970 214 971
subst 1579 1581 1558 1588 1589
= 1318 563
refl 80
law 1592
subst 1591 79 711 755 1593
subst 1576 1577 1558 1590 1594
refl 81
law 1596
subst 1575 80 1558 1595 1597
subst 1556 1559 1341 1574 1598
refl 1284
law 1600
subst 1555 81 1341 1599 1601
subst 1551 1552 0 1554 1602
subst 1550 1284 0 1603 1332
subst 1443 1446 1444 1548 1604
subst 1443 1444 1343 1445 1605
refl 1440
law 1607
subst 1442 1286 1343 1606 1608
+ 1 1329
= 1337 1610
= 1298 1
+ 214 73
+ 213 1613
+ 74 1614
+ 234 74
+ 233 1616
+ 82 1617
= 1618 1
+ 74 1613
+ 213 1620
+ 82 1616
+ 233 1622
= 1623 247
= 1622 1
+ 214 559
+ 234 340
= 1627 268
refl 1626
law 1629
subst 1628 559 229 567 1630
spec 961 73 962
subst 1625 1626 1340 1631 1632
refl 1621
law 1634
subst 1624 1620 1340 1633 1635
spec 970 1613 971
subst 1619 1621 1341 1636 1637
= 1298 563
= 1297 1
+ 73 711
+ 74 713
= 1642 1
+ 73 214
+ 213 1644
+ 74 234
+ 233 1646
= 1647 247
spec 604 214 605
refl 1645
law 1650
subst 1648 1644 1613 1649 1651
spec 930 214 931
subst 1643 1645 1614 1652 1653
= 1297 306
refl 1280
law 1656
subst 1655 146 711 828 1657
subst 1640 1641 1614 1654 1658
refl 1281
law 1660
subst 1639 1280 1614 1659 1661
subst 1612 1615 1341 1638 1662
refl 1324
law 1664
subst 1611 1281 1341 1663 1665
subst 1339 1440 1344 1609 1666
subst 1339 1344 222 1439 1667
subst 1338 1324 222 1668 1665
+ 1343 1341
+ 1348 1346
= 1671 1
+ 1342 1341
+ 212 1673
+ 1347 1346
+ 215 1675
= 1676 245
= 1675 1
+ 226 1341
+ 215 1679
+ 235 1346
+ 238 1681
= 1682 300
= 1681 1
+ 214 217
+ 213 1685
+ 17 1686
+ 234 290
+ 233 1688
+ 73 1689
= 1690 1
+ 17 1685
+ 213 1692
+ 73 1688
+ 233 1694
= 1695 247
spec 791 217 792
refl 1693
law 1698
subst 1696 1692 852 1697 1699
spec 730 1685 731
subst 1691 1693 853 1700 1701
+ 82 1341
+ 17 1703
+ 75 1346
+ 73 1705
= 1706 302
= 1705 1
+ 82 1340
+ 213 1709
+ 75 1345
+ 233 1711
= 1712 247
= 1711 1
+ 214 334
+ 234 336
= 1716 268
refl 1715
law 1718
subst 1717 334 217 364 1719
spec 696 229 697
subst 1714 1715 1685 1720 1721
refl 1710
law 1723
subst 1713 1709 1685 1722 1724
spec 705 1340 706
subst 1708 1710 1686 1725 1726
refl 1704
law 1728
subst 1707 1703 1686 1727 1729
spec 388 1341 394
subst 1684 1704 1687 1730 1731
subst 1684 1687 853 1702 1732
refl 1680
law 1734
subst 1683 1679 853 1733 1735
+ 1347 1
+ 238 386
= 1737 1738
spec 996 226 997
spec 1739 1341 1740
subst 1678 1680 854 1736 1741
subst 1678 854 221 884 1742
refl 1674
law 1744
subst 1677 1673 221 1743 1745
+ 1348 1
+ 215 1737
= 1747 1748
spec 1011 1342 1012
spec 1749 1341 1750
subst 1672 1674 222 1746 1751
+ 1343 1289
+ 1348 1321
= 1754 1747
= 1321 1
+ 0 1341
spec 3 1341 109
+ 0 1288
+ 0 1320
= 1760 2
= 1320 1
* 1341 45
* 1346 45
= 1764 1
* 1340 45
+ 1029 1766
* 1345 45
+ 1032 1768
= 1769 1
+ 213 1766
+ 233 1768
= 1772 247
= 1768 1
+ 1040 452
+ 1043 455
= 1776 1
+ 214 452
+ 234 455
= 1779 268
refl 1778
law 1781
subst 1780 452 229 495 1782
= 1776 499
refl 1775
law 1785
subst 1784 1040 214 1087 1786
subst 1777 1778 1340 1783 1787
* 1345 1
+ 1093 482
= 1789 1790
spec 1100 229 1101
spec 1791 45 1792
subst 1774 1775 1340 1788 1793
refl 1771
law 1795
subst 1773 1766 1340 1794 1796
+ 1 1768
= 1769 1798
refl 1767
law 1800
subst 1799 1029 213 1110 1801
subst 1770 1771 1341 1797 1802
* 1346 1
+ 1116 1789
= 1804 1805
spec 1123 1340 1124
spec 1806 45 1807
subst 1765 1767 1341 1803 1808
= 1320 46
refl 1288
law 1811
subst 1810 81 1341 1599 1812
subst 1762 1763 1341 1809 1813
refl 1759
law 1815
subst 1761 1288 1341 1814 1816
+ 1 1320
= 1321 1818
= 1317 1
* 1343 0
mul0 1343
law 1822
= 1317 669
refl 1287
law 1825
subst 1824 87 1343 1541 1826
subst 1820 1821 0 1823 1827
refl 1289
law 1829
subst 1819 1287 0 1828 1830
subst 1756 1759 1757 1817 1831
subst 1756 1757 1341 1758 1832
refl 1753
law 1834
subst 1755 1289 1341 1833 1835
+ 1 1321
= 1322 1837
= 1295 1
+ 215 17
+ 212 1840
+ 82 1841
+ 238 73
+ 215 1843
+ 75 1844
= 1845 1
+ 82 1840
+ 212 1847
+ 75 1843
+ 215 1849
= 1850 245
= 1849 1
+ 215 685
+ 238 687
= 1854 300
refl 1853
law 1856
subst 1855 685 226 690 1857
spec 370 17 371
subst 1852 1853 1342 1858 1859
refl 1848
law 1861
subst 1851 1847 1342 1860 1862
spec 379 1840 380
subst 1846 1848 1343 1863 1864
= 1295 345
= 1294 1
+ 17 593
+ 73 595
= 1869 1
+ 17 215
+ 212 1871
+ 73 238
+ 215 1873
= 1874 245
spec 722 215 723
refl 1872
law 1877
subst 1875 1871 1840 1876 1878
spec 318 215 319
subst 1870 1872 1841 1879 1880
= 1294 302
refl 1278
law 1883
subst 1882 143 593 1209 1884
subst 1867 1868 1841 1881 1885
refl 1279
law 1887
subst 1866 1278 1841 1886 1888
subst 1839 1842 1343 1865 1889
refl 1291
law 1891
subst 1838 1279 1343 1890 1892
subst 1323 1753 1670 1836 1893
subst 1323 1670 222 1752 1894
subst 1323 222 1324 1669 1895
subst 1323 1324 1292 1336 1896
mp 1293 1314 1897
intro 1898
+ 669 1328
+ 1317 46
= 1900 1901
= 1 1319
subst 1903 81 87 109 1597
+ 1287 1285
refl 1905
law 1906
subst 1902 87 81 1904 1907
mp 1290 1899 1908
mp 1282 1283 1909
intro 1910
mp 1262 1277 1911
intro 1912
mp 1276 109 1913
intro 1914
gen 1915
mp 91 109 1916
intro 1917
dne 1918
mp 1265 109 1919
intro 1920
gen 1921
mp 94 109 1922
intro 1923
dne 1924
intro 1925
mp 107 1254 1926
intro 1927
gen 1928
gen 1929
gen 1930
gen 1931
gen 1932
gen 1933
intro 1934
+ 73 17
* 1936 5
= 1937 1
* 1 18
* 5 1936
= 1940 1
* 1 17
+ 1942 55
* 5 73
* 5 17
+ 1944 1945
= 1946 1
+ 61 55
* 73 5
+ 1949 1945
+ 1949 1
= 1950 1951
spec 57 1 109
spec 56 5 1953
refl 1948
law 1955
subst 1952 55 50 1954 1956
+ 1 1945
= 1946 1958
spec 56 17 1953
refl 1943
law 1961
subst 1959 1942 61 1960 1962
subst 1947 1948 68 1957 1963
* 5 302
+ 1944 50
= 1965 1966
spec 65 1 109
spec 64 17 1968
spec 1967 5 1969
subst 1941 1943 68 1964 1970
* 1936 1
* 1 1936
= 1972 1973
spec 57 18 109
spec 1974 1 1975
subst 1938 1939 68 1971 1976
gen 1977
gen 1978
gen 1979
mp 72 1935 1980
intro 1981
s 1
+ 5 1983
* 17 1984
* 17 1983
+ 60 1986
= 1985 1987
imp 63 1988
all 1989
+ 1 0
* 5 1991
* 5 0
+ 50 1993
= 1992 1994
ind 63
+ 5 0
* 17 1997
= 1998 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 2002 2003
* 17 0
= 1 2005
mul0 5
law 2007
refl 1993
law 2009
subst 2006 1993 0 2008 2010
refl 2001
law 2012
subst 2004 0 1993 2011 2013
= 1 2002
add0 50
law 2016
subst 2015 2001 50 2017 2013
subst 2000 2001 1994 2014 2018
= 1998 61
add0 1
law 2021
refl 1992
law 2023
subst 2020 1991 1 2022 2024
subst 1999 50 1994 2019 2025
mp 1995 1996 2026
+ 17 6
* 73 2028
= 2029 1
* 17 9
s 18
* 73 2032
= 2033 1
+ 59 17
* 73 18
+ 2036 73
= 2037 1
+ 62 17
* 73 17
+ 2040 1949
+ 2041 73
= 2042 1
+ 61 17
+ 60 2044
+ 1949 73
+ 2040 2046
+ 2040 1
= 2047 2048
* 73 6
= 1 2050
mulS 17 1
law 2052
refl 1986
law 2054
subst 2051 1986 2044 2053 2055
refl 2045
law 2057
subst 2049 2044 1986 2056 2058
+ 2041 1
+ 2040 1951
= 2060 2061
* 74 73
+ 2063 5
+ 2064 1
+ 2063 8
= 2065 2066
all 2067
spec 23 60 109
spec 2068 61 2069
spec 2062 17 2070
subst 2043 2045 1987 2059 2071
= 2037 721
refl 2035
law 2074
subst 2073 59 62 109 2075
subst 2038 2039 1987 2072 2076
mulS 17 8
law 2078
subst 2034 2035 1987 2077 2079
= 2029 1071
addS 5 1
law 2082
refl 1985
law 2084
subst 2081 1984 9 2083 2085
subst 2030 2031 1987 2080 2086
intro 2087
gen 2088
mp 1990 2027 2089
gen 2090
gen 2091
mp 66 1982 2092
intro 2093
* 5 1983
* 1983 5
= 2095 2096
imp 56 2097
all 2098
= 669 42
ind 56
= 1993 1
* 0 5
= 1 2103
spec 43 1 109
refl 42
law 2106
subst 2104 42 0 2105 2107
mul0 1
law 2109
subst 2102 0 42 2108 2110
mp 2100 2101 2111
* 17 6
= 2113 1
+ 50 5
+ 60 17
= 2116 1
+ 55 5
* 6 17
= 1 2119
spec 53 1 109
spec 52 5 2121
refl 2096
law 2123
subst 2120 2096 2118 2122 2124
+ 1 17
= 2116 2126
refl 2115
law 2128
subst 2127 50 55 109 2129
subst 2117 2118 2096 2125 2130
mulS 5 1
law 2132
subst 2114 2115 2096 2131 2133
intro 2134
gen 2135
mp 2099 2112 2136
gen 2137
mp 58 2094 2138
intro 2139
* 6 1983
+ 2095 1983
= 2141 2142
imp 52 2143
all 2144
* 1983 0
+ 669 0
= 2146 2147
ind 52
* 6 0
= 2150 1
= 0 1
+ 1993 0
= 1 2153
add0 669
law 2155
refl 2147
law 2157
subst 2154 2147 669 2156 2158
= 1 1993
refl 669
law 2161
subst 2160 669 0 2110 2162
subst 2152 669 2147 2159 2163
mul0 1983
law 2165
subst 2151 0 2147 2164 2166
mp 2148 2149 2167
s 17
* 2169 6
= 2170 1
+ 49 6
* 2169 5
+ 2173 2169
= 2174 1
+ 51 6
+ 60 5
+ 2177 2169
= 2178 1
+ 51 5
s 2180
+ 2177 17
s 2182
= 2183 1
+ 2115 1
s 2185
+ 2116 5
s 2187
= 2188 1
+ 2115 1983
+ 2116 6
+ 1 6
= 2191 2192
= 1 2113
refl 2095
law 2195
subst 2194 2095 2115 2133 2196
refl 2190
law 2198
subst 2193 2115 2095 2197 2199
= 1 2191
addS 2115 1
law 2202
subst 2201 2190 2186 2203 2199
subst 2189 2190 2142 2200 2204
= 2183 1983
+ 2177 1
+ 2003 5
= 2207 2208
+ 2040 5
+ 2210 1
+ 2048 5
= 2211 2212
all 2213
spec 29 50 109
spec 2214 1 2215
spec 2209 5 2216
refl 2181
law 2218
subst 2206 2180 2185 2217 2219
subst 2184 2186 2142 2205 2220
addS 51 5
law 2222
subst 2179 2181 2142 2221 2223
+ 1 2169
= 2174 2225
refl 2172
law 2227
subst 2226 49 51 109 2228
subst 2175 2176 2142 2224 2229
mulS 6 1
law 2231
subst 2171 2172 2142 2230 2232
intro 2233
gen 2234
mp 2145 2168 2235
gen 2236
mp 54 2140 2237
intro 2238
* 5 45
= 2240 1
+ 669 1
+ 1993 5
= 2243 1
spec 3 1 109
= 2243 13
refl 2242
law 2247
subst 2246 669 0 2110 2248
subst 2244 2 1 2245 2249
mulS 1 0
law 2251
subst 2241 2242 1 2250 2252
gen 2253
mp 48 2239 2254
intro 2255
* 0 1983
= 2257 0
imp 43 2258
all 2259
* 0 0
= 2261 0
ind 43
mul0 0
law 2264
mp 2262 2263 2265
* 0 6
= 2267 1
+ 42 0
+ 2103 0
= 2270 1
add0 42
law 2272
subst 2271 42 0 109 2273
mulS 0 1
law 2275
subst 2268 2269 0 2274 2276
intro 2277
gen 2278
mp 2260 2266 2279
mp 44 2256 2280
intro 2281
+ 17 1983
= 2283 1984
imp 2284 37
imp 38 2285
all 2286
= 1997 1991
= 5 1
imp 2288 2289
ind 38
= 17 1
+ 17 0
= 2293 1
subst 2294 1991 1 2022 109
= 1 2293
add0 5
law 2297
refl 1997
law 2299
subst 2296 1997 5 2298 2300
subst 2292 1997 1 2295 2301
intro 2302
mp 2290 2291 2303
s 25
= 2305 9
inj 25 8
law 2307
+ 73 5
s 2309
= 2310 1
+ 73 6
= 2312 1
subst 2313 1984 9 2083 109
= 1 2312
addS 17 1
law 2316
refl 2283
law 2318
subst 2315 2283 2305 2317 2319
subst 2311 2283 9 2314 2320
mp 2306 2308 2321
mp 36 109 2322
intro 2323
intro 2324
gen 2325
mp 2287 2304 2326
gen 2327
gen 2328
mp 41 2282 2329
intro 2330
+ 73 18
= 2332 1
+ 1936 5
= 2334 1
+ 5 17
+ 2336 1
+ 17 73
+ 2338 1
+ 17 302
= 2339 2340
+ 2309 1
+ 73 8
= 2342 2343
all 2344
spec 23 5 109
spec 2345 17 2346
spec 2341 1 2347
= 2334 13
spec 722 5 723
refl 19
law 2351
subst 2349 18 2336 2350 2352
subst 2335 2337 31 2348 2353
= 1 2334
+ 1936 1
+ 73 25
= 2356 2357
spec 392 5 393
spec 2358 1 2359
subst 2355 19 20 2360 2352
subst 2333 19 31 2354 2361
gen 2362
gen 2363
gen 2364
mp 35 2331 2365
intro 2366
+ 17 13
+ 2309 17
= 1 2369
spec 392 1 393
spec 2344 5 2371
refl 26
law 2373
subst 2370 26 2368 2372 2374
= 2332 302
= 25 2126
spec 15 5 109
spec 2377 1 2378
refl 20
law 2380
subst 2376 8 13 2379 2381
subst 2333 2368 26 2375 2382
subst 2335 20 26 2383 2360
gen 2384
gen 2385
gen 2386
mp 30 2367 2387
intro 2388
+ 18 1983
+ 17 1984
= 2390 2391
imp 21 2392
all 2393
+ 8 0
+ 5 1991
= 2395 2396
ind 21
+ 18 0
= 2399 1
= 18 25
= 1 1997
refl 1991
law 2403
subst 2402 1991 1 2022 2404
refl 8
law 2406
subst 2401 1 1991 2405 2407
add0 8
law 2409
subst 2400 8 2396 2408 2410
mp 2397 2398 2411
+ 1936 6
= 2413 1
s 19
s 2334
= 2416 1
s 20
s 2332
= 2419 1
+ 17 9
+ 73 2032
= 2422 302
= 1 2028
refl 1984
law 2425
subst 2424 1984 9 2083 2426
refl 2421
law 2428
subst 2423 9 1984 2427 2429
= 1 2422
addS 17 8
law 2432
subst 2431 2421 2418 2433 2429
subst 2420 2421 2391 2430 2434
= 2416 1983
refl 2415
law 2437
subst 2436 19 20 109 2438
subst 2417 2418 2391 2435 2439
addS 18 1
law 2441
subst 2414 2415 2391 2440 2442
intro 2443
gen 2444
mp 2394 2412 2445
gen 2446
gen 2447
mp 24 2389 2448
intro 2449
+ 1983 5
= 1984 2451
imp 14 2452
all 2453
= 1991 2
ind 14
= 1997 1
+ 0 5
= 1 2458
refl 2
law 2460
subst 2459 2 1 2245 2461
subst 2457 1 2 2462 2022
mp 2455 2456 2463
= 2028 1
= 2032 1
s 13
+ 6 17
= 1 2468
spec 11 1 109
spec 10 5 2470
refl 2451
law 2472
subst 2469 2451 2467 2471 2473
= 2032 1983
refl 9
law 2476
subst 2475 8 13 109 2477
subst 2466 2467 2451 2474 2478
subst 2465 9 2451 2479 2083
intro 2480
gen 2481
mp 2454 2464 2482
gen 2483
mp 16 2450 2484
intro 2485
+ 6 1983
s 1984
= 2487 2488
imp 10 2489
all 2490
+ 1983 0
s 1991
= 2492 2493
ind 10
+ 6 0
= 2496 1
= 6 1983
refl 1983
law 2499
subst 2498 1 1991 2405 2500
add0 1983
law 2502
subst 2497 1983 2493 2501 2503
mp 2494 2495 2504
+ 2169 6
= 2506 1
s 7
+ 2169 5
s 2509
= 2510 1
s 9
s 2032
= 2513 1983
refl 2512
law 2515
subst 2514 9 1984 2427 2516
= 2510 1983
refl 2508
law 2519
subst 2518 7 9 109 2520
subst 2511 2512 2488 2517 2521
addS 6 1
law 2523
subst 2507 2508 2488 2522 2524
intro 2525
gen 2526
mp 2491 2505 2527
gen 2528
mp 12 2486 2529
intro 2530
+ 0 1983
= 2532 1983
imp 3 2533
all 2534
+ 0 0
= 2536 0
ind 3
add0 0
law 2539
mp 2537 2538 2540
+ 0 6
= 2542 1
s 2
s 2458
= 2545 1983
refl 2544
law 2547
subst 2546 2 1 109 2548
addS 0 1
law 2550
subst 2543 2544 1983 2549 2551
intro 2552
gen 2553
mp 2535 2541 2554
mp 4 2531 2555"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (n3 + ((n1 * n6) + (n0 * n7)))) = (n5 + (n2 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (n3 + ((n1 * n6) + (n0 * n7)))) = (n5 + (n2 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (n3 + ((n1 * n6) + (n0 * n7)))) = (n5 + (n2 + ((n0 * n6) + (n1 * n7)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (n3 + ((n1 * n6) + (n0 * n7)))) = (n5 + (n2 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))))))))))))) :=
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
