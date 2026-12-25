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
  peanis_table% "v n7
v n4
v n8
v n1
* 2 3
v n9
v n0
* 5 6
+ 4 7
+ 1 8
+ 0 9
v n6
v n5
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
v n3
* 0 26
v n2
* 11 28
+ 27 29
* 1 26
* 12 28
+ 31 32
+ 33 8
+ 30 34
* 11 26
* 0 28
+ 36 37
* 12 26
* 1 28
+ 39 40
+ 41 15
+ 38 42
= 35 43
imp 44 19
all 45
imp 46 19
imp 47 19
all 48
imp 49 19
imp 25 50
all 51
all 52
all 53
all 54
all 55
all 56
all 57
all 58"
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
* 6 1
* 5 1
+ 46 1
= 45 47
all 48
all 49
* 1 5
= 46 51
all 52
all 53
* 17 8
* 17 5
* 17 1
+ 56 57
= 55 58
all 59
all 60
all 61
* 18 1
+ 57 46
= 63 64
all 65
all 66
all 67
* 56 1
* 17 46
= 69 70
all 71
all 72
all 73
v n7
v n4
v n8
* 77 5
v n9
* 79 1
+ 78 80
+ 76 81
+ 75 82
v n6
v n5
* 79 5
* 77 1
+ 86 87
+ 85 88
+ 84 89
= 83 90
bot
imp 91 92
all 93
imp 94 92
imp 95 92
all 96
hyp
* 77 76
v n3
* 75 100
+ 99 101
* 85 76
* 84 100
+ 103 104
v n10
* 106 1
+ 86 107
+ 105 108
+ 102 109
* 75 76
* 77 100
+ 111 112
* 84 76
* 85 100
+ 114 115
* 106 5
+ 117 80
+ 116 118
+ 113 119
= 110 120
imp 121 92
all 122
imp 123 92
imp 124 92
all 125
imp 126 92
* 79 85
+ 128 99
* 84 85
+ 130 111
v n11
* 132 1
+ 117 133
+ 131 134
+ 129 135
* 77 85
* 79 76
+ 137 138
* 75 85
+ 140 114
* 132 5
+ 142 107
+ 141 143
+ 139 144
= 136 145
imp 146 92
all 147
imp 148 92
imp 149 92
all 150
imp 151 92
* 100 5
* 76 17
+ 153 154
* 79 155
+ 156 107
+ 105 157
+ 102 158
* 106 155
+ 160 80
+ 116 161
+ 113 162
= 159 163
imp 164 92
all 165
imp 166 92
+ 57 153
spec 150 168 98
* 84 17
+ 101 170
* 76 100
* 85 17
+ 172 173
* 77 168
* 100 1
+ 56 176
* 79 177
+ 175 178
+ 174 179
+ 171 180
* 75 17
+ 104 182
+ 115 154
* 79 168
* 77 177
+ 185 186
+ 184 187
+ 183 188
= 181 189
spec 165 177 98
* 83 100
* 90 17
+ 192 193
* 90 100
* 83 17
+ 195 196
= 194 197
+ 181 197
+ 189 197
= 199 200
* 100 17
* 76 5
+ 202 203
* 106 204
+ 156 205
+ 105 206
+ 102 207
+ 208 1
* 79 204
+ 160 210
+ 116 211
+ 113 212
+ 213 1
= 209 214
= 208 213
imp 215 216
+ 154 115
* 106 218
* 132 174
+ 219 220
+ 131 221
+ 129 222
+ 223 1
= 224 8
= 223 5
imp 225 226
all 227
spec 40 181 98
spec 228 189 229
spec 217 197 230
mp 201 231 98
intro 232
* 106 17
+ 234 86
+ 84 235
+ 75 236
* 237 76
* 79 17
+ 239 117
+ 85 240
+ 77 241
* 242 100
+ 238 243
+ 208 244
= 245 1
+ 189 194
+ 213 244
= 214 248
* 242 76
* 237 100
+ 250 251
= 1 252
refl 194
law 254
subst 253 194 197 98 255
refl 200
law 257
subst 249 197 194 256 258
* 17 77
* 1 260
* 17 79
* 1 262
* 100 77
* 1 264
* 100 79
* 1 266
* 5 260
* 5 262
* 5 264
* 5 266
* 17 76
* 17 85
* 17 84
* 17 75
* 100 76
* 100 85
* 100 84
* 100 75
+ 278 279
+ 277 280
+ 276 281
+ 275 282
+ 274 283
+ 273 284
+ 272 285
+ 271 286
+ 270 287
+ 269 288
+ 268 289
+ 267 290
+ 265 291
+ 263 292
+ 261 293
+ 213 252
= 1 295
= 295 1
+ 277 278
+ 275 298
+ 272 299
+ 271 300
+ 268 301
+ 265 302
+ 263 303
+ 276 279
+ 274 305
+ 273 306
+ 270 307
+ 269 308
+ 267 309
+ 261 310
+ 304 311
* 100 106
* 5 313
* 76 79
* 5 315
* 17 266
* 76 106
* 17 318
* 76 84
* 76 75
+ 320 321
+ 264 322
+ 277 323
+ 319 324
+ 317 325
+ 316 326
+ 314 327
* 5 318
* 17 313
* 17 315
* 76 85
* 76 77
+ 332 333
+ 279 334
+ 278 335
+ 331 336
+ 330 337
+ 329 338
+ 271 339
+ 328 340
= 341 1
+ 261 292
+ 263 343
+ 271 1
+ 314 345
+ 314 1
+ 271 347
= 346 348
* 76 132
* 17 350
+ 351 8
+ 351 1
+ 5 353
= 352 354
all 355
spec 34 263 98
spec 356 261 357
spec 349 292 358
+ 303 311
+ 263 360
+ 327 340
+ 314 362
= 363 347
= 362 1
+ 261 291
+ 265 366
+ 316 345
+ 316 1
+ 271 369
= 368 370
* 85 106
* 17 372
+ 373 8
+ 373 1
+ 5 375
= 374 376
all 377
spec 34 265 98
spec 378 261 379
spec 371 291 380
+ 302 311
+ 265 382
+ 326 340
+ 316 384
= 385 369
= 384 1
+ 267 289
+ 261 388
+ 268 389
+ 321 333
+ 320 391
+ 332 392
+ 264 393
+ 279 394
+ 278 395
+ 277 396
+ 319 397
+ 331 398
+ 330 399
+ 329 400
+ 271 401
+ 317 402
= 403 1
+ 268 388
+ 261 405
+ 317 401
+ 271 407
= 408 345
+ 329 1
+ 317 410
+ 317 1
+ 329 412
= 411 413
* 100 318
+ 415 8
+ 415 1
+ 5 417
= 416 418
all 419
spec 34 268 98
spec 420 267 421
spec 414 289 422
refl 406
law 424
subst 409 405 291 423 425
+ 317 345
+ 271 412
= 427 428
spec 420 261 421
spec 429 388 430
subst 404 406 366 426 431
+ 301 311
+ 268 433
+ 325 340
+ 317 435
= 436 412
= 435 1
+ 270 286
+ 269 439
+ 267 440
+ 261 441
+ 271 442
+ 331 397
+ 330 444
+ 329 445
+ 271 446
+ 319 447
= 448 1
+ 271 441
+ 261 450
+ 319 446
+ 271 452
= 453 345
= 452 1
+ 271 440
+ 267 456
+ 319 445
+ 329 458
= 459 410
= 458 1
+ 271 439
+ 269 462
+ 319 444
+ 330 464
+ 330 1
= 465 466
+ 331 1
+ 319 468
+ 319 1
+ 331 470
= 469 471
* 85 132
* 100 473
+ 474 8
+ 474 1
+ 5 476
= 475 477
all 478
spec 34 271 98
spec 479 270 480
spec 472 286 481
refl 463
law 483
subst 467 462 288 482 484
+ 319 466
+ 330 470
= 486 487
spec 479 269 480
spec 488 439 489
subst 461 463 289 485 490
refl 457
law 492
subst 460 456 289 491 493
+ 319 410
+ 329 470
= 495 496
spec 479 267 480
spec 497 440 498
subst 455 457 388 494 499
refl 451
law 501
subst 454 450 388 500 502
+ 319 345
+ 271 470
= 504 505
spec 479 261 480
spec 506 441 507
subst 449 451 389 503 508
+ 300 311
+ 271 510
+ 324 340
+ 319 512
= 513 470
= 512 1
+ 270 285
+ 269 516
+ 267 517
+ 261 518
+ 272 519
+ 331 396
+ 330 521
+ 329 522
+ 271 523
+ 277 524
= 525 1
+ 272 518
+ 261 527
+ 277 523
+ 271 529
= 530 345
= 529 1
+ 272 517
+ 267 533
+ 277 522
+ 329 535
= 536 410
= 535 1
+ 272 516
+ 269 539
+ 277 521
+ 330 541
= 542 466
+ 277 468
+ 277 1
+ 331 545
= 544 546
+ 320 8
+ 320 1
+ 5 549
= 548 550
all 551
spec 34 272 98
spec 552 270 553
spec 547 285 554
refl 540
law 556
subst 543 539 439 555 557
+ 277 466
+ 330 545
= 559 560
spec 552 269 553
spec 561 516 562
subst 538 540 440 558 563
refl 534
law 565
subst 537 533 440 564 566
+ 277 410
+ 329 545
= 568 569
spec 552 267 553
spec 570 517 571
subst 532 534 441 567 572
refl 528
law 574
subst 531 527 441 573 575
+ 277 345
+ 271 545
= 577 578
spec 552 261 553
spec 579 518 580
subst 526 528 442 576 581
+ 299 311
+ 272 583
+ 323 340
+ 277 585
= 586 545
= 585 1
+ 274 282
+ 273 589
+ 270 590
+ 269 591
+ 267 592
+ 261 593
+ 275 594
+ 279 393
+ 278 596
+ 331 597
+ 330 598
+ 329 599
+ 271 600
+ 264 601
= 602 1
+ 275 593
+ 261 604
+ 264 600
+ 271 606
= 607 345
= 606 1
+ 275 592
+ 267 610
+ 264 599
+ 329 612
= 613 410
= 612 1
+ 275 591
+ 269 616
+ 264 598
+ 330 618
= 619 466
= 618 1
+ 275 590
+ 270 622
+ 264 597
+ 331 624
= 625 468
= 624 1
+ 275 589
+ 273 628
+ 264 596
+ 278 630
+ 278 1
= 631 632
+ 279 1
+ 264 634
+ 264 1
+ 279 636
= 635 637
+ 315 8
+ 315 1
+ 5 640
= 639 641
all 642
spec 34 275 98
spec 643 274 644
spec 638 282 645
refl 629
law 647
subst 633 628 284 646 648
+ 264 632
+ 278 636
= 650 651
spec 643 273 644
spec 652 589 653
subst 627 629 285 649 654
refl 623
law 656
subst 626 622 285 655 657
+ 264 468
+ 331 636
= 659 660
spec 643 270 644
spec 661 590 662
subst 621 623 516 658 663
refl 617
law 665
subst 620 616 516 664 666
+ 264 466
+ 330 636
= 668 669
spec 643 269 644
spec 670 591 671
subst 615 617 517 667 672
refl 611
law 674
subst 614 610 517 673 675
+ 264 410
+ 329 636
= 677 678
spec 643 267 644
spec 679 592 680
subst 609 611 518 676 681
refl 605
law 683
subst 608 604 518 682 684
+ 264 345
+ 271 636
= 686 687
spec 643 261 644
spec 688 593 689
subst 603 605 519 685 690
+ 298 311
+ 275 692
+ 322 340
+ 264 694
= 695 636
= 694 1
+ 276 280
+ 274 698
+ 273 699
+ 270 700
+ 269 701
+ 267 702
+ 261 703
+ 277 704
+ 332 391
+ 279 706
+ 278 707
+ 331 708
+ 330 709
+ 329 710
+ 271 711
+ 320 712
= 713 1
+ 277 703
+ 261 715
+ 320 711
+ 271 717
= 718 345
= 717 1
+ 277 702
+ 267 721
+ 320 710
+ 329 723
= 724 410
= 723 1
+ 277 701
+ 269 727
+ 320 709
+ 330 729
= 730 466
= 729 1
+ 277 700
+ 270 733
+ 320 708
+ 331 735
= 736 468
= 735 1
+ 277 699
+ 273 739
+ 320 707
+ 278 741
= 742 632
= 741 1
+ 277 698
+ 274 745
+ 320 706
+ 279 747
= 748 634
+ 332 1
+ 320 750
+ 332 549
= 751 752
* 85 75
+ 754 8
+ 754 1
+ 5 756
= 755 757
all 758
spec 34 277 98
spec 759 276 760
spec 753 280 761
refl 746
law 763
subst 749 745 282 762 764
+ 320 634
+ 279 549
= 766 767
spec 759 274 760
spec 768 698 769
subst 744 746 589 765 770
refl 740
law 772
subst 743 739 589 771 773
+ 320 632
+ 278 549
= 775 776
spec 759 273 760
spec 777 699 778
subst 738 740 590 774 779
refl 734
law 781
subst 737 733 590 780 782
+ 320 468
+ 331 549
= 784 785
spec 759 270 760
spec 786 700 787
subst 732 734 591 783 788
refl 728
law 790
subst 731 727 591 789 791
+ 320 466
+ 330 549
= 793 794
spec 759 269 760
spec 795 701 796
subst 726 728 592 792 797
refl 722
law 799
subst 725 721 592 798 800
+ 320 410
+ 329 549
= 802 803
spec 759 267 760
spec 804 702 805
subst 720 722 593 801 806
refl 716
law 808
subst 719 715 593 807 809
+ 320 345
+ 271 549
= 811 812
spec 759 261 760
spec 813 703 814
subst 714 716 594 810 815
+ 278 311
+ 277 817
+ 321 340
+ 320 819
= 820 549
= 819 1
+ 278 310
+ 261 823
+ 321 339
+ 271 825
= 826 345
= 825 1
+ 278 309
+ 267 829
+ 321 338
+ 329 831
= 832 410
= 831 1
+ 278 308
+ 269 835
+ 321 337
+ 330 837
= 838 466
= 837 1
+ 278 307
+ 270 841
+ 321 336
+ 331 843
= 844 468
= 843 1
+ 278 306
+ 273 847
+ 321 335
+ 278 849
= 850 632
= 849 1
+ 278 305
+ 274 853
+ 321 334
+ 279 855
= 856 634
+ 321 750
+ 321 1
+ 332 859
= 858 860
* 85 77
+ 862 8
+ 862 1
+ 5 864
= 863 865
all 866
spec 34 278 98
spec 867 276 868
spec 861 279 869
refl 854
law 871
subst 857 853 698 870 872
+ 321 634
+ 279 859
= 874 875
spec 867 274 868
spec 876 305 877
subst 852 854 699 873 878
refl 848
law 880
subst 851 847 699 879 881
+ 321 632
+ 278 859
= 883 884
spec 867 273 868
spec 885 306 886
subst 846 848 700 882 887
refl 842
law 889
subst 845 841 700 888 890
+ 321 468
+ 331 859
= 892 893
spec 867 270 868
spec 894 307 895
subst 840 842 701 891 896
refl 836
law 898
subst 839 835 701 897 899
+ 321 466
+ 330 859
= 901 902
spec 867 269 868
spec 903 308 904
subst 834 836 702 900 905
refl 830
law 907
subst 833 829 702 906 908
+ 321 410
+ 329 859
= 910 911
spec 867 267 868
spec 912 309 913
subst 828 830 703 909 914
refl 824
law 916
subst 827 823 703 915 917
+ 321 345
+ 271 859
= 919 920
spec 867 261 868
spec 921 310 922
subst 822 824 704 918 923
refl 818
law 925
subst 821 817 704 924 926
+ 322 1
+ 320 859
= 928 929
+ 754 5
+ 931 1
= 932 755
all 933
spec 23 277 98
spec 934 278 935
spec 930 311 936
subst 697 818 705 927 937
subst 697 705 594 816 938
refl 693
law 940
subst 696 692 594 939 941
+ 323 1
+ 264 928
= 943 944
+ 315 5
+ 946 1
= 947 639
all 948
spec 23 275 98
spec 949 298 950
spec 945 311 951
subst 588 693 595 942 952
subst 588 595 519 691 953
refl 584
law 955
subst 587 583 519 954 956
+ 324 1
+ 277 943
= 958 959
+ 320 5
+ 961 1
= 962 548
all 963
spec 23 272 98
spec 964 299 965
spec 960 311 966
subst 515 584 520 957 967
subst 515 520 442 582 968
refl 511
law 970
subst 514 510 442 969 971
+ 325 1
+ 319 958
= 973 974
+ 474 5
+ 976 1
= 977 475
all 978
spec 23 271 98
spec 979 300 980
spec 975 311 981
subst 438 511 443 972 982
subst 438 443 389 509 983
refl 434
law 985
subst 437 433 389 984 986
+ 326 1
+ 317 973
= 988 989
+ 415 5
+ 991 1
= 992 416
all 993
spec 23 268 98
spec 994 301 995
spec 990 311 996
subst 387 434 390 987 997
subst 387 390 366 432 998
refl 383
law 1000
subst 386 382 366 999 1001
+ 327 1
+ 316 988
= 1003 1004
+ 373 5
+ 1006 1
= 1007 374
all 1008
spec 23 265 98
spec 1009 302 1010
spec 1005 311 1011
subst 365 383 367 1002 1012
subst 365 367 343 381 1013
refl 361
law 1015
subst 364 360 343 1014 1016
+ 328 1
+ 314 1003
= 1018 1019
+ 351 5
+ 1021 1
= 1022 352
all 1023
spec 23 263 98
spec 1024 303 1025
spec 1020 311 1026
subst 342 361 344 1017 1027
subst 342 344 294 359 1028
+ 304 194
+ 328 252
= 1031 1018
= 252 1
+ 270 305
+ 267 1034
+ 273 274
+ 269 1036
+ 261 1037
+ 1035 1038
+ 331 334
+ 329 1040
+ 330 280
+ 271 1042
+ 1041 1043
= 1044 1
+ 261 309
+ 267 1046
+ 329 345
+ 271 410
= 1048 1049
* 17 473
+ 1051 8
+ 1051 1
+ 5 1053
= 1052 1054
all 1055
spec 34 267 98
spec 1056 261 1057
spec 1050 309 1058
+ 1034 1038
+ 267 1060
+ 1040 1043
+ 329 1062
= 1063 410
= 1062 1
+ 269 307
+ 261 1066
+ 270 1067
+ 330 336
+ 271 1069
+ 331 1070
= 1071 1
+ 270 1066
+ 261 1073
+ 331 1069
+ 271 1075
= 1076 345
+ 331 466
+ 330 468
= 1078 1079
* 100 372
+ 1081 8
+ 1081 1
+ 5 1083
= 1082 1084
all 1085
spec 34 270 98
spec 1086 269 1087
spec 1080 307 1088
refl 1074
law 1090
subst 1077 1073 309 1089 1091
+ 331 345
+ 271 468
= 1093 1094
spec 1086 261 1087
spec 1095 1066 1096
subst 1072 1074 1046 1092 1097
+ 305 1038
+ 270 1099
+ 334 1043
+ 331 1101
= 1102 468
= 1101 1
+ 274 279
+ 273 1105
+ 269 1106
+ 261 1107
+ 276 1108
+ 279 333
+ 278 1110
+ 330 1111
+ 271 1112
+ 332 1113
= 1114 1
+ 276 1107
+ 261 1116
+ 332 1112
+ 271 1118
= 1119 345
= 1118 1
+ 276 1106
+ 269 1122
+ 332 1111
+ 330 1124
= 1125 466
= 1124 1
+ 276 1105
+ 273 1128
+ 332 1110
+ 278 1130
= 1131 632
+ 332 634
+ 279 750
= 1133 1134
* 85 84
+ 1136 8
+ 1136 1
+ 5 1138
= 1137 1139
all 1140
spec 34 276 98
spec 1141 274 1142
spec 1135 279 1143
refl 1129
law 1145
subst 1132 1128 306 1144 1146
+ 332 632
+ 278 750
= 1148 1149
spec 1141 273 1142
spec 1150 1105 1151
subst 1127 1129 307 1147 1152
refl 1123
law 1154
subst 1126 1122 307 1153 1155
+ 332 466
+ 330 750
= 1157 1158
spec 1141 269 1142
spec 1159 1106 1160
subst 1121 1123 1066 1156 1161
refl 1117
law 1163
subst 1120 1116 1066 1162 1164
+ 332 345
+ 271 750
= 1166 1167
spec 1141 261 1142
spec 1168 1107 1169
subst 1115 1117 1067 1165 1170
+ 279 1038
+ 276 1172
+ 333 1043
+ 332 1174
= 1175 750
= 1174 1
+ 279 1037
+ 261 1178
+ 333 1042
+ 271 1180
= 1181 345
= 1180 1
+ 279 1036
+ 269 1184
+ 333 280
+ 330 1186
= 1187 466
= 1186 1
+ 279 274
+ 273 1190
+ 333 279
+ 278 1192
= 1193 632
+ 333 1
+ 1 333
= 1195 1196
spec 15 279 98
spec 1197 274 1198
refl 1191
law 1200
subst 1194 1190 1105 1199 1201
+ 333 632
+ 278 1195
= 1203 1204
* 85 79
+ 1206 8
+ 1206 1
+ 5 1208
= 1207 1209
all 1210
spec 34 279 98
spec 1211 273 1212
spec 1205 274 1213
subst 1189 1191 1106 1202 1214
refl 1185
law 1216
subst 1188 1184 1106 1215 1217
+ 333 466
+ 330 1195
= 1219 1220
spec 1211 269 1212
spec 1221 1036 1222
subst 1183 1185 1107 1218 1223
refl 1179
law 1225
subst 1182 1178 1107 1224 1226
+ 333 345
+ 271 1195
= 1228 1229
spec 1211 261 1212
spec 1230 1037 1231
subst 1177 1179 1108 1227 1232
refl 1173
law 1234
subst 1176 1172 1108 1233 1235
+ 334 1
+ 332 1195
= 1237 1238
+ 1136 5
+ 1240 1
= 1241 1137
all 1242
spec 23 276 98
spec 1243 279 1244
spec 1239 1038 1245
subst 1104 1173 1109 1236 1246
subst 1104 1109 1067 1171 1247
refl 1100
law 1249
subst 1103 1099 1067 1248 1250
+ 1040 1
+ 331 1237
= 1252 1253
+ 1081 5
+ 1255 1
= 1256 1082
all 1257
spec 23 270 98
spec 1258 305 1259
spec 1254 1038 1260
subst 1065 1100 1068 1251 1261
subst 1065 1068 1046 1098 1262
refl 1061
law 1264
subst 1064 1060 1046 1263 1265
+ 1041 1
+ 329 1252
= 1267 1268
+ 1051 5
+ 1270 1
= 1271 1052
all 1272
spec 23 267 98
spec 1273 1034 1274
spec 1269 1038 1275
subst 1045 1061 1047 1266 1276
subst 1045 1047 311 1059 1277
+ 1035 193
+ 1041 251
= 1280 1267
= 251 1
* 1 77
* 5 79
+ 85 84
+ 1284 1285
+ 1283 1286
* 1287 17
* 17 106
+ 84 75
+ 1289 1290
+ 1284 1291
* 1292 100
= 1293 1
* 1283 17
* 1286 17
+ 1295 1296
* 1284 100
* 1291 100
+ 1298 1299
= 1300 1
+ 261 1296
+ 271 1299
= 1303 345
= 1299 1
* 1284 17
* 1285 17
+ 1306 1307
* 1289 100
* 1290 100
+ 1309 1310
= 1311 1
+ 269 1307
+ 330 1310
= 1314 466
= 1310 1
+ 173 170
+ 104 101
= 1318 1
+ 273 170
+ 278 101
= 1321 632
* 75 1
* 1 75
= 1323 1324
spec 53 84 98
spec 1325 17 1326
refl 1320
law 1328
subst 1322 170 274 1327 1329
+ 1 101
= 1318 1331
* 84 1
* 1 84
= 1333 1334
spec 53 85 98
spec 1335 17 1336
refl 1317
law 1338
subst 1332 173 273 1337 1339
subst 1319 1320 1036 1330 1340
* 1290 1
+ 1333 1323
= 1342 1343
+ 75 5
* 1345 1
+ 1323 46
= 1346 1347
all 1348
spec 67 85 98
spec 1349 84 1350
spec 1344 17 1351
subst 1316 1317 1036 1341 1352
refl 1313
law 1354
subst 1315 1307 1036 1353 1355
+ 1 1310
= 1311 1357
= 1309 1
* 5 239
* 106 100
* 17 1361
= 1362 57
* 1 106
= 107 1364
spec 53 79 98
spec 1365 17 1366
refl 1360
law 1368
subst 1363 239 262 1367 1369
* 1289 1
* 17 107
= 1371 1372
* 153 1
* 100 46
= 1374 1375
all 1376
spec 73 5 98
spec 1377 79 1378
spec 1373 17 1379
subst 1359 1360 269 1370 1380
refl 1308
law 1382
subst 1358 1306 269 1381 1383
subst 1312 1313 1037 1356 1384
* 1291 1
+ 1371 1342
= 1386 1387
* 100 132
+ 1389 5
* 1390 1
* 1389 1
+ 1392 46
= 1391 1393
all 1394
spec 67 1284 98
spec 1395 1285 1396
spec 1388 17 1397
subst 1305 1308 1037 1385 1398
refl 1302
law 1400
subst 1304 1296 1037 1399 1401
+ 1 1299
= 1300 1403
= 1298 1
* 77 17
* 1 1406
* 79 100
* 5 1408
= 1409 46
* 1 79
= 80 1411
spec 53 77 98
spec 1412 17 1413
refl 1407
law 1415
subst 1410 1406 260 1414 1416
* 1284 1
* 5 80
= 1418 1419
spec 73 1 98
spec 72 77 1421
spec 1420 17 1422
subst 1405 1407 261 1417 1423
refl 1297
law 1425
subst 1404 1295 261 1424 1426
subst 1301 1302 1038 1402 1427
* 1292 1
+ 1418 1386
= 1429 1430
+ 1289 5
* 1432 1
+ 1371 46
= 1433 1434
all 1435
spec 67 1283 98
spec 1436 1286 1437
spec 1431 17 1438
subst 1294 1297 1038 1428 1439
* 1 100
= 251 1441
= 237 1
+ 1284 85
+ 1283 1444
+ 84 1445
+ 1289 84
+ 1284 1447
+ 75 1448
= 1449 1
+ 84 1444
+ 1283 1451
+ 75 1447
+ 1284 1453
+ 1284 1
= 1454 1455
= 1453 1
+ 84 85
+ 1284 1458
+ 75 84
+ 1289 1460
+ 1289 1
= 1461 1462
+ 75 1
+ 1 75
= 1464 1465
spec 15 84 98
spec 1466 85 1467
refl 1459
law 1469
subst 1463 1458 1285 1468 1470
+ 75 1462
+ 1289 1464
= 1472 1473
+ 77 8
+ 77 1
+ 5 1476
= 1475 1477
all 1478
spec 34 84 98
spec 1479 1284 1480
spec 1474 85 1481
subst 1457 1459 1286 1471 1482
refl 1452
law 1484
subst 1456 1451 1286 1483 1485
+ 75 1455
+ 1284 1464
= 1487 1488
spec 1479 1283 1480
spec 1489 1444 1490
subst 1450 1452 1287 1486 1491
= 237 1464
= 236 1
+ 1283 1284
+ 85 1495
+ 1284 1289
+ 84 1497
= 1498 1
+ 85 1284
+ 1283 1500
+ 84 1289
+ 1284 1502
= 1503 1455
+ 84 1
+ 1 84
= 1505 1506
spec 15 85 98
spec 1507 1284 1508
refl 1501
law 1510
subst 1504 1500 1444 1509 1511
+ 84 1455
+ 1284 1505
= 1513 1514
+ 75 8
+ 5 1464
= 1516 1517
all 1518
spec 34 85 98
spec 1519 1283 1520
spec 1515 1284 1521
subst 1499 1501 1445 1512 1522
= 236 1505
= 235 1
+ 1284 1283
+ 1 1289
= 1462 1527
spec 15 1284 98
spec 1528 1283 1529
+ 1284 87
+ 1289 86
= 1532 1462
spec 1412 1 1413
refl 1531
law 1535
subst 1533 87 1283 1534 1536
+ 1 86
= 235 1538
spec 1365 5 1366
refl 88
law 1541
subst 1539 86 1284 1540 1542
subst 1525 1531 1526 1537 1543
subst 1525 1526 1495 1530 1544
refl 89
law 1546
subst 1524 88 1495 1545 1547
subst 1494 1496 1445 1523 1548
refl 90
law 1550
subst 1493 89 1445 1549 1551
subst 1443 1446 1287 1492 1552
refl 193
law 1554
subst 1442 90 1287 1553 1555
subst 1282 1288 1038 1440 1556
refl 1279
law 1558
subst 1281 193 1038 1557 1559
+ 1 251
= 252 1561
= 250 1
* 5 77
+ 76 75
+ 1564 1565
+ 1411 1566
* 1567 100
* 5 106
+ 85 77
+ 262 1570
+ 1569 1571
* 1572 76
= 1573 1
* 1411 100
* 1566 100
+ 1575 1576
* 1569 76
* 1571 76
+ 1578 1579
= 1580 1
+ 267 1576
+ 329 1579
= 1583 410
= 1579 1
* 1564 100
* 1565 100
+ 1586 1587
* 262 76
* 1570 76
+ 1589 1590
= 1591 1
+ 270 1587
+ 331 1590
= 1594 468
= 1590 1
+ 172 101
+ 103 99
= 1598 1
+ 276 101
+ 332 99
= 1601 750
= 87 1283
spec 53 75 98
spec 1603 100 1604
refl 1600
law 1606
subst 1602 101 279 1605 1607
+ 1 99
= 1598 1609
* 85 1
* 1 85
= 1611 1612
spec 53 76 98
spec 1613 100 1614
refl 1597
law 1616
subst 1610 172 276 1615 1617
subst 1599 1600 305 1608 1618
* 1570 1
+ 1611 87
= 1620 1621
+ 84 5
* 1623 1
+ 1333 46
= 1624 1625
all 1626
spec 67 76 98
spec 1627 75 1628
spec 1622 100 1629
subst 1596 1597 305 1619 1630
refl 1593
law 1632
subst 1595 1587 305 1631 1633
+ 1 1590
= 1591 1635
= 1589 1
* 5 112
* 17 138
= 1639 57
spec 1412 100 1413
refl 1638
law 1642
subst 1640 112 264 1641 1643
* 262 1
* 17 80
= 1645 1646
spec 1377 77 1378
spec 1647 100 1648
subst 1637 1638 270 1644 1649
refl 1588
law 1651
subst 1636 1586 270 1650 1652
subst 1592 1593 1034 1634 1653
* 1571 1
+ 1645 1620
= 1655 1656
+ 313 5
* 1658 1
* 313 1
+ 1660 46
= 1659 1661
all 1662
spec 67 1564 98
spec 1663 1565 1664
spec 1657 100 1665
subst 1585 1588 1034 1654 1666
refl 1582
law 1668
subst 1584 1576 1034 1667 1669
+ 1 1579
= 1580 1671
= 1578 1
* 1 1408
* 106 76
* 5 1675
= 1676 46
spec 1365 100 1366
refl 1674
law 1679
subst 1677 1408 266 1678 1680
* 1569 1
* 5 107
= 1682 1683
spec 72 79 1421
spec 1684 100 1685
subst 1673 1674 267 1681 1686
refl 1577
law 1688
subst 1672 1575 267 1687 1689
subst 1581 1582 1035 1670 1690
* 1572 1
+ 1682 1655
= 1692 1693
* 17 132
+ 1695 5
* 1696 1
* 1695 1
+ 1698 46
= 1697 1699
all 1700
spec 67 1411 98
spec 1701 1566 1702
spec 1694 100 1703
subst 1574 1577 1035 1691 1704
* 1 76
= 250 1706
= 242 1
+ 1564 76
+ 1411 1709
+ 75 1710
+ 262 85
+ 1569 1712
+ 77 1713
= 1714 1
+ 75 1709
+ 1411 1716
+ 77 1712
+ 1569 1718
+ 1569 1
= 1719 1720
= 1718 1
+ 75 76
+ 1564 1723
+ 77 85
+ 262 1725
+ 262 1
= 1726 1727
+ 1 77
= 1476 1729
spec 15 75 98
spec 1730 76 1731
refl 1724
law 1733
subst 1728 1723 1565 1732 1734
+ 77 1727
+ 262 1476
= 1736 1737
+ 79 8
+ 79 1
+ 5 1740
= 1739 1741
all 1742
spec 34 75 98
spec 1743 1564 1744
spec 1738 76 1745
subst 1722 1724 1566 1735 1746
refl 1717
law 1748
subst 1721 1716 1566 1747 1749
+ 77 1720
+ 1569 1476
= 1751 1752
spec 1743 1411 1744
spec 1753 1709 1754
subst 1715 1717 1567 1750 1755
= 242 1476
= 241 1
+ 1411 1564
+ 76 1759
+ 1569 262
+ 85 1761
= 1762 1
+ 76 1564
+ 1411 1764
+ 85 262
+ 1569 1766
= 1767 1720
+ 85 1
+ 1 85
= 1769 1770
spec 15 76 98
spec 1771 1564 1772
refl 1765
law 1774
subst 1768 1764 1709 1773 1775
+ 85 1720
+ 1569 1769
= 1777 1778
+ 84 8
+ 5 1505
= 1780 1781
all 1782
spec 34 76 98
spec 1783 1411 1784
spec 1779 1564 1785
subst 1763 1765 1710 1776 1786
= 241 1769
= 240 1
+ 1564 1411
+ 1 262
= 1727 1791
spec 15 1564 98
spec 1792 1411 1793
+ 1564 80
+ 262 117
= 1796 1727
spec 1365 1 1366
refl 1795
law 1799
subst 1797 80 1411 1798 1800
+ 1 117
= 240 1802
spec 1412 5 1413
refl 81
law 1805
subst 1803 78 1564 1804 1806
subst 1789 1795 1790 1801 1807
subst 1789 1790 1759 1794 1808
refl 82
law 1810
subst 1788 81 1759 1809 1811
subst 1758 1760 1710 1787 1812
refl 83
law 1814
subst 1757 82 1710 1813 1815
subst 1708 1711 1567 1756 1816
refl 192
law 1818
subst 1707 83 1567 1817 1819
subst 1563 1568 1035 1705 1820
subst 1562 192 1035 1821 255
subst 1033 1279 1039 1560 1822
subst 1033 1039 311 1278 1823
refl 1030
law 1825
subst 1032 194 311 1824 1826
+ 1 252
= 295 1828
= 213 1
+ 275 278
+ 272 277
+ 271 1832
+ 268 1833
+ 265 1834
+ 263 1835
+ 1831 1836
+ 264 321
+ 277 320
+ 319 1839
+ 317 1840
+ 316 1841
+ 314 1842
+ 1838 1843
= 1844 1
+ 272 298
+ 271 1846
+ 268 1847
+ 265 1848
+ 263 1849
+ 275 1850
+ 277 322
+ 319 1852
+ 317 1853
+ 316 1854
+ 314 1855
+ 264 1856
= 1857 1
+ 275 1849
+ 263 1859
+ 264 1855
+ 314 1861
= 1862 347
= 1861 1
+ 275 1848
+ 265 1865
+ 264 1854
+ 316 1867
= 1868 369
= 1867 1
+ 275 1847
+ 268 1871
+ 264 1853
+ 317 1873
= 1874 412
= 1873 1
+ 275 1846
+ 271 1877
+ 264 1852
+ 319 1879
= 1880 470
+ 264 545
+ 277 636
= 1882 1883
spec 643 272 644
spec 1884 298 1885
refl 1878
law 1887
subst 1881 1877 300 1886 1888
+ 264 470
+ 319 636
= 1890 1891
spec 643 271 644
spec 1892 1846 1893
subst 1876 1878 301 1889 1894
refl 1872
law 1896
subst 1875 1871 301 1895 1897
+ 264 412
+ 317 636
= 1899 1900
spec 643 268 644
spec 1901 1847 1902
subst 1870 1872 302 1898 1903
refl 1866
law 1905
subst 1869 1865 302 1904 1906
+ 264 369
+ 316 636
= 1908 1909
spec 643 265 644
spec 1910 1848 1911
subst 1864 1866 303 1907 1912
refl 1860
law 1914
subst 1863 1859 303 1913 1915
+ 264 347
+ 314 636
= 1917 1918
spec 643 263 644
spec 1919 1849 1920
subst 1858 1860 304 1916 1921
+ 278 1836
+ 275 1923
+ 321 1843
+ 264 1925
= 1926 636
= 1925 1
+ 278 1835
+ 263 1929
+ 321 1842
+ 314 1931
= 1932 347
= 1931 1
+ 278 1834
+ 265 1935
+ 321 1841
+ 316 1937
= 1938 369
= 1937 1
+ 278 1833
+ 268 1941
+ 321 1840
+ 317 1943
= 1944 412
= 1943 1
+ 278 1832
+ 271 1947
+ 321 1839
+ 319 1949
= 1950 470
= 1949 1
+ 278 277
+ 272 1953
+ 321 320
+ 277 1955
= 1956 545
+ 1 321
= 859 1958
spec 15 278 98
spec 1959 277 1960
refl 1954
law 1962
subst 1957 1953 298 1961 1963
+ 321 545
+ 277 859
= 1965 1966
spec 867 272 868
spec 1967 277 1968
subst 1952 1954 1846 1964 1969
refl 1948
law 1971
subst 1951 1947 1846 1970 1972
+ 321 470
+ 319 859
= 1974 1975
spec 867 271 868
spec 1976 1832 1977
subst 1946 1948 1847 1973 1978
refl 1942
law 1980
subst 1945 1941 1847 1979 1981
+ 321 412
+ 317 859
= 1983 1984
spec 867 268 868
spec 1985 1833 1986
subst 1940 1942 1848 1982 1987
refl 1936
law 1989
subst 1939 1935 1848 1988 1990
+ 321 369
+ 316 859
= 1992 1993
spec 867 265 868
spec 1994 1834 1995
subst 1934 1936 1849 1991 1996
refl 1930
law 1998
subst 1933 1929 1849 1997 1999
+ 321 347
+ 314 859
= 2001 2002
spec 867 263 868
spec 2003 1835 2004
subst 1928 1930 1850 2000 2005
refl 1924
law 2007
subst 1927 1923 1850 2006 2008
+ 1838 1
+ 264 859
= 2010 2011
spec 949 278 950
spec 2012 1836 2013
subst 1845 1924 1851 2009 2014
subst 1845 1851 304 1922 2015
+ 1831 188
+ 1838 212
= 2018 2010
= 212 1
+ 268 271
+ 265 2021
+ 263 2022
+ 1832 2023
+ 317 319
+ 316 2025
+ 314 2026
+ 1839 2027
= 2028 1
+ 271 277
+ 268 2030
+ 265 2031
+ 263 2032
+ 272 2033
+ 319 320
+ 317 2035
+ 316 2036
+ 314 2037
+ 277 2038
= 2039 1
+ 272 2032
+ 263 2041
+ 277 2037
+ 314 2043
= 2044 347
= 2043 1
+ 272 2031
+ 265 2047
+ 277 2036
+ 316 2049
= 2050 369
= 2049 1
+ 272 2030
+ 268 2053
+ 277 2035
+ 317 2055
= 2056 412
+ 277 470
+ 319 545
= 2058 2059
spec 552 271 553
spec 2060 277 2061
refl 2054
law 2063
subst 2057 2053 1833 2062 2064
+ 277 412
+ 317 545
= 2066 2067
spec 552 268 553
spec 2068 2030 2069
subst 2052 2054 1834 2065 2070
refl 2048
law 2072
subst 2051 2047 1834 2071 2073
+ 277 369
+ 316 545
= 2075 2076
spec 552 265 553
spec 2077 2031 2078
subst 2046 2048 1835 2074 2079
refl 2042
law 2081
subst 2045 2041 1835 2080 2082
+ 277 347
+ 314 545
= 2084 2085
spec 552 263 553
spec 2086 2032 2087
subst 2040 2042 1836 2083 2088
+ 277 2023
+ 272 2090
+ 320 2027
+ 277 2092
= 2093 545
= 2092 1
+ 277 2022
+ 263 2096
+ 320 2026
+ 314 2098
= 2099 347
= 2098 1
+ 277 2021
+ 265 2102
+ 320 2025
+ 316 2104
= 2105 369
= 2104 1
+ 277 271
+ 268 2108
+ 320 319
+ 317 2110
= 2111 412
+ 1 320
= 549 2113
spec 15 277 98
spec 2114 271 2115
refl 2109
law 2117
subst 2112 2108 2030 2116 2118
+ 320 412
+ 317 549
= 2120 2121
spec 759 268 760
spec 2122 271 2123
subst 2107 2109 2031 2119 2124
refl 2103
law 2126
subst 2106 2102 2031 2125 2127
+ 320 369
+ 316 549
= 2129 2130
spec 759 265 760
spec 2131 2021 2132
subst 2101 2103 2032 2128 2133
refl 2097
law 2135
subst 2100 2096 2032 2134 2136
+ 320 347
+ 314 549
= 2138 2139
spec 759 263 760
spec 2140 2022 2141
subst 2095 2097 2033 2137 2142
refl 2091
law 2144
subst 2094 2090 2033 2143 2145
+ 1839 1
+ 277 549
= 2147 2148
spec 964 277 965
spec 2149 2023 2150
subst 2029 2091 2034 2146 2151
subst 2029 2034 1836 2089 2152
+ 1832 187
+ 1839 211
= 2155 2147
= 211 1
+ 263 271
+ 265 268
+ 2158 2159
+ 314 319
+ 316 317
+ 2161 2162
= 2163 1
+ 271 2159
+ 263 2165
+ 319 2162
+ 314 2167
= 2168 347
= 2167 1
+ 271 268
+ 265 2171
+ 319 317
+ 316 2173
= 2174 369
+ 1 319
= 470 2176
spec 15 271 98
spec 2177 268 2178
refl 2172
law 2180
subst 2175 2171 2021 2179 2181
+ 319 369
+ 316 470
= 2183 2184
spec 479 265 480
spec 2185 268 2186
subst 2170 2172 2022 2182 2187
refl 2166
law 2189
subst 2169 2165 2022 2188 2190
+ 2161 1
+ 314 470
= 2192 2193
spec 1024 271 1025
spec 2194 2159 2195
subst 2164 2166 2023 2191 2196
+ 2158 186
+ 2161 210
= 2199 2192
= 210 1
* 5 17
+ 1441 2202
* 77 2203
* 5 76
* 17 100
+ 2205 2206
* 79 2207
= 2208 1
* 77 1441
* 77 2202
+ 2210 2211
* 79 2205
* 79 2206
+ 2213 2214
= 2215 1
+ 265 2211
+ 316 2214
= 2218 369
= 2214 1
* 5 1406
* 17 1408
= 2222 57
refl 2221
law 2224
subst 2223 1406 260 1414 2225
* 1564 17
spec 1647 17 1648
* 78 17
* 239 100
= 2230 1441
refl 2229
law 2232
subst 2231 78 1564 1804 2233
= 1 2230
* 239 1
* 79 57
= 2236 2237
* 117 1
* 106 46
= 2239 2240
all 2241
spec 73 77 98
spec 2242 5 2243
spec 2238 17 2244
subst 2235 2229 2211 2245 2233
subst 2220 2229 2227 2234 2246
subst 2220 2227 2221 2228 2247
subst 2220 2221 268 2226 2248
refl 2217
law 2250
subst 2219 2211 268 2249 2251
+ 1 2214
= 2215 2253
= 2213 1
* 1 112
* 5 138
= 2257 46
refl 2256
law 2259
subst 2258 112 264 1641 2260
* 1283 100
spec 1420 100 1422
* 87 100
* 86 76
= 2265 1706
refl 2264
law 2267
subst 2266 87 1283 1534 2268
= 1 2265
* 86 1
* 79 46
= 2271 2272
spec 2242 1 2243
spec 2273 100 2274
subst 2270 2264 2210 2275 2268
subst 2255 2264 2262 2269 2276
subst 2255 2262 2256 2263 2277
subst 2255 2256 265 2261 2278
refl 2212
law 2280
subst 2254 2210 265 2279 2281
subst 2216 2217 2159 2252 2282
+ 2205 1
* 79 2284
+ 2213 80
= 2285 2286
* 106 8
+ 117 107
= 2288 2289
all 2290
spec 61 77 98
spec 2291 1441 2292
spec 2287 2202 2293
subst 2209 2212 2159 2283 2294
= 210 80
= 204 1
+ 2202 1441
+ 2206 1
+ 1 2206
= 2299 2300
spec 15 2202 98
spec 2301 1441 2302
+ 2202 176
+ 2206 203
= 2305 2299
* 76 1
= 2307 1706
spec 53 100 98
spec 2308 1 2309
refl 2304
law 2311
subst 2306 176 1441 2310 2312
+ 1 203
= 204 2314
= 176 1441
spec 53 17 98
spec 2316 5 2317
refl 177
law 2319
subst 2315 56 2202 2318 2320
subst 2297 2304 2298 2313 2321
subst 2297 2298 2203 2303 2322
refl 186
law 2324
subst 2296 177 2203 2323 2325
subst 2201 2204 2159 2295 2326
refl 2198
law 2328
subst 2200 186 2159 2327 2329
+ 1 210
= 211 2331
= 160 1
* 1 17
* 5 100
+ 2334 2335
* 79 2336
+ 2335 272
* 106 2338
= 2339 1
* 79 2334
* 79 2335
+ 2341 2342
* 106 2335
* 106 272
+ 2344 2345
= 2346 1
+ 263 2342
+ 314 2345
= 2349 347
= 2345 1
* 17 1675
= 2352 57
refl 1409
law 2354
subst 2353 1408 266 1678 2355
spec 1373 100 1379
* 86 100
* 234 76
= 2359 1706
refl 2358
law 2361
subst 2360 86 1284 1540 2362
= 1 2359
* 234 1
* 106 57
= 2365 2366
* 142 1
* 132 46
= 2368 2369
all 2370
spec 73 79 98
spec 2371 5 2372
spec 2367 100 2373
subst 2364 2358 2342 2374 2362
subst 2351 2358 1298 2363 2375
subst 2351 1298 1409 2357 2376
subst 2351 1409 271 2356 2377
refl 2348
law 2379
subst 2350 2342 271 2378 2380
+ 1 2345
= 2346 2382
= 2344 1
* 1 239
* 5 1361
= 2386 46
refl 2385
law 2388
subst 2387 239 262 1367 2389
* 1411 17
spec 1684 17 1685
* 80 17
* 117 100
= 2394 1441
refl 2393
law 2396
subst 2395 80 1411 1798 2397
= 1 2394
spec 2371 1 2372
spec 2241 17 2400
subst 2399 2393 2341 2401 2397
subst 2384 2393 2391 2398 2402
subst 2384 2391 2385 2392 2403
subst 2384 2385 263 2390 2404
refl 2343
law 2406
subst 2383 2341 263 2405 2407
subst 2347 2348 2158 2381 2408
+ 2335 1
* 106 2410
+ 2344 107
= 2411 2412
* 132 8
+ 142 133
= 2414 2415
all 2416
spec 61 79 98
spec 2417 2334 2418
spec 2413 2335 2419
subst 2340 2343 2158 2409 2420
= 160 107
= 155 1
+ 2334 153
+ 2335 154
= 2425 2410
spec 2308 5 2309
refl 2424
law 2428
subst 2426 153 2335 2427 2429
+ 1 154
= 155 2431
spec 2316 1 2317
refl 168
law 2434
subst 2432 57 2334 2433 2435
subst 2423 2424 2336 2430 2436
refl 185
law 2438
subst 2422 168 2336 2437 2439
subst 2333 2337 2158 2421 2440
refl 187
law 2442
subst 2332 185 2158 2441 2443
subst 2157 2198 2160 2330 2444
subst 2157 2160 2023 2197 2445
refl 2154
law 2447
subst 2156 187 2023 2446 2448
+ 1 211
= 212 2450
= 116 1
+ 277 272
spec 2114 272 2115
+ 277 154
+ 320 115
= 2456 549
spec 1613 17 1614
refl 2455
law 2459
subst 2457 154 272 2458 2460
+ 1 115
= 116 2462
spec 1335 100 1336
refl 184
law 2465
subst 2463 115 277 2464 2466
subst 2452 2455 2453 2461 2467
subst 2452 2453 1832 2454 2468
refl 188
law 2470
subst 2451 184 1832 2469 2471
subst 2020 2154 2024 2449 2472
subst 2020 2024 1836 2153 2473
refl 2017
law 2475
subst 2019 188 1836 2474 2476
+ 1 212
= 213 2478
= 113 1
+ 278 275
spec 1959 275 1960
+ 278 182
+ 321 112
= 2484 859
spec 1603 17 1604
refl 2483
law 2487
subst 2485 182 275 2486 2488
+ 1 112
= 113 2490
spec 1325 100 1326
refl 183
law 2493
subst 2491 104 278 2492 2494
subst 2480 2483 2481 2489 2495
subst 2480 2481 1831 2482 2496
refl 189
law 2498
subst 2479 183 1831 2497 2499
subst 1830 2017 1837 2477 2500
subst 1830 1837 304 2016 2501
refl 247
law 2503
subst 1829 189 304 2502 2504
subst 297 1030 312 1827 2505
subst 297 312 294 1029 2506
subst 296 247 294 2507 2504
+ 311 304
+ 340 328
= 2510 1
+ 310 304
+ 261 2512
+ 339 328
+ 271 2514
= 2515 345
= 2514 1
+ 265 290
+ 263 2518
+ 267 2519
+ 317 400
+ 316 2521
+ 314 2522
+ 329 2523
= 2524 1
+ 267 2518
+ 263 2526
+ 329 2522
+ 314 2528
= 2529 347
+ 329 369
+ 316 410
= 2531 2532
spec 1056 265 1057
spec 2533 290 2534
refl 2527
law 2536
subst 2530 2526 292 2535 2537
+ 329 347
+ 314 410
= 2539 2540
spec 1056 263 1057
spec 2541 2518 2542
subst 2525 2527 293 2538 2543
+ 309 304
+ 267 2545
+ 338 328
+ 329 2547
= 2548 410
= 2547 1
+ 268 288
+ 265 2551
+ 263 2552
+ 269 2553
+ 317 399
+ 316 2555
+ 314 2556
+ 330 2557
= 2558 1
+ 269 2552
+ 263 2560
+ 330 2556
+ 314 2562
= 2563 347
= 2562 1
+ 269 2551
+ 265 2566
+ 330 2555
+ 316 2568
= 2569 369
+ 330 412
+ 317 466
= 2571 2572
* 100 350
+ 2574 8
+ 2574 1
+ 5 2576
= 2575 2577
all 2578
spec 34 269 98
spec 2579 268 2580
spec 2573 288 2581
refl 2567
law 2583
subst 2570 2566 290 2582 2584
+ 330 369
+ 316 466
= 2586 2587
spec 2579 265 2580
spec 2588 2551 2589
subst 2565 2567 2518 2585 2590
refl 2561
law 2592
subst 2564 2560 2518 2591 2593
+ 330 347
+ 314 466
= 2595 2596
spec 2579 263 2580
spec 2597 2552 2598
subst 2559 2561 2519 2594 2599
+ 308 304
+ 269 2601
+ 337 328
+ 330 2603
= 2604 466
= 2603 1
+ 268 287
+ 265 2607
+ 263 2608
+ 270 2609
+ 317 398
+ 316 2611
+ 314 2612
+ 331 2613
= 2614 1
+ 270 2608
+ 263 2616
+ 331 2612
+ 314 2618
= 2619 347
= 2618 1
+ 270 2607
+ 265 2622
+ 331 2611
+ 316 2624
= 2625 369
+ 331 412
+ 317 468
= 2627 2628
spec 1086 268 1087
spec 2629 287 2630
refl 2623
law 2632
subst 2626 2622 2551 2631 2633
+ 331 369
+ 316 468
= 2635 2636
spec 1086 265 1087
spec 2637 2607 2638
subst 2621 2623 2552 2634 2639
refl 2617
law 2641
subst 2620 2616 2552 2640 2642
+ 331 347
+ 314 468
= 2644 2645
spec 1086 263 1087
spec 2646 2608 2647
subst 2615 2617 2553 2643 2648
+ 307 304
+ 270 2650
+ 336 328
+ 331 2652
= 2653 468
= 2652 1
+ 272 284
+ 271 2656
+ 268 2657
+ 265 2658
+ 263 2659
+ 273 2660
+ 277 395
+ 319 2662
+ 317 2663
+ 316 2664
+ 314 2665
+ 278 2666
= 2667 1
+ 273 2659
+ 263 2669
+ 278 2665
+ 314 2671
= 2672 347
= 2671 1
+ 273 2658
+ 265 2675
+ 278 2664
+ 316 2677
= 2678 369
= 2677 1
+ 273 2657
+ 268 2681
+ 278 2663
+ 317 2683
= 2684 412
= 2683 1
+ 273 2656
+ 271 2687
+ 278 2662
+ 319 2689
= 2690 470
+ 278 545
+ 277 632
= 2692 2693
+ 321 8
+ 5 859
= 2695 2696
all 2697
spec 34 273 98
spec 2698 272 2699
spec 2694 284 2700
refl 2688
law 2702
subst 2691 2687 286 2701 2703
+ 278 470
+ 319 632
= 2705 2706
spec 2698 271 2699
spec 2707 2656 2708
subst 2686 2688 287 2704 2709
refl 2682
law 2711
subst 2685 2681 287 2710 2712
+ 278 412
+ 317 632
= 2714 2715
spec 2698 268 2699
spec 2716 2657 2717
subst 2680 2682 2607 2713 2718
refl 2676
law 2720
subst 2679 2675 2607 2719 2721
+ 278 369
+ 316 632
= 2723 2724
spec 2698 265 2699
spec 2725 2658 2726
subst 2674 2676 2608 2722 2727
refl 2670
law 2729
subst 2673 2669 2608 2728 2730
+ 278 347
+ 314 632
= 2732 2733
spec 2698 263 2699
spec 2734 2659 2735
subst 2668 2670 2609 2731 2736
+ 306 304
+ 273 2738
+ 335 328
+ 278 2740
= 2741 632
= 2740 1
+ 272 283
+ 271 2744
+ 268 2745
+ 265 2746
+ 263 2747
+ 274 2748
+ 277 394
+ 319 2750
+ 317 2751
+ 316 2752
+ 314 2753
+ 279 2754
= 2755 1
+ 274 2747
+ 263 2757
+ 279 2753
+ 314 2759
= 2760 347
= 2759 1
+ 274 2746
+ 265 2763
+ 279 2752
+ 316 2765
= 2766 369
= 2765 1
+ 274 2745
+ 268 2769
+ 279 2751
+ 317 2771
= 2772 412
= 2771 1
+ 274 2744
+ 271 2775
+ 279 2750
+ 319 2777
= 2778 470
+ 279 545
+ 277 634
= 2780 2781
+ 333 8
+ 5 1195
= 2783 2784
all 2785
spec 34 274 98
spec 2786 272 2787
spec 2782 283 2788
refl 2776
law 2790
subst 2779 2775 2656 2789 2791
+ 279 470
+ 319 634
= 2793 2794
spec 2786 271 2787
spec 2795 2744 2796
subst 2774 2776 2657 2792 2797
refl 2770
law 2799
subst 2773 2769 2657 2798 2800
+ 279 412
+ 317 634
= 2802 2803
spec 2786 268 2787
spec 2804 2745 2805
subst 2768 2770 2658 2801 2806
refl 2764
law 2808
subst 2767 2763 2658 2807 2809
+ 279 369
+ 316 634
= 2811 2812
spec 2786 265 2787
spec 2813 2746 2814
subst 2762 2764 2659 2810 2815
refl 2758
law 2817
subst 2761 2757 2659 2816 2818
+ 279 347
+ 314 634
= 2820 2821
spec 2786 263 2787
spec 2822 2747 2823
subst 2756 2758 2660 2819 2824
+ 305 304
+ 274 2826
+ 334 328
+ 279 2828
= 2829 634
= 2828 1
+ 275 281
+ 272 2832
+ 271 2833
+ 268 2834
+ 265 2835
+ 263 2836
+ 276 2837
+ 264 392
+ 277 2839
+ 319 2840
+ 317 2841
+ 316 2842
+ 314 2843
+ 332 2844
= 2845 1
+ 276 2836
+ 263 2847
+ 332 2843
+ 314 2849
= 2850 347
= 2849 1
+ 276 2835
+ 265 2853
+ 332 2842
+ 316 2855
= 2856 369
= 2855 1
+ 276 2834
+ 268 2859
+ 332 2841
+ 317 2861
= 2862 412
= 2861 1
+ 276 2833
+ 271 2865
+ 332 2840
+ 319 2867
= 2868 470
= 2867 1
+ 276 2832
+ 272 2871
+ 332 2839
+ 277 2873
= 2874 545
+ 332 636
+ 264 750
= 2876 2877
spec 1141 275 1142
spec 2878 281 2879
refl 2872
law 2881
subst 2875 2871 283 2880 2882
+ 332 545
+ 277 750
= 2884 2885
spec 1141 272 1142
spec 2886 2832 2887
subst 2870 2872 2744 2883 2888
refl 2866
law 2890
subst 2869 2865 2744 2889 2891
+ 332 470
+ 319 750
= 2893 2894
spec 1141 271 1142
spec 2895 2833 2896
subst 2864 2866 2745 2892 2897
refl 2860
law 2899
subst 2863 2859 2745 2898 2900
+ 332 412
+ 317 750
= 2902 2903
spec 1141 268 1142
spec 2904 2834 2905
subst 2858 2860 2746 2901 2906
refl 2854
law 2908
subst 2857 2853 2746 2907 2909
+ 332 369
+ 316 750
= 2911 2912
spec 1141 265 1142
spec 2913 2835 2914
subst 2852 2854 2747 2910 2915
refl 2848
law 2917
subst 2851 2847 2747 2916 2918
+ 332 347
+ 314 750
= 2920 2921
spec 1141 263 1142
spec 2922 2836 2923
subst 2846 2848 2748 2919 2924
+ 279 304
+ 276 2926
+ 333 328
+ 332 2928
= 2929 750
= 2928 1
+ 279 303
+ 263 2932
+ 333 327
+ 314 2934
= 2935 347
= 2934 1
+ 279 302
+ 265 2938
+ 333 326
+ 316 2940
= 2941 369
= 2940 1
+ 279 301
+ 268 2944
+ 333 325
+ 317 2946
= 2947 412
= 2946 1
+ 279 300
+ 271 2950
+ 333 324
+ 319 2952
= 2953 470
= 2952 1
+ 279 299
+ 272 2956
+ 333 323
+ 277 2958
= 2959 545
= 2958 1
+ 279 298
+ 275 2962
+ 333 322
+ 264 2964
= 2965 636
= 2964 1
+ 279 278
+ 277 2968
+ 333 321
+ 320 2970
= 2971 549
spec 1197 278 1198
refl 2969
law 2974
subst 2972 2968 280 2973 2975
+ 333 549
+ 320 1195
= 2977 2978
spec 1211 277 1212
spec 2979 278 2980
subst 2967 2969 281 2976 2981
refl 2963
law 2983
subst 2966 2962 281 2982 2984
+ 333 636
+ 264 1195
= 2986 2987
spec 1211 275 1212
spec 2988 298 2989
subst 2961 2963 2832 2985 2990
refl 2957
law 2992
subst 2960 2956 2832 2991 2993
+ 333 545
+ 277 1195
= 2995 2996
spec 1211 272 1212
spec 2997 299 2998
subst 2955 2957 2833 2994 2999
refl 2951
law 3001
subst 2954 2950 2833 3000 3002
+ 333 470
+ 319 1195
= 3004 3005
spec 1211 271 1212
spec 3006 300 3007
subst 2949 2951 2834 3003 3008
refl 2945
law 3010
subst 2948 2944 2834 3009 3011
+ 333 412
+ 317 1195
= 3013 3014
spec 1211 268 1212
spec 3015 301 3016
subst 2943 2945 2835 3012 3017
refl 2939
law 3019
subst 2942 2938 2835 3018 3020
+ 333 369
+ 316 1195
= 3022 3023
spec 1211 265 1212
spec 3024 302 3025
subst 2937 2939 2836 3021 3026
refl 2933
law 3028
subst 2936 2932 2836 3027 3029
+ 333 347
+ 314 1195
= 3031 3032
spec 1211 263 1212
spec 3033 303 3034
subst 2931 2933 2837 3030 3035
refl 2927
law 3037
subst 2930 2926 2837 3036 3038
spec 1239 304 1245
subst 2831 2927 2838 3039 3040
subst 2831 2838 2748 2925 3041
refl 2827
law 3043
subst 2830 2826 2748 3042 3044
+ 335 1
+ 279 1237
= 3046 3047
+ 333 5
+ 3049 1
= 3050 2783
all 3051
spec 23 274 98
spec 3052 305 3053
spec 3048 304 3054
subst 2743 2827 2749 3045 3055
subst 2743 2749 2660 2825 3056
refl 2739
law 3058
subst 2742 2738 2660 3057 3059
+ 336 1
+ 278 3046
= 3061 3062
+ 321 5
+ 3064 1
= 3065 2695
all 3066
spec 23 273 98
spec 3067 306 3068
spec 3063 304 3069
subst 2655 2739 2661 3060 3070
subst 2655 2661 2609 2737 3071
refl 2651
law 3073
subst 2654 2650 2609 3072 3074
+ 337 1
+ 331 3061
= 3076 3077
spec 1258 307 1259
spec 3078 304 3079
subst 2606 2651 2610 3075 3080
subst 2606 2610 2553 2649 3081
refl 2602
law 3083
subst 2605 2601 2553 3082 3084
+ 338 1
+ 330 3076
= 3086 3087
+ 2574 5
+ 3089 1
= 3090 2575
all 3091
spec 23 269 98
spec 3092 308 3093
spec 3088 304 3094
subst 2550 2602 2554 3085 3095
subst 2550 2554 2519 2600 3096
refl 2546
law 3098
subst 2549 2545 2519 3097 3099
+ 339 1
+ 329 3086
= 3101 3102
spec 1273 309 1274
spec 3103 304 3104
subst 2517 2546 2520 3100 3105
subst 2517 2520 293 2544 3106
refl 2513
law 3108
subst 2516 2512 293 3107 3109
+ 340 1
+ 271 3101
= 3111 3112
+ 319 5
+ 3114 1
+ 319 8
= 3115 3116
all 3117
spec 23 261 98
spec 3118 310 3119
spec 3113 304 3120
subst 2511 2513 294 3110 3121
+ 311 197
+ 340 244
= 3124 3111
= 244 1
+ 271 298
+ 265 3127
+ 272 275
+ 268 3129
+ 263 3130
+ 3128 3131
+ 319 322
+ 316 3133
+ 277 264
+ 317 3135
+ 314 3136
+ 3134 3137
= 3138 1
+ 263 302
+ 265 3140
+ 316 347
+ 314 369
= 3142 3143
spec 378 263 379
spec 3144 302 3145
+ 3127 3131
+ 265 3147
+ 3133 3137
+ 316 3149
= 3150 369
= 3149 1
+ 268 300
+ 263 3153
+ 271 3154
+ 317 324
+ 314 3156
+ 319 3157
= 3158 1
+ 271 3153
+ 263 3160
+ 319 3156
+ 314 3162
= 3163 347
+ 319 412
+ 317 470
= 3165 3166
spec 479 268 480
spec 3167 300 3168
refl 3161
law 3170
subst 3164 3160 302 3169 3171
+ 319 347
= 3173 2193
spec 479 263 480
spec 3174 3153 3175
subst 3159 3161 3140 3172 3176
+ 298 3131
+ 271 3178
+ 322 3137
+ 319 3180
= 3181 470
= 3180 1
+ 272 1831
+ 268 3184
+ 263 3185
+ 277 3186
+ 277 1838
+ 317 3188
+ 314 3189
+ 320 3190
= 3191 1
+ 277 3185
+ 263 3193
+ 320 3189
+ 314 3195
= 3196 347
= 3195 1
+ 277 3184
+ 268 3199
+ 320 3188
+ 317 3201
= 3202 412
= 3201 1
+ 277 1831
+ 272 3205
+ 320 1838
+ 277 3207
= 3208 545
+ 320 636
+ 264 549
= 3210 3211
spec 759 275 760
spec 3212 278 3213
refl 3206
law 3215
subst 3209 3205 299 3214 3216
+ 320 545
= 3218 2148
spec 759 272 760
spec 3219 1831 3220
subst 3204 3206 300 3217 3221
refl 3200
law 3223
subst 3203 3199 300 3222 3224
spec 2122 3184 2123
subst 3198 3200 3153 3225 3226
refl 3194
law 3228
subst 3197 3193 3153 3227 3229
spec 2140 3185 2141
subst 3192 3194 3154 3230 3231
+ 278 3131
+ 277 3233
+ 321 3137
+ 320 3235
= 3236 549
= 3235 1
+ 278 3130
+ 263 3239
+ 321 3136
+ 314 3241
= 3242 347
= 3241 1
+ 278 3129
+ 268 3245
+ 321 3135
+ 317 3247
= 3248 412
= 3247 1
+ 272 2481
+ 321 264
+ 277 3252
= 3253 545
refl 3251
law 3255
subst 3254 2481 1831 2482 3256
spec 1967 275 1968
subst 3250 3251 3184 3257 3258
refl 3246
law 3260
subst 3249 3245 3184 3259 3261
spec 1985 3129 1986
subst 3244 3246 3185 3262 3263
refl 3240
law 3265
subst 3243 3239 3185 3264 3266
spec 2003 3130 2004
subst 3238 3240 3186 3267 3268
refl 3234
law 3270
subst 3237 3233 3186 3269 3271
spec 930 3131 936
subst 3183 3234 3187 3272 3273
subst 3183 3187 3154 3232 3274
refl 3179
law 3276
subst 3182 3178 3154 3275 3277
+ 3133 1
+ 319 928
= 3279 3280
spec 979 298 980
spec 3281 3131 3282
subst 3152 3179 3155 3278 3283
subst 3152 3155 3140 3177 3284
refl 3148
law 3286
subst 3151 3147 3140 3285 3287
+ 3134 1
+ 316 3279
= 3289 3290
spec 1009 3127 1010
spec 3291 3131 3292
subst 3139 3148 3141 3288 3293
subst 3139 3141 304 3146 3294
+ 3128 196
+ 3134 243
= 3297 3289
= 243 1
* 1567 17
* 1572 100
= 3301 1
* 1566 17
+ 2391 3303
* 1569 100
* 1571 100
+ 3305 3306
= 3307 1
+ 263 3303
+ 314 3306
= 3310 347
= 3306 1
* 1565 17
+ 2227 3313
* 262 100
* 1570 100
+ 3315 3316
= 3317 1
+ 268 3313
+ 317 3316
= 3320 412
= 3316 1
+ 154 182
+ 115 112
= 3324 1
+ 272 182
+ 277 112
= 3327 545
refl 3326
law 3329
subst 3328 182 275 2486 3330
= 3324 2490
refl 3323
law 3333
subst 3332 154 272 2458 3334
subst 3325 3326 3129 3331 3335
spec 1622 17 1629
subst 3322 3323 3129 3336 3337
refl 3319
law 3339
subst 3321 3313 3129 3338 3340
+ 1 3316
= 3317 3342
= 3315 1
subst 3344 2221 268 2226 2228
refl 3314
law 3346
subst 3343 2227 268 3345 3347
subst 3318 3319 3130 3341 3348
spec 1657 17 1665
subst 3312 3314 3130 3349 3350
refl 3309
law 3352
subst 3311 3303 3130 3351 3353
+ 1 3306
= 3307 3355
= 3305 1
subst 3357 2385 263 2390 2392
refl 3304
law 3359
subst 3356 2391 263 3358 3360
subst 3308 3309 3131 3354 3361
spec 1694 17 1703
subst 3302 3304 3131 3362 3363
= 243 1441
refl 196
law 3366
subst 3365 83 1567 1817 3367
subst 3299 3300 3131 3364 3368
refl 3296
law 3370
subst 3298 196 3131 3369 3371
+ 1 243
= 244 3373
= 238 1
* 1287 100
* 1292 76
= 3377 1
* 1286 100
+ 2262 3379
* 1284 76
* 1291 76
+ 3381 3382
= 3383 1
+ 265 3379
+ 316 3382
= 3386 369
= 3382 1
* 1285 100
+ 1298 3389
* 1289 76
* 1290 76
+ 3391 3392
= 3393 1
+ 271 3389
+ 319 3392
= 3396 470
= 3392 1
+ 115 104
+ 114 111
= 3400 1
+ 277 104
+ 320 111
= 3403 549
refl 3402
law 3405
subst 3404 104 278 2492 3406
+ 1 111
= 3400 3408
refl 3399
law 3410
subst 3409 115 277 2464 3411
subst 3401 3402 298 3407 3412
spec 1344 100 1351
subst 3398 3399 298 3413 3414
refl 3395
law 3416
subst 3397 3389 298 3415 3417
+ 1 3392
= 3393 3419
= 3391 1
subst 3421 1409 271 2356 2357
refl 3390
law 3423
subst 3420 1298 271 3422 3424
subst 3394 3395 3127 3418 3425
spec 1388 100 1397
subst 3388 3390 3127 3426 3427
refl 3385
law 3429
subst 3387 3379 3127 3428 3430
+ 1 3382
= 3383 3432
= 3381 1
subst 3434 2256 265 2261 2263
refl 3380
law 3436
subst 3433 2262 265 3435 3437
subst 3384 3385 3128 3431 3438
spec 1431 100 1438
subst 3378 3380 3128 3439 3440
= 238 1706
refl 195
law 3443
subst 3442 90 1287 1553 3444
subst 3375 3376 3128 3441 3445
refl 197
law 3447
subst 3374 195 3128 3446 3448
subst 3126 3296 3132 3372 3449
subst 3126 3132 304 3295 3450
refl 3123
law 3452
subst 3125 197 304 3451 3453
+ 1 244
= 245 3455
= 208 1
+ 273 276
+ 270 3458
+ 269 3459
+ 267 3460
+ 261 3461
+ 1105 3462
+ 278 332
+ 331 3464
+ 330 3465
+ 329 3466
+ 271 3467
+ 1110 3468
= 3469 1
+ 273 305
+ 270 3471
+ 269 3472
+ 267 3473
+ 261 3474
+ 274 3475
+ 278 334
+ 331 3477
+ 330 3478
+ 329 3479
+ 271 3480
+ 279 3481
= 3482 1
+ 274 3474
+ 261 3484
+ 279 3480
+ 271 3486
= 3487 345
= 3486 1
+ 274 3473
+ 267 3490
+ 279 3479
+ 329 3492
= 3493 410
= 3492 1
+ 274 3472
+ 269 3496
+ 279 3478
+ 330 3498
= 3499 466
= 3498 1
+ 274 3471
+ 270 3502
+ 279 3477
+ 331 3504
= 3505 468
+ 279 632
+ 278 634
= 3507 3508
spec 2786 273 2787
spec 3509 305 3510
refl 3503
law 3512
subst 3506 3502 307 3511 3513
+ 279 468
+ 331 634
= 3515 3516
spec 2786 270 2787
spec 3517 3471 3518
subst 3501 3503 308 3514 3519
refl 3497
law 3521
subst 3500 3496 308 3520 3522
+ 279 466
+ 330 634
= 3524 3525
spec 2786 269 2787
spec 3526 3472 3527
subst 3495 3497 309 3523 3528
refl 3491
law 3530
subst 3494 3490 309 3529 3531
+ 279 410
+ 329 634
= 3533 3534
spec 2786 267 2787
spec 3535 3473 3536
subst 3489 3491 310 3532 3537
refl 3485
law 3539
subst 3488 3484 310 3538 3540
+ 279 345
+ 271 634
= 3542 3543
spec 2786 261 2787
spec 3544 3474 3545
subst 3483 3485 311 3541 3546
+ 279 3462
+ 274 3548
+ 333 3468
+ 279 3550
= 3551 634
= 3550 1
+ 279 3461
+ 261 3554
+ 333 3467
+ 271 3556
= 3557 345
= 3556 1
+ 279 3460
+ 267 3560
+ 333 3466
+ 329 3562
= 3563 410
= 3562 1
+ 279 3459
+ 269 3566
+ 333 3465
+ 330 3568
= 3569 466
= 3568 1
+ 279 3458
+ 270 3572
+ 333 3464
+ 331 3574
= 3575 468
= 3574 1
+ 279 276
+ 273 3578
+ 333 332
+ 278 3580
= 3581 632
spec 1197 276 1198
refl 3579
law 3584
subst 3582 3578 305 3583 3585
spec 1205 276 1213
subst 3577 3579 3471 3586 3587
refl 3573
law 3589
subst 3576 3572 3471 3588 3590
+ 333 468
+ 331 1195
= 3592 3593
spec 1211 270 1212
spec 3594 3458 3595
subst 3571 3573 3472 3591 3596
refl 3567
law 3598
subst 3570 3566 3472 3597 3599
spec 1221 3459 1222
subst 3565 3567 3473 3600 3601
refl 3561
law 3603
subst 3564 3560 3473 3602 3604
+ 333 410
+ 329 1195
= 3606 3607
spec 1211 267 1212
spec 3608 3460 3609
subst 3559 3561 3474 3605 3610
refl 3555
law 3612
subst 3558 3554 3474 3611 3613
spec 1230 3461 1231
subst 3553 3555 3475 3614 3615
refl 3549
law 3617
subst 3552 3548 3475 3616 3618
+ 1110 1
+ 279 1195
= 3620 3621
spec 3052 279 3053
spec 3622 3462 3623
subst 3470 3549 3476 3619 3624
subst 3470 3476 311 3547 3625
+ 1105 180
+ 1110 207
= 3628 3620
= 207 1
+ 269 270
+ 267 3631
+ 261 3632
+ 3458 3633
+ 330 331
+ 329 3635
+ 271 3636
+ 3464 3637
= 3638 1
+ 270 276
+ 269 3640
+ 267 3641
+ 261 3642
+ 273 3643
+ 331 332
+ 330 3645
+ 329 3646
+ 271 3647
+ 278 3648
= 3649 1
+ 273 3642
+ 261 3651
+ 278 3647
+ 271 3653
= 3654 345
= 3653 1
+ 273 3641
+ 267 3657
+ 278 3646
+ 329 3659
= 3660 410
= 3659 1
+ 273 3640
+ 269 3663
+ 278 3645
+ 330 3665
= 3666 466
+ 278 468
+ 331 632
= 3668 3669
spec 2698 270 2699
spec 3670 276 3671
refl 3664
law 3673
subst 3667 3663 3459 3672 3674
+ 278 466
+ 330 632
= 3676 3677
spec 2698 269 2699
spec 3678 3640 3679
subst 3662 3664 3460 3675 3680
refl 3658
law 3682
subst 3661 3657 3460 3681 3683
+ 278 410
+ 329 632
= 3685 3686
spec 2698 267 2699
spec 3687 3641 3688
subst 3656 3658 3461 3684 3689
refl 3652
law 3691
subst 3655 3651 3461 3690 3692
+ 278 345
+ 271 632
= 3694 3695
spec 2698 261 2699
spec 3696 3642 3697
subst 3650 3652 3462 3693 3698
+ 276 3633
+ 273 3700
+ 332 3637
+ 278 3702
= 3703 632
= 3702 1
+ 276 3632
+ 261 3706
+ 332 3636
+ 271 3708
= 3709 345
= 3708 1
+ 276 3631
+ 267 3712
+ 332 3635
+ 329 3714
= 3715 410
= 3714 1
+ 276 270
+ 269 3718
+ 332 331
+ 330 3720
= 3721 466
+ 1 332
= 750 3723
spec 15 276 98
spec 3724 270 3725
refl 3719
law 3727
subst 3722 3718 3640 3726 3728
spec 1159 270 1160
subst 3717 3719 3641 3729 3730
refl 3713
law 3732
subst 3716 3712 3641 3731 3733
+ 332 410
+ 329 750
= 3735 3736
spec 1141 267 1142
spec 3737 3631 3738
subst 3711 3713 3642 3734 3739
refl 3707
law 3741
subst 3710 3706 3642 3740 3742
spec 1168 3632 1169
subst 3705 3707 3643 3743 3744
refl 3701
law 3746
subst 3704 3700 3643 3745 3747
+ 3464 1
= 3749 1149
spec 3067 276 3068
spec 3750 3633 3751
subst 3639 3701 3644 3748 3752
subst 3639 3644 3462 3699 3753
+ 3458 179
+ 3464 206
= 3756 3749
= 206 1
+ 261 270
+ 267 269
+ 3759 3760
+ 271 331
+ 329 330
+ 3762 3763
= 3764 1
+ 270 3760
+ 261 3766
+ 331 3763
+ 271 3768
= 3769 345
= 3768 1
+ 270 269
+ 267 3772
+ 331 330
+ 329 3774
= 3775 410
+ 1 331
= 468 3777
spec 15 270 98
spec 3778 269 3779
refl 3773
law 3781
subst 3776 3772 3631 3780 3782
+ 331 410
+ 329 468
= 3784 3785
spec 1086 267 1087
spec 3786 269 3787
subst 3771 3773 3632 3783 3788
refl 3767
law 3790
subst 3770 3766 3632 3789 3791
+ 3762 1
= 3793 1094
spec 3118 270 3119
spec 3794 3760 3795
subst 3765 3767 3633 3792 3796
+ 3759 178
+ 3762 205
= 3799 3793
= 205 1
* 79 2203
* 106 2207
= 3803 1
* 79 1441
* 79 2202
+ 3805 3806
* 106 2205
* 106 2206
+ 3808 3809
= 3810 1
+ 267 3806
+ 329 3809
= 3813 410
= 3809 1
* 86 17
* 234 100
= 3817 1441
refl 3816
law 3819
subst 3818 86 1284 1540 3820
= 1 3817
spec 2367 17 2373
subst 3822 3816 3806 3823 3820
subst 3815 3816 1306 3821 3824
subst 3815 1306 1360 1380 3825
subst 3815 1360 269 1370 3826
refl 3812
law 3828
subst 3814 3806 269 3827 3829
+ 1 3809
= 3810 3831
= 3808 1
* 80 100
* 117 76
= 3835 1706
refl 3834
law 3837
subst 3836 80 1411 1798 3838
= 1 3835
spec 2241 100 2400
subst 3840 3834 3805 3841 3838
subst 3833 3834 1575 3839 3842
subst 3833 1575 1674 1686 3843
subst 3833 1674 267 1681 3844
refl 3807
law 3846
subst 3832 3805 267 3845 3847
subst 3811 3812 3760 3830 3848
* 106 2284
+ 3808 107
= 3850 3851
spec 2417 1441 2418
spec 3852 2202 3853
subst 3804 3807 3760 3849 3854
= 205 107
refl 178
law 3857
subst 3856 177 2203 2323 3858
subst 3801 3802 3760 3855 3859
refl 3798
law 3861
subst 3800 178 3760 3860 3862
+ 1 205
= 206 3864
= 156 1
* 77 2336
* 79 2338
= 3868 1
* 77 2334
* 77 2335
+ 3870 3871
* 79 272
+ 2342 3873
= 3874 1
+ 261 3871
+ 271 3873
= 3877 345
= 3873 1
* 78 100
* 239 76
= 3881 1706
refl 3880
law 3883
subst 3882 78 1564 1804 3884
= 1 3881
spec 2238 100 2244
subst 3886 3880 3871 3887 3884
subst 3879 3880 1586 3885 3888
subst 3879 1586 1638 1649 3889
subst 3879 1638 270 1644 3890
refl 3876
law 3892
subst 3878 3871 270 3891 3893
+ 1 3873
= 3874 3895
= 2342 1
* 87 17
= 2358 1441
refl 3898
law 3900
subst 3899 87 1283 1534 3901
= 1 2358
spec 2273 17 2274
subst 3903 3898 3870 3904 3901
subst 3897 3898 1295 3902 3905
subst 3897 1295 1407 1423 3906
subst 3897 1407 261 1417 3907
refl 3872
law 3909
subst 3896 3870 261 3908 3910
subst 3875 3876 3759 3894 3911
* 79 2410
+ 2342 80
= 3913 3914
spec 2291 2334 2292
spec 3915 2335 3916
subst 3869 3872 3759 3912 3917
= 156 80
refl 175
law 3920
subst 3919 168 2336 2437 3921
subst 3866 3867 3759 3918 3922
refl 179
law 3924
subst 3865 175 3759 3923 3925
subst 3758 3798 3761 3863 3926
subst 3758 3761 3633 3797 3927
refl 3755
law 3929
subst 3757 179 3633 3928 3930
+ 1 206
= 207 3932
= 105 1
+ 276 273
spec 3724 273 3725
+ 276 173
+ 332 104
= 3938 750
refl 3937
law 3940
subst 3939 173 273 1337 3941
+ 1 104
= 105 3943
refl 174
law 3945
subst 3944 172 276 1615 3946
subst 3934 3937 3935 3942 3947
subst 3934 3935 3458 3936 3948
refl 180
law 3950
subst 3933 174 3458 3949 3951
subst 3630 3755 3634 3931 3952
subst 3630 3634 3462 3754 3953
refl 3627
law 3955
subst 3629 180 3462 3954 3956
+ 1 207
= 208 3958
= 102 1
+ 279 170
+ 333 101
= 3962 1195
refl 3961
law 3964
subst 3963 170 274 1327 3965
= 102 1331
refl 171
law 3968
subst 3967 101 279 1605 3969
subst 3960 3961 1190 3966 3970
subst 3960 1190 1105 1199 3971
refl 181
law 3973
subst 3959 171 1105 3972 3974
subst 3457 3627 3463 3957 3975
subst 3457 3463 311 3626 3976
refl 199
law 3978
subst 3456 181 311 3977 3979
subst 246 3123 2509 3454 3980
subst 246 2509 294 3122 3981
subst 246 294 247 2508 3982
subst 246 247 200 259 3983
mp 201 233 3984
intro 3985
+ 1706 251
+ 238 1441
= 3987 3988
= 1 242
subst 3990 83 90 98 1815
+ 195 193
refl 3992
law 3993
subst 3989 90 83 3991 3994
mp 198 3986 3995
mp 190 191 3996
intro 3997
mp 167 169 3998
intro 3999
mp 152 98 4000
intro 4001
gen 4002
mp 94 98 4003
intro 4004
dne 4005
mp 127 98 4006
intro 4007
gen 4008
mp 97 98 4009
intro 4010
dne 4011
intro 4012
gen 4013
gen 4014
gen 4015
gen 4016
gen 4017
gen 4018
gen 4019
gen 4020
intro 4021
s 1
* 56 4023
* 5 4023
* 17 4025
= 4024 4026
imp 71 4027
all 4028
* 46 0
* 1 0
* 5 4031
= 4030 4032
ind 71
* 56 0
= 4035 1
= 0 1
* 5 0
* 17 0
= 4039 57
= 1 4038
mul0 1
law 4042
refl 4031
law 4044
subst 4041 4031 0 4043 4045
refl 4038
law 4047
subst 4040 0 4031 4046 4048
= 1 4039
mul0 5
law 4051
subst 4050 4038 0 4052 4048
subst 4037 4038 4032 4049 4053
mul0 46
law 4055
subst 4036 0 4032 4054 4056
mp 4033 4034 4057
* 202 6
= 4059 1
+ 69 56
* 202 5
+ 4062 202
= 4063 1
+ 70 56
* 100 56
+ 4066 202
= 4067 1
+ 46 5
* 17 4069
+ 56 17
* 100 4071
= 4072 176
* 17 6
= 1 4074
mulS 5 1
law 4076
refl 4025
law 4078
subst 4075 4025 4069 4077 4079
refl 4070
law 4081
subst 4073 4069 4025 4080 4082
= 1 4072
+ 56 1
* 100 4085
+ 4066 176
= 4086 4087
* 76 8
+ 203 2307
= 4089 4090
all 4091
spec 61 17 98
spec 4092 46 4093
spec 4088 5 4094
subst 4084 4070 4065 4095 4082
subst 4068 4070 4026 4083 4096
+ 1 202
= 4063 4098
refl 4061
law 4100
subst 4099 69 70 98 4101
subst 4064 4065 4026 4097 4102
mulS 56 1
law 4104
subst 4060 4061 4026 4103 4105
intro 4106
gen 4107
mp 4029 4058 4108
gen 4109
gen 4110
mp 74 4022 4111
intro 4112
+ 100 17
* 4114 5
= 4115 1
* 1 18
* 5 4114
= 4118 1
+ 2334 51
+ 2335 2202
= 4121 1
+ 57 51
+ 153 2202
+ 153 1
= 4124 4125
spec 53 1 98
spec 52 5 4127
refl 4123
law 4129
subst 4126 51 46 4128 4130
+ 1 2202
= 4121 4132
spec 52 17 4127
refl 4120
law 4135
subst 4133 2334 57 4134 4136
subst 4122 4123 64 4131 4137
+ 100 1
* 5 4139
+ 2335 46
= 4140 4141
spec 61 1 98
spec 60 17 4143
spec 4142 5 4144
subst 4119 4120 64 4138 4145
* 4114 1
* 1 4114
= 4147 4148
spec 53 18 98
spec 4149 1 4150
subst 4116 4117 64 4146 4151
gen 4152
gen 4153
gen 4154
mp 68 4113 4155
intro 4156
+ 5 4023
* 17 4158
* 17 4023
+ 56 4160
= 4159 4161
imp 59 4162
all 4163
+ 1 0
* 5 4165
+ 46 4038
= 4166 4167
ind 59
+ 5 0
* 17 4170
= 4171 1
= 56 1
+ 46 0
+ 56 0
= 4175 4085
refl 4174
law 4177
subst 4176 0 4038 4053 4178
= 1 4175
add0 46
law 4181
subst 4180 4174 46 4182 4178
subst 4173 4174 4167 4179 4183
= 4171 57
add0 1
law 4186
refl 4166
law 4188
subst 4185 4165 1 4187 4189
subst 4172 46 4167 4184 4190
mp 4168 4169 4191
+ 17 6
* 100 4193
= 4194 1
* 17 9
s 18
* 100 4197
= 4198 1
+ 55 17
* 100 18
+ 4201 100
= 4202 1
+ 58 17
+ 202 153
+ 4205 100
= 4206 1
+ 57 17
+ 56 4208
+ 153 100
+ 202 4210
+ 202 1
= 4211 4212
* 100 6
= 1 4214
mulS 17 1
law 4216
refl 4160
law 4218
subst 4215 4160 4208 4217 4219
refl 4209
law 4221
subst 4213 4208 4160 4220 4222
+ 4205 1
+ 202 4125
= 4224 4225
+ 172 5
+ 4227 1
+ 172 8
= 4228 4229
all 4230
spec 23 56 98
spec 4231 57 4232
spec 4226 17 4233
subst 4207 4209 4161 4223 4234
+ 1 100
= 4202 4236
refl 4200
law 4238
subst 4237 55 58 98 4239
subst 4203 4204 4161 4235 4240
mulS 17 8
law 4242
subst 4199 4200 4161 4241 4243
= 4194 176
addS 5 1
law 4246
refl 4159
law 4248
subst 4245 4158 9 4247 4249
subst 4195 4196 4161 4244 4250
intro 4251
gen 4252
mp 4164 4192 4253
gen 4254
gen 4255
mp 62 4157 4256
intro 4257
* 4023 5
= 4025 4259
imp 52 4260
all 4261
= 4031 42
ind 52
= 4038 1
* 0 5
= 1 4266
spec 43 1 98
refl 42
law 4269
subst 4267 42 0 4268 4270
subst 4265 0 42 4271 4043
mp 4263 4264 4272
= 4074 1
= 4071 1
+ 51 5
* 6 17
= 1 4277
spec 49 1 98
spec 48 5 4279
refl 4259
law 4281
subst 4278 4259 4276 4280 4282
+ 1 17
= 4071 4284
refl 4069
law 4286
subst 4285 46 51 98 4287
subst 4275 4276 4259 4283 4288
subst 4274 4069 4259 4289 4077
intro 4290
gen 4291
mp 4262 4273 4292
gen 4293
mp 54 4258 4294
intro 4295
* 6 4023
+ 4025 4023
= 4297 4298
imp 48 4299
all 4300
* 4023 0
+ 4031 0
= 4302 4303
ind 48
* 6 0
= 4306 1
+ 4038 0
= 1 4308
add0 4031
law 4310
refl 4303
law 4312
subst 4309 4303 4031 4311 4313
subst 4037 4031 4303 4314 4046
mul0 4023
law 4316
subst 4307 0 4303 4315 4317
mp 4304 4305 4318
s 17
* 4320 6
= 4321 1
+ 45 6
* 4320 5
+ 4324 4320
= 4325 1
+ 47 6
+ 56 5
+ 4328 4320
= 4329 1
+ 47 5
s 4331
+ 4328 17
s 4333
= 4334 1
+ 4069 1
s 4336
+ 4071 5
s 4338
= 4339 1
+ 4069 4023
+ 4071 6
+ 1 6
= 4342 4343
refl 4341
law 4345
subst 4344 4069 4025 4080 4346
= 1 4342
addS 4069 1
law 4349
subst 4348 4341 4337 4350 4346
subst 4340 4341 4298 4347 4351
= 4334 4023
+ 4328 1
+ 4085 5
= 4354 4355
+ 202 5
+ 4357 1
+ 4212 5
= 4358 4359
all 4360
spec 29 46 98
spec 4361 1 4362
spec 4356 5 4363
refl 4332
law 4365
subst 4353 4331 4336 4364 4366
subst 4335 4337 4298 4352 4367
addS 47 5
law 4369
subst 4330 4332 4298 4368 4370
+ 1 4320
= 4325 4372
refl 4323
law 4374
subst 4373 45 47 98 4375
subst 4326 4327 4298 4371 4376
mulS 6 1
law 4378
subst 4322 4323 4298 4377 4379
intro 4380
gen 4381
mp 4301 4319 4382
gen 4383
mp 50 4296 4384
intro 4385
* 0 4023
= 4387 0
imp 43 4388
all 4389
* 0 0
= 4391 0
ind 43
mul0 0
law 4394
mp 4392 4393 4395
* 0 6
= 4397 1
+ 42 0
+ 4266 0
= 4400 1
add0 42
law 4402
subst 4401 42 0 98 4403
mulS 0 1
law 4405
subst 4398 4399 0 4404 4406
intro 4407
gen 4408
mp 4390 4396 4409
mp 44 4386 4410
intro 4411
+ 17 4023
= 4413 4158
imp 4414 37
imp 38 4415
all 4416
= 4170 4165
= 5 1
imp 4418 4419
ind 38
= 17 1
+ 17 0
= 4423 1
subst 4424 4165 1 4187 98
= 1 4423
add0 5
law 4427
refl 4170
law 4429
subst 4426 4170 5 4428 4430
subst 4422 4170 1 4425 4431
intro 4432
mp 4420 4421 4433
s 25
= 4435 9
inj 25 8
law 4437
+ 100 5
s 4439
= 4440 1
+ 100 6
= 4442 1
subst 4443 4158 9 4247 98
= 1 4442
addS 17 1
law 4446
refl 4413
law 4448
subst 4445 4413 4435 4447 4449
subst 4441 4413 9 4444 4450
mp 4436 4438 4451
mp 36 98 4452
intro 4453
intro 4454
gen 4455
mp 4417 4434 4456
gen 4457
gen 4458
mp 41 4412 4459
intro 4460
+ 100 18
= 4462 1
+ 4114 5
= 4464 1
+ 5 17
+ 4466 1
+ 17 100
+ 4468 1
+ 17 4139
= 4469 4470
+ 4439 1
+ 100 8
= 4472 4473
all 4474
spec 23 5 98
spec 4475 17 4476
spec 4471 1 4477
= 4464 13
= 4139 4236
spec 15 17 98
spec 4480 5 4481
refl 19
law 4483
subst 4479 18 4466 4482 4484
subst 4465 4467 31 4478 4485
= 1 4464
+ 4114 1
+ 100 25
= 4488 4489
+ 76 5
+ 4491 1
+ 76 8
= 4492 4493
all 4494
spec 23 17 98
spec 4495 5 4496
spec 4490 1 4497
subst 4487 19 20 4498 4484
subst 4463 19 31 4486 4499
gen 4500
gen 4501
gen 4502
mp 35 4461 4503
intro 4504
+ 17 13
+ 4439 17
= 1 4507
spec 4495 1 4496
spec 4474 5 4509
refl 26
law 4511
subst 4508 26 4506 4510 4512
= 4462 4139
= 25 4284
spec 15 5 98
spec 4515 1 4516
refl 20
law 4518
subst 4514 8 13 4517 4519
subst 4463 4506 26 4513 4520
subst 4465 20 26 4521 4498
gen 4522
gen 4523
gen 4524
mp 30 4505 4525
intro 4526
+ 18 4023
+ 17 4158
= 4528 4529
imp 21 4530
all 4531
+ 8 0
+ 5 4165
= 4533 4534
ind 21
+ 18 0
= 4537 1
= 18 25
= 1 4170
refl 4165
law 4541
subst 4540 4165 1 4187 4542
refl 8
law 4544
subst 4539 1 4165 4543 4545
add0 8
law 4547
subst 4538 8 4534 4546 4548
mp 4535 4536 4549
+ 4114 6
= 4551 1
s 19
s 4464
= 4554 1
s 20
s 4462
= 4557 1
+ 17 9
+ 100 4197
= 4560 4139
= 1 4193
refl 4158
law 4563
subst 4562 4158 9 4247 4564
refl 4559
law 4566
subst 4561 9 4158 4565 4567
= 1 4560
addS 17 8
law 4570
subst 4569 4559 4556 4571 4567
subst 4558 4559 4529 4568 4572
= 4554 4023
refl 4553
law 4575
subst 4574 19 20 98 4576
subst 4555 4556 4529 4573 4577
addS 18 1
law 4579
subst 4552 4553 4529 4578 4580
intro 4581
gen 4582
mp 4532 4550 4583
gen 4584
gen 4585
mp 24 4527 4586
intro 4587
+ 4023 5
= 4158 4589
imp 14 4590
all 4591
= 4165 2
ind 14
= 4170 1
+ 0 5
= 1 4596
spec 3 1 98
refl 2
law 4599
subst 4597 2 1 4598 4600
subst 4595 1 2 4601 4187
mp 4593 4594 4602
= 4193 1
= 4197 1
s 13
+ 6 17
= 1 4607
spec 11 1 98
spec 10 5 4609
refl 4589
law 4611
subst 4608 4589 4606 4610 4612
= 4197 4023
refl 9
law 4615
subst 4614 8 13 98 4616
subst 4605 4606 4589 4613 4617
subst 4604 9 4589 4618 4247
intro 4619
gen 4620
mp 4592 4603 4621
gen 4622
mp 16 4588 4623
intro 4624
+ 6 4023
s 4158
= 4626 4627
imp 10 4628
all 4629
+ 4023 0
s 4165
= 4631 4632
ind 10
+ 6 0
= 4635 1
= 6 4023
refl 4023
law 4638
subst 4637 1 4165 4543 4639
add0 4023
law 4641
subst 4636 4023 4632 4640 4642
mp 4633 4634 4643
+ 4320 6
= 4645 1
s 7
+ 4320 5
s 4648
= 4649 1
s 9
s 4197
= 4652 4023
refl 4651
law 4654
subst 4653 9 4158 4565 4655
= 4649 4023
refl 4647
law 4658
subst 4657 7 9 98 4659
subst 4650 4651 4627 4656 4660
addS 6 1
law 4662
subst 4646 4647 4627 4661 4663
intro 4664
gen 4665
mp 4630 4644 4666
gen 4667
mp 12 4625 4668
intro 4669
+ 0 4023
= 4671 4023
imp 3 4672
all 4673
+ 0 0
= 4675 0
ind 3
add0 0
law 4678
mp 4676 4677 4679
+ 0 6
= 4681 1
s 2
s 4596
= 4684 4023
refl 4683
law 4686
subst 4685 2 1 98 4687
addS 0 1
law 4689
subst 4682 4683 4023 4688 4690
intro 4691
gen 4692
mp 4674 4680 4693
mp 4 4670 4694"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((n2 * n6) + (n3 * n7)) + (((n5 * n6) + (n4 * n7)) + ((n1 * n8) + (n0 * n9)))) = (((n3 * n6) + (n2 * n7)) + (((n4 * n6) + (n5 * n7)) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((((n2 * n6) + (n3 * n7)) + (((n5 * n6) + (n4 * n7)) + ((n1 * n8) + (n0 * n9)))) = (((n3 * n6) + (n2 * n7)) + (((n4 * n6) + (n5 * n7)) + ((n0 * n8) + (n1 * n9)))))))))))))))) :=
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
