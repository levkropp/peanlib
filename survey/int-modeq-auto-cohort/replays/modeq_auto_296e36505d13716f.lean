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
  peanis_table% "v n9
v n6
v n10
v n1
* 2 3
v n11
v n0
* 5 6
+ 4 7
+ 1 8
+ 0 9
v n8
v n7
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
v n5
v n2
+ 27 8
+ 26 28
v n4
v n3
+ 31 15
+ 30 32
= 29 33
imp 34 19
all 35
imp 36 19
imp 37 19
all 38
imp 39 19
+ 0 30
+ 1 31
+ 42 8
+ 41 43
+ 11 26
+ 12 27
+ 46 15
+ 45 47
= 44 48
imp 49 19
all 50
imp 51 19
imp 52 19
all 53
imp 54 19
imp 40 55
imp 25 56
all 57
all 58
all 59
all 60
all 61
all 62
all 63
all 64
all 65
all 66"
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
v n9
v n6
v n10
* 75 5
v n11
* 77 1
+ 76 78
+ 74 79
+ 73 80
v n8
v n7
* 77 5
* 75 1
+ 84 85
+ 83 86
+ 82 87
= 81 88
bot
imp 89 90
all 91
imp 92 90
imp 93 90
all 94
hyp
v n3
v n12
* 98 1
+ 84 99
+ 97 100
+ 74 101
v n5
v n4
* 98 5
+ 105 78
+ 104 106
+ 103 107
= 102 108
imp 109 90
all 110
imp 111 90
imp 112 90
all 113
imp 114 90
+ 75 103
+ 83 104
+ 117 100
+ 116 118
+ 73 74
+ 82 97
+ 121 106
+ 120 122
= 119 123
imp 124 90
all 125
imp 126 90
imp 127 90
all 128
imp 129 90
imp 115 130
v n13
* 132 1
+ 105 133
+ 104 134
+ 83 135
* 132 5
+ 137 99
+ 103 138
+ 74 139
= 136 140
imp 141 90
all 142
imp 143 90
imp 144 90
all 145
imp 146 90
+ 77 74
+ 82 103
+ 149 134
+ 148 150
+ 75 83
+ 73 104
+ 153 138
+ 152 154
= 151 155
imp 156 90
all 157
imp 158 90
imp 159 90
all 160
imp 161 90
imp 147 162
+ 98 83
v n14
* 165 1
+ 137 166
+ 120 167
+ 164 168
+ 77 82
* 165 5
+ 171 133
+ 116 172
+ 170 173
= 169 174
imp 175 90
all 176
imp 177 90
imp 178 90
all 179
imp 180 90
+ 132 82
v n15
* 183 1
+ 171 184
+ 152 185
+ 182 186
+ 98 73
* 183 5
+ 189 166
+ 148 190
+ 188 191
= 187 192
imp 193 90
all 194
imp 195 90
imp 196 90
all 197
imp 198 90
+ 104 5
* 132 200
+ 201 166
+ 120 202
+ 164 203
* 165 200
+ 205 133
+ 116 206
+ 170 207
= 204 208
imp 209 90
all 210
imp 211 90
+ 97 1
spec 197 213 96
* 98 213
+ 5 17
* 132 216
+ 215 217
+ 149 218
+ 148 219
* 132 213
* 98 216
+ 221 222
+ 153 223
+ 152 224
= 220 225
spec 210 216 96
* 98 97
* 132 17
+ 228 229
+ 82 230
+ 77 231
* 232 45
* 132 97
* 98 17
+ 234 235
+ 73 236
+ 75 237
* 238 0
+ 233 239
* 136 0
* 140 45
+ 241 242
+ 240 243
* 238 45
* 232 0
+ 245 246
* 140 0
* 136 45
+ 248 249
+ 247 250
= 244 251
+ 220 251
+ 225 251
= 253 254
+ 17 97
* 165 256
+ 201 257
+ 120 258
+ 164 259
+ 260 1
* 132 256
+ 205 262
+ 116 263
+ 170 264
+ 265 1
= 261 266
= 260 265
imp 267 268
+ 103 17
* 165 270
+ 97 104
* 183 272
+ 271 273
+ 152 274
+ 182 275
+ 276 1
= 277 8
= 276 5
imp 278 279
all 280
spec 40 220 96
spec 281 225 282
spec 269 251 283
mp 255 284 96
intro 285
* 165 104
+ 287 234
+ 75 288
+ 77 289
* 290 45
* 132 104
* 165 97
+ 292 293
+ 73 294
+ 98 295
* 296 0
+ 291 297
* 165 17
+ 299 137
+ 74 300
+ 83 301
* 302 0
+ 229 171
+ 103 304
+ 82 305
* 306 45
+ 303 307
+ 298 308
+ 260 309
= 310 1
+ 225 244
+ 265 309
= 266 313
* 296 45
* 290 0
+ 315 316
* 306 0
* 302 45
+ 318 319
+ 317 320
= 1 321
refl 244
law 323
subst 322 244 251 96 324
refl 254
law 326
subst 314 251 244 325 327
* 1 98
* 1 132
* 5 98
* 5 132
* 17 98
* 17 132
* 97 98
* 97 132
+ 75 77
+ 73 337
+ 82 338
+ 83 339
+ 74 340
+ 103 341
+ 104 342
+ 336 343
+ 335 344
+ 334 345
+ 333 346
+ 332 347
+ 331 348
+ 330 349
+ 329 350
+ 265 321
= 1 352
= 352 1
+ 73 75
+ 83 355
+ 104 356
+ 336 357
+ 333 358
+ 331 359
+ 330 360
+ 82 77
+ 74 362
+ 103 363
+ 335 364
+ 334 365
+ 332 366
+ 329 367
+ 361 368
* 5 165
* 104 165
+ 82 337
+ 103 372
+ 371 373
+ 336 374
+ 334 375
+ 370 376
* 17 165
* 97 165
* 104 132
+ 73 98
+ 83 381
+ 74 382
+ 380 383
+ 379 384
+ 378 385
+ 332 386
+ 377 387
= 388 1
+ 329 349
+ 330 390
+ 332 1
+ 370 392
+ 370 1
+ 332 394
= 393 395
* 17 183
+ 397 8
+ 397 1
+ 5 399
= 398 400
all 401
spec 34 330 96
spec 402 329 403
spec 396 349 404
+ 360 368
+ 330 406
+ 376 387
+ 370 408
= 409 394
= 408 1
+ 329 348
+ 331 412
+ 334 392
+ 334 1
+ 332 415
= 414 416
+ 379 8
+ 379 1
+ 5 419
= 418 420
all 421
spec 34 331 96
spec 422 329 423
spec 417 348 424
+ 359 368
+ 331 426
+ 375 387
+ 334 428
= 429 415
= 428 1
+ 332 346
+ 329 432
+ 333 433
+ 77 98
+ 75 435
+ 73 436
+ 82 437
+ 83 438
+ 74 439
+ 103 440
+ 371 441
+ 380 442
+ 379 443
+ 378 444
+ 332 445
+ 336 446
= 447 1
+ 333 432
+ 329 449
+ 336 445
+ 332 451
= 452 392
+ 378 1
+ 336 454
+ 336 1
+ 378 456
= 455 457
+ 371 8
+ 371 1
+ 5 460
= 459 461
all 462
spec 34 333 96
spec 463 332 464
spec 458 346 465
refl 450
law 467
subst 453 449 348 466 468
+ 336 392
+ 332 456
= 470 471
spec 463 329 464
spec 472 432 473
subst 448 450 412 469 474
+ 358 368
+ 333 476
+ 374 387
+ 336 478
= 479 456
= 478 1
+ 335 343
+ 334 482
+ 332 483
+ 329 484
+ 336 485
+ 380 441
+ 379 487
+ 378 488
+ 332 489
+ 371 490
= 491 1
+ 336 484
+ 329 493
+ 371 489
+ 332 495
= 496 392
= 495 1
+ 336 483
+ 332 499
+ 371 488
+ 378 501
= 502 454
= 501 1
+ 336 482
+ 334 505
+ 371 487
+ 379 507
= 508 419
+ 380 1
+ 371 510
+ 380 460
= 511 512
* 103 183
+ 514 8
+ 514 1
+ 5 516
= 515 517
all 518
spec 34 336 96
spec 519 335 520
spec 513 343 521
refl 506
law 523
subst 509 505 345 522 524
+ 371 419
+ 379 460
= 526 527
spec 519 334 520
spec 528 482 529
subst 504 506 346 525 530
refl 500
law 532
subst 503 499 346 531 533
+ 371 454
+ 378 460
= 535 536
spec 519 332 520
spec 537 483 538
subst 498 500 432 534 539
refl 494
law 541
subst 497 493 432 540 542
+ 371 392
+ 332 460
= 544 545
spec 519 329 520
spec 546 484 547
subst 492 494 433 543 548
+ 357 368
+ 336 550
+ 373 387
+ 371 552
= 553 460
= 552 1
+ 335 342
+ 334 556
+ 332 557
+ 329 558
+ 104 559
+ 380 440
+ 379 561
+ 378 562
+ 332 563
+ 103 564
= 565 1
+ 104 558
+ 329 567
+ 103 563
+ 332 569
= 570 392
= 569 1
+ 104 557
+ 332 573
+ 103 562
+ 378 575
= 576 454
= 575 1
+ 104 556
+ 334 579
+ 103 561
+ 379 581
= 582 419
+ 103 510
+ 103 1
+ 380 585
= 584 586
+ 74 8
+ 74 1
+ 5 589
= 588 590
all 591
spec 34 104 96
spec 592 335 593
spec 587 342 594
refl 580
law 596
subst 583 579 482 595 597
+ 103 419
+ 379 585
= 599 600
spec 592 334 593
spec 601 556 602
subst 578 580 483 598 603
refl 574
law 605
subst 577 573 483 604 606
+ 103 454
+ 378 585
= 608 609
spec 592 332 593
spec 610 557 611
subst 572 574 484 607 612
refl 568
law 614
subst 571 567 484 613 615
+ 103 392
+ 332 585
= 617 618
spec 592 329 593
spec 619 558 620
subst 566 568 485 616 621
+ 356 368
+ 104 623
+ 372 387
+ 103 625
= 626 585
= 625 1
+ 74 339
+ 103 629
+ 335 630
+ 334 631
+ 332 632
+ 329 633
+ 83 634
+ 83 437
+ 74 636
+ 380 637
+ 379 638
+ 378 639
+ 332 640
+ 82 641
= 642 1
+ 83 633
+ 329 644
+ 82 640
+ 332 646
= 647 392
= 646 1
+ 83 632
+ 332 650
+ 82 639
+ 378 652
= 653 454
= 652 1
+ 83 631
+ 334 656
+ 82 638
+ 379 658
= 659 419
= 658 1
+ 83 630
+ 335 662
+ 82 637
+ 380 664
= 665 510
= 664 1
+ 83 629
+ 103 668
+ 82 636
+ 74 670
= 671 589
+ 83 1
+ 82 673
+ 82 1
+ 83 675
= 674 676
+ 73 8
+ 73 1
+ 5 679
= 678 680
all 681
spec 34 83 96
spec 682 74 683
spec 677 339 684
refl 669
law 686
subst 672 668 341 685 687
+ 82 589
+ 74 675
= 689 690
spec 682 103 683
spec 691 629 692
subst 667 669 342 688 693
refl 663
law 695
subst 666 662 342 694 696
+ 82 510
+ 380 675
= 698 699
spec 682 335 683
spec 700 630 701
subst 661 663 556 697 702
refl 657
law 704
subst 660 656 556 703 705
+ 82 419
+ 379 675
= 707 708
spec 682 334 683
spec 709 631 710
subst 655 657 557 706 711
refl 651
law 713
subst 654 650 557 712 714
+ 82 454
+ 378 675
= 716 717
spec 682 332 683
spec 718 632 719
subst 649 651 558 715 720
refl 645
law 722
subst 648 644 558 721 723
+ 82 392
+ 332 675
= 725 726
spec 682 329 683
spec 727 633 728
subst 643 645 559 724 729
+ 355 368
+ 83 731
+ 337 387
+ 82 733
= 734 675
= 733 1
+ 74 372
+ 103 737
+ 335 738
+ 334 739
+ 332 740
+ 329 741
+ 73 742
+ 73 435
+ 83 744
+ 74 745
+ 380 746
+ 379 747
+ 378 748
+ 332 749
+ 75 750
= 751 1
+ 73 741
+ 329 753
+ 75 749
+ 332 755
= 756 392
= 755 1
+ 73 740
+ 332 759
+ 75 748
+ 378 761
= 762 454
= 761 1
+ 73 739
+ 334 765
+ 75 747
+ 379 767
= 768 419
= 767 1
+ 73 738
+ 335 771
+ 75 746
+ 380 773
= 774 510
= 773 1
+ 73 737
+ 103 777
+ 75 745
+ 74 779
= 780 589
= 779 1
+ 73 372
+ 74 783
+ 75 744
+ 83 785
= 786 673
+ 75 679
+ 75 1
+ 73 789
= 788 790
+ 77 8
+ 77 1
+ 5 793
= 792 794
all 795
spec 34 73 96
spec 796 82 797
spec 791 337 798
refl 784
law 800
subst 787 783 339 799 801
+ 75 673
+ 83 789
= 803 804
spec 796 74 797
spec 805 372 806
subst 782 784 629 802 807
refl 778
law 809
subst 781 777 629 808 810
+ 75 589
+ 74 789
= 812 813
spec 796 103 797
spec 814 737 815
subst 776 778 630 811 816
refl 772
law 818
subst 775 771 630 817 819
+ 75 510
+ 380 789
= 821 822
spec 796 335 797
spec 823 738 824
subst 770 772 631 820 825
refl 766
law 827
subst 769 765 631 826 828
+ 75 419
+ 379 789
= 830 831
spec 796 334 797
spec 832 739 833
subst 764 766 632 829 834
refl 760
law 836
subst 763 759 632 835 837
+ 75 454
+ 378 789
= 839 840
spec 796 332 797
spec 841 740 842
subst 758 760 633 838 843
refl 754
law 845
subst 757 753 633 844 846
+ 75 392
+ 332 789
= 848 849
spec 796 329 797
spec 850 741 851
subst 752 754 634 847 852
+ 75 368
+ 73 854
+ 77 387
+ 75 856
= 857 789
= 856 1
+ 75 367
+ 329 860
+ 77 386
+ 332 862
= 863 392
= 862 1
+ 75 366
+ 332 866
+ 77 385
+ 378 868
= 869 454
= 868 1
+ 75 365
+ 334 872
+ 77 384
+ 379 874
= 875 419
= 874 1
+ 75 364
+ 335 878
+ 77 383
+ 380 880
= 881 510
= 880 1
+ 75 363
+ 103 884
+ 77 382
+ 74 886
= 887 589
= 886 1
+ 75 362
+ 74 890
+ 77 381
+ 83 892
= 893 673
+ 77 679
+ 73 793
= 895 896
+ 98 8
+ 98 1
+ 5 899
= 898 900
all 901
spec 34 75 96
spec 902 82 903
spec 897 77 904
refl 891
law 906
subst 894 890 372 905 907
+ 77 673
+ 83 793
= 909 910
spec 902 74 903
spec 911 362 912
subst 889 891 737 908 913
refl 885
law 915
subst 888 884 737 914 916
+ 77 589
+ 74 793
= 918 919
spec 902 103 903
spec 920 363 921
subst 883 885 738 917 922
refl 879
law 924
subst 882 878 738 923 925
+ 77 510
+ 380 793
= 927 928
spec 902 335 903
spec 929 364 930
subst 877 879 739 926 931
refl 873
law 933
subst 876 872 739 932 934
+ 77 419
+ 379 793
= 936 937
spec 902 334 903
spec 938 365 939
subst 871 873 740 935 940
refl 867
law 942
subst 870 866 740 941 943
+ 77 454
+ 378 793
= 945 946
spec 902 332 903
spec 947 366 948
subst 865 867 741 944 949
refl 861
law 951
subst 864 860 741 950 952
+ 77 392
+ 332 793
= 954 955
spec 902 329 903
spec 956 367 957
subst 859 861 742 953 958
refl 855
law 960
subst 858 854 742 959 961
+ 337 1
+ 75 793
= 963 964
+ 77 5
+ 966 1
= 967 792
all 968
spec 23 73 96
spec 969 75 970
spec 965 368 971
subst 736 855 743 962 972
subst 736 743 634 853 973
refl 732
law 975
subst 735 731 634 974 976
+ 372 1
+ 82 963
= 978 979
+ 73 5
+ 981 1
= 982 678
all 983
spec 23 83 96
spec 984 355 985
spec 980 368 986
subst 628 732 635 977 987
subst 628 635 559 730 988
refl 624
law 990
subst 627 623 559 989 991
+ 373 1
+ 103 978
= 993 994
+ 74 5
+ 996 1
= 997 588
all 998
spec 23 104 96
spec 999 356 1000
spec 995 368 1001
subst 555 624 560 992 1002
subst 555 560 485 622 1003
refl 551
law 1005
subst 554 550 485 1004 1006
+ 374 1
+ 371 993
= 1008 1009
+ 514 5
+ 1011 1
= 1012 515
all 1013
spec 23 336 96
spec 1014 357 1015
spec 1010 368 1016
subst 481 551 486 1007 1017
subst 481 486 433 549 1018
refl 477
law 1020
subst 480 476 433 1019 1021
+ 375 1
+ 336 1008
= 1023 1024
+ 371 5
+ 1026 1
= 1027 459
all 1028
spec 23 333 96
spec 1029 358 1030
spec 1025 368 1031
subst 431 477 434 1022 1032
subst 431 434 412 475 1033
refl 427
law 1035
subst 430 426 412 1034 1036
+ 376 1
+ 334 1023
= 1038 1039
+ 379 5
+ 1041 1
= 1042 418
all 1043
spec 23 331 96
spec 1044 359 1045
spec 1040 368 1046
subst 411 427 413 1037 1047
subst 411 413 390 425 1048
refl 407
law 1050
subst 410 406 390 1049 1051
+ 377 1
+ 370 1038
= 1053 1054
+ 397 5
+ 1056 1
= 1057 398
all 1058
spec 23 330 96
spec 1059 360 1060
spec 1055 368 1061
subst 389 407 391 1052 1062
subst 389 391 351 405 1063
+ 361 244
+ 377 321
= 1066 1053
= 321 1
+ 335 362
+ 334 1069
+ 103 74
+ 332 1071
+ 329 1072
+ 1070 1073
+ 380 381
+ 379 1075
+ 74 83
+ 378 1077
+ 332 1078
+ 1076 1079
= 1080 1
+ 332 365
+ 329 1082
+ 334 1083
+ 378 384
+ 332 1085
+ 379 1086
= 1087 1
+ 334 1082
+ 329 1089
+ 379 1085
+ 332 1091
= 1092 392
+ 379 454
+ 378 419
= 1094 1095
* 104 183
+ 1097 8
+ 1097 1
+ 5 1099
= 1098 1100
all 1101
spec 34 334 96
spec 1102 332 1103
spec 1096 365 1104
refl 1090
law 1106
subst 1093 1089 367 1105 1107
+ 379 392
+ 332 419
= 1109 1110
spec 1102 329 1103
spec 1111 1082 1112
subst 1088 1090 368 1108 1113
+ 1069 1073
+ 334 1115
+ 1075 1079
+ 379 1117
= 1118 419
= 1117 1
+ 332 364
+ 329 1121
+ 335 1122
+ 378 383
+ 332 1124
+ 380 1125
= 1126 1
+ 335 1121
+ 329 1128
+ 380 1124
+ 332 1130
= 1131 392
+ 380 454
+ 378 510
= 1133 1134
* 103 165
+ 1136 8
+ 1136 1
+ 5 1138
= 1137 1139
all 1140
spec 34 335 96
spec 1141 332 1142
spec 1135 364 1143
refl 1129
law 1145
subst 1132 1128 1082 1144 1146
+ 380 392
+ 332 510
= 1148 1149
spec 1141 329 1142
spec 1150 1121 1151
subst 1127 1129 1083 1147 1152
+ 362 1073
+ 335 1154
+ 381 1079
+ 380 1156
= 1157 510
= 1156 1
+ 74 77
+ 103 1160
+ 332 1161
+ 329 1162
+ 82 1163
+ 83 98
+ 74 1165
+ 378 1166
+ 332 1167
+ 73 1168
= 1169 1
+ 82 1162
+ 329 1171
+ 73 1167
+ 332 1173
= 1174 392
= 1173 1
+ 82 1161
+ 332 1177
+ 73 1166
+ 378 1179
= 1180 454
= 1179 1
+ 82 1160
+ 103 1183
+ 73 1165
+ 74 1185
= 1186 589
+ 73 673
+ 83 679
= 1188 1189
+ 75 8
+ 5 789
= 1191 1192
all 1193
spec 34 82 96
spec 1194 74 1195
spec 1190 77 1196
refl 1184
law 1198
subst 1187 1183 363 1197 1199
+ 73 589
+ 74 679
= 1201 1202
spec 1194 103 1195
spec 1203 1160 1204
subst 1182 1184 364 1200 1205
refl 1178
law 1207
subst 1181 1177 364 1206 1208
+ 73 454
+ 378 679
= 1210 1211
spec 1194 332 1195
spec 1212 1161 1213
subst 1176 1178 1121 1209 1214
refl 1172
law 1216
subst 1175 1171 1121 1215 1217
+ 73 392
+ 332 679
= 1219 1220
spec 1194 329 1195
spec 1221 1162 1222
subst 1170 1172 1122 1218 1223
+ 77 1073
+ 82 1225
+ 98 1079
+ 73 1227
= 1228 679
= 1227 1
+ 77 1072
+ 329 1231
+ 98 1078
+ 332 1233
= 1234 392
= 1233 1
+ 77 1071
+ 332 1237
+ 98 1077
+ 378 1239
= 1240 454
= 1239 1
+ 103 148
+ 74 164
= 1244 589
+ 1 98
= 899 1246
spec 15 77 96
spec 1247 74 1248
refl 1243
law 1250
subst 1245 148 1160 1249 1251
+ 98 589
+ 74 899
= 1253 1254
+ 132 8
+ 132 1
+ 5 1257
= 1256 1258
all 1259
spec 34 77 96
spec 1260 103 1261
spec 1255 74 1262
subst 1242 1243 1161 1252 1263
refl 1238
law 1265
subst 1241 1237 1161 1264 1266
+ 98 454
+ 378 899
= 1268 1269
spec 1260 332 1261
spec 1270 1071 1271
subst 1236 1238 1162 1267 1272
refl 1232
law 1274
subst 1235 1231 1162 1273 1275
+ 98 392
+ 332 899
= 1277 1278
spec 1260 329 1261
spec 1279 1072 1280
subst 1230 1232 1163 1276 1281
refl 1226
law 1283
subst 1229 1225 1163 1282 1284
+ 381 1
+ 73 899
= 1286 1287
+ 75 5
+ 1289 1
= 1290 1191
all 1291
spec 23 82 96
spec 1292 77 1293
spec 1288 1073 1294
subst 1159 1226 1164 1285 1295
subst 1159 1164 1122 1224 1296
refl 1155
law 1298
subst 1158 1154 1122 1297 1299
+ 1075 1
+ 380 1286
= 1301 1302
+ 1136 5
+ 1304 1
= 1305 1137
all 1306
spec 23 335 96
spec 1307 362 1308
spec 1303 1073 1309
subst 1120 1155 1123 1300 1310
subst 1120 1123 1083 1153 1311
refl 1116
law 1313
subst 1119 1115 1083 1312 1314
+ 1076 1
+ 379 1301
= 1316 1317
+ 1097 5
+ 1319 1
= 1320 1098
all 1321
spec 23 334 96
spec 1322 1069 1323
spec 1318 1073 1324
subst 1081 1116 1084 1315 1325
subst 1081 1084 368 1114 1326
+ 1070 243
+ 1076 320
= 1329 1316
= 320 1
+ 0 1073
spec 3 1073 96
+ 0 242
+ 0 319
= 1335 2
= 319 1
* 1073 45
* 1079 45
= 1339 1
* 329 45
* 1072 45
+ 1341 1342
* 332 45
* 1078 45
+ 1344 1345
= 1346 1
+ 329 1342
+ 332 1345
= 1349 392
= 1345 1
* 1071 45
+ 1344 1352
* 378 45
* 1077 45
+ 1354 1355
= 1356 1
+ 332 1352
+ 378 1355
= 1359 454
= 1355 1
* 103 45
* 74 45
+ 1362 1363
* 83 45
+ 1363 1365
= 1366 1
+ 103 1363
+ 74 1365
= 1369 589
spec 47 74 96
refl 1368
law 1372
subst 1370 1363 74 1371 1373
+ 1 1365
= 1366 1375
spec 47 103 96
refl 1364
law 1378
subst 1376 1362 103 1377 1379
subst 1367 1368 1071 1374 1380
* 1077 1
* 74 1
* 83 1
+ 1383 1384
= 1382 1385
+ 83 5
* 1387 1
+ 1384 50
= 1388 1389
all 1390
spec 71 103 96
spec 1391 74 1392
spec 1386 45 1393
subst 1361 1364 1071 1381 1394
refl 1358
law 1396
subst 1360 1352 1071 1395 1397
+ 1 1355
= 1356 1399
spec 47 332 96
refl 1353
law 1402
subst 1400 1344 332 1401 1403
subst 1357 1358 1072 1398 1404
* 1078 1
* 378 1
+ 1407 1382
= 1406 1408
* 97 183
+ 1410 5
* 1411 1
* 1410 1
+ 1413 50
= 1412 1414
all 1415
spec 71 332 96
spec 1416 1071 1417
spec 1409 45 1418
subst 1351 1353 1072 1405 1419
refl 1348
law 1421
subst 1350 1342 1072 1420 1422
+ 1 1345
= 1346 1424
spec 47 329 96
refl 1343
law 1427
subst 1425 1341 329 1426 1428
subst 1347 1348 1073 1423 1429
* 1079 1
* 332 1
+ 1432 1406
= 1431 1433
+ 378 5
* 1435 1
+ 1407 50
= 1436 1437
all 1438
spec 71 329 96
spec 1439 1072 1440
spec 1434 45 1441
subst 1340 1343 1073 1430 1442
= 319 46
= 302 1
+ 332 103
+ 329 1446
+ 74 1447
+ 378 74
+ 332 1449
+ 83 1450
= 1451 1
+ 74 1446
+ 329 1453
+ 83 1449
+ 332 1455
= 1456 392
= 1455 1
+ 74 103
+ 332 1459
+ 83 74
+ 378 1461
= 1462 454
+ 1 83
= 673 1464
spec 15 74 96
spec 1465 103 1466
refl 1460
law 1468
subst 1463 1459 1071 1467 1469
+ 83 454
+ 378 673
= 1471 1472
+ 82 8
+ 5 675
= 1474 1475
all 1476
spec 34 74 96
spec 1477 332 1478
spec 1473 103 1479
subst 1458 1460 1072 1470 1480
refl 1454
law 1482
subst 1457 1453 1072 1481 1483
+ 83 392
+ 332 673
= 1485 1486
spec 1477 329 1478
spec 1487 1446 1488
subst 1452 1454 1073 1484 1489
= 302 673
= 301 1
+ 329 332
+ 103 1493
+ 332 378
+ 74 1495
= 1496 1
+ 103 332
+ 329 1498
+ 74 378
+ 332 1500
= 1501 392
+ 1 74
= 589 1503
spec 15 103 96
spec 1504 332 1505
refl 1499
law 1507
subst 1502 1498 1446 1506 1508
+ 74 392
+ 332 589
= 1510 1511
+ 83 8
+ 5 673
= 1513 1514
all 1515
spec 34 103 96
spec 1516 329 1517
spec 1512 332 1518
subst 1497 1499 1447 1509 1519
= 301 589
= 300 1
+ 332 329
+ 1 378
= 454 1524
spec 15 332 96
spec 1525 329 1526
+ 332 99
+ 378 137
= 1529 454
= 133 330
spec 57 98 96
spec 1531 1 1532
refl 1528
law 1534
subst 1530 99 329 1533 1535
+ 1 137
= 300 1537
* 1 165
= 166 1539
spec 57 132 96
spec 1540 5 1541
refl 138
law 1543
subst 1538 137 332 1542 1544
subst 1522 1528 1523 1536 1545
subst 1522 1523 1493 1527 1546
refl 139
law 1548
subst 1521 138 1493 1547 1549
subst 1492 1494 1447 1520 1550
refl 140
law 1552
subst 1491 139 1447 1551 1553
subst 1445 1448 1073 1490 1554
refl 242
law 1556
subst 1444 140 1073 1555 1557
subst 1337 1338 1073 1443 1558
refl 1334
law 1560
subst 1336 242 1073 1559 1561
+ 1 319
= 320 1563
= 318 1
+ 104 83
+ 331 1566
+ 330 1567
* 1568 0
mul0 1568
law 1570
* 1 0
= 318 1572
= 306 1
+ 331 104
+ 330 1575
+ 83 1576
+ 334 103
+ 370 1578
+ 82 1579
= 1580 1
+ 83 1575
+ 330 1582
+ 82 1578
+ 370 1584
= 1585 394
= 1584 1
+ 331 117
+ 334 149
= 1589 415
+ 1 82
= 675 1591
spec 15 83 96
spec 1592 104 1593
refl 1588
law 1595
subst 1590 117 1566 1594 1596
+ 82 415
+ 334 675
= 1598 1599
spec 682 331 683
spec 1600 104 1601
subst 1587 1588 1567 1597 1602
refl 1583
law 1604
subst 1586 1582 1567 1603 1605
+ 82 394
+ 370 675
= 1607 1608
spec 682 330 683
spec 1609 1575 1610
subst 1581 1583 1568 1606 1611
= 306 675
= 305 1
+ 330 331
+ 104 1615
+ 370 334
+ 103 1617
= 1618 1
+ 104 331
+ 330 1620
+ 103 334
+ 370 1622
= 1623 394
+ 1 103
= 585 1625
spec 15 104 96
spec 1626 331 1627
refl 1621
law 1629
subst 1624 1620 1575 1628 1630
+ 103 394
+ 370 585
= 1632 1633
spec 592 330 593
spec 1634 331 1635
subst 1619 1621 1576 1631 1636
= 305 585
= 304 1
+ 331 330
+ 1 334
= 415 1641
spec 15 331 96
spec 1642 330 1643
+ 331 133
+ 334 171
= 1646 415
spec 1540 1 1541
refl 1645
law 1649
subst 1647 133 330 1648 1650
+ 1 171
= 304 1652
spec 1531 5 1532
refl 134
law 1655
subst 1653 105 331 1654 1656
subst 1639 1645 1640 1651 1657
subst 1639 1640 1615 1644 1658
refl 135
law 1660
subst 1638 134 1615 1659 1661
subst 1614 1616 1576 1637 1662
refl 136
law 1664
subst 1613 135 1576 1663 1665
subst 1574 1577 1568 1612 1666
refl 241
law 1668
subst 1573 136 1568 1667 1669
subst 1565 1569 0 1571 1670
refl 243
law 1672
subst 1564 241 0 1671 1673
subst 1331 1334 1332 1562 1674
subst 1331 1332 1073 1333 1675
refl 1328
law 1677
subst 1330 243 1073 1676 1678
+ 1 320
= 321 1680
= 317 1
+ 1070 0
add0 1070
law 1684
+ 1070 239
+ 1076 316
= 1687 1316
= 316 1
+ 336 355
+ 333 1690
* 1691 0
mul0 1691
law 1693
= 316 1572
= 290 1
+ 336 73
+ 333 1697
+ 75 1698
+ 371 75
+ 336 1700
+ 77 1701
= 1702 1
+ 75 1697
+ 333 1704
+ 77 1700
+ 336 1706
= 1707 456
= 1706 1
+ 75 73
+ 336 1710
+ 77 75
+ 371 1712
= 1713 460
+ 1 77
= 793 1715
spec 15 75 96
spec 1716 73 1717
refl 1711
law 1719
subst 1714 1710 355 1718 1720
+ 77 460
+ 371 793
= 1722 1723
spec 902 336 903
spec 1724 73 1725
subst 1709 1711 1690 1721 1726
refl 1705
law 1728
subst 1708 1704 1690 1727 1729
+ 77 456
+ 336 793
= 1731 1732
spec 902 333 903
spec 1733 1697 1734
subst 1703 1705 1691 1730 1735
= 290 793
= 289 1
+ 333 336
+ 73 1739
+ 336 371
+ 75 1741
= 1742 1
+ 73 336
+ 333 1744
+ 75 371
+ 336 1746
= 1747 456
+ 1 75
= 789 1749
spec 15 73 96
spec 1750 336 1751
refl 1745
law 1753
subst 1748 1744 1697 1752 1754
+ 75 456
+ 336 789
= 1756 1757
spec 796 333 797
spec 1758 336 1759
subst 1743 1745 1698 1755 1760
= 289 789
= 288 1
+ 336 333
+ 1 371
= 460 1765
spec 15 336 96
spec 1766 333 1767
+ 336 235
+ 371 234
= 1770 460
spec 1531 17 1532
refl 1769
law 1773
subst 1771 235 333 1772 1774
+ 1 234
= 288 1776
spec 1540 97 1541
refl 236
law 1779
subst 1777 234 336 1778 1780
subst 1763 1769 1764 1775 1781
subst 1763 1764 1739 1768 1782
refl 237
law 1784
subst 1762 236 1739 1783 1785
subst 1738 1740 1698 1761 1786
refl 238
law 1788
subst 1737 237 1698 1787 1789
subst 1696 1699 1691 1736 1790
refl 239
law 1792
subst 1695 238 1691 1791 1793
subst 1689 1692 0 1694 1794
refl 1686
law 1796
subst 1688 239 0 1795 1797
+ 1 316
= 317 1799
= 315 1
* 1070 45
* 1076 45
= 1803 1
* 334 45
* 1069 45
+ 1805 1806
* 379 45
* 1075 45
+ 1808 1809
= 1810 1
+ 334 1806
+ 379 1809
= 1813 419
= 1809 1
* 335 45
* 362 45
+ 1816 1817
* 380 45
* 381 45
+ 1819 1820
= 1821 1
+ 335 1817
+ 380 1820
= 1824 510
= 1820 1
* 82 45
* 77 45
+ 1827 1828
* 73 45
* 98 45
+ 1830 1831
= 1832 1
+ 82 1828
+ 73 1831
= 1835 679
spec 47 77 96
refl 1834
law 1838
subst 1836 1828 77 1837 1839
+ 1 1831
= 1832 1841
spec 47 82 96
refl 1829
law 1844
subst 1842 1827 82 1843 1845
subst 1833 1834 362 1840 1846
* 381 1
* 73 1
+ 1849 99
= 1848 1850
* 1289 1
+ 85 50
= 1852 1853
all 1854
spec 71 82 96
spec 1855 77 1856
spec 1851 45 1857
subst 1826 1829 362 1847 1858
refl 1823
law 1860
subst 1825 1817 362 1859 1861
+ 1 1820
= 1821 1863
spec 47 335 96
refl 1818
law 1866
subst 1864 1816 335 1865 1867
subst 1822 1823 1069 1862 1868
* 1075 1
* 380 1
+ 1871 1848
= 1870 1872
* 1304 1
* 1136 1
+ 1875 50
= 1874 1876
all 1877
spec 71 335 96
spec 1878 362 1879
spec 1873 45 1880
subst 1815 1818 1069 1869 1881
refl 1812
law 1883
subst 1814 1806 1069 1882 1884
+ 1 1809
= 1810 1886
spec 47 334 96
refl 1807
law 1889
subst 1887 1805 334 1888 1890
subst 1811 1812 1070 1885 1891
* 1076 1
* 379 1
+ 1894 1870
= 1893 1895
* 1319 1
* 1097 1
+ 1898 50
= 1897 1899
all 1900
spec 71 334 96
spec 1901 1069 1902
spec 1896 45 1903
subst 1804 1807 1070 1892 1904
= 315 46
= 296 1
+ 335 82
+ 334 1908
+ 77 1909
+ 380 73
+ 379 1911
+ 98 1912
= 1913 1
+ 77 1908
+ 334 1915
+ 98 1911
+ 379 1917
= 1918 419
= 1917 1
+ 335 170
+ 380 188
= 1922 510
spec 1247 82 1248
refl 1921
law 1925
subst 1923 170 362 1924 1926
+ 98 510
+ 380 899
= 1928 1929
spec 1260 335 1261
spec 1930 82 1931
subst 1920 1921 1069 1927 1932
refl 1916
law 1934
subst 1919 1915 1069 1933 1935
+ 98 419
+ 379 899
= 1937 1938
spec 1260 334 1261
spec 1939 1908 1940
subst 1914 1916 1070 1936 1941
= 296 899
= 295 1
+ 334 335
+ 82 1945
+ 379 380
+ 73 1947
= 1948 1
+ 82 335
+ 334 1950
+ 73 380
+ 379 1952
= 1953 419
+ 1 73
= 679 1955
spec 15 82 96
spec 1956 335 1957
refl 1951
law 1959
subst 1954 1950 1908 1958 1960
+ 73 419
+ 379 679
= 1962 1963
spec 1194 334 1195
spec 1964 335 1965
subst 1949 1951 1909 1961 1966
= 295 679
= 294 1
+ 335 334
+ 1 380
= 510 1971
spec 15 335 96
spec 1972 334 1973
+ 335 229
+ 380 293
= 1976 510
spec 1540 17 1541
refl 1975
law 1979
subst 1977 229 334 1978 1980
+ 1 293
= 294 1982
spec 1531 97 1532
refl 230
law 1985
subst 1983 228 335 1984 1986
subst 1969 1975 1970 1981 1987
subst 1969 1970 1945 1974 1988
refl 231
law 1990
subst 1968 230 1945 1989 1991
subst 1944 1946 1909 1967 1992
refl 232
law 1994
subst 1943 231 1909 1993 1995
subst 1907 1910 1070 1942 1996
refl 233
law 1998
subst 1906 232 1070 1997 1999
subst 1801 1802 1070 1905 2000
refl 240
law 2002
subst 1800 233 1070 2001 2003
subst 1682 1686 1683 1798 2004
subst 1682 1683 1070 1685 2005
subst 1681 240 1070 2006 324
subst 1068 1328 1074 1679 2007
subst 1068 1074 368 1327 2008
refl 1065
law 2010
subst 1067 244 368 2009 2011
+ 1 321
= 352 2013
= 265 1
+ 83 75
+ 104 73
+ 336 2017
+ 333 2018
+ 331 2019
+ 330 2020
+ 2016 2021
+ 103 75
+ 371 2023
+ 336 2024
+ 334 2025
+ 370 2026
+ 362 2027
= 2028 1
+ 104 355
+ 336 2030
+ 333 2031
+ 331 2032
+ 330 2033
+ 83 2034
+ 103 337
+ 371 2036
+ 336 2037
+ 334 2038
+ 370 2039
+ 82 2040
= 2041 1
+ 83 2033
+ 330 2043
+ 82 2039
+ 370 2045
= 2046 394
= 2045 1
+ 83 2032
+ 331 2049
+ 82 2038
+ 334 2051
= 2052 415
= 2051 1
+ 83 2031
+ 333 2055
+ 82 2037
+ 336 2057
= 2058 456
= 2057 1
+ 83 2030
+ 336 2061
+ 82 2036
+ 371 2063
= 2064 460
+ 82 585
+ 103 675
= 2066 2067
spec 682 104 683
spec 2068 355 2069
refl 2062
law 2071
subst 2065 2061 357 2070 2072
+ 82 460
+ 371 675
= 2074 2075
spec 682 336 683
spec 2076 2030 2077
subst 2060 2062 358 2073 2078
refl 2056
law 2080
subst 2059 2055 358 2079 2081
+ 82 456
+ 336 675
= 2083 2084
spec 682 333 683
spec 2085 2031 2086
subst 2054 2056 359 2082 2087
refl 2050
law 2089
subst 2053 2049 359 2088 2090
spec 1600 2032 1601
subst 2048 2050 360 2091 2092
refl 2044
law 2094
subst 2047 2043 360 2093 2095
spec 1609 2033 1610
subst 2042 2044 361 2096 2097
+ 75 2021
+ 83 2099
+ 77 2027
+ 82 2101
= 2102 675
= 2101 1
+ 75 2020
+ 330 2105
+ 77 2026
+ 370 2107
= 2108 394
= 2107 1
+ 75 2019
+ 331 2111
+ 77 2025
+ 334 2113
= 2114 415
= 2113 1
+ 75 2018
+ 333 2117
+ 77 2024
+ 336 2119
= 2120 456
= 2119 1
+ 75 2017
+ 336 2123
+ 77 2023
+ 371 2125
= 2126 460
= 2125 1
+ 104 1710
+ 103 1712
= 2130 585
refl 2129
law 2132
subst 2131 1710 355 1718 2133
+ 77 585
+ 103 793
= 2135 2136
spec 902 104 903
spec 2137 73 2138
subst 2128 2129 2030 2134 2139
refl 2124
law 2141
subst 2127 2123 2030 2140 2142
spec 1724 2017 1725
subst 2122 2124 2031 2143 2144
refl 2118
law 2146
subst 2121 2117 2031 2145 2147
spec 1733 2018 1734
subst 2116 2118 2032 2148 2149
refl 2112
law 2151
subst 2115 2111 2032 2150 2152
+ 77 415
+ 334 793
= 2154 2155
spec 902 331 903
spec 2156 2019 2157
subst 2110 2112 2033 2153 2158
refl 2106
law 2160
subst 2109 2105 2033 2159 2161
+ 77 394
+ 370 793
= 2163 2164
spec 902 330 903
spec 2165 2020 2166
subst 2104 2106 2034 2162 2167
refl 2100
law 2169
subst 2103 2099 2034 2168 2170
+ 362 1
+ 82 793
= 2172 2173
spec 984 75 985
spec 2174 2021 2175
subst 2029 2100 2035 2171 2176
subst 2029 2035 361 2098 2177
+ 2016 224
+ 362 264
= 2180 2172
= 264 1
+ 331 1739
+ 330 2183
+ 2017 2184
+ 334 1741
+ 370 2186
+ 2023 2187
= 2188 1
+ 331 1698
+ 330 2190
+ 104 2191
+ 334 1701
+ 370 2193
+ 103 2194
= 2195 1
+ 104 2190
+ 330 2197
+ 103 2193
+ 370 2199
= 2200 394
= 2199 1
+ 104 1698
+ 331 2203
+ 103 1701
+ 334 2205
= 2206 415
= 2205 1
+ 104 1697
+ 333 2209
+ 103 1700
+ 336 2211
= 2212 456
+ 103 460
+ 371 585
= 2214 2215
spec 592 336 593
spec 2216 73 2217
refl 2210
law 2219
subst 2213 2209 2018 2218 2220
+ 103 456
+ 336 585
= 2222 2223
spec 592 333 593
spec 2224 1697 2225
subst 2208 2210 2019 2221 2226
refl 2204
law 2228
subst 2207 2203 2019 2227 2229
+ 103 415
+ 334 585
= 2231 2232
spec 592 331 593
spec 2233 1698 2234
subst 2202 2204 2020 2230 2235
refl 2198
law 2237
subst 2201 2197 2020 2236 2238
spec 1634 2190 1635
subst 2196 2198 2021 2239 2240
+ 73 2184
+ 104 2242
+ 75 2187
+ 103 2244
= 2245 585
= 2244 1
+ 73 2183
+ 330 2248
+ 75 2186
+ 370 2250
= 2251 394
= 2250 1
+ 331 1740
+ 334 1742
= 2255 415
refl 2254
law 2257
subst 2256 1740 1698 1761 2258
+ 75 415
+ 334 789
= 2260 2261
spec 796 331 797
spec 2262 1739 2263
subst 2253 2254 2190 2259 2264
refl 2249
law 2266
subst 2252 2248 2190 2265 2267
+ 75 394
+ 370 789
= 2269 2270
spec 796 330 797
spec 2271 2183 2272
subst 2247 2249 2191 2268 2273
refl 2243
law 2275
subst 2246 2242 2191 2274 2276
+ 2023 1
+ 103 789
= 2278 2279
spec 999 73 1000
spec 2280 2184 2281
subst 2189 2243 2192 2277 2282
subst 2189 2192 2021 2241 2283
+ 2017 223
+ 2023 263
= 2286 2278
= 263 1
+ 330 336
+ 331 333
+ 2289 2290
+ 370 371
+ 334 336
+ 2292 2293
= 2294 1
+ 336 2290
+ 330 2296
+ 371 2293
+ 370 2298
= 2299 394
= 2298 1
+ 331 1764
+ 371 336
+ 334 2303
= 2304 415
refl 2302
law 2306
subst 2305 1764 1739 1768 2307
+ 371 415
+ 334 460
= 2309 2310
spec 519 331 520
spec 2311 333 2312
subst 2301 2302 2183 2308 2313
refl 2297
law 2315
subst 2300 2296 2183 2314 2316
+ 2292 1
+ 370 460
= 2318 2319
spec 1059 336 1060
spec 2320 2290 2321
subst 2295 2297 2184 2317 2322
+ 2289 222
+ 2292 262
= 2325 2318
= 262 1
+ 105 235
+ 229 234
= 2329 1
+ 331 235
+ 334 234
= 2332 415
refl 2331
law 2334
subst 2333 235 333 1772 2335
= 2329 1776
refl 2328
law 2338
subst 2337 105 331 1654 2339
subst 2330 2331 2290 2336 2340
* 132 25
+ 229 133
= 2342 2343
* 165 8
+ 171 166
= 2345 2346
all 2347
spec 65 98 96
spec 2348 5 2349
spec 2344 17 2350
subst 2327 2328 2290 2341 2351
refl 2324
law 2353
subst 2326 222 2290 2352 2354
+ 1 262
= 263 2356
= 205 1
+ 1 97
* 132 2359
+ 5 104
* 165 2361
= 2362 1
+ 133 234
+ 171 287
= 2365 1
+ 330 234
+ 370 287
= 2368 394
refl 2367
law 2370
subst 2369 234 336 1778 2371
+ 1 287
= 2365 2373
refl 2364
law 2375
subst 2374 133 330 1648 2376
subst 2366 2367 2289 2372 2377
* 183 8
+ 189 184
= 2379 2380
all 2381
spec 65 132 96
spec 2382 1 2383
spec 2347 97 2384
subst 2363 2364 2289 2378 2385
= 205 166
+ 104 1
+ 1 104
= 2388 2389
spec 15 97 96
spec 2390 1 2391
refl 221
law 2393
subst 2387 213 2359 2392 2394
subst 2358 2360 2289 2386 2395
refl 223
law 2397
subst 2357 221 2289 2396 2398
subst 2288 2324 2291 2355 2399
subst 2288 2291 2184 2323 2400
refl 2285
law 2402
subst 2287 223 2184 2401 2403
+ 1 263
= 264 2405
spec 1750 104 1751
refl 224
law 2408
subst 2406 153 2017 2407 2409
subst 2182 2285 2185 2404 2410
subst 2182 2185 2021 2284 2411
refl 2179
law 2413
subst 2181 224 2021 2412 2414
+ 1 264
= 265 2416
spec 1716 83 1717
refl 225
law 2419
subst 2417 152 2016 2418 2420
subst 2015 2179 2022 2415 2421
subst 2015 2022 361 2178 2422
refl 312
law 2424
subst 2014 225 361 2423 2425
subst 354 1065 369 2012 2426
subst 354 369 351 1064 2427
subst 353 312 351 2428 2425
+ 368 361
+ 387 377
= 2431 1
+ 367 361
+ 329 2433
+ 386 377
+ 332 2435
= 2436 392
= 2435 1
+ 331 347
+ 330 2439
+ 332 2440
+ 336 444
+ 334 2442
+ 370 2443
+ 378 2444
= 2445 1
+ 332 2439
+ 330 2447
+ 378 2443
+ 370 2449
= 2450 394
+ 378 415
+ 334 454
= 2452 2453
+ 1410 8
+ 1410 1
+ 5 2456
= 2455 2457
all 2458
spec 34 332 96
spec 2459 331 2460
spec 2454 347 2461
refl 2448
law 2463
subst 2451 2447 349 2462 2464
+ 378 394
+ 370 454
= 2466 2467
spec 2459 330 2460
spec 2468 2439 2469
subst 2446 2448 350 2465 2470
+ 366 361
+ 332 2472
+ 385 377
+ 378 2474
= 2475 454
= 2474 1
+ 333 345
+ 331 2478
+ 330 2479
+ 334 2480
+ 336 443
+ 334 2482
+ 370 2483
+ 379 2484
= 2485 1
+ 334 2479
+ 330 2487
+ 379 2483
+ 370 2489
= 2490 394
= 2489 1
+ 334 2478
+ 331 2493
+ 379 2482
+ 334 2495
= 2496 415
+ 379 456
+ 336 419
= 2498 2499
spec 1102 333 1103
spec 2500 345 2501
refl 2494
law 2503
subst 2497 2493 347 2502 2504
+ 379 415
+ 334 419
= 2506 2507
spec 1102 331 1103
spec 2508 2478 2509
subst 2492 2494 2439 2505 2510
refl 2488
law 2512
subst 2491 2487 2439 2511 2513
+ 379 394
+ 370 419
= 2515 2516
spec 1102 330 1103
spec 2517 2479 2518
subst 2486 2488 2440 2514 2519
+ 365 361
+ 334 2521
+ 384 377
+ 379 2523
= 2524 419
= 2523 1
+ 333 344
+ 331 2527
+ 330 2528
+ 335 2529
+ 336 442
+ 334 2531
+ 370 2532
+ 380 2533
= 2534 1
+ 335 2528
+ 330 2536
+ 380 2532
+ 370 2538
= 2539 394
= 2538 1
+ 335 2527
+ 331 2542
+ 380 2531
+ 334 2544
= 2545 415
+ 380 456
+ 336 510
= 2547 2548
spec 1141 333 1142
spec 2549 344 2550
refl 2543
law 2552
subst 2546 2542 2478 2551 2553
+ 380 415
+ 334 510
= 2555 2556
spec 1141 331 1142
spec 2557 2527 2558
subst 2541 2543 2479 2554 2559
refl 2537
law 2561
subst 2540 2536 2479 2560 2562
+ 380 394
+ 370 510
= 2564 2565
spec 1141 330 1142
spec 2566 2528 2567
subst 2535 2537 2480 2563 2568
+ 364 361
+ 335 2570
+ 383 377
+ 380 2572
= 2573 510
= 2572 1
+ 104 341
+ 336 2576
+ 333 2577
+ 331 2578
+ 330 2579
+ 103 2580
+ 103 439
+ 371 2582
+ 336 2583
+ 334 2584
+ 370 2585
+ 74 2586
= 2587 1
+ 103 2579
+ 330 2589
+ 74 2585
+ 370 2591
= 2592 394
= 2591 1
+ 103 2578
+ 331 2595
+ 74 2584
+ 334 2597
= 2598 415
= 2597 1
+ 103 2577
+ 333 2601
+ 74 2583
+ 336 2603
= 2604 456
= 2603 1
+ 103 2576
+ 336 2607
+ 74 2582
+ 371 2609
= 2610 460
+ 74 585
+ 103 589
= 2612 2613
spec 1516 104 1517
spec 2614 341 2615
refl 2608
law 2617
subst 2611 2607 343 2616 2618
+ 74 460
+ 371 589
= 2620 2621
spec 1516 336 1517
spec 2622 2576 2623
subst 2606 2608 344 2619 2624
refl 2602
law 2626
subst 2605 2601 344 2625 2627
+ 74 456
+ 336 589
= 2629 2630
spec 1516 333 1517
spec 2631 2577 2632
subst 2600 2602 2527 2628 2633
refl 2596
law 2635
subst 2599 2595 2527 2634 2636
+ 74 415
+ 334 589
= 2638 2639
spec 1516 331 1517
spec 2640 2578 2641
subst 2594 2596 2528 2637 2642
refl 2590
law 2644
subst 2593 2589 2528 2643 2645
+ 74 394
+ 370 589
= 2647 2648
spec 1516 330 1517
spec 2649 2579 2650
subst 2588 2590 2529 2646 2651
+ 363 361
+ 103 2653
+ 382 377
+ 74 2655
= 2656 589
= 2655 1
+ 104 340
+ 336 2659
+ 333 2660
+ 331 2661
+ 330 2662
+ 74 2663
+ 103 438
+ 371 2665
+ 336 2666
+ 334 2667
+ 370 2668
+ 83 2669
= 2670 1
+ 74 2662
+ 330 2672
+ 83 2668
+ 370 2674
= 2675 394
= 2674 1
+ 74 2661
+ 331 2678
+ 83 2667
+ 334 2680
= 2681 415
= 2680 1
+ 74 2660
+ 333 2684
+ 83 2666
+ 336 2686
= 2687 456
= 2686 1
+ 74 2659
+ 336 2690
+ 83 2665
+ 371 2692
= 2693 460
+ 83 585
+ 103 673
= 2695 2696
spec 1477 104 1478
spec 2697 340 2698
refl 2691
law 2700
subst 2694 2690 2576 2699 2701
+ 83 460
+ 371 673
= 2703 2704
spec 1477 336 1478
spec 2705 2659 2706
subst 2689 2691 2577 2702 2707
refl 2685
law 2709
subst 2688 2684 2577 2708 2710
+ 83 456
+ 336 673
= 2712 2713
spec 1477 333 1478
spec 2714 2660 2715
subst 2683 2685 2578 2711 2716
refl 2679
law 2718
subst 2682 2678 2578 2717 2719
+ 83 415
+ 334 673
= 2721 2722
spec 1477 331 1478
spec 2723 2661 2724
subst 2677 2679 2579 2720 2725
refl 2673
law 2727
subst 2676 2672 2579 2726 2728
+ 83 394
+ 370 673
= 2730 2731
spec 1477 330 1478
spec 2732 2662 2733
subst 2671 2673 2580 2729 2734
+ 362 361
+ 74 2736
+ 381 377
+ 83 2738
= 2739 673
= 2738 1
+ 83 338
+ 104 2742
+ 336 2743
+ 333 2744
+ 331 2745
+ 330 2746
+ 82 2747
+ 82 436
+ 103 2749
+ 371 2750
+ 336 2751
+ 334 2752
+ 370 2753
+ 73 2754
= 2755 1
+ 82 2746
+ 330 2757
+ 73 2753
+ 370 2759
= 2760 394
= 2759 1
+ 82 2745
+ 331 2763
+ 73 2752
+ 334 2765
= 2766 415
= 2765 1
+ 82 2744
+ 333 2769
+ 73 2751
+ 336 2771
= 2772 456
= 2771 1
+ 82 2743
+ 336 2775
+ 73 2750
+ 371 2777
= 2778 460
= 2777 1
+ 82 2742
+ 104 2781
+ 73 2749
+ 103 2783
= 2784 585
+ 73 675
+ 82 679
= 2786 2787
spec 1194 83 1195
spec 2788 338 2789
refl 2782
law 2791
subst 2785 2781 340 2790 2792
+ 73 585
+ 103 679
= 2794 2795
spec 1194 104 1195
spec 2796 2742 2797
subst 2780 2782 2659 2793 2798
refl 2776
law 2800
subst 2779 2775 2659 2799 2801
+ 73 460
+ 371 679
= 2803 2804
spec 1194 336 1195
spec 2805 2743 2806
subst 2774 2776 2660 2802 2807
refl 2770
law 2809
subst 2773 2769 2660 2808 2810
+ 73 456
+ 336 679
= 2812 2813
spec 1194 333 1195
spec 2814 2744 2815
subst 2768 2770 2661 2811 2816
refl 2764
law 2818
subst 2767 2763 2661 2817 2819
+ 73 415
+ 334 679
= 2821 2822
spec 1194 331 1195
spec 2823 2745 2824
subst 2762 2764 2662 2820 2825
refl 2758
law 2827
subst 2761 2757 2662 2826 2828
+ 73 394
+ 370 679
= 2830 2831
spec 1194 330 1195
spec 2832 2746 2833
subst 2756 2758 2663 2829 2834
+ 77 361
+ 82 2836
+ 98 377
+ 73 2838
= 2839 679
= 2838 1
+ 77 360
+ 330 2842
+ 98 376
+ 370 2844
= 2845 394
= 2844 1
+ 77 359
+ 331 2848
+ 98 375
+ 334 2850
= 2851 415
= 2850 1
+ 77 358
+ 333 2854
+ 98 374
+ 336 2856
= 2857 456
= 2856 1
+ 77 357
+ 336 2860
+ 98 373
+ 371 2862
= 2863 460
= 2862 1
+ 77 356
+ 104 2866
+ 98 372
+ 103 2868
= 2869 585
= 2868 1
+ 77 355
+ 83 2872
+ 98 337
+ 82 2874
= 2875 675
= 2874 1
+ 73 1712
+ 98 77
+ 75 2879
= 2880 789
spec 1247 75 1248
refl 2878
law 2883
subst 2881 1712 337 2882 2884
+ 98 789
+ 75 899
= 2886 2887
spec 1260 73 1261
spec 2888 75 2889
subst 2877 2878 338 2885 2890
refl 2873
law 2892
subst 2876 2872 338 2891 2893
+ 98 675
+ 82 899
= 2895 2896
spec 1260 83 1261
spec 2897 355 2898
subst 2871 2873 2742 2894 2899
refl 2867
law 2901
subst 2870 2866 2742 2900 2902
+ 98 585
+ 103 899
= 2904 2905
spec 1260 104 1261
spec 2906 356 2907
subst 2865 2867 2743 2903 2908
refl 2861
law 2910
subst 2864 2860 2743 2909 2911
+ 98 460
+ 371 899
= 2913 2914
spec 1260 336 1261
spec 2915 357 2916
subst 2859 2861 2744 2912 2917
refl 2855
law 2919
subst 2858 2854 2744 2918 2920
+ 98 456
+ 336 899
= 2922 2923
spec 1260 333 1261
spec 2924 358 2925
subst 2853 2855 2745 2921 2926
refl 2849
law 2928
subst 2852 2848 2745 2927 2929
+ 98 415
+ 334 899
= 2931 2932
spec 1260 331 1261
spec 2933 359 2934
subst 2847 2849 2746 2930 2935
refl 2843
law 2937
subst 2846 2842 2746 2936 2938
+ 98 394
+ 370 899
= 2940 2941
spec 1260 330 1261
spec 2942 360 2943
subst 2841 2843 2747 2939 2944
refl 2837
law 2946
subst 2840 2836 2747 2945 2947
spec 1288 361 1294
subst 2741 2837 2748 2948 2949
subst 2741 2748 2663 2835 2950
refl 2737
law 2952
subst 2740 2736 2663 2951 2953
+ 382 1
+ 83 1286
= 2955 2956
+ 82 5
+ 2958 1
= 2959 1474
all 2960
spec 23 74 96
spec 2961 362 2962
spec 2957 361 2963
subst 2658 2737 2664 2954 2964
subst 2658 2664 2580 2735 2965
refl 2654
law 2967
subst 2657 2653 2580 2966 2968
+ 383 1
+ 74 2955
= 2970 2971
+ 1387 1
= 2973 1513
all 2974
spec 23 103 96
spec 2975 363 2976
spec 2972 361 2977
subst 2575 2654 2581 2969 2978
subst 2575 2581 2529 2652 2979
refl 2571
law 2981
subst 2574 2570 2529 2980 2982
+ 384 1
+ 380 2970
= 2984 2985
spec 1307 364 1308
spec 2986 361 2987
subst 2526 2571 2530 2983 2988
subst 2526 2530 2480 2569 2989
refl 2522
law 2991
subst 2525 2521 2480 2990 2992
+ 385 1
+ 379 2984
= 2994 2995
spec 1322 365 1323
spec 2996 361 2997
subst 2477 2522 2481 2993 2998
subst 2477 2481 2440 2520 2999
refl 2473
law 3001
subst 2476 2472 2440 3000 3002
+ 386 1
+ 378 2994
= 3004 3005
+ 1411 1
= 3007 2455
all 3008
spec 23 332 96
spec 3009 366 3010
spec 3006 361 3011
subst 2438 2473 2441 3003 3012
subst 2438 2441 350 2471 3013
refl 2434
law 3015
subst 2437 2433 350 3014 3016
+ 387 1
+ 332 3004
= 3018 3019
+ 1435 1
+ 378 8
= 3021 3022
all 3023
spec 23 329 96
spec 3024 367 3025
spec 3020 361 3026
subst 2432 2434 351 3017 3027
+ 368 251
+ 387 309
= 3030 3018
= 309 1
+ 1691 1568
+ 371 337
+ 336 3034
+ 103 82
+ 334 3036
+ 370 3037
+ 3035 3038
= 3039 1
+ 331 358
+ 330 3041
+ 333 3042
+ 334 374
+ 370 3044
+ 336 3045
= 3046 1
+ 333 3041
+ 330 3048
+ 336 3044
+ 370 3050
= 3051 394
+ 336 415
+ 334 456
= 3053 3054
spec 463 331 464
spec 3055 358 3056
refl 3049
law 3058
subst 3052 3048 360 3057 3059
+ 336 394
+ 370 456
= 3061 3062
spec 463 330 464
spec 3063 3041 3064
subst 3047 3049 361 3060 3065
+ 1690 1568
+ 333 3067
+ 3034 3038
+ 336 3069
= 3070 456
= 3069 1
+ 331 357
+ 330 3073
+ 336 3074
+ 334 373
+ 370 3076
+ 371 3077
= 3078 1
+ 336 3073
+ 330 3080
+ 371 3076
+ 370 3082
= 3083 394
spec 2311 357 2312
refl 3081
law 3086
subst 3084 3080 3041 3085 3087
+ 371 394
= 3089 2319
spec 519 330 520
spec 3090 3073 3091
subst 3079 3081 3042 3088 3092
+ 355 1568
+ 336 3094
+ 337 3038
+ 371 3096
= 3097 460
= 3096 1
+ 104 2016
+ 331 3100
+ 330 3101
+ 73 3102
+ 103 362
+ 334 3104
+ 370 3105
+ 75 3106
= 3107 1
+ 73 3101
+ 330 3109
+ 75 3105
+ 370 3111
= 3112 394
= 3111 1
+ 73 3100
+ 331 3115
+ 75 3104
+ 334 3117
= 3118 415
= 3117 1
+ 73 2016
+ 104 3121
+ 103 890
= 3123 585
+ 75 675
+ 82 789
= 3125 3126
spec 796 83 797
spec 3127 75 3128
refl 3122
law 3130
subst 3124 3121 356 3129 3131
+ 75 585
= 3133 2279
spec 796 104 797
spec 3134 2016 3135
subst 3120 3122 357 3132 3136
refl 3116
law 3138
subst 3119 3115 357 3137 3139
spec 2262 3100 2263
subst 3114 3116 3073 3140 3141
refl 3110
law 3143
subst 3113 3109 3073 3142 3144
spec 2271 3101 2272
subst 3108 3110 3074 3145 3146
+ 75 1568
+ 73 3148
+ 77 3038
+ 75 3150
= 3151 789
= 3150 1
+ 75 1567
+ 330 3154
+ 77 3037
+ 370 3156
= 3157 394
= 3156 1
+ 75 1566
+ 331 3160
+ 77 3036
+ 334 3162
= 3163 415
= 3162 1
+ 104 152
+ 103 170
= 3167 585
refl 3166
law 3169
subst 3168 152 2016 2418 3170
spec 2137 83 2138
subst 3165 3166 3100 3171 3172
refl 3161
law 3174
subst 3164 3160 3100 3173 3175
spec 2156 1566 2157
subst 3159 3161 3101 3176 3177
refl 3155
law 3179
subst 3158 3154 3101 3178 3180
spec 2165 1567 2166
subst 3153 3155 3102 3181 3182
refl 3149
law 3184
subst 3152 3148 3102 3183 3185
spec 965 1568 971
subst 3099 3149 3103 3186 3187
subst 3099 3103 3074 3147 3188
refl 3095
law 3190
subst 3098 3094 3074 3189 3191
+ 3034 1
+ 371 963
= 3193 3194
spec 1014 355 1015
spec 3195 1568 3196
subst 3072 3095 3075 3192 3197
subst 3072 3075 3042 3093 3198
refl 3068
law 3200
subst 3071 3067 3042 3199 3201
+ 3035 1
+ 336 3193
= 3203 3204
spec 1029 1690 1030
spec 3205 1568 3206
subst 3040 3068 3043 3202 3207
subst 3040 3043 361 3066 3208
+ 1691 250
+ 3035 308
= 3211 3203
= 308 1
+ 0 1568
spec 3 1568 96
+ 0 249
+ 0 307
= 3217 2
= 307 1
* 1568 45
* 3038 45
= 3221 1
* 330 45
* 1567 45
+ 3223 3224
* 370 45
* 3037 45
+ 3226 3227
= 3228 1
+ 330 3224
+ 370 3227
= 3231 394
= 3227 1
* 331 45
* 1566 45
+ 3234 3235
* 3036 45
+ 1805 3237
= 3238 1
+ 331 3235
+ 334 3237
= 3241 415
= 3237 1
* 104 45
+ 3244 1365
+ 1362 1827
= 3246 1
+ 104 1365
+ 103 1827
= 3249 585
spec 47 83 96
refl 3248
law 3252
subst 3250 1365 83 3251 3253
+ 1 1827
= 3246 3255
spec 47 104 96
refl 3245
law 3258
subst 3256 3244 104 3257 3259
subst 3247 3248 1566 3254 3260
* 3036 1
* 103 1
* 82 1
+ 3263 3264
= 3262 3265
* 996 1
+ 1383 50
= 3267 3268
all 3269
spec 71 104 96
spec 3270 83 3271
spec 3266 45 3272
subst 3243 3245 1566 3261 3273
refl 3240
law 3275
subst 3242 3235 1566 3274 3276
+ 1 3237
= 3238 3278
spec 47 331 96
refl 3236
law 3281
subst 3279 3234 331 3280 3282
subst 3239 3240 1567 3277 3283
* 3037 1
* 334 1
+ 3286 3262
= 3285 3287
* 1041 1
+ 1894 50
= 3289 3290
all 3291
spec 71 331 96
spec 3292 1566 3293
spec 3288 45 3294
subst 3233 3236 1567 3284 3295
refl 3230
law 3297
subst 3232 3224 1567 3296 3298
+ 1 3227
= 3228 3300
spec 47 330 96
refl 3225
law 3303
subst 3301 3223 330 3302 3304
subst 3229 3230 1568 3299 3305
* 3038 1
* 370 1
+ 3308 3285
= 3307 3309
* 1056 1
* 397 1
+ 3312 50
= 3311 3313
all 3314
spec 71 330 96
spec 3315 1567 3316
spec 3310 45 3317
subst 3222 3225 1568 3306 3318
= 307 46
refl 249
law 3321
subst 3320 136 1568 1667 3322
subst 3219 3220 1568 3319 3323
refl 3216
law 3325
subst 3218 249 1568 3324 3326
+ 1 307
= 308 3328
= 303 1
* 1073 0
mul0 1073
law 3332
= 303 1572
refl 248
law 3335
subst 3334 140 1073 1555 3336
subst 3330 3331 0 3333 3337
refl 250
law 3339
subst 3329 248 0 3338 3340
subst 3213 3216 3214 3327 3341
subst 3213 3214 1568 3215 3342
refl 3210
law 3344
subst 3212 250 1568 3343 3345
+ 1 308
= 309 3347
= 298 1
+ 1691 0
add0 1691
law 3351
+ 1691 246
+ 3035 297
= 3354 3203
= 297 1
* 1070 0
mul0 1070
law 3358
= 297 1572
refl 246
law 3361
subst 3360 232 1070 1997 3362
subst 3356 3357 0 3359 3363
refl 3353
law 3365
subst 3355 246 0 3364 3366
+ 1 297
= 298 3368
= 291 1
* 1691 45
* 3035 45
= 3372 1
* 333 45
* 1690 45
+ 3374 3375
* 336 45
* 3034 45
+ 3377 3378
= 3379 1
+ 333 3375
+ 336 3378
= 3382 456
= 3378 1
* 355 45
+ 3377 3385
* 371 45
* 337 45
+ 3387 3388
= 3389 1
+ 336 3385
+ 371 3388
= 3392 460
= 3388 1
* 75 45
+ 1830 3395
+ 3395 1828
= 3397 1
+ 73 3395
+ 75 1828
= 3400 789
spec 47 75 96
refl 3399
law 3403
subst 3401 3395 75 3402 3404
+ 1 1828
= 3397 3406
spec 47 73 96
refl 3396
law 3409
subst 3407 1830 73 3408 3410
subst 3398 3399 355 3405 3411
* 337 1
+ 85 78
= 3413 3414
* 966 1
+ 78 50
= 3416 3417
all 3418
spec 71 73 96
spec 3419 75 3420
spec 3415 45 3421
subst 3394 3396 355 3412 3422
refl 3391
law 3424
subst 3393 3385 355 3423 3425
+ 1 3388
= 3389 3427
spec 47 336 96
refl 3386
law 3430
subst 3428 3377 336 3429 3431
subst 3390 3391 1690 3426 3432
* 3034 1
* 371 1
+ 3435 3413
= 3434 3436
* 1011 1
* 514 1
+ 3439 50
= 3438 3440
all 3441
spec 71 336 96
spec 3442 355 3443
spec 3437 45 3444
subst 3384 3386 1690 3433 3445
refl 3381
law 3447
subst 3383 3375 1690 3446 3448
+ 1 3378
= 3379 3450
spec 47 333 96
refl 3376
law 3453
subst 3451 3374 333 3452 3454
subst 3380 3381 1691 3449 3455
* 3035 1
* 336 1
+ 3458 3434
= 3457 3459
* 1026 1
+ 3435 50
= 3461 3462
all 3463
spec 71 333 96
spec 3464 1690 3465
spec 3460 45 3466
subst 3373 3376 1691 3456 3467
= 291 46
refl 245
law 3470
subst 3469 238 1691 1791 3471
subst 3370 3371 1691 3468 3472
refl 247
law 3474
subst 3369 245 1691 3473 3475
subst 3349 3353 3350 3367 3476
subst 3349 3350 1691 3352 3477
refl 251
law 3479
subst 3348 247 1691 3478 3480
subst 3032 3210 3033 3346 3481
subst 3032 3033 361 3209 3482
refl 3029
law 3484
subst 3031 251 361 3483 3485
+ 1 309
= 310 3487
= 260 1
+ 335 3036
+ 334 3490
+ 332 3491
+ 329 3492
+ 1160 3493
+ 74 73
+ 380 3495
+ 379 3496
+ 378 3497
+ 332 3498
+ 1165 3499
= 3500 1
+ 335 3104
+ 334 3502
+ 332 3503
+ 329 3504
+ 74 3505
+ 74 381
+ 380 3507
+ 379 3508
+ 378 3509
+ 332 3510
+ 83 3511
= 3512 1
+ 74 3504
+ 329 3514
+ 83 3510
+ 332 3516
= 3517 392
= 3516 1
+ 74 3503
+ 332 3520
+ 83 3509
+ 378 3522
= 3523 454
= 3522 1
+ 74 3502
+ 334 3526
+ 83 3508
+ 379 3528
= 3529 419
= 3528 1
+ 74 3104
+ 335 3532
+ 83 3507
+ 380 3534
= 3535 510
+ 83 589
+ 74 673
= 3537 3538
spec 1477 103 1478
spec 3539 362 3540
refl 3533
law 3542
subst 3536 3532 364 3541 3543
+ 83 510
+ 380 673
= 3545 3546
spec 1477 335 1478
spec 3547 3104 3548
subst 3531 3533 365 3544 3549
refl 3527
law 3551
subst 3530 3526 365 3550 3552
+ 83 419
+ 379 673
= 3554 3555
spec 1477 334 1478
spec 3556 3502 3557
subst 3525 3527 366 3553 3558
refl 3521
law 3560
subst 3524 3520 366 3559 3561
spec 1473 3503 1479
subst 3519 3521 367 3562 3563
refl 3515
law 3565
subst 3518 3514 367 3564 3566
spec 1487 3504 1488
subst 3513 3515 368 3567 3568
+ 77 3493
+ 74 3570
+ 98 3499
+ 83 3572
= 3573 673
= 3572 1
+ 77 3492
+ 329 3576
+ 98 3498
+ 332 3578
= 3579 392
= 3578 1
+ 77 3491
+ 332 3582
+ 98 3497
+ 378 3584
= 3585 454
= 3584 1
+ 77 3490
+ 334 3588
+ 98 3496
+ 379 3590
= 3591 419
= 3590 1
+ 335 3162
+ 98 3495
+ 380 3595
= 3596 510
= 3595 1
+ 74 188
= 3599 589
refl 3167
law 3601
subst 3600 170 362 1924 3602
spec 1255 82 1262
subst 3598 3167 3104 3603 3604
refl 3594
law 3606
subst 3597 3162 3104 3605 3607
spec 1930 3036 1931
subst 3593 3594 3502 3608 3609
refl 3589
law 3611
subst 3592 3588 3502 3610 3612
spec 1939 3490 1940
subst 3587 3589 3503 3613 3614
refl 3583
law 3616
subst 3586 3582 3503 3615 3617
spec 1270 3491 1271
subst 3581 3583 3504 3618 3619
refl 3577
law 3621
subst 3580 3576 3504 3620 3622
spec 1279 3492 1280
subst 3575 3577 3505 3623 3624
refl 3571
law 3626
subst 3574 3570 3505 3625 3627
+ 1165 1
+ 83 899
= 3629 3630
spec 2961 77 2962
spec 3631 3493 3632
subst 3501 3571 3506 3628 3633
subst 3501 3506 368 3569 3634
+ 1160 219
+ 1165 259
= 3637 3629
= 259 1
+ 332 1945
+ 329 3640
+ 3036 3641
+ 378 1947
+ 332 3643
+ 3495 3644
= 3645 1
+ 332 1909
+ 329 3647
+ 103 3648
+ 378 1912
+ 332 3650
+ 74 3651
= 3652 1
+ 103 3647
+ 329 3654
+ 74 3650
+ 332 3656
= 3657 392
= 3656 1
+ 103 1909
+ 332 3660
+ 74 1912
+ 378 3662
= 3663 454
= 3662 1
+ 103 1908
+ 334 3666
+ 74 1911
+ 379 3668
= 3669 419
+ 74 510
+ 380 589
= 3671 3672
spec 1516 335 1517
spec 3673 82 3674
refl 3667
law 3676
subst 3670 3666 3490 3675 3677
+ 74 419
+ 379 589
= 3679 3680
spec 1516 334 1517
spec 3681 1908 3682
subst 3665 3667 3491 3678 3683
refl 3661
law 3685
subst 3664 3660 3491 3684 3686
+ 74 454
+ 378 589
= 3688 3689
spec 1516 332 1517
spec 3690 1909 3691
subst 3659 3661 3492 3687 3692
refl 3655
law 3694
subst 3658 3654 3492 3693 3695
spec 1512 3647 1518
subst 3653 3655 3493 3696 3697
+ 82 3641
+ 103 3699
+ 73 3644
+ 74 3701
= 3702 589
= 3701 1
+ 82 3640
+ 329 3705
+ 73 3643
+ 332 3707
= 3708 392
= 3707 1
+ 332 1946
+ 378 1948
= 3712 454
refl 3711
law 3714
subst 3713 1946 1909 1967 3715
spec 1212 1945 1213
subst 3710 3711 3647 3716 3717
refl 3706
law 3719
subst 3709 3705 3647 3718 3720
spec 1221 3640 1222
subst 3704 3706 3648 3721 3722
refl 3700
law 3724
subst 3703 3699 3648 3723 3725
+ 3495 1
= 3727 1202
spec 2975 82 2976
spec 3728 3641 3729
subst 3646 3700 3649 3726 3730
subst 3646 3649 3493 3698 3731
+ 3036 218
+ 3495 258
= 3734 3727
= 258 1
+ 329 335
+ 332 334
+ 3737 3738
+ 332 380
+ 378 379
+ 3740 3741
= 3742 1
+ 335 3738
+ 329 3744
+ 380 3741
+ 332 3746
= 3747 392
= 3746 1
+ 332 1970
+ 380 379
+ 378 3751
= 3752 454
refl 3750
law 3754
subst 3753 1970 1945 1974 3755
spec 1135 334 1143
subst 3749 3750 3640 3756 3757
refl 3745
law 3759
subst 3748 3744 3640 3758 3760
+ 3740 1
= 3762 1149
spec 3024 335 3025
spec 3763 3738 3764
subst 3743 3745 3641 3761 3765
+ 3737 217
+ 3740 257
= 3768 3762
= 257 1
+ 137 229
+ 299 293
= 3772 1
+ 332 229
+ 378 293
= 3775 454
refl 3774
law 3777
subst 3776 229 334 1978 3778
= 3772 1982
refl 3771
law 3781
subst 3780 137 332 1542 3782
subst 3773 3774 3738 3779 3783
* 165 25
+ 299 166
= 3785 3786
spec 2382 5 2383
spec 3787 17 3788
subst 3770 3771 3738 3784 3789
refl 3767
law 3791
subst 3769 217 3738 3790 3792
+ 1 257
= 258 3794
= 201 1
* 98 2359
* 132 2361
= 3798 1
+ 99 228
+ 137 292
= 3801 1
+ 329 228
+ 332 292
= 3804 392
refl 3803
law 3806
subst 3805 228 335 1984 3807
+ 1 292
= 3801 3809
refl 3800
law 3811
subst 3810 99 329 1533 3812
subst 3802 3803 3737 3808 3813
* 132 8
+ 137 133
= 3815 3816
spec 2348 1 2349
spec 3817 97 3818
subst 3799 3800 3737 3814 3819
= 201 133
refl 215
law 3822
subst 3821 213 2359 2392 3823
subst 3796 3797 3737 3820 3824
refl 218
law 3826
subst 3795 215 3737 3825 3827
subst 3736 3767 3739 3793 3828
subst 3736 3739 3641 3766 3829
refl 3733
law 3831
subst 3735 218 3641 3830 3832
+ 1 258
= 259 3834
spec 1956 103 1957
refl 219
law 3837
subst 3835 149 3036 3836 3838
subst 3639 3733 3642 3833 3839
subst 3639 3642 3493 3732 3840
refl 3636
law 3842
subst 3638 219 3493 3841 3843
+ 1 259
= 260 3845
refl 220
law 3847
subst 3846 148 1160 1249 3848
subst 3489 3636 3494 3844 3849
subst 3489 3494 368 3635 3850
refl 253
law 3852
subst 3488 220 368 3851 3853
subst 311 3029 2430 3486 3854
subst 311 2430 351 3028 3855
subst 311 351 312 2429 3856
subst 311 312 254 328 3857
mp 255 286 3858
intro 3859
+ 1572 319
+ 317 3861
+ 303 46
+ 298 3863
= 3862 3864
= 1 306
subst 3866 136 140 96 1665
+ 46 316
+ 303 319
+ 3868 3869
+ 291 1572
+ 3871 3869
= 3870 3872
= 1 296
subst 3874 232 238 96 1995
+ 245 239
+ 248 242
+ 3876 3877
refl 3878
law 3879
subst 3873 238 232 3875 3880
subst 3865 140 136 3867 3881
mp 252 3860 3882
mp 226 227 3883
intro 3884
mp 212 214 3885
intro 3886
mp 199 96 3887
intro 3888
gen 3889
mp 143 96 3890
intro 3891
dne 3892
mp 181 96 3893
intro 3894
gen 3895
mp 146 96 3896
intro 3897
dne 3898
intro 3899
mp 163 96 3900
intro 3901
gen 3902
mp 92 96 3903
intro 3904
dne 3905
mp 131 96 3906
intro 3907
gen 3908
mp 95 96 3909
intro 3910
dne 3911
intro 3912
gen 3913
gen 3914
gen 3915
gen 3916
gen 3917
gen 3918
gen 3919
gen 3920
gen 3921
gen 3922
intro 3923
+ 97 17
* 3925 5
= 3926 1
* 1 18
* 5 3925
= 3929 1
* 1 17
+ 3931 55
* 5 97
* 5 17
+ 3933 3934
= 3935 1
+ 61 55
* 97 5
+ 3938 3934
+ 3938 1
= 3939 3940
spec 57 1 96
spec 56 5 3942
refl 3937
law 3944
subst 3941 55 50 3943 3945
+ 1 3934
= 3935 3947
spec 56 17 3942
refl 3932
law 3950
subst 3948 3931 61 3949 3951
subst 3936 3937 68 3946 3952
* 5 213
+ 3933 50
= 3954 3955
spec 65 1 96
spec 64 17 3957
spec 3956 5 3958
subst 3930 3932 68 3953 3959
* 3925 1
* 1 3925
= 3961 3962
spec 57 18 96
spec 3963 1 3964
subst 3927 3928 68 3960 3965
gen 3966
gen 3967
gen 3968
mp 72 3924 3969
intro 3970
s 1
+ 5 3972
* 17 3973
* 17 3972
+ 60 3975
= 3974 3976
imp 63 3977
all 3978
+ 1 0
* 5 3980
* 5 0
+ 50 3982
= 3981 3983
ind 63
+ 5 0
* 17 3986
= 3987 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 3991 3992
* 17 0
= 1 3994
mul0 5
law 3996
refl 3982
law 3998
subst 3995 3982 0 3997 3999
refl 3990
law 4001
subst 3993 0 3982 4000 4002
= 1 3991
add0 50
law 4005
subst 4004 3990 50 4006 4002
subst 3989 3990 3983 4003 4007
= 3987 61
add0 1
law 4010
refl 3981
law 4012
subst 4009 3980 1 4011 4013
subst 3988 50 3983 4008 4014
mp 3984 3985 4015
+ 17 6
* 97 4017
= 4018 1
* 17 9
s 18
* 97 4021
= 4022 1
+ 59 17
* 97 18
+ 4025 97
= 4026 1
+ 62 17
* 97 17
+ 4029 3938
+ 4030 97
= 4031 1
+ 61 17
+ 60 4033
+ 3938 97
+ 4029 4035
+ 4029 1
= 4036 4037
* 97 6
= 1 4039
mulS 17 1
law 4041
refl 3975
law 4043
subst 4040 3975 4033 4042 4044
refl 4034
law 4046
subst 4038 4033 3975 4045 4047
+ 4030 1
+ 4029 3940
= 4049 4050
* 104 97
+ 4052 5
+ 4053 1
+ 4052 8
= 4054 4055
all 4056
spec 23 60 96
spec 4057 61 4058
spec 4051 17 4059
subst 4032 4034 3976 4048 4060
= 4026 2359
refl 4024
law 4063
subst 4062 59 62 96 4064
subst 4027 4028 3976 4061 4065
mulS 17 8
law 4067
subst 4023 4024 3976 4066 4068
* 97 1
= 4018 4070
addS 5 1
law 4072
refl 3974
law 4074
subst 4071 3973 9 4073 4075
subst 4019 4020 3976 4069 4076
intro 4077
gen 4078
mp 3979 4016 4079
gen 4080
gen 4081
mp 66 3971 4082
intro 4083
* 5 3972
* 3972 5
= 4085 4086
imp 56 4087
all 4088
= 1572 42
ind 56
= 3982 1
* 0 5
= 1 4093
spec 43 1 96
refl 42
law 4096
subst 4094 42 0 4095 4097
mul0 1
law 4099
subst 4092 0 42 4098 4100
mp 4090 4091 4101
* 17 6
= 4103 1
+ 50 5
+ 60 17
= 4106 1
+ 55 5
* 6 17
= 1 4109
spec 53 1 96
spec 52 5 4111
refl 4086
law 4113
subst 4110 4086 4108 4112 4114
+ 1 17
= 4106 4116
refl 4105
law 4118
subst 4117 50 55 96 4119
subst 4107 4108 4086 4115 4120
mulS 5 1
law 4122
subst 4104 4105 4086 4121 4123
intro 4124
gen 4125
mp 4089 4102 4126
gen 4127
mp 58 4084 4128
intro 4129
* 6 3972
+ 4085 3972
= 4131 4132
imp 52 4133
all 4134
* 3972 0
+ 1572 0
= 4136 4137
ind 52
* 6 0
= 4140 1
= 0 1
+ 3982 0
= 1 4143
add0 1572
law 4145
refl 4137
law 4147
subst 4144 4137 1572 4146 4148
= 1 3982
refl 1572
law 4151
subst 4150 1572 0 4100 4152
subst 4142 1572 4137 4149 4153
mul0 3972
law 4155
subst 4141 0 4137 4154 4156
mp 4138 4139 4157
s 17
* 4159 6
= 4160 1
+ 49 6
* 4159 5
+ 4163 4159
= 4164 1
+ 51 6
+ 60 5
+ 4167 4159
= 4168 1
+ 51 5
s 4170
+ 4167 17
s 4172
= 4173 1
+ 4105 1
s 4175
+ 4106 5
s 4177
= 4178 1
+ 4105 3972
+ 4106 6
+ 1 6
= 4181 4182
= 1 4103
refl 4085
law 4185
subst 4184 4085 4105 4123 4186
refl 4180
law 4188
subst 4183 4105 4085 4187 4189
= 1 4181
addS 4105 1
law 4192
subst 4191 4180 4176 4193 4189
subst 4179 4180 4132 4190 4194
= 4173 3972
+ 4167 1
+ 3992 5
= 4197 4198
+ 4029 5
+ 4200 1
+ 4037 5
= 4201 4202
all 4203
spec 29 50 96
spec 4204 1 4205
spec 4199 5 4206
refl 4171
law 4208
subst 4196 4170 4175 4207 4209
subst 4174 4176 4132 4195 4210
addS 51 5
law 4212
subst 4169 4171 4132 4211 4213
+ 1 4159
= 4164 4215
refl 4162
law 4217
subst 4216 49 51 96 4218
subst 4165 4166 4132 4214 4219
mulS 6 1
law 4221
subst 4161 4162 4132 4220 4222
intro 4223
gen 4224
mp 4135 4158 4225
gen 4226
mp 54 4130 4227
intro 4228
* 5 45
= 4230 1
+ 1572 1
+ 3982 5
= 4233 1
spec 3 1 96
= 4233 13
refl 4232
law 4237
subst 4236 1572 0 4100 4238
subst 4234 2 1 4235 4239
mulS 1 0
law 4241
subst 4231 4232 1 4240 4242
gen 4243
mp 48 4229 4244
intro 4245
* 0 3972
= 4247 0
imp 43 4248
all 4249
* 0 0
= 4251 0
ind 43
mul0 0
law 4254
mp 4252 4253 4255
* 0 6
= 4257 1
+ 42 0
+ 4093 0
= 4260 1
add0 42
law 4262
subst 4261 42 0 96 4263
mulS 0 1
law 4265
subst 4258 4259 0 4264 4266
intro 4267
gen 4268
mp 4250 4256 4269
mp 44 4246 4270
intro 4271
+ 17 3972
= 4273 3973
imp 4274 37
imp 38 4275
all 4276
= 3986 3980
= 5 1
imp 4278 4279
ind 38
= 17 1
+ 17 0
= 4283 1
subst 4284 3980 1 4011 96
= 1 4283
add0 5
law 4287
refl 3986
law 4289
subst 4286 3986 5 4288 4290
subst 4282 3986 1 4285 4291
intro 4292
mp 4280 4281 4293
s 25
= 4295 9
inj 25 8
law 4297
+ 97 5
s 4299
= 4300 1
+ 97 6
= 4302 1
subst 4303 3973 9 4073 96
= 1 4302
addS 17 1
law 4306
refl 4273
law 4308
subst 4305 4273 4295 4307 4309
subst 4301 4273 9 4304 4310
mp 4296 4298 4311
mp 36 96 4312
intro 4313
intro 4314
gen 4315
mp 4277 4294 4316
gen 4317
gen 4318
mp 41 4272 4319
intro 4320
+ 97 18
= 4322 1
+ 3925 5
= 4324 1
+ 216 1
+ 256 1
+ 17 213
= 4327 4328
+ 4299 1
+ 97 8
= 4330 4331
all 4332
spec 23 5 96
spec 4333 17 4334
spec 4329 1 4335
= 4324 13
= 213 2359
spec 15 17 96
spec 4338 5 4339
refl 19
law 4341
subst 4337 18 216 4340 4342
subst 4325 4326 31 4336 4343
= 1 4324
+ 3925 1
+ 97 25
= 4346 4347
+ 200 1
+ 104 8
= 4349 4350
all 4351
spec 23 17 96
spec 4352 5 4353
spec 4348 1 4354
subst 4345 19 20 4355 4342
subst 4323 19 31 4344 4356
gen 4357
gen 4358
gen 4359
mp 35 4321 4360
intro 4361
+ 17 13
+ 4299 17
= 1 4364
spec 4352 1 4353
spec 4332 5 4366
refl 26
law 4368
subst 4365 26 4363 4367 4369
= 4322 213
= 25 4116
spec 15 5 96
spec 4372 1 4373
refl 20
law 4375
subst 4371 8 13 4374 4376
subst 4323 4363 26 4370 4377
subst 4325 20 26 4378 4355
gen 4379
gen 4380
gen 4381
mp 30 4362 4382
intro 4383
+ 18 3972
+ 17 3973
= 4385 4386
imp 21 4387
all 4388
+ 8 0
+ 5 3980
= 4390 4391
ind 21
+ 18 0
= 4394 1
= 18 25
= 1 3986
refl 3980
law 4398
subst 4397 3980 1 4011 4399
refl 8
law 4401
subst 4396 1 3980 4400 4402
add0 8
law 4404
subst 4395 8 4391 4403 4405
mp 4392 4393 4406
+ 3925 6
= 4408 1
s 19
s 4324
= 4411 1
s 20
s 4322
= 4414 1
+ 17 9
+ 97 4021
= 4417 213
= 1 4017
refl 3973
law 4420
subst 4419 3973 9 4073 4421
refl 4416
law 4423
subst 4418 9 3973 4422 4424
= 1 4417
addS 17 8
law 4427
subst 4426 4416 4413 4428 4424
subst 4415 4416 4386 4425 4429
= 4411 3972
refl 4410
law 4432
subst 4431 19 20 96 4433
subst 4412 4413 4386 4430 4434
addS 18 1
law 4436
subst 4409 4410 4386 4435 4437
intro 4438
gen 4439
mp 4389 4407 4440
gen 4441
gen 4442
mp 24 4384 4443
intro 4444
+ 3972 5
= 3973 4446
imp 14 4447
all 4448
= 3980 2
ind 14
= 3986 1
+ 0 5
= 1 4453
refl 2
law 4455
subst 4454 2 1 4235 4456
subst 4452 1 2 4457 4011
mp 4450 4451 4458
= 4017 1
= 4021 1
s 13
+ 6 17
= 1 4463
spec 11 1 96
spec 10 5 4465
refl 4446
law 4467
subst 4464 4446 4462 4466 4468
= 4021 3972
refl 9
law 4471
subst 4470 8 13 96 4472
subst 4461 4462 4446 4469 4473
subst 4460 9 4446 4474 4073
intro 4475
gen 4476
mp 4449 4459 4477
gen 4478
mp 16 4445 4479
intro 4480
+ 6 3972
s 3973
= 4482 4483
imp 10 4484
all 4485
+ 3972 0
s 3980
= 4487 4488
ind 10
+ 6 0
= 4491 1
= 6 3972
refl 3972
law 4494
subst 4493 1 3980 4400 4495
add0 3972
law 4497
subst 4492 3972 4488 4496 4498
mp 4489 4490 4499
+ 4159 6
= 4501 1
s 7
+ 4159 5
s 4504
= 4505 1
s 9
s 4021
= 4508 3972
refl 4507
law 4510
subst 4509 9 3973 4422 4511
= 4505 3972
refl 4503
law 4514
subst 4513 7 9 96 4515
subst 4506 4507 4483 4512 4516
addS 6 1
law 4518
subst 4502 4503 4483 4517 4519
intro 4520
gen 4521
mp 4486 4500 4522
gen 4523
mp 12 4481 4524
intro 4525
+ 0 3972
= 4527 3972
imp 3 4528
all 4529
+ 0 0
= 4531 0
ind 3
add0 0
law 4534
mp 4532 4533 4535
+ 0 6
= 4537 1
s 2
s 4453
= 4540 3972
refl 4539
law 4542
subst 4541 2 1 96 4543
addS 0 1
law 4545
subst 4538 4539 3972 4544 4546
intro 4547
gen 4548
mp 4530 4536 4549
mp 4 4526 4550"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((n2 + (n5 + ((n1 * n10) + (n0 * n11)))) = (n3 + (n4 + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n6 + (n9 + ((n1 * n10) + (n0 * n11)))) = (n7 + (n8 + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((n2 + n7) + ((n5 + n8) + ((n1 * n10) + (n0 * n11)))) = ((n3 + n6) + ((n4 + n9) + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, ((n2 + (n5 + ((n1 * n10) + (n0 * n11)))) = (n3 + (n4 + ((n0 * n10) + (n1 * n11))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, ((n6 + (n9 + ((n1 * n10) + (n0 * n11)))) = (n7 + (n8 + ((n0 * n10) + (n1 * n11))))))) → (∃ n10 : Nat, (∃ n11 : Nat, (((n2 + n7) + ((n5 + n8) + ((n1 * n10) + (n0 * n11)))) = ((n3 + n6) + ((n4 + n9) + ((n0 * n10) + (n1 * n11))))))))))))))))))) :=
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
