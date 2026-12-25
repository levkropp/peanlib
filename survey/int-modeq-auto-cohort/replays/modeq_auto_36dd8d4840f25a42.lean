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
v n3
+ 0 1
v n4
v n2
+ 3 4
v n8
v n1
* 6 7
v n9
v n0
* 9 10
+ 8 11
+ 5 12
+ 2 13
v n6
+ 15 4
v n5
+ 17 1
* 9 7
* 6 10
+ 19 20
+ 18 21
+ 16 22
= 14 23
bot
imp 24 25
all 26
imp 27 25
imp 28 25
all 29
imp 30 25
+ 3 12
+ 0 32
+ 17 21
+ 15 34
= 33 35
imp 36 25
all 37
imp 38 25
imp 39 25
all 40
imp 41 25
imp 31 42
all 43
all 44
all 45
all 46
all 47
all 48
all 49
all 50"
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
v n7
v n3
+ 73 74
v n4
+ 76 17
v n8
* 78 5
v n9
* 80 1
+ 79 81
+ 77 82
+ 75 83
v n6
+ 85 17
v n5
+ 87 74
* 80 5
* 78 1
+ 89 90
+ 88 91
+ 86 92
= 84 93
bot
imp 94 95
all 96
imp 97 95
imp 98 95
all 99
hyp
v n10
* 102 1
+ 89 103
+ 87 104
+ 78 105
* 102 5
+ 107 81
+ 85 108
+ 73 109
= 106 110
imp 111 95
all 112
imp 113 95
imp 114 95
all 115
imp 116 95
v n11
* 118 1
+ 107 119
+ 85 120
+ 80 121
* 118 5
+ 123 103
+ 73 124
+ 78 125
= 122 126
imp 127 95
all 128
imp 129 95
imp 130 95
all 131
imp 132 95
* 80 17
+ 134 103
+ 87 135
+ 78 136
* 102 17
+ 138 81
+ 85 139
+ 73 140
= 137 141
imp 142 95
all 143
imp 144 95
spec 131 5 101
+ 76 82
+ 73 147
+ 87 91
+ 85 149
= 148 150
spec 143 1 101
* 84 45
* 93 0
+ 153 154
* 93 45
* 84 0
+ 156 157
= 155 158
+ 148 158
+ 150 158
= 160 161
+ 134 107
+ 87 163
+ 78 164
+ 165 1
+ 138 89
+ 85 167
+ 73 168
+ 169 1
= 166 170
= 165 169
imp 171 172
* 102 74
* 118 17
+ 174 175
+ 85 176
+ 80 177
+ 178 1
= 179 8
= 178 5
imp 180 181
all 182
spec 40 148 101
spec 183 150 184
spec 173 158 185
mp 162 186 101
intro 187
+ 85 76
+ 189 167
+ 75 190
* 191 45
+ 78 76
+ 88 163
+ 193 194
* 195 0
+ 192 196
+ 165 197
= 198 1
+ 150 155
+ 169 197
= 170 201
* 195 45
* 191 0
+ 203 204
= 1 205
refl 155
law 207
subst 206 155 158 101 208
refl 161
law 210
subst 202 158 155 209 211
* 1 78
* 1 80
* 5 78
* 5 80
+ 85 73
+ 87 217
+ 76 218
+ 74 219
+ 17 220
+ 216 221
+ 215 222
+ 214 223
+ 213 224
+ 169 205
= 1 226
= 226 1
+ 87 85
+ 216 229
+ 213 230
+ 76 73
+ 74 232
+ 17 233
+ 215 234
+ 214 235
+ 231 236
* 17 102
+ 238 217
+ 216 239
* 5 102
* 17 80
+ 87 78
+ 76 243
+ 74 244
+ 242 245
+ 241 246
+ 240 247
= 248 1
+ 230 236
+ 213 250
+ 239 247
+ 216 252
+ 216 1
= 253 254
= 252 1
+ 215 221
+ 214 257
+ 216 258
+ 73 78
+ 85 260
+ 87 261
+ 76 262
+ 74 263
+ 242 264
+ 241 265
+ 238 266
= 267 1
+ 216 257
+ 214 269
+ 238 265
+ 241 271
+ 241 1
= 272 273
+ 242 1
+ 238 275
+ 238 1
+ 242 277
= 276 278
* 74 118
+ 280 8
+ 280 1
+ 5 282
= 281 283
all 284
spec 34 216 101
spec 285 215 286
spec 279 221 287
refl 270
law 289
subst 274 269 223 288 290
+ 238 273
+ 241 277
= 292 293
spec 285 214 286
spec 294 257 295
subst 268 270 224 291 296
+ 229 236
+ 216 298
+ 217 247
+ 238 300
= 301 277
= 300 1
+ 76 217
+ 74 304
+ 17 305
+ 215 306
+ 214 307
+ 87 308
+ 87 260
+ 76 310
+ 74 311
+ 242 312
+ 241 313
+ 85 314
= 315 1
+ 87 307
+ 214 317
+ 85 313
+ 241 319
= 320 273
= 319 1
+ 87 306
+ 215 323
+ 85 312
+ 242 325
= 326 275
= 325 1
+ 87 305
+ 17 329
+ 85 311
+ 74 331
+ 74 1
= 332 333
= 331 1
+ 87 304
+ 74 336
+ 85 310
+ 76 338
+ 76 1
= 339 340
+ 87 1
+ 85 342
+ 85 1
+ 87 344
= 343 345
+ 73 8
+ 73 1
+ 5 348
= 347 349
all 350
spec 34 87 101
spec 351 76 352
spec 346 217 353
refl 337
law 355
subst 341 336 219 354 356
+ 85 340
+ 76 344
= 358 359
spec 351 74 352
spec 360 304 361
subst 335 337 220 357 362
refl 330
law 364
subst 334 329 220 363 365
+ 85 333
+ 74 344
= 367 368
spec 351 17 352
spec 369 305 370
subst 328 330 221 366 371
refl 324
law 373
subst 327 323 221 372 374
+ 85 275
+ 242 344
= 376 377
spec 351 215 352
spec 378 306 379
subst 322 324 257 375 380
refl 318
law 382
subst 321 317 257 381 383
+ 85 273
+ 241 344
= 385 386
spec 351 214 352
spec 387 307 388
subst 316 318 258 384 389
+ 85 236
+ 87 391
+ 73 247
+ 85 393
= 394 344
= 393 1
+ 85 235
+ 214 397
+ 73 246
+ 241 399
= 400 273
= 399 1
+ 85 234
+ 215 403
+ 73 245
+ 242 405
= 406 275
= 405 1
+ 85 233
+ 17 409
+ 73 244
+ 74 411
= 412 333
= 411 1
+ 85 232
+ 74 415
+ 73 243
+ 76 417
= 418 340
+ 73 342
+ 87 348
= 420 421
+ 78 8
+ 78 1
+ 5 424
= 423 425
all 426
spec 34 85 101
spec 427 76 428
spec 422 73 429
refl 416
law 431
subst 419 415 304 430 432
+ 73 340
+ 76 348
= 434 435
spec 427 74 428
spec 436 232 437
subst 414 416 305 433 438
refl 410
law 440
subst 413 409 305 439 441
+ 73 333
+ 74 348
= 443 444
spec 427 17 428
spec 445 233 446
subst 408 410 306 442 447
refl 404
law 449
subst 407 403 306 448 450
+ 73 275
+ 242 348
= 452 453
spec 427 215 428
spec 454 234 455
subst 402 404 307 451 456
refl 398
law 458
subst 401 397 307 457 459
+ 73 273
+ 241 348
= 461 462
spec 427 214 428
spec 463 235 464
subst 396 398 308 460 465
refl 392
law 467
subst 395 391 308 466 468
+ 217 1
+ 85 348
= 470 471
+ 73 5
+ 473 1
= 474 347
all 475
spec 23 87 101
spec 476 85 477
spec 472 236 478
subst 303 392 309 469 479
subst 303 309 258 390 480
refl 299
law 482
subst 302 298 258 481 483
+ 239 1
+ 238 470
= 485 486
+ 280 5
+ 488 1
= 489 281
all 490
spec 23 216 101
spec 491 229 492
spec 487 236 493
subst 256 299 259 484 494
subst 256 259 224 297 495
refl 251
law 497
subst 255 250 224 496 498
+ 240 1
+ 216 485
= 500 501
+ 238 5
+ 503 1
+ 238 8
= 504 505
all 506
spec 23 213 101
spec 507 230 508
spec 502 236 509
subst 249 251 225 499 510
+ 231 155
+ 240 205
= 513 500
= 205 1
+ 236 0
add0 236
law 517
+ 236 154
+ 247 204
+ 247 1
= 520 521
= 204 1
+ 74 229
+ 17 524
+ 216 525
+ 213 526
* 527 0
mul0 527
law 529
* 1 0
= 204 531
= 191 1
+ 17 85
+ 74 87
+ 216 535
+ 213 536
+ 534 537
+ 74 73
+ 76 85
+ 238 540
+ 216 541
+ 539 542
= 543 1
+ 216 524
+ 213 545
+ 17 546
+ 238 304
+ 216 548
+ 74 549
= 550 1
+ 17 545
+ 213 552
+ 74 548
+ 216 554
= 555 254
+ 74 277
+ 238 333
= 557 558
+ 76 8
+ 5 340
= 560 561
all 562
spec 34 17 101
spec 563 216 564
spec 559 524 565
refl 553
law 567
subst 556 552 526 566 568
+ 74 254
+ 216 333
= 570 571
spec 563 213 564
spec 572 545 573
subst 551 553 527 569 574
+ 85 537
+ 17 576
+ 73 542
+ 74 578
= 579 333
= 578 1
+ 85 536
+ 213 582
+ 73 541
+ 216 584
= 585 254
= 584 1
+ 85 535
+ 216 588
+ 73 540
+ 238 590
= 591 277
= 590 1
+ 85 87
+ 74 594
+ 73 85
+ 76 596
= 597 340
+ 1 73
= 348 599
spec 15 85 101
spec 600 87 601
refl 595
law 603
subst 598 594 229 602 604
spec 436 87 437
subst 593 595 524 605 606
refl 589
law 608
subst 592 588 524 607 609
+ 73 277
+ 238 348
= 611 612
spec 427 216 428
spec 613 535 614
subst 587 589 545 610 615
refl 583
law 617
subst 586 582 545 616 618
+ 73 254
+ 216 348
= 620 621
spec 427 213 428
spec 622 536 623
subst 581 583 546 619 624
refl 577
law 626
subst 580 576 546 625 627
+ 539 1
= 629 444
+ 76 5
+ 631 1
= 632 560
all 633
spec 23 17 101
spec 634 85 635
spec 630 537 636
subst 544 577 547 628 637
subst 544 547 527 575 638
+ 534 92
+ 539 190
= 641 629
= 190 1
+ 213 216
+ 535 644
+ 216 238
+ 540 646
= 647 1
+ 216 87
+ 213 649
+ 74 650
+ 238 85
+ 216 652
+ 76 653
= 654 1
+ 74 649
+ 213 656
+ 76 652
+ 216 658
= 659 254
+ 76 277
+ 238 340
= 661 662
+ 87 8
+ 5 342
= 664 665
all 666
spec 34 74 101
spec 667 216 668
spec 663 87 669
refl 657
law 671
subst 660 656 536 670 672
+ 76 254
+ 216 340
= 674 675
spec 667 213 668
spec 676 649 677
subst 655 657 537 673 678
+ 87 644
+ 74 680
+ 85 646
+ 76 682
= 683 340
= 682 1
+ 87 216
+ 213 686
+ 85 238
+ 216 688
= 689 254
+ 1 85
= 344 691
spec 15 87 101
spec 692 216 693
refl 687
law 695
subst 690 686 649 694 696
+ 85 254
+ 216 344
= 698 699
spec 351 213 352
spec 700 216 701
subst 685 687 650 697 702
refl 681
law 704
subst 684 680 650 703 705
+ 540 1
= 707 359
+ 87 5
+ 709 1
= 710 664
all 711
spec 23 74 101
spec 712 87 713
spec 708 644 714
subst 648 681 651 706 715
subst 648 651 537 679 716
+ 535 91
+ 540 167
= 719 707
= 167 1
+ 216 213
+ 1 238
= 277 723
spec 15 216 101
spec 724 213 725
+ 216 90
+ 238 89
= 728 277
= 81 214
spec 57 78 101
spec 730 1 731
refl 727
law 733
subst 729 90 213 732 734
+ 1 89
= 167 736
* 1 102
= 103 738
spec 57 80 101
spec 739 5 740
refl 91
law 742
subst 737 89 216 741 743
subst 721 727 722 735 744
subst 721 722 644 726 745
refl 718
law 747
subst 720 91 644 746 748
+ 1 167
= 190 750
spec 692 74 693
refl 92
law 753
subst 751 88 535 752 754
subst 643 718 645 749 755
subst 643 645 537 717 756
refl 640
law 758
subst 642 92 537 757 759
+ 1 190
= 191 761
spec 600 17 601
refl 93
law 764
subst 762 86 534 763 765
subst 533 640 538 760 766
subst 533 538 527 639 767
refl 154
law 769
subst 532 93 527 768 770
subst 523 528 0 530 771
refl 519
law 773
subst 522 154 0 772 774
+ 1 204
= 205 776
= 203 1
* 236 45
* 247 45
= 780 1
* 214 45
* 235 45
+ 782 783
* 241 45
* 246 45
+ 785 786
= 787 1
+ 214 783
+ 241 786
= 790 273
= 786 1
* 215 45
* 234 45
+ 793 794
* 242 45
* 245 45
+ 796 797
= 798 1
+ 215 794
+ 242 797
= 801 275
= 797 1
* 17 45
* 233 45
+ 804 805
* 74 45
* 244 45
+ 807 808
= 809 1
+ 17 805
+ 74 808
= 812 333
= 808 1
* 232 45
+ 807 815
* 76 45
* 243 45
+ 817 818
= 819 1
+ 74 815
+ 76 818
= 822 340
= 818 1
* 73 45
+ 817 825
* 87 45
* 78 45
+ 827 828
= 829 1
+ 76 825
+ 87 828
= 832 342
spec 47 73 101
refl 831
law 835
subst 833 825 73 834 836
+ 1 828
= 829 838
spec 47 76 101
refl 826
law 841
subst 839 817 76 840 842
subst 830 831 232 837 843
* 243 1
* 87 1
+ 846 90
= 845 847
+ 85 5
* 849 1
* 85 1
+ 851 50
= 850 852
all 853
spec 71 76 101
spec 854 73 855
spec 848 45 856
subst 824 826 232 844 857
refl 821
law 859
subst 823 815 232 858 860
+ 1 818
= 819 862
spec 47 74 101
refl 816
law 865
subst 863 807 74 864 866
subst 820 821 233 861 867
* 244 1
* 76 1
+ 870 845
= 869 871
* 709 1
+ 846 50
= 873 874
all 875
spec 71 74 101
spec 876 232 877
spec 872 45 878
subst 814 816 233 868 879
refl 811
law 881
subst 813 805 233 880 882
+ 1 808
= 809 884
spec 47 17 101
refl 806
law 887
subst 885 804 17 886 888
subst 810 811 234 883 889
* 245 1
* 74 1
+ 892 869
= 891 893
* 631 1
+ 870 50
= 895 896
all 897
spec 71 17 101
spec 898 233 899
spec 894 45 900
subst 803 806 234 890 901
refl 800
law 903
subst 802 794 234 902 904
+ 1 797
= 798 906
spec 47 215 101
refl 795
law 909
subst 907 793 215 908 910
subst 799 800 235 905 911
* 246 1
* 242 1
+ 914 891
= 913 915
* 74 102
+ 917 5
* 918 1
* 917 1
+ 920 50
= 919 921
all 922
spec 71 215 101
spec 923 234 924
spec 916 45 925
subst 792 795 235 912 926
refl 789
law 928
subst 791 783 235 927 929
+ 1 786
= 787 931
spec 47 214 101
refl 784
law 934
subst 932 782 214 933 935
subst 788 789 236 930 936
* 247 1
* 241 1
+ 939 913
= 938 940
* 17 118
+ 942 5
* 943 1
* 942 1
+ 945 50
= 944 946
all 947
spec 71 214 101
spec 948 235 949
spec 941 45 950
subst 781 784 236 937 951
= 203 46
= 195 1
+ 17 76
+ 215 955
+ 214 956
+ 539 957
+ 76 78
+ 242 535
+ 241 960
+ 959 961
= 962 1
+ 17 232
+ 215 964
+ 214 965
+ 74 966
+ 74 243
+ 242 968
+ 241 969
+ 76 970
= 971 1
+ 74 965
+ 214 973
+ 76 969
+ 241 975
= 976 273
= 975 1
+ 74 964
+ 215 979
+ 76 968
+ 242 981
= 982 275
+ 76 333
+ 74 340
= 984 985
spec 667 17 668
spec 986 232 987
refl 980
law 989
subst 983 979 234 988 990
+ 76 275
+ 242 340
= 992 993
spec 667 215 668
spec 994 964 995
subst 978 980 235 991 996
refl 974
law 998
subst 977 973 235 997 999
+ 76 273
+ 241 340
= 1001 1002
spec 667 214 668
spec 1003 965 1004
subst 972 974 236 1000 1005
+ 73 957
+ 74 1007
+ 78 961
+ 76 1009
= 1010 340
= 1009 1
+ 73 956
+ 214 1013
+ 78 960
+ 241 1015
= 1016 273
= 1015 1
+ 73 955
+ 215 1019
+ 78 535
+ 242 1021
= 1022 275
= 1021 1
+ 73 76
+ 17 1025
+ 78 87
+ 74 1027
= 1028 333
+ 1 78
= 424 1030
spec 15 73 101
spec 1031 76 1032
refl 1026
law 1034
subst 1029 1025 232 1033 1035
+ 78 333
+ 74 424
= 1037 1038
+ 80 8
+ 80 1
+ 5 1041
= 1040 1042
all 1043
spec 34 73 101
spec 1044 17 1045
spec 1039 76 1046
subst 1024 1026 964 1036 1047
refl 1020
law 1049
subst 1023 1019 964 1048 1050
+ 78 275
+ 242 424
= 1052 1053
spec 1044 215 1045
spec 1054 955 1055
subst 1018 1020 965 1051 1056
refl 1014
law 1058
subst 1017 1013 965 1057 1059
+ 78 273
+ 241 424
= 1061 1062
spec 1044 214 1045
spec 1063 956 1064
subst 1012 1014 966 1060 1065
refl 1008
law 1067
subst 1011 1007 966 1066 1068
+ 959 1
+ 76 424
= 1070 1071
spec 712 73 713
spec 1072 957 1073
subst 963 1008 967 1069 1074
subst 963 967 236 1006 1075
+ 539 83
+ 959 194
= 1078 1070
= 194 1
+ 214 215
+ 955 1081
+ 241 242
+ 535 1083
= 1084 1
+ 215 76
+ 214 1086
+ 17 1087
+ 242 87
+ 241 1089
+ 74 1090
= 1091 1
+ 17 1086
+ 214 1093
+ 74 1089
+ 241 1095
= 1096 273
+ 74 275
+ 242 333
= 1098 1099
spec 563 215 564
spec 1100 76 1101
refl 1094
law 1103
subst 1097 1093 956 1102 1104
+ 74 273
+ 241 333
= 1106 1107
spec 563 214 564
spec 1108 1086 1109
subst 1092 1094 957 1105 1110
+ 76 1081
+ 17 1112
+ 87 1083
+ 74 1114
= 1115 333
= 1114 1
+ 76 215
+ 214 1118
+ 87 242
+ 241 1120
= 1121 273
+ 1 87
= 342 1123
spec 15 76 101
spec 1124 215 1125
refl 1119
law 1127
subst 1122 1118 1086 1126 1128
+ 87 273
+ 241 342
= 1130 1131
+ 85 8
+ 5 344
= 1133 1134
all 1135
spec 34 76 101
spec 1136 214 1137
spec 1132 215 1138
subst 1117 1119 1087 1129 1139
refl 1113
law 1141
subst 1116 1112 1087 1140 1142
+ 535 1
+ 74 342
= 1144 1145
spec 634 76 635
spec 1146 1081 1147
subst 1085 1113 1088 1143 1148
subst 1085 1088 957 1111 1149
+ 955 82
+ 535 163
= 1152 1144
= 163 1
+ 215 214
+ 1 242
= 275 1156
spec 15 215 101
spec 1157 214 1158
+ 215 81
+ 242 107
= 1161 275
spec 739 1 740
refl 1160
law 1164
subst 1162 81 214 1163 1165
+ 1 107
= 163 1167
spec 730 5 731
refl 82
law 1170
subst 1168 79 215 1169 1171
subst 1154 1160 1155 1166 1172
subst 1154 1155 1081 1159 1173
refl 1151
law 1175
subst 1153 82 1081 1174 1176
+ 1 163
= 194 1178
spec 1124 17 1125
refl 83
law 1181
subst 1179 77 955 1180 1182
subst 1080 1151 1082 1177 1183
subst 1080 1082 957 1150 1184
refl 1077
law 1186
subst 1079 83 957 1185 1187
+ 1 194
= 195 1189
spec 1031 74 1032
refl 84
law 1192
subst 1190 75 539 1191 1193
subst 954 1077 958 1188 1194
subst 954 958 236 1076 1195
refl 153
law 1197
subst 953 84 236 1196 1198
subst 778 779 236 952 1199
subst 777 153 236 1200 208
subst 515 519 516 775 1201
subst 515 516 236 518 1202
refl 512
law 1204
subst 514 155 236 1203 1205
+ 1 205
= 226 1207
= 169 1
+ 85 650
+ 73 653
= 1211 1
+ 85 649
+ 213 1213
+ 73 652
+ 216 1215
= 1216 254
= 1215 1
+ 216 594
+ 238 596
= 1220 277
refl 1219
law 1222
subst 1221 594 229 602 1223
spec 613 87 614
subst 1218 1219 230 1224 1225
refl 1214
law 1227
subst 1217 1213 230 1226 1228
spec 622 649 623
subst 1212 1214 231 1229 1230
= 169 348
= 168 1
= 168 344
refl 149
law 1235
subst 1234 91 644 746 1236
subst 1233 680 650 703 1237
refl 150
law 1239
subst 1232 149 650 1238 1240
subst 1209 1210 231 1231 1241
refl 200
law 1243
subst 1208 150 231 1242 1244
subst 228 512 237 1206 1245
subst 228 237 225 511 1246
subst 227 200 225 1247 1244
+ 215 232
+ 214 1249
+ 1250 527
+ 242 243
+ 241 1252
+ 238 305
+ 216 1254
+ 1253 1255
= 1256 1
+ 213 223
+ 214 1258
+ 241 254
+ 216 273
= 1260 1261
+ 942 8
+ 942 1
+ 5 1264
= 1263 1265
all 1266
spec 34 214 101
spec 1267 213 1268
spec 1262 223 1269
+ 1249 527
+ 214 1271
+ 1252 1255
+ 241 1273
= 1274 273
= 1273 1
+ 213 222
+ 215 1277
+ 242 254
+ 216 275
= 1279 1280
+ 917 8
+ 917 1
+ 5 1283
= 1282 1284
all 1285
spec 34 215 101
spec 1286 213 1287
spec 1281 222 1288
+ 232 527
+ 215 1290
+ 243 1255
+ 242 1292
= 1293 275
= 1292 1
+ 74 218
+ 17 1296
+ 216 1297
+ 213 1298
+ 76 1299
+ 76 261
+ 74 1301
+ 238 1302
+ 216 1303
+ 87 1304
= 1305 1
+ 76 1298
+ 213 1307
+ 87 1303
+ 216 1309
= 1310 254
= 1309 1
+ 76 1297
+ 216 1313
+ 87 1302
+ 238 1315
= 1316 277
= 1315 1
+ 76 1296
+ 17 1319
+ 87 1301
+ 74 1321
= 1322 333
+ 87 340
+ 76 342
= 1324 1325
spec 1136 74 1137
spec 1326 218 1327
refl 1320
law 1329
subst 1323 1319 220 1328 1330
+ 87 333
= 1332 1145
spec 1136 17 1137
spec 1333 1296 1334
subst 1318 1320 221 1331 1335
refl 1314
law 1337
subst 1317 1313 221 1336 1338
+ 87 277
+ 238 342
= 1340 1341
spec 1136 216 1137
spec 1342 1297 1343
subst 1312 1314 222 1339 1344
refl 1308
law 1346
subst 1311 1307 222 1345 1347
+ 87 254
+ 216 342
= 1349 1350
spec 1136 213 1137
spec 1351 1298 1352
subst 1306 1308 1277 1348 1353
+ 73 527
+ 76 1355
+ 78 1255
+ 87 1357
= 1358 342
= 1357 1
+ 73 526
+ 213 1361
+ 78 1254
+ 216 1363
= 1364 254
= 1363 1
+ 73 525
+ 216 1367
+ 78 305
+ 238 1369
= 1370 277
= 1369 1
+ 73 524
+ 17 1373
+ 78 304
+ 74 1375
= 1376 333
= 1375 1
+ 73 229
+ 74 1379
+ 78 217
+ 76 1381
= 1382 340
= 1381 1
+ 87 596
+ 78 73
+ 85 1386
= 1387 344
spec 1031 85 1032
refl 1385
law 1390
subst 1388 596 217 1389 1391
+ 78 344
+ 85 424
= 1393 1394
spec 1044 87 1045
spec 1395 85 1396
subst 1384 1385 218 1392 1397
refl 1380
law 1399
subst 1383 1379 218 1398 1400
+ 78 340
= 1402 1071
spec 1044 74 1045
spec 1403 229 1404
subst 1378 1380 1296 1401 1405
refl 1374
law 1407
subst 1377 1373 1296 1406 1408
spec 1039 524 1046
subst 1372 1374 1297 1409 1410
refl 1368
law 1412
subst 1371 1367 1297 1411 1413
+ 78 277
+ 238 424
= 1415 1416
spec 1044 216 1045
spec 1417 525 1418
subst 1366 1368 1298 1414 1419
refl 1362
law 1421
subst 1365 1361 1298 1420 1422
+ 78 254
+ 216 424
= 1424 1425
spec 1044 213 1045
spec 1426 526 1427
subst 1360 1362 1299 1423 1428
refl 1356
law 1430
subst 1359 1355 1299 1429 1431
+ 243 1
+ 87 424
= 1433 1434
+ 849 1
= 1436 1133
all 1437
spec 23 76 101
spec 1438 73 1439
spec 1435 527 1440
subst 1295 1356 1300 1432 1441
subst 1295 1300 1277 1354 1442
refl 1291
law 1444
subst 1294 1290 1277 1443 1445
+ 1252 1
+ 242 1433
= 1447 1448
+ 918 1
= 1450 1282
all 1451
spec 23 215 101
spec 1452 232 1453
spec 1449 527 1454
subst 1276 1291 1278 1446 1455
subst 1276 1278 1258 1289 1456
refl 1272
law 1458
subst 1275 1271 1258 1457 1459
+ 1253 1
+ 241 1447
= 1461 1462
+ 943 1
= 1464 1263
all 1465
spec 23 214 101
spec 1466 1249 1467
spec 1463 527 1468
subst 1257 1272 1259 1460 1469
subst 1257 1259 225 1270 1470
+ 1250 158
+ 1253 197
= 1473 1461
= 197 1
+ 527 0
add0 527
law 1477
+ 527 157
+ 1255 196
+ 1255 1
= 1480 1481
= 196 1
* 236 0
mul0 236
law 1485
= 196 531
refl 157
law 1488
subst 1487 84 236 1196 1489
subst 1483 1484 0 1486 1490
refl 1479
law 1492
subst 1482 157 0 1491 1493
+ 1 196
= 197 1495
= 192 1
* 527 45
* 1255 45
= 1499 1
* 213 45
* 526 45
+ 1501 1502
* 216 45
* 1254 45
+ 1504 1505
= 1506 1
+ 213 1502
+ 216 1505
= 1509 254
= 1505 1
* 525 45
+ 1504 1512
* 238 45
* 305 45
+ 1514 1515
= 1516 1
+ 216 1512
+ 238 1515
= 1519 277
= 1515 1
* 524 45
+ 804 1522
* 304 45
+ 807 1524
= 1525 1
+ 17 1522
+ 74 1524
= 1528 333
= 1524 1
* 229 45
+ 807 1531
* 217 45
+ 817 1533
= 1534 1
+ 74 1531
+ 76 1533
= 1537 340
= 1533 1
* 85 45
+ 827 1540
+ 1540 825
= 1542 1
+ 87 1540
+ 85 825
= 1545 344
spec 47 85 101
refl 1544
law 1548
subst 1546 1540 85 1547 1549
+ 1 825
= 1542 1551
spec 47 87 101
refl 1541
law 1554
subst 1552 827 87 1553 1555
subst 1543 1544 229 1550 1556
* 217 1
* 73 1
+ 851 1559
= 1558 1560
* 473 1
+ 1559 50
= 1562 1563
all 1564
spec 71 87 101
spec 1565 85 1566
spec 1561 45 1567
subst 1539 1541 229 1557 1568
refl 1536
law 1570
subst 1538 1531 229 1569 1571
+ 1 1533
= 1534 1573
refl 1532
law 1575
subst 1574 807 74 864 1576
subst 1535 1536 524 1572 1577
* 304 1
+ 870 1558
= 1579 1580
spec 876 229 877
spec 1581 45 1582
subst 1530 1532 524 1578 1583
refl 1527
law 1585
subst 1529 1522 524 1584 1586
+ 1 1524
= 1525 1588
refl 1523
law 1590
subst 1589 804 17 886 1591
subst 1526 1527 525 1587 1592
* 305 1
+ 892 1579
= 1594 1595
spec 898 524 899
spec 1596 45 1597
subst 1521 1523 525 1593 1598
refl 1518
law 1600
subst 1520 1512 525 1599 1601
+ 1 1515
= 1516 1603
spec 47 216 101
refl 1513
law 1606
subst 1604 1504 216 1605 1607
subst 1517 1518 526 1602 1608
* 1254 1
* 238 1
+ 1611 1594
= 1610 1612
* 488 1
* 280 1
+ 1615 50
= 1614 1616
all 1617
spec 71 216 101
spec 1618 525 1619
spec 1613 45 1620
subst 1511 1513 526 1609 1621
refl 1508
law 1623
subst 1510 1502 526 1622 1624
+ 1 1505
= 1506 1626
spec 47 213 101
refl 1503
law 1629
subst 1627 1501 213 1628 1630
subst 1507 1508 527 1625 1631
* 1255 1
* 216 1
+ 1634 1610
= 1633 1635
* 503 1
+ 1611 50
= 1637 1638
all 1639
spec 71 213 101
spec 1640 526 1641
spec 1636 45 1642
subst 1500 1503 527 1632 1643
= 192 46
refl 156
law 1646
subst 1645 93 527 768 1647
subst 1497 1498 527 1644 1648
refl 158
law 1650
subst 1496 156 527 1649 1651
subst 1475 1479 1476 1494 1652
subst 1475 1476 527 1478 1653
refl 1472
law 1655
subst 1474 158 527 1654 1656
+ 1 197
= 198 1658
= 165 1
+ 73 1087
+ 78 1090
= 1662 1
+ 73 1086
+ 214 1664
+ 78 1089
+ 241 1666
= 1667 273
= 1666 1
+ 215 1025
+ 242 1027
= 1671 275
refl 1670
law 1673
subst 1672 1025 232 1033 1674
spec 1054 76 1055
subst 1669 1670 1249 1675 1676
refl 1665
law 1678
subst 1668 1664 1249 1677 1679
spec 1063 1086 1064
subst 1663 1665 1250 1680 1681
= 165 424
= 164 1
= 164 342
refl 147
law 1686
subst 1685 82 1081 1174 1687
subst 1684 1112 1087 1140 1688
refl 148
law 1690
subst 1683 147 1087 1689 1691
subst 1660 1661 1250 1682 1692
refl 160
law 1694
subst 1659 148 1250 1693 1695
subst 199 1472 1251 1657 1696
subst 199 1251 225 1471 1697
subst 199 225 200 1248 1698
subst 199 200 161 212 1699
mp 162 188 1700
intro 1701
+ 46 204
+ 192 531
= 1703 1704
= 1 195
subst 1706 84 93 101 1193
+ 156 154
refl 1708
law 1709
subst 1705 93 84 1707 1710
mp 159 1702 1711
mp 151 152 1712
intro 1713
mp 145 146 1714
intro 1715
mp 133 101 1716
intro 1717
gen 1718
mp 97 101 1719
intro 1720
dne 1721
mp 117 101 1722
intro 1723
gen 1724
mp 100 101 1725
intro 1726
dne 1727
intro 1728
gen 1729
gen 1730
gen 1731
gen 1732
gen 1733
gen 1734
gen 1735
gen 1736
intro 1737
+ 74 17
* 1739 5
= 1740 1
* 1 18
* 5 1739
= 1743 1
* 1 17
+ 1745 55
* 5 74
* 5 17
+ 1747 1748
= 1749 1
+ 61 55
* 74 5
+ 1752 1748
+ 1752 1
= 1753 1754
spec 57 1 101
spec 56 5 1756
refl 1751
law 1758
subst 1755 55 50 1757 1759
+ 1 1748
= 1749 1761
spec 56 17 1756
refl 1746
law 1764
subst 1762 1745 61 1763 1765
subst 1750 1751 68 1760 1766
* 5 333
+ 1747 50
= 1768 1769
spec 65 1 101
spec 64 17 1771
spec 1770 5 1772
subst 1744 1746 68 1767 1773
* 1739 1
* 1 1739
= 1775 1776
spec 57 18 101
spec 1777 1 1778
subst 1741 1742 68 1774 1779
gen 1780
gen 1781
gen 1782
mp 72 1738 1783
intro 1784
s 1
+ 5 1786
* 17 1787
* 17 1786
+ 60 1789
= 1788 1790
imp 63 1791
all 1792
+ 1 0
* 5 1794
* 5 0
+ 50 1796
= 1795 1797
ind 63
+ 5 0
* 17 1800
= 1801 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 1805 1806
* 17 0
= 1 1808
mul0 5
law 1810
refl 1796
law 1812
subst 1809 1796 0 1811 1813
refl 1804
law 1815
subst 1807 0 1796 1814 1816
= 1 1805
add0 50
law 1819
subst 1818 1804 50 1820 1816
subst 1803 1804 1797 1817 1821
= 1801 61
add0 1
law 1824
refl 1795
law 1826
subst 1823 1794 1 1825 1827
subst 1802 50 1797 1822 1828
mp 1798 1799 1829
+ 17 6
* 74 1831
= 1832 1
* 17 9
s 18
* 74 1835
= 1836 1
+ 59 17
* 74 18
+ 1839 74
= 1840 1
+ 62 17
* 74 17
+ 1843 1752
+ 1844 74
= 1845 1
+ 61 17
+ 60 1847
+ 1752 74
+ 1843 1849
+ 1843 1
= 1850 1851
* 74 6
= 1 1853
mulS 17 1
law 1855
refl 1789
law 1857
subst 1854 1789 1847 1856 1858
refl 1848
law 1860
subst 1852 1847 1789 1859 1861
+ 1844 1
+ 1843 1754
= 1863 1864
* 76 74
+ 1866 5
+ 1867 1
+ 1866 8
= 1868 1869
all 1870
spec 23 60 101
spec 1871 61 1872
spec 1865 17 1873
subst 1846 1848 1790 1862 1874
+ 1 74
= 1840 1876
refl 1838
law 1878
subst 1877 59 62 101 1879
subst 1841 1842 1790 1875 1880
mulS 17 8
law 1882
subst 1837 1838 1790 1881 1883
= 1832 892
addS 5 1
law 1886
refl 1788
law 1888
subst 1885 1787 9 1887 1889
subst 1833 1834 1790 1884 1890
intro 1891
gen 1892
mp 1793 1830 1893
gen 1894
gen 1895
mp 66 1785 1896
intro 1897
* 5 1786
* 1786 5
= 1899 1900
imp 56 1901
all 1902
= 531 42
ind 56
= 1796 1
* 0 5
= 1 1907
spec 43 1 101
refl 42
law 1910
subst 1908 42 0 1909 1911
mul0 1
law 1913
subst 1906 0 42 1912 1914
mp 1904 1905 1915
* 17 6
= 1917 1
+ 50 5
+ 60 17
= 1920 1
+ 55 5
* 6 17
= 1 1923
spec 53 1 101
spec 52 5 1925
refl 1900
law 1927
subst 1924 1900 1922 1926 1928
+ 1 17
= 1920 1930
refl 1919
law 1932
subst 1931 50 55 101 1933
subst 1921 1922 1900 1929 1934
mulS 5 1
law 1936
subst 1918 1919 1900 1935 1937
intro 1938
gen 1939
mp 1903 1916 1940
gen 1941
mp 58 1898 1942
intro 1943
* 6 1786
+ 1899 1786
= 1945 1946
imp 52 1947
all 1948
* 1786 0
+ 531 0
= 1950 1951
ind 52
* 6 0
= 1954 1
= 0 1
+ 1796 0
= 1 1957
add0 531
law 1959
refl 1951
law 1961
subst 1958 1951 531 1960 1962
= 1 1796
refl 531
law 1965
subst 1964 531 0 1914 1966
subst 1956 531 1951 1963 1967
mul0 1786
law 1969
subst 1955 0 1951 1968 1970
mp 1952 1953 1971
s 17
* 1973 6
= 1974 1
+ 49 6
* 1973 5
+ 1977 1973
= 1978 1
+ 51 6
+ 60 5
+ 1981 1973
= 1982 1
+ 51 5
s 1984
+ 1981 17
s 1986
= 1987 1
+ 1919 1
s 1989
+ 1920 5
s 1991
= 1992 1
+ 1919 1786
+ 1920 6
+ 1 6
= 1995 1996
= 1 1917
refl 1899
law 1999
subst 1998 1899 1919 1937 2000
refl 1994
law 2002
subst 1997 1919 1899 2001 2003
= 1 1995
addS 1919 1
law 2006
subst 2005 1994 1990 2007 2003
subst 1993 1994 1946 2004 2008
= 1987 1786
+ 1981 1
+ 1806 5
= 2011 2012
+ 1843 5
+ 2014 1
+ 1851 5
= 2015 2016
all 2017
spec 29 50 101
spec 2018 1 2019
spec 2013 5 2020
refl 1985
law 2022
subst 2010 1984 1989 2021 2023
subst 1988 1990 1946 2009 2024
addS 51 5
law 2026
subst 1983 1985 1946 2025 2027
+ 1 1973
= 1978 2029
refl 1976
law 2031
subst 2030 49 51 101 2032
subst 1979 1980 1946 2028 2033
mulS 6 1
law 2035
subst 1975 1976 1946 2034 2036
intro 2037
gen 2038
mp 1949 1972 2039
gen 2040
mp 54 1944 2041
intro 2042
* 5 45
= 2044 1
+ 531 1
+ 1796 5
= 2047 1
spec 3 1 101
= 2047 13
refl 2046
law 2051
subst 2050 531 0 1914 2052
subst 2048 2 1 2049 2053
mulS 1 0
law 2055
subst 2045 2046 1 2054 2056
gen 2057
mp 48 2043 2058
intro 2059
* 0 1786
= 2061 0
imp 43 2062
all 2063
* 0 0
= 2065 0
ind 43
mul0 0
law 2068
mp 2066 2067 2069
* 0 6
= 2071 1
+ 42 0
+ 1907 0
= 2074 1
add0 42
law 2076
subst 2075 42 0 101 2077
mulS 0 1
law 2079
subst 2072 2073 0 2078 2080
intro 2081
gen 2082
mp 2064 2070 2083
mp 44 2060 2084
intro 2085
+ 17 1786
= 2087 1787
imp 2088 37
imp 38 2089
all 2090
= 1800 1794
= 5 1
imp 2092 2093
ind 38
= 17 1
+ 17 0
= 2097 1
subst 2098 1794 1 1825 101
= 1 2097
add0 5
law 2101
refl 1800
law 2103
subst 2100 1800 5 2102 2104
subst 2096 1800 1 2099 2105
intro 2106
mp 2094 2095 2107
s 25
= 2109 9
inj 25 8
law 2111
+ 74 5
s 2113
= 2114 1
+ 74 6
= 2116 1
subst 2117 1787 9 1887 101
= 1 2116
addS 17 1
law 2120
refl 2087
law 2122
subst 2119 2087 2109 2121 2123
subst 2115 2087 9 2118 2124
mp 2110 2112 2125
mp 36 101 2126
intro 2127
intro 2128
gen 2129
mp 2091 2108 2130
gen 2131
gen 2132
mp 41 2086 2133
intro 2134
+ 74 18
= 2136 1
+ 1739 5
= 2138 1
+ 5 17
+ 2140 1
+ 17 74
+ 2142 1
+ 17 333
= 2143 2144
+ 2113 1
+ 74 8
= 2146 2147
all 2148
spec 23 5 101
spec 2149 17 2150
spec 2145 1 2151
= 2138 13
= 333 1876
spec 15 17 101
spec 2154 5 2155
refl 19
law 2157
subst 2153 18 2140 2156 2158
subst 2139 2141 31 2152 2159
= 1 2138
+ 1739 1
+ 74 25
= 2162 2163
spec 634 5 635
spec 2164 1 2165
subst 2161 19 20 2166 2158
subst 2137 19 31 2160 2167
gen 2168
gen 2169
gen 2170
mp 35 2135 2171
intro 2172
+ 17 13
+ 2113 17
= 1 2175
spec 634 1 635
spec 2148 5 2177
refl 26
law 2179
subst 2176 26 2174 2178 2180
= 2136 333
= 25 1930
spec 15 5 101
spec 2183 1 2184
refl 20
law 2186
subst 2182 8 13 2185 2187
subst 2137 2174 26 2181 2188
subst 2139 20 26 2189 2166
gen 2190
gen 2191
gen 2192
mp 30 2173 2193
intro 2194
+ 18 1786
+ 17 1787
= 2196 2197
imp 21 2198
all 2199
+ 8 0
+ 5 1794
= 2201 2202
ind 21
+ 18 0
= 2205 1
= 18 25
= 1 1800
refl 1794
law 2209
subst 2208 1794 1 1825 2210
refl 8
law 2212
subst 2207 1 1794 2211 2213
add0 8
law 2215
subst 2206 8 2202 2214 2216
mp 2203 2204 2217
+ 1739 6
= 2219 1
s 19
s 2138
= 2222 1
s 20
s 2136
= 2225 1
+ 17 9
+ 74 1835
= 2228 333
= 1 1831
refl 1787
law 2231
subst 2230 1787 9 1887 2232
refl 2227
law 2234
subst 2229 9 1787 2233 2235
= 1 2228
addS 17 8
law 2238
subst 2237 2227 2224 2239 2235
subst 2226 2227 2197 2236 2240
= 2222 1786
refl 2221
law 2243
subst 2242 19 20 101 2244
subst 2223 2224 2197 2241 2245
addS 18 1
law 2247
subst 2220 2221 2197 2246 2248
intro 2249
gen 2250
mp 2200 2218 2251
gen 2252
gen 2253
mp 24 2195 2254
intro 2255
+ 1786 5
= 1787 2257
imp 14 2258
all 2259
= 1794 2
ind 14
= 1800 1
+ 0 5
= 1 2264
refl 2
law 2266
subst 2265 2 1 2049 2267
subst 2263 1 2 2268 1825
mp 2261 2262 2269
= 1831 1
= 1835 1
s 13
+ 6 17
= 1 2274
spec 11 1 101
spec 10 5 2276
refl 2257
law 2278
subst 2275 2257 2273 2277 2279
= 1835 1786
refl 9
law 2282
subst 2281 8 13 101 2283
subst 2272 2273 2257 2280 2284
subst 2271 9 2257 2285 1887
intro 2286
gen 2287
mp 2260 2270 2288
gen 2289
mp 16 2256 2290
intro 2291
+ 6 1786
s 1787
= 2293 2294
imp 10 2295
all 2296
+ 1786 0
s 1794
= 2298 2299
ind 10
+ 6 0
= 2302 1
= 6 1786
refl 1786
law 2305
subst 2304 1 1794 2211 2306
add0 1786
law 2308
subst 2303 1786 2299 2307 2309
mp 2300 2301 2310
+ 1973 6
= 2312 1
s 7
+ 1973 5
s 2315
= 2316 1
s 9
s 1835
= 2319 1786
refl 2318
law 2321
subst 2320 9 1787 2233 2322
= 2316 1786
refl 2314
law 2325
subst 2324 7 9 101 2326
subst 2317 2318 2294 2323 2327
addS 6 1
law 2329
subst 2313 2314 2294 2328 2330
intro 2331
gen 2332
mp 2297 2311 2333
gen 2334
mp 12 2292 2335
intro 2336
+ 0 1786
= 2338 1786
imp 3 2339
all 2340
+ 0 0
= 2342 0
ind 3
add0 0
law 2345
mp 2343 2344 2346
+ 0 6
= 2348 1
s 2
s 2264
= 2351 1786
refl 2350
law 2353
subst 2352 2 1 101 2354
addS 0 1
law 2356
subst 2349 2350 1786 2355 2357
intro 2358
gen 2359
mp 2341 2347 2360
mp 4 2337 2361"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, ((((n2 + n6) + ((n5 + n7) + ((n1 * n8) + (n0 * n9)))) = ((n3 + n7) + ((n4 + n6) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((n2 + n6) + ((n5 + n7) + ((n1 * n8) + (n0 * n9)))) = ((n3 + n7) + ((n4 + n6) + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9)))))))))))))))) :=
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
