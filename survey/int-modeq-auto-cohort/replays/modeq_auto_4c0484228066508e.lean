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
  peanis_table% "v n3
v n7
+ 0 1
v n2
v n4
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
+ 3 15
v n5
+ 0 17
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
+ 4 12
+ 1 32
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
v n3
v n7
+ 73 74
v n4
+ 17 76
v n8
* 78 5
v n9
* 80 1
+ 79 81
+ 77 82
+ 75 83
v n6
+ 17 85
v n5
+ 73 87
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
+ 74 109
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
+ 74 124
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
+ 74 140
= 137 141
imp 142 95
all 143
imp 144 95
spec 131 5 101
+ 76 82
+ 74 147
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
+ 74 168
+ 169 1
= 166 170
= 165 169
imp 171 172
* 102 73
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
+ 76 85
+ 189 167
+ 75 190
* 191 45
+ 76 78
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
+ 85 74
+ 87 217
+ 76 218
+ 73 219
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
+ 76 74
+ 73 232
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
+ 73 244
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
+ 74 78
+ 85 260
+ 87 261
+ 76 262
+ 73 263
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
* 73 118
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
+ 73 304
+ 17 305
+ 215 306
+ 214 307
+ 87 308
+ 87 260
+ 76 310
+ 73 311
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
+ 73 331
+ 73 1
= 332 333
= 331 1
+ 87 304
+ 73 336
+ 85 310
+ 76 338
+ 76 1
= 339 340
+ 87 1
+ 85 342
+ 85 1
+ 87 344
= 343 345
+ 74 8
+ 74 1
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
spec 351 73 352
spec 360 304 361
subst 335 337 220 357 362
refl 330
law 364
subst 334 329 220 363 365
+ 85 333
+ 73 344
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
+ 74 247
+ 85 393
= 394 344
= 393 1
+ 85 235
+ 214 397
+ 74 246
+ 241 399
= 400 273
= 399 1
+ 85 234
+ 215 403
+ 74 245
+ 242 405
= 406 275
= 405 1
+ 85 233
+ 17 409
+ 74 244
+ 73 411
= 412 333
= 411 1
+ 85 232
+ 73 415
+ 74 243
+ 76 417
= 418 340
+ 74 342
+ 87 348
= 420 421
+ 78 8
+ 78 1
+ 5 424
= 423 425
all 426
spec 34 85 101
spec 427 76 428
spec 422 74 429
refl 416
law 431
subst 419 415 304 430 432
+ 74 340
+ 76 348
= 434 435
spec 427 73 428
spec 436 232 437
subst 414 416 305 433 438
refl 410
law 440
subst 413 409 305 439 441
+ 74 333
+ 73 348
= 443 444
spec 427 17 428
spec 445 233 446
subst 408 410 306 442 447
refl 404
law 449
subst 407 403 306 448 450
+ 74 275
+ 242 348
= 452 453
spec 427 215 428
spec 454 234 455
subst 402 404 307 451 456
refl 398
law 458
subst 401 397 307 457 459
+ 74 273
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
+ 74 5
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
+ 73 229
+ 17 524
+ 216 525
+ 213 526
* 527 0
mul0 527
law 529
* 1 0
= 204 531
= 191 1
+ 216 88
+ 213 534
+ 86 535
+ 238 189
+ 216 537
+ 75 538
= 539 1
+ 216 524
+ 213 541
+ 17 542
+ 238 304
+ 216 544
+ 73 545
= 546 1
+ 17 541
+ 213 548
+ 73 544
+ 216 550
= 551 254
+ 73 277
+ 238 333
= 553 554
+ 76 8
+ 5 340
= 556 557
all 558
spec 34 17 101
spec 559 216 560
spec 555 524 561
refl 549
law 563
subst 552 548 526 562 564
+ 73 254
+ 216 333
= 566 567
spec 559 213 560
spec 568 541 569
subst 547 549 527 565 570
+ 85 535
+ 17 572
+ 74 538
+ 73 574
= 575 333
= 574 1
+ 85 534
+ 213 578
+ 74 537
+ 216 580
= 581 254
= 580 1
+ 85 88
+ 216 584
+ 74 189
+ 238 586
= 587 277
= 586 1
+ 85 87
+ 73 590
+ 74 85
+ 76 592
= 593 340
+ 1 74
= 348 595
spec 15 85 101
spec 596 87 597
refl 591
law 599
subst 594 590 229 598 600
spec 436 87 437
subst 589 591 524 601 602
refl 585
law 604
subst 588 584 524 603 605
+ 74 277
+ 238 348
= 607 608
spec 427 216 428
spec 609 88 610
subst 583 585 541 606 611
refl 579
law 613
subst 582 578 541 612 614
+ 74 254
+ 216 348
= 616 617
spec 427 213 428
spec 618 534 619
subst 577 579 542 615 620
refl 573
law 622
subst 576 572 542 621 623
+ 75 1
= 625 444
+ 76 5
+ 627 1
= 628 556
all 629
spec 23 17 101
spec 630 85 631
spec 626 535 632
subst 540 573 543 624 633
subst 540 543 527 571 634
= 191 625
= 190 1
+ 213 216
+ 88 638
+ 216 238
+ 189 640
= 641 1
+ 216 87
+ 213 643
+ 73 644
+ 238 85
+ 216 646
+ 76 647
= 648 1
+ 73 643
+ 213 650
+ 76 646
+ 216 652
= 653 254
+ 76 277
+ 238 340
= 655 656
+ 87 8
+ 5 342
= 658 659
all 660
spec 34 73 101
spec 661 216 662
spec 657 87 663
refl 651
law 665
subst 654 650 534 664 666
+ 76 254
+ 216 340
= 668 669
spec 661 213 662
spec 670 643 671
subst 649 651 535 667 672
+ 87 638
+ 73 674
+ 85 640
+ 76 676
= 677 340
= 676 1
+ 87 216
+ 213 680
+ 85 238
+ 216 682
= 683 254
+ 1 85
= 344 685
spec 15 87 101
spec 686 216 687
refl 681
law 689
subst 684 680 643 688 690
+ 85 254
+ 216 344
= 692 693
spec 351 213 352
spec 694 216 695
subst 679 681 644 691 696
refl 675
law 698
subst 678 674 644 697 699
+ 189 1
= 701 359
+ 87 5
+ 703 1
= 704 658
all 705
spec 23 73 101
spec 706 87 707
spec 702 638 708
subst 642 675 645 700 709
subst 642 645 535 673 710
= 190 701
= 167 1
+ 216 213
+ 1 238
= 277 715
spec 15 216 101
spec 716 213 717
+ 216 90
+ 238 89
= 720 277
= 81 214
spec 57 78 101
spec 722 1 723
refl 719
law 725
subst 721 90 213 724 726
+ 1 89
= 167 728
* 1 102
= 103 730
spec 57 80 101
spec 731 5 732
refl 91
law 734
subst 729 89 216 733 735
subst 713 719 714 727 736
subst 713 714 638 718 737
refl 92
law 739
subst 712 91 638 738 740
subst 637 639 535 711 741
refl 93
law 743
subst 636 92 535 742 744
subst 533 536 527 635 745
refl 154
law 747
subst 532 93 527 746 748
subst 523 528 0 530 749
refl 519
law 751
subst 522 154 0 750 752
+ 1 204
= 205 754
= 203 1
* 236 45
* 247 45
= 758 1
* 214 45
* 235 45
+ 760 761
* 241 45
* 246 45
+ 763 764
= 765 1
+ 214 761
+ 241 764
= 768 273
= 764 1
* 215 45
* 234 45
+ 771 772
* 242 45
* 245 45
+ 774 775
= 776 1
+ 215 772
+ 242 775
= 779 275
= 775 1
* 17 45
* 233 45
+ 782 783
* 73 45
* 244 45
+ 785 786
= 787 1
+ 17 783
+ 73 786
= 790 333
= 786 1
* 232 45
+ 785 793
* 76 45
* 243 45
+ 795 796
= 797 1
+ 73 793
+ 76 796
= 800 340
= 796 1
* 74 45
+ 795 803
* 87 45
* 78 45
+ 805 806
= 807 1
+ 76 803
+ 87 806
= 810 342
spec 47 74 101
refl 809
law 813
subst 811 803 74 812 814
+ 1 806
= 807 816
spec 47 76 101
refl 804
law 819
subst 817 795 76 818 820
subst 808 809 232 815 821
* 243 1
* 87 1
+ 824 90
= 823 825
+ 85 5
* 827 1
* 85 1
+ 829 50
= 828 830
all 831
spec 71 76 101
spec 832 74 833
spec 826 45 834
subst 802 804 232 822 835
refl 799
law 837
subst 801 793 232 836 838
+ 1 796
= 797 840
spec 47 73 101
refl 794
law 843
subst 841 785 73 842 844
subst 798 799 233 839 845
* 244 1
* 76 1
+ 848 823
= 847 849
* 703 1
+ 824 50
= 851 852
all 853
spec 71 73 101
spec 854 232 855
spec 850 45 856
subst 792 794 233 846 857
refl 789
law 859
subst 791 783 233 858 860
+ 1 786
= 787 862
spec 47 17 101
refl 784
law 865
subst 863 782 17 864 866
subst 788 789 234 861 867
* 245 1
* 73 1
+ 870 847
= 869 871
* 627 1
+ 848 50
= 873 874
all 875
spec 71 17 101
spec 876 233 877
spec 872 45 878
subst 781 784 234 868 879
refl 778
law 881
subst 780 772 234 880 882
+ 1 775
= 776 884
spec 47 215 101
refl 773
law 887
subst 885 771 215 886 888
subst 777 778 235 883 889
* 246 1
* 242 1
+ 892 869
= 891 893
* 73 102
+ 895 5
* 896 1
* 895 1
+ 898 50
= 897 899
all 900
spec 71 215 101
spec 901 234 902
spec 894 45 903
subst 770 773 235 890 904
refl 767
law 906
subst 769 761 235 905 907
+ 1 764
= 765 909
spec 47 214 101
refl 762
law 912
subst 910 760 214 911 913
subst 766 767 236 908 914
* 247 1
* 241 1
+ 917 891
= 916 918
* 17 118
+ 920 5
* 921 1
* 920 1
+ 923 50
= 922 924
all 925
spec 71 214 101
spec 926 235 927
spec 919 45 928
subst 759 762 236 915 929
= 203 46
= 195 1
+ 215 77
+ 214 933
+ 75 934
+ 242 88
+ 241 936
+ 193 937
= 938 1
+ 17 232
+ 215 940
+ 214 941
+ 73 942
+ 73 243
+ 242 944
+ 241 945
+ 76 946
= 947 1
+ 73 941
+ 214 949
+ 76 945
+ 241 951
= 952 273
= 951 1
+ 73 940
+ 215 955
+ 76 944
+ 242 957
= 958 275
+ 76 333
+ 73 340
= 960 961
spec 661 17 662
spec 962 232 963
refl 956
law 965
subst 959 955 234 964 966
+ 76 275
+ 242 340
= 968 969
spec 661 215 662
spec 970 940 971
subst 954 956 235 967 972
refl 950
law 974
subst 953 949 235 973 975
+ 76 273
+ 241 340
= 977 978
spec 661 214 662
spec 979 941 980
subst 948 950 236 976 981
+ 74 934
+ 73 983
+ 78 937
+ 76 985
= 986 340
= 985 1
+ 74 933
+ 214 989
+ 78 936
+ 241 991
= 992 273
= 991 1
+ 74 77
+ 215 995
+ 78 88
+ 242 997
= 998 275
= 997 1
+ 74 76
+ 17 1001
+ 78 87
+ 73 1003
= 1004 333
+ 1 78
= 424 1006
spec 15 74 101
spec 1007 76 1008
refl 1002
law 1010
subst 1005 1001 232 1009 1011
+ 78 333
+ 73 424
= 1013 1014
+ 80 8
+ 80 1
+ 5 1017
= 1016 1018
all 1019
spec 34 74 101
spec 1020 17 1021
spec 1015 76 1022
subst 1000 1002 940 1012 1023
refl 996
law 1025
subst 999 995 940 1024 1026
+ 78 275
+ 242 424
= 1028 1029
spec 1020 215 1021
spec 1030 77 1031
subst 994 996 941 1027 1032
refl 990
law 1034
subst 993 989 941 1033 1035
+ 78 273
+ 241 424
= 1037 1038
spec 1020 214 1021
spec 1039 933 1040
subst 988 990 942 1036 1041
refl 984
law 1043
subst 987 983 942 1042 1044
+ 193 1
+ 76 424
= 1046 1047
spec 706 74 707
spec 1048 934 1049
subst 939 984 943 1045 1050
subst 939 943 236 982 1051
= 195 1046
= 194 1
+ 214 215
+ 77 1055
+ 241 242
+ 88 1057
= 1058 1
+ 215 76
+ 214 1060
+ 17 1061
+ 242 87
+ 241 1063
+ 73 1064
= 1065 1
+ 17 1060
+ 214 1067
+ 73 1063
+ 241 1069
= 1070 273
+ 73 275
+ 242 333
= 1072 1073
spec 559 215 560
spec 1074 76 1075
refl 1068
law 1077
subst 1071 1067 933 1076 1078
+ 73 273
+ 241 333
= 1080 1081
spec 559 214 560
spec 1082 1060 1083
subst 1066 1068 934 1079 1084
+ 76 1055
+ 17 1086
+ 87 1057
+ 73 1088
= 1089 333
= 1088 1
+ 76 215
+ 214 1092
+ 87 242
+ 241 1094
= 1095 273
+ 1 87
= 342 1097
spec 15 76 101
spec 1098 215 1099
refl 1093
law 1101
subst 1096 1092 1060 1100 1102
+ 87 273
+ 241 342
= 1104 1105
+ 85 8
+ 5 344
= 1107 1108
all 1109
spec 34 76 101
spec 1110 214 1111
spec 1106 215 1112
subst 1091 1093 1061 1103 1113
refl 1087
law 1115
subst 1090 1086 1061 1114 1116
+ 88 1
+ 73 342
= 1118 1119
spec 630 76 631
spec 1120 1055 1121
subst 1059 1087 1062 1117 1122
subst 1059 1062 934 1085 1123
= 194 1118
= 163 1
+ 215 214
+ 1 242
= 275 1128
spec 15 215 101
spec 1129 214 1130
+ 215 81
+ 242 107
= 1133 275
spec 731 1 732
refl 1132
law 1136
subst 1134 81 214 1135 1137
+ 1 107
= 163 1139
spec 722 5 723
refl 82
law 1142
subst 1140 79 215 1141 1143
subst 1126 1132 1127 1138 1144
subst 1126 1127 1055 1131 1145
refl 83
law 1147
subst 1125 82 1055 1146 1148
subst 1054 1056 934 1124 1149
refl 84
law 1151
subst 1053 83 934 1150 1152
subst 932 935 236 1052 1153
refl 153
law 1155
subst 931 84 236 1154 1156
subst 756 757 236 930 1157
subst 755 153 236 1158 208
subst 515 519 516 753 1159
subst 515 516 236 518 1160
refl 512
law 1162
subst 514 155 236 1161 1163
+ 1 205
= 226 1165
= 169 1
+ 85 644
+ 74 647
= 1169 1
+ 85 643
+ 213 1171
+ 74 646
+ 216 1173
= 1174 254
= 1173 1
+ 216 590
+ 238 592
= 1178 277
refl 1177
law 1180
subst 1179 590 229 598 1181
spec 609 87 610
subst 1176 1177 230 1182 1183
refl 1172
law 1185
subst 1175 1171 230 1184 1186
spec 618 643 619
subst 1170 1172 231 1187 1188
= 169 348
= 168 1
= 168 344
refl 149
law 1193
subst 1192 91 638 738 1194
subst 1191 674 644 697 1195
refl 150
law 1197
subst 1190 149 644 1196 1198
subst 1167 1168 231 1189 1199
refl 200
law 1201
subst 1166 150 231 1200 1202
subst 228 512 237 1164 1203
subst 228 237 225 511 1204
subst 227 200 225 1205 1202
+ 215 232
+ 214 1207
+ 1208 527
+ 242 243
+ 241 1210
+ 238 305
+ 216 1212
+ 1211 1213
= 1214 1
+ 213 223
+ 214 1216
+ 241 254
+ 216 273
= 1218 1219
+ 920 8
+ 920 1
+ 5 1222
= 1221 1223
all 1224
spec 34 214 101
spec 1225 213 1226
spec 1220 223 1227
+ 1207 527
+ 214 1229
+ 1210 1213
+ 241 1231
= 1232 273
= 1231 1
+ 213 222
+ 215 1235
+ 242 254
+ 216 275
= 1237 1238
+ 895 8
+ 895 1
+ 5 1241
= 1240 1242
all 1243
spec 34 215 101
spec 1244 213 1245
spec 1239 222 1246
+ 232 527
+ 215 1248
+ 243 1213
+ 242 1250
= 1251 275
= 1250 1
+ 73 218
+ 17 1254
+ 216 1255
+ 213 1256
+ 76 1257
+ 76 261
+ 73 1259
+ 238 1260
+ 216 1261
+ 87 1262
= 1263 1
+ 76 1256
+ 213 1265
+ 87 1261
+ 216 1267
= 1268 254
= 1267 1
+ 76 1255
+ 216 1271
+ 87 1260
+ 238 1273
= 1274 277
= 1273 1
+ 76 1254
+ 17 1277
+ 87 1259
+ 73 1279
= 1280 333
+ 87 340
+ 76 342
= 1282 1283
spec 1110 73 1111
spec 1284 218 1285
refl 1278
law 1287
subst 1281 1277 220 1286 1288
+ 87 333
= 1290 1119
spec 1110 17 1111
spec 1291 1254 1292
subst 1276 1278 221 1289 1293
refl 1272
law 1295
subst 1275 1271 221 1294 1296
+ 87 277
+ 238 342
= 1298 1299
spec 1110 216 1111
spec 1300 1255 1301
subst 1270 1272 222 1297 1302
refl 1266
law 1304
subst 1269 1265 222 1303 1305
+ 87 254
+ 216 342
= 1307 1308
spec 1110 213 1111
spec 1309 1256 1310
subst 1264 1266 1235 1306 1311
+ 74 527
+ 76 1313
+ 78 1213
+ 87 1315
= 1316 342
= 1315 1
+ 74 526
+ 213 1319
+ 78 1212
+ 216 1321
= 1322 254
= 1321 1
+ 74 525
+ 216 1325
+ 78 305
+ 238 1327
= 1328 277
= 1327 1
+ 74 524
+ 17 1331
+ 78 304
+ 73 1333
= 1334 333
= 1333 1
+ 74 229
+ 73 1337
+ 78 217
+ 76 1339
= 1340 340
= 1339 1
+ 87 592
+ 78 74
+ 85 1344
= 1345 344
spec 1007 85 1008
refl 1343
law 1348
subst 1346 592 217 1347 1349
+ 78 344
+ 85 424
= 1351 1352
spec 1020 87 1021
spec 1353 85 1354
subst 1342 1343 218 1350 1355
refl 1338
law 1357
subst 1341 1337 218 1356 1358
+ 78 340
= 1360 1047
spec 1020 73 1021
spec 1361 229 1362
subst 1336 1338 1254 1359 1363
refl 1332
law 1365
subst 1335 1331 1254 1364 1366
spec 1015 524 1022
subst 1330 1332 1255 1367 1368
refl 1326
law 1370
subst 1329 1325 1255 1369 1371
+ 78 277
+ 238 424
= 1373 1374
spec 1020 216 1021
spec 1375 525 1376
subst 1324 1326 1256 1372 1377
refl 1320
law 1379
subst 1323 1319 1256 1378 1380
+ 78 254
+ 216 424
= 1382 1383
spec 1020 213 1021
spec 1384 526 1385
subst 1318 1320 1257 1381 1386
refl 1314
law 1388
subst 1317 1313 1257 1387 1389
+ 243 1
+ 87 424
= 1391 1392
+ 827 1
= 1394 1107
all 1395
spec 23 76 101
spec 1396 74 1397
spec 1393 527 1398
subst 1253 1314 1258 1390 1399
subst 1253 1258 1235 1312 1400
refl 1249
law 1402
subst 1252 1248 1235 1401 1403
+ 1210 1
+ 242 1391
= 1405 1406
+ 896 1
= 1408 1240
all 1409
spec 23 215 101
spec 1410 232 1411
spec 1407 527 1412
subst 1234 1249 1236 1404 1413
subst 1234 1236 1216 1247 1414
refl 1230
law 1416
subst 1233 1229 1216 1415 1417
+ 1211 1
+ 241 1405
= 1419 1420
+ 921 1
= 1422 1221
all 1423
spec 23 214 101
spec 1424 1207 1425
spec 1421 527 1426
subst 1215 1230 1217 1418 1427
subst 1215 1217 225 1228 1428
+ 1208 158
+ 1211 197
= 1431 1419
= 197 1
+ 527 0
add0 527
law 1435
+ 527 157
+ 1213 196
+ 1213 1
= 1438 1439
= 196 1
* 236 0
mul0 236
law 1443
= 196 531
refl 157
law 1446
subst 1445 84 236 1154 1447
subst 1441 1442 0 1444 1448
refl 1437
law 1450
subst 1440 157 0 1449 1451
+ 1 196
= 197 1453
= 192 1
* 527 45
* 1213 45
= 1457 1
* 213 45
* 526 45
+ 1459 1460
* 216 45
* 1212 45
+ 1462 1463
= 1464 1
+ 213 1460
+ 216 1463
= 1467 254
= 1463 1
* 525 45
+ 1462 1470
* 238 45
* 305 45
+ 1472 1473
= 1474 1
+ 216 1470
+ 238 1473
= 1477 277
= 1473 1
* 524 45
+ 782 1480
* 304 45
+ 785 1482
= 1483 1
+ 17 1480
+ 73 1482
= 1486 333
= 1482 1
* 229 45
+ 785 1489
* 217 45
+ 795 1491
= 1492 1
+ 73 1489
+ 76 1491
= 1495 340
= 1491 1
* 85 45
+ 805 1498
+ 1498 803
= 1500 1
+ 87 1498
+ 85 803
= 1503 344
spec 47 85 101
refl 1502
law 1506
subst 1504 1498 85 1505 1507
+ 1 803
= 1500 1509
spec 47 87 101
refl 1499
law 1512
subst 1510 805 87 1511 1513
subst 1501 1502 229 1508 1514
* 217 1
* 74 1
+ 829 1517
= 1516 1518
* 473 1
+ 1517 50
= 1520 1521
all 1522
spec 71 87 101
spec 1523 85 1524
spec 1519 45 1525
subst 1497 1499 229 1515 1526
refl 1494
law 1528
subst 1496 1489 229 1527 1529
+ 1 1491
= 1492 1531
refl 1490
law 1533
subst 1532 785 73 842 1534
subst 1493 1494 524 1530 1535
* 304 1
+ 848 1516
= 1537 1538
spec 854 229 855
spec 1539 45 1540
subst 1488 1490 524 1536 1541
refl 1485
law 1543
subst 1487 1480 524 1542 1544
+ 1 1482
= 1483 1546
refl 1481
law 1548
subst 1547 782 17 864 1549
subst 1484 1485 525 1545 1550
* 305 1
+ 870 1537
= 1552 1553
spec 876 524 877
spec 1554 45 1555
subst 1479 1481 525 1551 1556
refl 1476
law 1558
subst 1478 1470 525 1557 1559
+ 1 1473
= 1474 1561
spec 47 216 101
refl 1471
law 1564
subst 1562 1462 216 1563 1565
subst 1475 1476 526 1560 1566
* 1212 1
* 238 1
+ 1569 1552
= 1568 1570
* 488 1
* 280 1
+ 1573 50
= 1572 1574
all 1575
spec 71 216 101
spec 1576 525 1577
spec 1571 45 1578
subst 1469 1471 526 1567 1579
refl 1466
law 1581
subst 1468 1460 526 1580 1582
+ 1 1463
= 1464 1584
spec 47 213 101
refl 1461
law 1587
subst 1585 1459 213 1586 1588
subst 1465 1466 527 1583 1589
* 1213 1
* 216 1
+ 1592 1568
= 1591 1593
* 503 1
+ 1569 50
= 1595 1596
all 1597
spec 71 213 101
spec 1598 526 1599
spec 1594 45 1600
subst 1458 1461 527 1590 1601
= 192 46
refl 156
law 1604
subst 1603 93 527 746 1605
subst 1455 1456 527 1602 1606
refl 158
law 1608
subst 1454 156 527 1607 1609
subst 1433 1437 1434 1452 1610
subst 1433 1434 527 1436 1611
refl 1430
law 1613
subst 1432 158 527 1612 1614
+ 1 197
= 198 1616
= 165 1
+ 74 1061
+ 78 1064
= 1620 1
+ 74 1060
+ 214 1622
+ 78 1063
+ 241 1624
= 1625 273
= 1624 1
+ 215 1001
+ 242 1003
= 1629 275
refl 1628
law 1631
subst 1630 1001 232 1009 1632
spec 1030 76 1031
subst 1627 1628 1207 1633 1634
refl 1623
law 1636
subst 1626 1622 1207 1635 1637
spec 1039 1060 1040
subst 1621 1623 1208 1638 1639
= 165 424
= 164 1
= 164 342
refl 147
law 1644
subst 1643 82 1055 1146 1645
subst 1642 1086 1061 1114 1646
refl 148
law 1648
subst 1641 147 1061 1647 1649
subst 1618 1619 1208 1640 1650
refl 160
law 1652
subst 1617 148 1208 1651 1653
subst 199 1430 1209 1615 1654
subst 199 1209 225 1429 1655
subst 199 225 200 1206 1656
subst 199 200 161 212 1657
mp 162 188 1658
intro 1659
+ 46 204
+ 192 531
= 1661 1662
= 1 195
subst 1664 84 93 101 1152
+ 156 154
refl 1666
law 1667
subst 1663 93 84 1665 1668
mp 159 1660 1669
mp 151 152 1670
intro 1671
mp 145 146 1672
intro 1673
mp 133 101 1674
intro 1675
gen 1676
mp 97 101 1677
intro 1678
dne 1679
mp 117 101 1680
intro 1681
gen 1682
mp 100 101 1683
intro 1684
dne 1685
intro 1686
gen 1687
gen 1688
gen 1689
gen 1690
gen 1691
gen 1692
gen 1693
gen 1694
intro 1695
+ 73 17
* 1697 5
= 1698 1
* 1 18
* 5 1697
= 1701 1
* 1 17
+ 1703 55
* 5 73
* 5 17
+ 1705 1706
= 1707 1
+ 61 55
* 73 5
+ 1710 1706
+ 1710 1
= 1711 1712
spec 57 1 101
spec 56 5 1714
refl 1709
law 1716
subst 1713 55 50 1715 1717
+ 1 1706
= 1707 1719
spec 56 17 1714
refl 1704
law 1722
subst 1720 1703 61 1721 1723
subst 1708 1709 68 1718 1724
* 5 333
+ 1705 50
= 1726 1727
spec 65 1 101
spec 64 17 1729
spec 1728 5 1730
subst 1702 1704 68 1725 1731
* 1697 1
* 1 1697
= 1733 1734
spec 57 18 101
spec 1735 1 1736
subst 1699 1700 68 1732 1737
gen 1738
gen 1739
gen 1740
mp 72 1696 1741
intro 1742
s 1
+ 5 1744
* 17 1745
* 17 1744
+ 60 1747
= 1746 1748
imp 63 1749
all 1750
+ 1 0
* 5 1752
* 5 0
+ 50 1754
= 1753 1755
ind 63
+ 5 0
* 17 1758
= 1759 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 1763 1764
* 17 0
= 1 1766
mul0 5
law 1768
refl 1754
law 1770
subst 1767 1754 0 1769 1771
refl 1762
law 1773
subst 1765 0 1754 1772 1774
= 1 1763
add0 50
law 1777
subst 1776 1762 50 1778 1774
subst 1761 1762 1755 1775 1779
= 1759 61
add0 1
law 1782
refl 1753
law 1784
subst 1781 1752 1 1783 1785
subst 1760 50 1755 1780 1786
mp 1756 1757 1787
+ 17 6
* 73 1789
= 1790 1
* 17 9
s 18
* 73 1793
= 1794 1
+ 59 17
* 73 18
+ 1797 73
= 1798 1
+ 62 17
* 73 17
+ 1801 1710
+ 1802 73
= 1803 1
+ 61 17
+ 60 1805
+ 1710 73
+ 1801 1807
+ 1801 1
= 1808 1809
* 73 6
= 1 1811
mulS 17 1
law 1813
refl 1747
law 1815
subst 1812 1747 1805 1814 1816
refl 1806
law 1818
subst 1810 1805 1747 1817 1819
+ 1802 1
+ 1801 1712
= 1821 1822
* 76 73
+ 1824 5
+ 1825 1
+ 1824 8
= 1826 1827
all 1828
spec 23 60 101
spec 1829 61 1830
spec 1823 17 1831
subst 1804 1806 1748 1820 1832
+ 1 73
= 1798 1834
refl 1796
law 1836
subst 1835 59 62 101 1837
subst 1799 1800 1748 1833 1838
mulS 17 8
law 1840
subst 1795 1796 1748 1839 1841
= 1790 870
addS 5 1
law 1844
refl 1746
law 1846
subst 1843 1745 9 1845 1847
subst 1791 1792 1748 1842 1848
intro 1849
gen 1850
mp 1751 1788 1851
gen 1852
gen 1853
mp 66 1743 1854
intro 1855
* 5 1744
* 1744 5
= 1857 1858
imp 56 1859
all 1860
= 531 42
ind 56
= 1754 1
* 0 5
= 1 1865
spec 43 1 101
refl 42
law 1868
subst 1866 42 0 1867 1869
mul0 1
law 1871
subst 1864 0 42 1870 1872
mp 1862 1863 1873
* 17 6
= 1875 1
+ 50 5
+ 60 17
= 1878 1
+ 55 5
* 6 17
= 1 1881
spec 53 1 101
spec 52 5 1883
refl 1858
law 1885
subst 1882 1858 1880 1884 1886
+ 1 17
= 1878 1888
refl 1877
law 1890
subst 1889 50 55 101 1891
subst 1879 1880 1858 1887 1892
mulS 5 1
law 1894
subst 1876 1877 1858 1893 1895
intro 1896
gen 1897
mp 1861 1874 1898
gen 1899
mp 58 1856 1900
intro 1901
* 6 1744
+ 1857 1744
= 1903 1904
imp 52 1905
all 1906
* 1744 0
+ 531 0
= 1908 1909
ind 52
* 6 0
= 1912 1
= 0 1
+ 1754 0
= 1 1915
add0 531
law 1917
refl 1909
law 1919
subst 1916 1909 531 1918 1920
= 1 1754
refl 531
law 1923
subst 1922 531 0 1872 1924
subst 1914 531 1909 1921 1925
mul0 1744
law 1927
subst 1913 0 1909 1926 1928
mp 1910 1911 1929
s 17
* 1931 6
= 1932 1
+ 49 6
* 1931 5
+ 1935 1931
= 1936 1
+ 51 6
+ 60 5
+ 1939 1931
= 1940 1
+ 51 5
s 1942
+ 1939 17
s 1944
= 1945 1
+ 1877 1
s 1947
+ 1878 5
s 1949
= 1950 1
+ 1877 1744
+ 1878 6
+ 1 6
= 1953 1954
= 1 1875
refl 1857
law 1957
subst 1956 1857 1877 1895 1958
refl 1952
law 1960
subst 1955 1877 1857 1959 1961
= 1 1953
addS 1877 1
law 1964
subst 1963 1952 1948 1965 1961
subst 1951 1952 1904 1962 1966
= 1945 1744
+ 1939 1
+ 1764 5
= 1969 1970
+ 1801 5
+ 1972 1
+ 1809 5
= 1973 1974
all 1975
spec 29 50 101
spec 1976 1 1977
spec 1971 5 1978
refl 1943
law 1980
subst 1968 1942 1947 1979 1981
subst 1946 1948 1904 1967 1982
addS 51 5
law 1984
subst 1941 1943 1904 1983 1985
+ 1 1931
= 1936 1987
refl 1934
law 1989
subst 1988 49 51 101 1990
subst 1937 1938 1904 1986 1991
mulS 6 1
law 1993
subst 1933 1934 1904 1992 1994
intro 1995
gen 1996
mp 1907 1930 1997
gen 1998
mp 54 1902 1999
intro 2000
* 5 45
= 2002 1
+ 531 1
+ 1754 5
= 2005 1
spec 3 1 101
= 2005 13
refl 2004
law 2009
subst 2008 531 0 1872 2010
subst 2006 2 1 2007 2011
mulS 1 0
law 2013
subst 2003 2004 1 2012 2014
gen 2015
mp 48 2001 2016
intro 2017
* 0 1744
= 2019 0
imp 43 2020
all 2021
* 0 0
= 2023 0
ind 43
mul0 0
law 2026
mp 2024 2025 2027
* 0 6
= 2029 1
+ 42 0
+ 1865 0
= 2032 1
add0 42
law 2034
subst 2033 42 0 101 2035
mulS 0 1
law 2037
subst 2030 2031 0 2036 2038
intro 2039
gen 2040
mp 2022 2028 2041
mp 44 2018 2042
intro 2043
+ 17 1744
= 2045 1745
imp 2046 37
imp 38 2047
all 2048
= 1758 1752
= 5 1
imp 2050 2051
ind 38
= 17 1
+ 17 0
= 2055 1
subst 2056 1752 1 1783 101
= 1 2055
add0 5
law 2059
refl 1758
law 2061
subst 2058 1758 5 2060 2062
subst 2054 1758 1 2057 2063
intro 2064
mp 2052 2053 2065
s 25
= 2067 9
inj 25 8
law 2069
+ 73 5
s 2071
= 2072 1
+ 73 6
= 2074 1
subst 2075 1745 9 1845 101
= 1 2074
addS 17 1
law 2078
refl 2045
law 2080
subst 2077 2045 2067 2079 2081
subst 2073 2045 9 2076 2082
mp 2068 2070 2083
mp 36 101 2084
intro 2085
intro 2086
gen 2087
mp 2049 2066 2088
gen 2089
gen 2090
mp 41 2044 2091
intro 2092
+ 73 18
= 2094 1
+ 1697 5
= 2096 1
+ 5 17
+ 2098 1
+ 17 73
+ 2100 1
+ 17 333
= 2101 2102
+ 2071 1
+ 73 8
= 2104 2105
all 2106
spec 23 5 101
spec 2107 17 2108
spec 2103 1 2109
= 2096 13
= 333 1834
spec 15 17 101
spec 2112 5 2113
refl 19
law 2115
subst 2111 18 2098 2114 2116
subst 2097 2099 31 2110 2117
= 1 2096
+ 1697 1
+ 73 25
= 2120 2121
spec 630 5 631
spec 2122 1 2123
subst 2119 19 20 2124 2116
subst 2095 19 31 2118 2125
gen 2126
gen 2127
gen 2128
mp 35 2093 2129
intro 2130
+ 17 13
+ 2071 17
= 1 2133
spec 630 1 631
spec 2106 5 2135
refl 26
law 2137
subst 2134 26 2132 2136 2138
= 2094 333
= 25 1888
spec 15 5 101
spec 2141 1 2142
refl 20
law 2144
subst 2140 8 13 2143 2145
subst 2095 2132 26 2139 2146
subst 2097 20 26 2147 2124
gen 2148
gen 2149
gen 2150
mp 30 2131 2151
intro 2152
+ 18 1744
+ 17 1745
= 2154 2155
imp 21 2156
all 2157
+ 8 0
+ 5 1752
= 2159 2160
ind 21
+ 18 0
= 2163 1
= 18 25
= 1 1758
refl 1752
law 2167
subst 2166 1752 1 1783 2168
refl 8
law 2170
subst 2165 1 1752 2169 2171
add0 8
law 2173
subst 2164 8 2160 2172 2174
mp 2161 2162 2175
+ 1697 6
= 2177 1
s 19
s 2096
= 2180 1
s 20
s 2094
= 2183 1
+ 17 9
+ 73 1793
= 2186 333
= 1 1789
refl 1745
law 2189
subst 2188 1745 9 1845 2190
refl 2185
law 2192
subst 2187 9 1745 2191 2193
= 1 2186
addS 17 8
law 2196
subst 2195 2185 2182 2197 2193
subst 2184 2185 2155 2194 2198
= 2180 1744
refl 2179
law 2201
subst 2200 19 20 101 2202
subst 2181 2182 2155 2199 2203
addS 18 1
law 2205
subst 2178 2179 2155 2204 2206
intro 2207
gen 2208
mp 2158 2176 2209
gen 2210
gen 2211
mp 24 2153 2212
intro 2213
+ 1744 5
= 1745 2215
imp 14 2216
all 2217
= 1752 2
ind 14
= 1758 1
+ 0 5
= 1 2222
refl 2
law 2224
subst 2223 2 1 2007 2225
subst 2221 1 2 2226 1783
mp 2219 2220 2227
= 1789 1
= 1793 1
s 13
+ 6 17
= 1 2232
spec 11 1 101
spec 10 5 2234
refl 2215
law 2236
subst 2233 2215 2231 2235 2237
= 1793 1744
refl 9
law 2240
subst 2239 8 13 101 2241
subst 2230 2231 2215 2238 2242
subst 2229 9 2215 2243 1845
intro 2244
gen 2245
mp 2218 2228 2246
gen 2247
mp 16 2214 2248
intro 2249
+ 6 1744
s 1745
= 2251 2252
imp 10 2253
all 2254
+ 1744 0
s 1752
= 2256 2257
ind 10
+ 6 0
= 2260 1
= 6 1744
refl 1744
law 2263
subst 2262 1 1752 2169 2264
add0 1744
law 2266
subst 2261 1744 2257 2265 2267
mp 2258 2259 2268
+ 1931 6
= 2270 1
s 7
+ 1931 5
s 2273
= 2274 1
s 9
s 1793
= 2277 1744
refl 2276
law 2279
subst 2278 9 1745 2191 2280
= 2274 1744
refl 2272
law 2283
subst 2282 7 9 101 2284
subst 2275 2276 2252 2281 2285
addS 6 1
law 2287
subst 2271 2272 2252 2286 2288
intro 2289
gen 2290
mp 2255 2269 2291
gen 2292
mp 12 2250 2293
intro 2294
+ 0 1744
= 2296 1744
imp 3 2297
all 2298
+ 0 0
= 2300 0
ind 3
add0 0
law 2303
mp 2301 2302 2304
+ 0 6
= 2306 1
s 2
s 2222
= 2309 1744
refl 2308
law 2311
subst 2310 2 1 101 2312
addS 0 1
law 2314
subst 2307 2308 1744 2313 2315
intro 2316
gen 2317
mp 2299 2305 2318
mp 4 2295 2319"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, ((((n6 + n2) + ((n7 + n5) + ((n1 * n8) + (n0 * n9)))) = ((n7 + n3) + ((n6 + n4) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((n6 + n2) + ((n7 + n5) + ((n1 * n8) + (n0 * n9)))) = ((n7 + n3) + ((n6 + n4) + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9)))))))))))))))) :=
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
