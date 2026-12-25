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
+ 1 2
v n1
* 2 4
v n7
v n0
* 6 7
+ 5 8
+ 3 9
+ 0 10
v n4
v n3
+ 13 6
* 6 4
* 2 7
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
+ 17 74
+ 96 78
+ 73 97
+ 82 76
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
+ 45 17
* 76 144
+ 145 113
+ 82 146
+ 74 147
* 112 144
+ 149 77
+ 81 150
+ 73 151
= 148 152
imp 153 89
all 154
imp 155 89
+ 45 5
spec 141 157 111
* 74 157
+ 159 77
+ 17 160
+ 73 161
* 76 157
+ 163 84
+ 82 164
+ 81 165
= 162 166
spec 154 1 111
* 98 45
* 101 0
+ 169 170
* 101 45
* 98 0
+ 172 173
= 171 174
+ 162 174
+ 166 174
= 176 177
+ 145 117
+ 82 179
+ 74 180
+ 181 1
+ 149 83
+ 81 183
+ 73 184
+ 185 1
= 182 186
= 181 185
imp 187 188
+ 45 82
* 112 190
* 128 17
+ 191 192
+ 81 193
+ 76 194
+ 195 1
= 196 8
= 195 5
imp 197 198
all 199
spec 40 162 111
spec 200 166 201
spec 189 174 202
mp 178 203 111
intro 204
+ 81 112
* 112 17
+ 207 83
+ 206 208
+ 73 209
* 210 45
* 76 17
+ 212 117
+ 99 213
+ 74 214
* 215 0
+ 211 216
+ 181 217
= 218 1
+ 166 171
+ 185 217
= 186 221
* 215 45
* 210 0
+ 223 224
= 1 225
refl 171
law 227
subst 226 171 174 111 228
refl 177
law 230
subst 222 174 171 229 231
* 1 74
* 1 76
* 5 74
* 5 76
+ 74 76
+ 73 237
+ 81 238
+ 82 239
+ 17 240
+ 236 241
+ 235 242
+ 234 243
+ 233 244
+ 185 225
= 1 246
= 246 1
+ 81 76
+ 82 249
+ 236 250
+ 233 251
+ 73 74
+ 17 253
+ 235 254
+ 234 255
+ 252 256
* 17 112
+ 73 112
+ 81 259
+ 258 260
+ 236 261
* 5 112
* 17 76
+ 82 237
+ 264 265
+ 263 266
+ 262 267
= 268 1
+ 251 256
+ 233 270
+ 261 267
+ 236 272
+ 236 1
= 273 274
= 272 1
+ 235 241
+ 234 277
+ 236 278
+ 76 112
+ 74 280
+ 73 281
+ 81 282
+ 82 283
+ 264 284
+ 263 285
+ 258 286
= 287 1
+ 236 277
+ 234 289
+ 258 285
+ 263 291
+ 263 1
= 292 293
+ 264 1
+ 258 295
+ 258 1
+ 264 297
= 296 298
* 82 128
+ 300 8
+ 300 1
+ 5 302
= 301 303
all 304
spec 34 236 111
spec 305 235 306
spec 299 241 307
refl 290
law 309
subst 294 289 243 308 310
+ 258 293
+ 263 297
= 312 313
spec 305 234 306
spec 314 277 315
subst 288 290 244 311 316
+ 250 256
+ 236 318
+ 260 267
+ 258 320
= 321 297
= 320 1
+ 17 239
+ 235 324
+ 234 325
+ 82 326
+ 82 282
+ 264 328
+ 263 329
+ 81 330
= 331 1
+ 82 325
+ 234 333
+ 81 329
+ 263 335
= 336 293
= 335 1
+ 82 324
+ 235 339
+ 81 328
+ 264 341
= 342 295
+ 82 1
+ 81 344
+ 81 1
+ 82 346
= 345 347
+ 73 8
+ 73 1
+ 5 350
= 349 351
all 352
spec 34 82 111
spec 353 17 354
spec 348 239 355
refl 340
law 357
subst 343 339 241 356 358
+ 81 295
+ 264 346
= 360 361
spec 353 235 354
spec 362 324 363
subst 338 340 277 359 364
refl 334
law 366
subst 337 333 277 365 367
+ 81 293
+ 263 346
= 369 370
spec 353 234 354
spec 371 325 372
subst 332 334 278 368 373
+ 249 256
+ 82 375
+ 259 267
+ 81 377
= 378 346
= 377 1
+ 17 238
+ 235 381
+ 234 382
+ 81 383
+ 82 281
+ 264 385
+ 263 386
+ 73 387
= 388 1
+ 81 382
+ 234 390
+ 73 386
+ 263 392
= 393 293
= 392 1
+ 81 381
+ 235 396
+ 73 385
+ 264 398
= 399 295
+ 73 344
+ 82 350
= 401 402
+ 74 8
+ 74 1
+ 5 405
= 404 406
all 407
spec 34 81 111
spec 408 17 409
spec 403 238 410
refl 397
law 412
subst 400 396 324 411 413
+ 73 295
+ 264 350
= 415 416
spec 408 235 409
spec 417 381 418
subst 395 397 325 414 419
refl 391
law 421
subst 394 390 325 420 422
+ 73 293
+ 263 350
= 424 425
spec 408 234 409
spec 426 382 427
subst 389 391 326 423 428
+ 76 256
+ 81 430
+ 112 267
+ 73 432
= 433 350
= 432 1
+ 76 255
+ 234 436
+ 112 266
+ 263 438
= 439 293
= 438 1
+ 76 254
+ 235 442
+ 112 265
+ 264 444
= 445 295
= 444 1
+ 76 253
+ 17 448
+ 112 237
+ 82 450
= 451 344
= 450 1
+ 76 74
+ 73 454
+ 112 76
+ 74 456
= 457 405
+ 112 1
+ 1 112
= 459 460
spec 15 76 111
spec 461 74 462
refl 455
law 464
subst 458 454 237 463 465
+ 112 405
+ 74 459
= 467 468
+ 128 8
+ 128 1
+ 5 471
= 470 472
all 473
spec 34 76 111
spec 474 73 475
spec 469 74 476
subst 453 455 238 466 477
refl 449
law 479
subst 452 448 238 478 480
+ 112 344
+ 82 459
= 482 483
spec 474 17 475
spec 484 253 485
subst 447 449 381 481 486
refl 443
law 488
subst 446 442 381 487 489
+ 112 295
+ 264 459
= 491 492
spec 474 235 475
spec 493 254 494
subst 441 443 382 490 495
refl 437
law 497
subst 440 436 382 496 498
+ 112 293
+ 263 459
= 500 501
spec 474 234 475
spec 502 255 503
subst 435 437 383 499 504
refl 431
law 506
subst 434 430 383 505 507
+ 259 1
+ 73 459
= 509 510
+ 74 5
+ 512 1
= 513 404
all 514
spec 23 81 111
spec 515 76 516
spec 511 256 517
subst 380 431 384 508 518
subst 380 384 326 429 519
refl 376
law 521
subst 379 375 326 520 522
+ 260 1
+ 81 509
= 524 525
+ 73 5
+ 527 1
= 528 349
all 529
spec 23 82 111
spec 530 249 531
spec 526 256 532
subst 323 376 327 523 533
subst 323 327 278 374 534
refl 319
law 536
subst 322 318 278 535 537
+ 261 1
+ 258 524
= 539 540
+ 300 5
+ 542 1
= 543 301
all 544
spec 23 236 111
spec 545 250 546
spec 541 256 547
subst 276 319 279 538 548
subst 276 279 244 317 549
refl 271
law 551
subst 275 270 244 550 552
+ 262 1
+ 236 539
= 554 555
+ 258 5
+ 557 1
+ 258 8
= 558 559
all 560
spec 23 233 111
spec 561 251 562
spec 556 256 563
subst 269 271 245 553 564
+ 252 171
+ 262 225
= 567 554
= 225 1
+ 256 0
add0 256
law 571
+ 256 170
+ 267 224
+ 267 1
= 574 575
= 224 1
* 252 0
mul0 252
law 579
* 1 0
= 224 581
= 210 1
+ 236 99
+ 233 584
+ 81 585
+ 258 206
+ 236 587
+ 73 588
= 589 1
+ 81 584
+ 233 591
+ 73 587
+ 236 593
= 594 274
= 593 1
+ 81 99
+ 236 597
+ 73 206
+ 258 599
= 600 297
+ 73 346
+ 81 350
= 602 603
spec 408 82 409
spec 604 76 605
refl 598
law 607
subst 601 597 250 606 608
+ 73 297
+ 258 350
= 610 611
spec 408 236 409
spec 612 99 613
subst 596 598 251 609 614
refl 592
law 616
subst 595 591 251 615 617
+ 73 274
+ 236 350
= 619 620
spec 408 233 409
spec 621 584 622
subst 590 592 252 618 623
= 210 350
= 209 1
+ 233 236
+ 99 627
+ 236 258
+ 206 629
= 630 1
+ 236 76
+ 233 632
+ 82 633
+ 258 112
+ 236 635
+ 81 636
= 637 1
+ 82 632
+ 233 639
+ 81 635
+ 236 641
= 642 274
+ 81 297
+ 258 346
= 644 645
spec 353 236 354
spec 646 76 647
refl 640
law 649
subst 643 639 584 648 650
+ 81 274
+ 236 346
= 652 653
spec 353 233 354
spec 654 632 655
subst 638 640 585 651 656
+ 76 627
+ 82 658
+ 112 629
+ 81 660
= 661 346
= 660 1
+ 76 236
+ 233 664
+ 112 258
+ 236 666
= 667 274
spec 461 236 462
refl 665
law 670
subst 668 664 632 669 671
+ 112 274
+ 236 459
= 673 674
spec 474 233 475
spec 675 236 676
subst 663 665 633 672 677
refl 659
law 679
subst 662 658 633 678 680
+ 206 1
+ 81 459
= 682 683
spec 530 76 531
spec 684 627 685
subst 631 659 634 681 686
subst 631 634 585 657 687
= 209 682
= 208 1
+ 236 233
+ 1 258
= 297 692
spec 15 236 111
spec 693 233 694
+ 236 84
+ 258 83
= 697 297
= 77 234
spec 57 74 111
spec 699 1 700
refl 696
law 702
subst 698 84 233 701 703
+ 1 83
= 208 705
* 1 112
= 113 707
spec 57 76 111
spec 708 5 709
refl 85
law 711
subst 706 83 236 710 712
subst 690 696 691 704 713
subst 690 691 627 695 714
refl 100
law 716
subst 689 85 627 715 717
subst 626 628 585 688 718
refl 101
law 720
subst 625 100 585 719 721
subst 583 586 252 624 722
refl 170
law 724
subst 582 101 252 723 725
subst 577 578 0 580 726
refl 573
law 728
subst 576 170 0 727 729
+ 1 224
= 225 731
= 223 1
* 256 45
* 267 45
= 735 1
* 234 45
* 255 45
+ 737 738
* 263 45
* 266 45
+ 740 741
= 742 1
+ 234 738
+ 263 741
= 745 293
= 741 1
* 235 45
* 254 45
+ 748 749
* 264 45
* 265 45
+ 751 752
= 753 1
+ 235 749
+ 264 752
= 756 295
= 752 1
* 17 45
* 253 45
+ 759 760
* 82 45
* 237 45
+ 762 763
= 764 1
+ 17 760
+ 82 763
= 767 344
= 763 1
* 73 45
* 74 45
+ 770 771
* 76 45
+ 771 773
= 774 1
+ 73 771
+ 74 773
= 777 405
spec 47 74 111
refl 776
law 780
subst 778 771 74 779 781
+ 1 773
= 774 783
spec 47 73 111
refl 772
law 786
subst 784 770 73 785 787
subst 775 776 253 782 788
* 237 1
+ 84 77
= 790 791
+ 76 5
* 793 1
+ 77 50
= 794 795
all 796
spec 71 73 111
spec 797 74 798
spec 792 45 799
subst 769 772 253 789 800
refl 766
law 802
subst 768 760 253 801 803
+ 1 763
= 764 805
spec 47 17 111
refl 761
law 808
subst 806 759 17 807 809
subst 765 766 254 804 810
* 265 1
* 82 1
+ 813 790
= 812 814
+ 81 5
* 816 1
* 81 1
+ 818 50
= 817 819
all 820
spec 71 17 111
spec 821 253 822
spec 815 45 823
subst 758 761 254 811 824
refl 755
law 826
subst 757 749 254 825 827
+ 1 752
= 753 829
spec 47 235 111
refl 750
law 832
subst 830 748 235 831 833
subst 754 755 255 828 834
* 266 1
* 264 1
+ 837 812
= 836 838
* 82 112
+ 840 5
* 841 1
* 840 1
+ 843 50
= 842 844
all 845
spec 71 235 111
spec 846 254 847
spec 839 45 848
subst 747 750 255 835 849
refl 744
law 851
subst 746 738 255 850 852
+ 1 741
= 742 854
spec 47 234 111
refl 739
law 857
subst 855 737 234 856 858
subst 743 744 256 853 859
* 267 1
* 263 1
+ 862 836
= 861 863
* 17 128
+ 865 5
* 866 1
* 865 1
+ 868 50
= 867 869
all 870
spec 71 234 111
spec 871 255 872
spec 864 45 873
subst 736 739 256 860 874
= 223 46
= 215 1
+ 235 96
+ 234 878
+ 73 879
+ 264 99
+ 263 881
+ 74 882
= 883 1
+ 73 878
+ 234 885
+ 74 881
+ 263 887
= 888 293
= 887 1
+ 73 96
+ 235 891
+ 74 99
+ 264 893
= 894 295
+ 74 344
+ 82 405
= 896 897
+ 76 8
+ 76 1
+ 5 900
= 899 901
all 902
spec 34 73 111
spec 903 17 904
spec 898 74 905
refl 892
law 907
subst 895 891 254 906 908
+ 74 295
+ 264 405
= 910 911
spec 903 235 904
spec 912 96 913
subst 890 892 255 909 914
refl 886
law 916
subst 889 885 255 915 917
+ 74 293
+ 263 405
= 919 920
spec 903 234 904
spec 921 878 922
subst 884 886 256 918 923
= 215 405
= 214 1
+ 234 235
+ 96 927
+ 263 264
+ 99 929
= 930 1
+ 235 74
+ 234 932
+ 17 933
+ 264 76
+ 263 935
+ 82 936
= 937 1
+ 17 932
+ 234 939
+ 82 935
+ 263 941
= 942 293
+ 82 295
+ 264 344
= 944 945
+ 81 8
+ 5 346
= 947 948
all 949
spec 34 17 111
spec 950 235 951
spec 946 74 952
refl 940
law 954
subst 943 939 878 953 955
+ 82 293
+ 263 344
= 957 958
spec 950 234 951
spec 959 932 960
subst 938 940 879 956 961
+ 74 927
+ 17 963
+ 76 929
+ 82 965
= 966 344
= 965 1
+ 74 235
+ 234 969
+ 76 264
+ 263 971
= 972 293
+ 1 76
= 900 974
spec 15 74 111
spec 975 235 976
refl 970
law 978
subst 973 969 932 977 979
+ 76 293
+ 263 900
= 981 982
+ 112 8
+ 5 459
= 984 985
all 986
spec 34 74 111
spec 987 234 988
spec 983 235 989
subst 968 970 933 980 990
refl 964
law 992
subst 967 963 933 991 993
+ 99 1
+ 82 900
= 995 996
+ 816 1
= 998 947
all 999
spec 23 17 111
spec 1000 74 1001
spec 997 927 1002
subst 931 964 934 994 1003
subst 931 934 879 962 1004
= 214 995
= 213 1
+ 235 234
+ 1 264
= 295 1009
spec 15 235 111
spec 1010 234 1011
+ 235 77
+ 264 117
= 1014 295
spec 708 1 709
refl 1013
law 1017
subst 1015 77 234 1016 1018
+ 1 117
= 213 1020
spec 699 5 700
refl 78
law 1023
subst 1021 75 235 1022 1024
subst 1007 1013 1008 1019 1025
subst 1007 1008 927 1012 1026
refl 97
law 1028
subst 1006 78 927 1027 1029
subst 926 928 879 1005 1030
refl 98
law 1032
subst 925 97 879 1031 1033
subst 877 880 256 924 1034
refl 169
law 1036
subst 876 98 256 1035 1037
subst 733 734 256 875 1038
subst 732 169 256 1039 228
subst 569 573 570 730 1040
subst 569 570 256 572 1041
refl 566
law 1043
subst 568 171 256 1042 1044
+ 1 225
= 246 1046
= 185 1
= 185 350
= 184 1
= 184 346
= 183 1
+ 632 233
+ 635 236
= 1054 1
+ 233 76
+ 236 1056
+ 258 274
+ 236 297
= 1058 1059
spec 305 233 306
spec 1060 76 1061
+ 76 233
+ 236 1063
+ 112 236
+ 258 1065
= 1066 297
spec 461 233 462
refl 1064
law 1069
subst 1067 1063 1056 1068 1070
+ 635 1
+ 258 459
= 1072 1073
spec 545 76 546
spec 1074 233 1075
subst 1055 1064 1057 1071 1076
subst 1055 1057 633 1062 1077
+ 632 84
+ 635 83
= 1080 1072
refl 1079
law 1082
subst 1081 84 233 701 1083
= 183 705
= 149 1
+ 773 83
* 112 45
+ 1088 207
= 1089 1
+ 76 83
+ 112 207
= 1092 459
refl 1091
law 1094
subst 1093 83 236 710 1095
+ 1 207
= 1089 1097
spec 47 76 111
refl 1087
law 1100
subst 1098 773 76 1099 1101
subst 1090 1091 664 1096 1102
+ 45 1
* 112 1104
+ 1088 113
= 1105 1106
* 128 8
+ 133 129
= 1108 1109
all 1110
spec 65 76 111
spec 1111 45 1112
spec 1107 5 1113
subst 1086 1087 664 1103 1114
subst 1086 664 632 669 1115
refl 164
law 1117
subst 1085 163 632 1116 1118
subst 1052 1079 1053 1084 1119
subst 1052 1053 633 1078 1120
refl 165
law 1122
subst 1051 164 633 1121 1123
subst 1050 634 585 657 1124
refl 166
law 1126
subst 1049 165 585 1125 1127
subst 1048 586 252 624 1128
refl 220
law 1130
subst 1047 166 252 1129 1131
subst 248 566 257 1045 1132
subst 248 257 245 565 1133
subst 247 220 245 1134 1131
+ 256 252
+ 267 262
= 1137 1
+ 233 243
+ 234 1139
+ 263 274
+ 236 293
= 1141 1142
+ 865 8
+ 865 1
+ 5 1145
= 1144 1146
all 1147
spec 34 234 111
spec 1148 233 1149
spec 1143 243 1150
+ 255 252
+ 234 1152
+ 266 262
+ 263 1154
= 1155 293
= 1154 1
+ 233 242
+ 235 1158
+ 264 274
+ 236 295
= 1160 1161
+ 840 8
+ 840 1
+ 5 1164
= 1163 1165
all 1166
spec 34 235 111
spec 1167 233 1168
spec 1162 242 1169
+ 254 252
+ 235 1171
+ 265 262
+ 264 1173
= 1174 295
= 1173 1
+ 236 240
+ 233 1177
+ 17 1178
+ 258 283
+ 236 1180
+ 82 1181
= 1182 1
+ 17 1177
+ 233 1184
+ 82 1180
+ 236 1186
= 1187 274
+ 82 297
+ 258 344
= 1189 1190
spec 950 236 951
spec 1191 240 1192
refl 1185
law 1194
subst 1188 1184 242 1193 1195
+ 82 274
+ 236 344
= 1197 1198
spec 950 233 951
spec 1199 1177 1200
subst 1183 1185 1158 1196 1201
+ 253 252
+ 17 1203
+ 237 262
+ 82 1205
= 1206 344
= 1205 1
+ 81 237
+ 82 1209
+ 236 1210
+ 233 1211
+ 73 1212
+ 73 280
+ 81 1214
+ 258 1215
+ 236 1216
+ 74 1217
= 1218 1
+ 73 1211
+ 233 1220
+ 74 1216
+ 236 1222
= 1223 274
= 1222 1
+ 73 1210
+ 236 1226
+ 74 1215
+ 258 1228
= 1229 297
= 1228 1
+ 73 1209
+ 82 1232
+ 74 1214
+ 81 1234
= 1235 346
+ 74 350
+ 73 405
= 1237 1238
spec 903 81 904
spec 1239 237 1240
refl 1233
law 1242
subst 1236 1232 239 1241 1243
+ 74 346
+ 81 405
= 1245 1246
spec 903 82 904
spec 1247 1209 1248
subst 1231 1233 240 1244 1249
refl 1227
law 1251
subst 1230 1226 240 1250 1252
+ 74 297
+ 258 405
= 1254 1255
spec 903 236 904
spec 1256 1210 1257
subst 1225 1227 1177 1253 1258
refl 1221
law 1260
subst 1224 1220 1177 1259 1261
+ 74 274
+ 236 405
= 1263 1264
spec 903 233 904
spec 1265 1211 1266
subst 1219 1221 1178 1262 1267
+ 74 252
+ 73 1269
+ 76 262
+ 74 1271
= 1272 405
= 1271 1
+ 74 251
+ 233 1275
+ 76 261
+ 236 1277
= 1278 274
= 1277 1
+ 74 250
+ 236 1281
+ 76 260
+ 258 1283
= 1284 297
= 1283 1
+ 74 249
+ 82 1287
+ 76 259
+ 81 1289
= 1290 346
+ 76 350
+ 73 900
= 1292 1293
spec 987 81 988
spec 1294 76 1295
refl 1288
law 1297
subst 1291 1287 1209 1296 1298
+ 76 346
+ 81 900
= 1300 1301
spec 987 82 988
spec 1302 249 1303
subst 1286 1288 1210 1299 1304
refl 1282
law 1306
subst 1285 1281 1210 1305 1307
+ 76 297
+ 258 900
= 1309 1310
spec 987 236 988
spec 1311 250 1312
subst 1280 1282 1211 1308 1313
refl 1276
law 1315
subst 1279 1275 1211 1314 1316
+ 76 274
+ 236 900
= 1318 1319
spec 987 233 988
spec 1320 251 1321
subst 1274 1276 1212 1317 1322
refl 1270
law 1324
subst 1273 1269 1212 1323 1325
+ 237 1
+ 74 900
= 1327 1328
+ 793 1
= 1330 899
all 1331
spec 23 73 111
spec 1332 74 1333
spec 1329 252 1334
subst 1208 1270 1213 1326 1335
subst 1208 1213 1178 1268 1336
refl 1204
law 1338
subst 1207 1203 1178 1337 1339
+ 265 1
+ 82 1327
= 1341 1342
spec 1000 253 1001
spec 1343 252 1344
subst 1176 1204 1179 1340 1345
subst 1176 1179 1158 1202 1346
refl 1172
law 1348
subst 1175 1171 1158 1347 1349
+ 266 1
+ 264 1341
= 1351 1352
+ 841 1
= 1354 1163
all 1355
spec 23 235 111
spec 1356 254 1357
spec 1353 252 1358
subst 1157 1172 1159 1350 1359
subst 1157 1159 1139 1170 1360
refl 1153
law 1362
subst 1156 1152 1139 1361 1363
+ 263 1351
= 575 1365
+ 866 1
= 1367 1144
all 1368
spec 23 234 111
spec 1369 255 1370
spec 1366 252 1371
subst 1138 1153 1140 1364 1372
subst 1138 1140 245 1151 1373
+ 256 174
+ 267 217
= 1376 575
= 217 1
+ 252 0
add0 252
law 1380
+ 252 173
+ 262 216
= 1383 554
= 216 1
* 256 0
mul0 256
law 1387
= 216 581
refl 173
law 1390
subst 1389 98 256 1035 1391
subst 1385 1386 0 1388 1392
refl 1382
law 1394
subst 1384 173 0 1393 1395
+ 1 216
= 217 1397
= 211 1
* 252 45
* 262 45
= 1401 1
* 233 45
* 251 45
+ 1403 1404
* 236 45
* 261 45
+ 1406 1407
= 1408 1
+ 233 1404
+ 236 1407
= 1411 274
= 1407 1
* 250 45
+ 1406 1414
* 258 45
* 260 45
+ 1416 1417
= 1418 1
+ 236 1414
+ 258 1417
= 1421 297
= 1417 1
* 249 45
+ 762 1424
* 81 45
* 259 45
+ 1426 1427
= 1428 1
+ 82 1424
+ 81 1427
= 1431 346
= 1427 1
+ 1426 773
+ 770 1088
= 1435 1
+ 81 773
+ 73 1088
= 1438 350
refl 1437
law 1440
subst 1439 773 76 1099 1441
+ 1 1088
= 1435 1443
spec 47 81 111
refl 1434
law 1446
subst 1444 1426 81 1445 1447
subst 1436 1437 249 1442 1448
* 259 1
* 73 1
+ 1451 113
= 1450 1452
* 512 1
+ 84 50
= 1454 1455
all 1456
spec 71 81 111
spec 1457 76 1458
spec 1453 45 1459
subst 1433 1434 249 1449 1460
refl 1430
law 1462
subst 1432 1424 249 1461 1463
+ 1 1427
= 1428 1465
spec 47 82 111
refl 1425
law 1468
subst 1466 762 82 1467 1469
subst 1429 1430 250 1464 1470
* 260 1
+ 818 1450
= 1472 1473
* 527 1
+ 1451 50
= 1475 1476
all 1477
spec 71 82 111
spec 1478 249 1479
spec 1474 45 1480
subst 1423 1425 250 1471 1481
refl 1420
law 1483
subst 1422 1414 250 1482 1484
+ 1 1417
= 1418 1486
spec 47 236 111
refl 1415
law 1489
subst 1487 1406 236 1488 1490
subst 1419 1420 251 1485 1491
* 261 1
* 258 1
+ 1494 1472
= 1493 1495
* 542 1
* 300 1
+ 1498 50
= 1497 1499
all 1500
spec 71 236 111
spec 1501 250 1502
spec 1496 45 1503
subst 1413 1415 251 1492 1504
refl 1410
law 1506
subst 1412 1404 251 1505 1507
+ 1 1407
= 1408 1509
spec 47 233 111
refl 1405
law 1512
subst 1510 1403 233 1511 1513
subst 1409 1410 252 1508 1514
* 262 1
* 236 1
+ 1517 1493
= 1516 1518
* 557 1
+ 1494 50
= 1520 1521
all 1522
spec 71 233 111
spec 1523 251 1524
spec 1519 45 1525
subst 1402 1405 252 1515 1526
= 211 46
refl 172
law 1529
subst 1528 101 252 723 1530
subst 1399 1400 252 1527 1531
refl 174
law 1533
subst 1398 172 252 1532 1534
subst 1378 1382 1379 1396 1535
subst 1378 1379 252 1381 1536
refl 1375
law 1538
subst 1377 174 252 1537 1539
+ 1 217
= 218 1541
= 181 1
= 181 405
= 180 1
= 180 344
= 179 1
+ 932 234
+ 935 263
= 1549 1
+ 234 74
+ 235 1551
+ 264 293
+ 263 295
= 1553 1554
spec 1167 234 1168
spec 1555 74 1556
+ 74 234
+ 235 1558
+ 76 263
+ 264 1560
= 1561 295
spec 975 234 976
refl 1559
law 1564
subst 1562 1558 1551 1563 1565
+ 935 1
+ 264 900
= 1567 1568
spec 1356 74 1357
spec 1569 234 1570
subst 1550 1559 1552 1566 1571
subst 1550 1552 933 1557 1572
+ 932 77
+ 935 117
= 1575 1567
refl 1574
law 1577
subst 1576 77 234 1016 1578
= 179 1020
= 145 1
+ 771 75
+ 773 212
= 1583 1
+ 74 75
+ 76 212
= 1586 900
refl 1585
law 1588
subst 1587 75 235 1022 1589
+ 1 212
= 1583 1591
refl 1582
law 1593
subst 1592 771 74 779 1594
subst 1584 1585 969 1590 1595
* 76 1104
+ 773 77
= 1597 1598
* 112 8
+ 117 113
= 1600 1601
all 1602
spec 65 74 111
spec 1603 45 1604
spec 1599 5 1605
subst 1581 1582 969 1596 1606
subst 1581 969 932 977 1607
refl 160
law 1609
subst 1580 159 932 1608 1610
subst 1547 1574 1548 1579 1611
subst 1547 1548 933 1573 1612
refl 161
law 1614
subst 1546 160 933 1613 1615
subst 1545 934 879 962 1616
refl 162
law 1618
subst 1544 161 879 1617 1619
subst 1543 880 256 924 1620
refl 176
law 1622
subst 1542 162 256 1621 1623
subst 219 1375 1136 1540 1624
subst 219 1136 245 1374 1625
subst 219 245 220 1135 1626
subst 219 220 177 232 1627
mp 178 205 1628
intro 1629
+ 46 224
+ 211 581
= 1631 1632
= 1 215
subst 1634 98 101 111 1033
+ 172 170
refl 1636
law 1637
subst 1633 101 98 1635 1638
mp 175 1630 1639
mp 167 168 1640
intro 1641
mp 156 158 1642
intro 1643
mp 143 111 1644
intro 1645
gen 1646
mp 104 111 1647
intro 1648
dne 1649
mp 127 111 1650
intro 1651
gen 1652
mp 107 111 1653
intro 1654
dne 1655
intro 1656
mp 110 111 1657
+ 99 114
+ 74 1659
+ 206 118
+ 73 1661
= 1660 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
+ 206 130
+ 76 1670
+ 73 128
+ 1672 134
+ 74 1673
= 1671 1674
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
+ 212 113
+ 99 1682
+ 74 1683
+ 207 77
+ 206 1685
+ 73 1686
= 1684 1687
imp 1688 89
all 1689
imp 1690 89
spec 1679 5 111
+ 75 1597
+ 96 1693
+ 73 1694
* 74 1104
+ 83 1696
+ 99 1697
+ 81 1698
= 1695 1699
spec 1689 1104 111
* 80 45
* 87 0
+ 1702 1703
* 87 45
* 80 0
+ 1705 1706
= 1704 1707
+ 1695 1707
+ 1699 1707
= 1709 1710
* 112 157
+ 212 1712
+ 99 1713
+ 74 1714
+ 1715 1
+ 207 163
+ 206 1717
+ 73 1718
+ 1719 1
= 1716 1720
= 1715 1719
imp 1721 1722
* 112 82
* 128 144
+ 1724 1725
+ 206 1726
+ 76 1727
+ 1728 1
= 1729 8
= 1728 5
imp 1730 1731
all 1732
spec 40 1695 111
spec 1733 1699 1734
spec 1723 1707 1735
mp 1711 1736 111
intro 1737
+ 81 208
+ 73 1739
* 1740 45
+ 82 213
+ 74 1742
* 1743 0
+ 1741 1744
+ 1715 1745
= 1746 1
+ 1699 1704
+ 1719 1745
= 1720 1749
* 1743 45
* 1740 0
+ 1751 1752
= 1 1753
refl 1704
law 1755
subst 1754 1704 1707 111 1756
refl 1710
law 1758
subst 1750 1707 1704 1757 1759
+ 1719 1753
= 1 1761
= 1761 1
+ 17 73
+ 235 1764
+ 234 1765
+ 1212 1766
+ 82 74
+ 264 1768
+ 263 1769
+ 1217 1770
= 1771 1
+ 1211 1766
+ 233 1773
+ 1216 1770
+ 236 1775
= 1776 274
= 1775 1
+ 1210 1766
+ 236 1779
+ 1215 1770
+ 258 1781
= 1782 297
= 1781 1
+ 1209 1766
+ 82 1785
+ 1214 1770
+ 81 1787
= 1788 346
= 1787 1
+ 237 1766
+ 81 1791
+ 280 1770
+ 73 1793
= 1794 350
= 1793 1
+ 73 76
+ 17 1797
+ 235 1798
+ 234 1799
+ 74 1800
+ 74 112
+ 82 1802
+ 264 1803
+ 263 1804
+ 76 1805
= 1806 1
+ 74 1799
+ 234 1808
+ 76 1804
+ 263 1810
= 1811 293
= 1810 1
+ 74 1798
+ 235 1814
+ 76 1803
+ 264 1816
= 1817 295
= 1816 1
+ 74 1797
+ 17 1820
+ 76 1802
+ 82 1822
= 1823 344
+ 76 405
= 1825 1328
spec 987 73 988
spec 1826 76 1827
refl 1821
law 1829
subst 1824 1820 238 1828 1830
+ 76 344
= 1832 996
spec 987 17 988
spec 1833 1797 1834
subst 1819 1821 381 1831 1835
refl 1815
law 1837
subst 1818 1814 381 1836 1838
+ 76 295
= 1840 1568
spec 987 235 988
spec 1841 1798 1842
subst 1813 1815 382 1839 1843
refl 1809
law 1845
subst 1812 1808 382 1844 1846
spec 983 1799 989
subst 1807 1809 383 1847 1848
+ 76 1766
+ 74 1850
+ 112 1770
+ 76 1852
= 1853 900
= 1852 1
+ 76 1765
+ 234 1856
+ 112 1769
+ 263 1858
= 1859 293
= 1858 1
+ 76 1764
+ 235 1862
+ 112 1768
+ 264 1864
= 1865 295
= 1864 1
+ 76 73
+ 17 1868
+ 112 74
+ 82 1870
= 1871 344
spec 461 73 462
refl 1869
law 1874
subst 1872 1868 1797 1873 1875
spec 484 73 485
subst 1867 1869 1798 1876 1877
refl 1863
law 1879
subst 1866 1862 1798 1878 1880
spec 493 1764 494
subst 1861 1863 1799 1881 1882
refl 1857
law 1884
subst 1860 1856 1799 1883 1885
spec 502 1765 503
subst 1855 1857 1800 1886 1887
refl 1851
law 1889
subst 1854 1850 1800 1888 1890
+ 280 1
+ 76 459
= 1892 1893
+ 112 5
+ 1895 1
= 1896 984
all 1897
spec 23 74 111
spec 1898 76 1899
spec 1894 1766 1900
subst 1796 1851 1801 1891 1901
subst 1796 1801 383 1849 1902
refl 1792
law 1904
subst 1795 1791 383 1903 1905
+ 1214 1
+ 73 1892
= 1907 1908
spec 515 237 516
spec 1909 1766 1910
subst 1790 1792 384 1906 1911
subst 1790 384 326 429 1912
refl 1786
law 1914
subst 1789 1785 326 1913 1915
+ 1215 1
+ 81 1907
= 1917 1918
spec 530 1209 531
spec 1919 1766 1920
subst 1784 1786 327 1916 1921
subst 1784 327 278 374 1922
refl 1780
law 1924
subst 1783 1779 278 1923 1925
+ 1216 1
+ 258 1917
= 1927 1928
spec 545 1210 546
spec 1929 1766 1930
subst 1778 1780 279 1926 1931
subst 1778 279 244 317 1932
refl 1774
law 1934
subst 1777 1773 244 1933 1935
+ 1217 1
+ 236 1927
= 1937 1938
spec 561 1211 562
spec 1939 1766 1940
subst 1772 1774 245 1936 1941
+ 1212 1704
+ 1217 1753
= 1944 1937
= 1753 1
+ 1766 0
add0 1766
law 1948
+ 1766 1703
+ 1770 1752
+ 1770 1
= 1951 1952
= 1752 1
+ 82 81
+ 236 1955
+ 233 1956
* 1957 0
mul0 1957
law 1959
= 1752 581
= 1740 1
+ 236 82
+ 233 1963
+ 81 1964
+ 258 81
+ 236 1966
+ 73 1967
= 1968 1
+ 81 1963
+ 233 1970
+ 73 1966
+ 236 1972
= 1973 274
= 1972 1
+ 81 82
+ 236 1976
+ 73 81
+ 258 1978
= 1979 297
+ 1 73
= 350 1981
spec 15 81 111
spec 1982 82 1983
refl 1977
law 1985
subst 1980 1976 1955 1984 1986
spec 612 82 613
subst 1975 1977 1956 1987 1988
refl 1971
law 1990
subst 1974 1970 1956 1989 1991
spec 621 1963 622
subst 1969 1971 1957 1992 1993
= 1740 350
= 1739 1
+ 82 627
+ 81 629
= 1998 1
+ 82 236
+ 233 2000
+ 81 258
+ 236 2002
= 2003 274
+ 1 81
= 346 2005
spec 15 82 111
spec 2006 236 2007
refl 2001
law 2009
subst 2004 2000 1963 2008 2010
spec 654 236 655
subst 1999 2001 1964 2011 2012
= 1739 346
refl 86
law 2015
subst 2014 85 627 715 2016
subst 1996 1997 1964 2013 2017
refl 87
law 2019
subst 1995 86 1964 2018 2020
subst 1962 1965 1957 1994 2021
refl 1703
law 2023
subst 1961 87 1957 2022 2024
subst 1954 1958 0 1960 2025
refl 1950
law 2027
subst 1953 1703 0 2026 2028
+ 1 1752
= 1753 2030
= 1751 1
* 1766 45
* 1770 45
= 2034 1
* 1765 45
+ 737 2036
* 1769 45
+ 740 2038
= 2039 1
+ 234 2036
+ 263 2038
= 2042 293
= 2038 1
* 1764 45
+ 748 2045
* 1768 45
+ 751 2047
= 2048 1
+ 235 2045
+ 264 2047
= 2051 295
= 2047 1
+ 759 770
+ 762 771
= 2055 1
+ 17 770
+ 82 771
= 2058 344
refl 2057
law 2060
subst 2059 770 73 785 2061
+ 1 771
= 2055 2063
refl 2054
law 2065
subst 2064 759 17 807 2066
subst 2056 2057 1764 2062 2067
* 1768 1
+ 813 84
= 2069 2070
spec 821 73 822
spec 2071 45 2072
subst 2053 2054 1764 2068 2073
refl 2050
law 2075
subst 2052 2045 1764 2074 2076
+ 1 2047
= 2048 2078
refl 2046
law 2080
subst 2079 748 235 831 2081
subst 2049 2050 1765 2077 2082
* 1769 1
+ 837 2069
= 2084 2085
spec 846 1764 847
spec 2086 45 2087
subst 2044 2046 1765 2083 2088
refl 2041
law 2090
subst 2043 2036 1765 2089 2091
+ 1 2038
= 2039 2093
refl 2037
law 2095
subst 2094 737 234 856 2096
subst 2040 2041 1766 2092 2097
* 1770 1
+ 862 2084
= 2099 2100
spec 871 1765 872
spec 2101 45 2102
subst 2035 2037 1766 2098 2103
= 1751 46
= 1743 1
+ 235 17
+ 234 2107
+ 73 2108
+ 264 82
+ 263 2110
+ 74 2111
= 2112 1
+ 73 2107
+ 234 2114
+ 74 2110
+ 263 2116
= 2117 293
= 2116 1
+ 73 17
+ 235 2120
+ 74 82
+ 264 2122
= 2123 295
+ 1 74
= 405 2125
spec 15 73 111
spec 2126 17 2127
refl 2121
law 2129
subst 2124 2120 1764 2128 2130
spec 912 17 913
subst 2119 2121 1765 2131 2132
refl 2115
law 2134
subst 2118 2114 1765 2133 2135
spec 921 2107 922
subst 2113 2115 1766 2136 2137
= 1743 405
= 1742 1
+ 17 927
+ 82 929
= 2142 1
+ 17 235
+ 234 2144
+ 82 264
+ 263 2146
= 2147 293
+ 1 82
= 344 2149
spec 15 17 111
spec 2150 235 2151
refl 2145
law 2153
subst 2148 2144 2107 2152 2154
spec 959 235 960
subst 2143 2145 2108 2155 2156
= 1742 344
refl 79
law 2159
subst 2158 78 927 1027 2160
subst 2140 2141 2108 2157 2161
refl 80
law 2163
subst 2139 79 2108 2162 2164
subst 2106 2109 1766 2138 2165
refl 1702
law 2167
subst 2105 80 1766 2166 2168
subst 2032 2033 1766 2104 2169
subst 2031 1702 1766 2170 1756
subst 1946 1950 1947 2029 2171
subst 1946 1947 1766 1949 2172
refl 1943
law 2174
subst 1945 1704 1766 2173 2175
+ 1 1753
= 1761 2177
= 1719 1
+ 236 265
+ 233 2180
+ 81 2181
+ 81 280
+ 258 2183
+ 236 2184
+ 73 2185
= 2186 1
+ 81 2180
+ 233 2188
+ 73 2184
+ 236 2190
= 2191 274
= 2190 1
+ 81 265
+ 236 2194
+ 73 2183
+ 258 2196
= 2197 297
spec 604 237 605
refl 2195
law 2200
subst 2198 2194 1210 2199 2201
spec 612 265 613
subst 2193 2195 1211 2202 2203
refl 2189
law 2205
subst 2192 2188 1211 2204 2206
spec 621 2180 622
subst 2187 2189 1212 2207 2208
= 1719 350
= 1718 1
+ 236 74
+ 233 2212
+ 99 2213
+ 258 76
+ 236 2215
+ 206 2216
= 2217 1
+ 236 237
+ 233 2219
+ 82 2220
+ 258 280
+ 236 2222
+ 81 2223
= 2224 1
+ 82 2219
+ 233 2226
+ 81 2222
+ 236 2228
= 2229 274
spec 646 237 647
refl 2227
law 2232
subst 2230 2226 2180 2231 2233
spec 654 2219 655
subst 2225 2227 2181 2234 2235
+ 76 2213
+ 82 2237
+ 112 2216
+ 81 2239
= 2240 346
= 2239 1
+ 76 2212
+ 233 2243
+ 112 2215
+ 236 2245
= 2246 274
= 2245 1
+ 236 454
+ 258 456
= 2250 297
refl 2249
law 2252
subst 2251 454 237 463 2253
+ 112 297
= 2255 1073
spec 474 236 475
spec 2256 74 2257
subst 2248 2249 2219 2254 2258
refl 2244
law 2260
subst 2247 2243 2219 2259 2261
spec 675 2212 676
subst 2242 2244 2220 2262 2263
refl 2238
law 2265
subst 2241 2237 2220 2264 2266
spec 684 2213 685
subst 2218 2238 2221 2267 2268
subst 2218 2221 2181 2236 2269
= 1718 682
= 1717 1
+ 233 74
+ 236 2273
spec 1060 74 1061
+ 236 1696
+ 258 163
= 2277 297
= 163 1
+ 74 233
spec 975 233 976
+ 771 84
= 1087 1
+ 74 84
= 1091 900
refl 2284
law 2286
subst 2285 84 233 701 2287
= 1087 705
refl 2282
law 2290
subst 2289 771 74 779 2291
subst 2283 2284 2280 2288 2292
spec 1599 1 1605
subst 2279 2282 2280 2293 2294
subst 2279 2280 2273 2281 2295
refl 2276
law 2297
subst 2278 1696 2273 2296 2298
+ 1 163
= 1717 2300
refl 1697
law 2302
subst 2301 83 236 710 2303
subst 2272 2276 2274 2299 2304
subst 2272 2274 2213 2275 2305
refl 1698
law 2307
subst 2271 1697 2213 2306 2308
subst 2211 2214 2181 2270 2309
refl 1699
law 2311
subst 2210 1698 2181 2310 2312
subst 2179 2182 1212 2209 2313
refl 1748
law 2315
subst 2178 1699 1212 2314 2316
subst 1763 1943 1767 2176 2317
subst 1763 1767 245 1942 2318
subst 1762 1748 245 2319 2316
+ 383 1957
+ 81 73
+ 258 2322
+ 236 2323
+ 387 2324
= 2325 1
+ 382 1957
+ 234 2327
+ 386 2324
+ 263 2329
= 2330 293
= 2329 1
+ 381 1957
+ 235 2333
+ 385 2324
+ 264 2335
= 2336 295
= 2335 1
+ 238 1957
+ 17 2339
+ 281 2324
+ 82 2341
= 2342 344
= 2341 1
+ 237 1957
+ 73 2345
+ 280 2324
+ 74 2347
= 2348 405
= 2347 1
+ 76 1957
+ 74 2351
+ 112 2324
+ 76 2353
= 2354 900
= 2353 1
+ 76 1956
+ 233 2357
+ 112 2323
+ 236 2359
= 2360 274
= 2359 1
+ 76 1955
+ 236 2363
+ 112 2322
+ 258 2365
= 2366 297
= 2365 1
+ 76 81
+ 82 2369
+ 112 73
+ 81 2371
= 2372 346
spec 461 81 462
refl 2370
law 2375
subst 2373 2369 249 2374 2376
+ 112 346
= 2378 683
spec 474 82 475
spec 2379 81 2380
subst 2368 2370 250 2377 2381
refl 2364
law 2383
subst 2367 2363 250 2382 2384
spec 2256 1955 2257
subst 2362 2364 251 2385 2386
refl 2358
law 2388
subst 2361 2357 251 2387 2389
spec 675 1956 676
subst 2356 2358 252 2390 2391
refl 2352
law 2393
subst 2355 2351 252 2392 2394
spec 1894 1957 1900
subst 2350 2352 1269 2395 2396
subst 2350 1269 1212 1323 2397
refl 2346
law 2399
subst 2349 2345 1212 2398 2400
+ 281 1
+ 74 1892
= 2402 2403
spec 1332 237 1333
spec 2404 1957 2405
subst 2344 2346 1213 2401 2406
subst 2344 1213 1178 1268 2407
refl 2340
law 2409
subst 2343 2339 1178 2408 2410
+ 385 1
+ 82 2402
= 2412 2413
spec 1000 238 1001
spec 2414 1957 2415
subst 2338 2340 1179 2411 2416
subst 2338 1179 1158 1202 2417
refl 2334
law 2419
subst 2337 2333 1158 2418 2420
+ 386 1
+ 264 2412
= 2422 2423
spec 1356 381 1357
spec 2424 1957 2425
subst 2332 2334 1159 2421 2426
subst 2332 1159 1139 1170 2427
refl 2328
law 2429
subst 2331 2327 1139 2428 2430
+ 387 1
+ 263 2422
= 2432 2433
spec 1369 382 1370
spec 2434 1957 2435
subst 2326 2328 1140 2431 2436
subst 2326 1140 245 1151 2437
+ 383 1707
+ 387 1745
= 2440 2432
= 1745 1
+ 1957 0
add0 1957
law 2444
+ 1957 1706
+ 2324 1744
+ 2324 1
= 2447 2448
= 1744 1
* 1766 0
mul0 1766
law 2452
= 1744 581
refl 1706
law 2455
subst 2454 80 1766 2166 2456
subst 2450 2451 0 2453 2457
refl 2446
law 2459
subst 2449 1706 0 2458 2460
+ 1 1744
= 1745 2462
= 1741 1
* 1957 45
* 2324 45
= 2466 1
* 1956 45
+ 1403 2468
* 2323 45
+ 1406 2470
= 2471 1
+ 233 2468
+ 236 2470
= 2474 274
= 2470 1
* 1955 45
+ 1406 2477
* 2322 45
+ 1416 2479
= 2480 1
+ 236 2477
+ 258 2479
= 2483 297
= 2479 1
+ 762 1426
+ 1426 770
= 2487 1
+ 82 1426
+ 81 770
= 2490 346
refl 2489
law 2492
subst 2491 1426 81 1445 2493
+ 1 770
= 2487 2495
refl 2486
law 2497
subst 2496 762 82 1467 2498
subst 2488 2489 1955 2494 2499
* 2322 1
+ 818 1451
= 2501 2502
spec 1478 81 1479
spec 2503 45 2504
subst 2485 2486 1955 2500 2505
refl 2482
law 2507
subst 2484 2477 1955 2506 2508
+ 1 2479
= 2480 2510
refl 2478
law 2512
subst 2511 1406 236 1488 2513
subst 2481 2482 1956 2509 2514
* 2323 1
+ 1494 2501
= 2516 2517
spec 1501 1955 1502
spec 2518 45 2519
subst 2476 2478 1956 2515 2520
refl 2473
law 2522
subst 2475 2468 1956 2521 2523
+ 1 2470
= 2471 2525
refl 2469
law 2527
subst 2526 1403 233 1511 2528
subst 2472 2473 1957 2524 2529
* 2324 1
+ 1517 2516
= 2531 2532
spec 1523 1956 1524
spec 2533 45 2534
subst 2467 2469 1957 2530 2535
= 1741 46
refl 1705
law 2538
subst 2537 87 1957 2022 2539
subst 2464 2465 1957 2536 2540
refl 1707
law 2542
subst 2463 1705 1957 2541 2543
subst 2442 2446 2443 2461 2544
subst 2442 2443 1957 2445 2545
refl 2439
law 2547
subst 2441 1707 1957 2546 2548
+ 1 1745
= 1746 2550
= 1715 1
+ 17 237
+ 235 2553
+ 234 2554
+ 73 2555
+ 82 280
+ 264 2557
+ 263 2558
+ 74 2559
= 2560 1
+ 73 2554
+ 234 2562
+ 74 2558
+ 263 2564
= 2565 293
= 2564 1
+ 73 2553
+ 235 2568
+ 74 2557
+ 264 2570
= 2571 295
spec 898 237 905
refl 2569
law 2574
subst 2572 2568 381 2573 2575
spec 912 2553 913
subst 2567 2569 382 2576 2577
refl 2563
law 2579
subst 2566 2562 382 2578 2580
spec 921 2554 922
subst 2561 2563 383 2581 2582
= 1715 405
= 1714 1
+ 235 76
+ 234 2586
+ 96 2587
+ 264 112
+ 263 2589
+ 99 2590
= 2591 1
+ 235 237
+ 234 2593
+ 17 2594
+ 264 280
+ 263 2596
+ 82 2597
= 2598 1
+ 17 2593
+ 234 2600
+ 82 2596
+ 263 2602
= 2603 293
spec 946 237 952
refl 2601
law 2606
subst 2604 2600 2554 2605 2607
spec 959 2593 960
subst 2599 2601 2555 2608 2609
+ 74 2587
+ 17 2611
+ 76 2590
+ 82 2613
= 2614 344
= 2613 1
+ 74 2586
+ 234 2617
+ 76 2589
+ 263 2619
= 2620 293
spec 1841 76 1842
refl 2618
law 2623
subst 2621 2617 2593 2622 2624
spec 983 2586 989
subst 2616 2618 2594 2625 2626
refl 2612
law 2628
subst 2615 2611 2594 2627 2629
spec 997 2587 1002
subst 2592 2612 2595 2630 2631
subst 2592 2595 2555 2610 2632
= 1714 995
= 1713 1
+ 234 76
+ 235 2636
spec 1555 76 1556
+ 235 1597
+ 264 1712
= 2640 295
= 1712 1
+ 76 234
spec 461 234 462
+ 1088 117
= 2645 1
+ 76 77
+ 112 117
= 2648 459
refl 2647
law 2650
subst 2649 77 234 1016 2651
= 2645 1020
refl 1598
law 2654
subst 2653 773 76 1099 2655
subst 2646 2647 2643 2652 2656
spec 1107 1 1113
subst 2642 1598 2643 2657 2658
subst 2642 2643 2636 2644 2659
refl 2639
law 2661
subst 2641 1597 2636 2660 2662
+ 1 1712
= 1713 2664
refl 1693
law 2666
subst 2665 75 235 1022 2667
subst 2635 2639 2637 2663 2668
subst 2635 2637 2587 2638 2669
refl 1694
law 2671
subst 2634 1693 2587 2670 2672
subst 2585 2588 2555 2633 2673
refl 1695
law 2675
subst 2584 1694 2555 2674 2676
subst 2552 2556 383 2583 2677
refl 1709
law 2679
subst 2551 1695 383 2678 2680
subst 1747 2439 2321 2549 2681
subst 1747 2321 245 2438 2682
subst 1747 245 1748 2320 2683
subst 1747 1748 1710 1760 2684
mp 1711 1738 2685
intro 2686
+ 46 1752
+ 1741 581
= 2688 2689
= 1 1743
subst 2691 80 87 111 2164
+ 1705 1703
refl 2693
law 2694
subst 2690 87 80 2692 2695
mp 1708 2687 2696
mp 1700 1701 2697
intro 2698
mp 1691 1692 2699
intro 2700
mp 1681 111 2701
intro 2702
gen 2703
mp 91 111 2704
intro 2705
dne 2706
mp 1669 111 2707
intro 2708
gen 2709
mp 94 111 2710
intro 2711
dne 2712
intro 2713
mp 109 1658 2714
intro 2715
gen 2716
gen 2717
gen 2718
gen 2719
gen 2720
gen 2721
intro 2722
+ 82 17
* 2724 5
= 2725 1
* 1 18
* 5 2724
= 2728 1
* 1 17
+ 2730 55
* 5 82
* 5 17
+ 2732 2733
= 2734 1
+ 61 55
* 82 5
+ 2737 2733
+ 2737 1
= 2738 2739
spec 57 1 111
spec 56 5 2741
refl 2736
law 2743
subst 2740 55 50 2742 2744
+ 1 2733
= 2734 2746
spec 56 17 2741
refl 2731
law 2749
subst 2747 2730 61 2748 2750
subst 2735 2736 68 2745 2751
* 5 344
+ 2732 50
= 2753 2754
spec 65 1 111
spec 64 17 2756
spec 2755 5 2757
subst 2729 2731 68 2752 2758
* 2724 1
* 1 2724
= 2760 2761
spec 57 18 111
spec 2762 1 2763
subst 2726 2727 68 2759 2764
gen 2765
gen 2766
gen 2767
mp 72 2723 2768
intro 2769
s 1
+ 5 2771
* 17 2772
* 17 2771
+ 60 2774
= 2773 2775
imp 63 2776
all 2777
+ 1 0
* 5 2779
* 5 0
+ 50 2781
= 2780 2782
ind 63
+ 5 0
* 17 2785
= 2786 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 2790 2791
* 17 0
= 1 2793
mul0 5
law 2795
refl 2781
law 2797
subst 2794 2781 0 2796 2798
refl 2789
law 2800
subst 2792 0 2781 2799 2801
= 1 2790
add0 50
law 2804
subst 2803 2789 50 2805 2801
subst 2788 2789 2782 2802 2806
= 2786 61
add0 1
law 2809
refl 2780
law 2811
subst 2808 2779 1 2810 2812
subst 2787 50 2782 2807 2813
mp 2783 2784 2814
+ 17 6
* 82 2816
= 2817 1
* 17 9
s 18
* 82 2820
= 2821 1
+ 59 17
* 82 18
+ 2824 82
= 2825 1
+ 62 17
* 82 17
+ 2828 2737
+ 2829 82
= 2830 1
+ 61 17
+ 60 2832
+ 2737 82
+ 2828 2834
+ 2828 1
= 2835 2836
* 82 6
= 1 2838
mulS 17 1
law 2840
refl 2774
law 2842
subst 2839 2774 2832 2841 2843
refl 2833
law 2845
subst 2837 2832 2774 2844 2846
+ 2829 1
+ 2828 2739
= 2848 2849
* 81 82
+ 2851 5
+ 2852 1
+ 2851 8
= 2853 2854
all 2855
spec 23 60 111
spec 2856 61 2857
spec 2850 17 2858
subst 2831 2833 2775 2847 2859
= 2825 2149
refl 2823
law 2862
subst 2861 59 62 111 2863
subst 2826 2827 2775 2860 2864
mulS 17 8
law 2866
subst 2822 2823 2775 2865 2867
= 2817 813
addS 5 1
law 2870
refl 2773
law 2872
subst 2869 2772 9 2871 2873
subst 2818 2819 2775 2868 2874
intro 2875
gen 2876
mp 2778 2815 2877
gen 2878
gen 2879
mp 66 2770 2880
intro 2881
* 5 2771
* 2771 5
= 2883 2884
imp 56 2885
all 2886
= 581 42
ind 56
= 2781 1
* 0 5
= 1 2891
spec 43 1 111
refl 42
law 2894
subst 2892 42 0 2893 2895
mul0 1
law 2897
subst 2890 0 42 2896 2898
mp 2888 2889 2899
* 17 6
= 2901 1
+ 50 5
+ 60 17
= 2904 1
+ 55 5
* 6 17
= 1 2907
spec 53 1 111
spec 52 5 2909
refl 2884
law 2911
subst 2908 2884 2906 2910 2912
+ 1 17
= 2904 2914
refl 2903
law 2916
subst 2915 50 55 111 2917
subst 2905 2906 2884 2913 2918
mulS 5 1
law 2920
subst 2902 2903 2884 2919 2921
intro 2922
gen 2923
mp 2887 2900 2924
gen 2925
mp 58 2882 2926
intro 2927
* 6 2771
+ 2883 2771
= 2929 2930
imp 52 2931
all 2932
* 2771 0
+ 581 0
= 2934 2935
ind 52
* 6 0
= 2938 1
= 0 1
+ 2781 0
= 1 2941
add0 581
law 2943
refl 2935
law 2945
subst 2942 2935 581 2944 2946
= 1 2781
refl 581
law 2949
subst 2948 581 0 2898 2950
subst 2940 581 2935 2947 2951
mul0 2771
law 2953
subst 2939 0 2935 2952 2954
mp 2936 2937 2955
s 17
* 2957 6
= 2958 1
+ 49 6
* 2957 5
+ 2961 2957
= 2962 1
+ 51 6
+ 60 5
+ 2965 2957
= 2966 1
+ 51 5
s 2968
+ 2965 17
s 2970
= 2971 1
+ 2903 1
s 2973
+ 2904 5
s 2975
= 2976 1
+ 2903 2771
+ 2904 6
+ 1 6
= 2979 2980
= 1 2901
refl 2883
law 2983
subst 2982 2883 2903 2921 2984
refl 2978
law 2986
subst 2981 2903 2883 2985 2987
= 1 2979
addS 2903 1
law 2990
subst 2989 2978 2974 2991 2987
subst 2977 2978 2930 2988 2992
= 2971 2771
+ 2965 1
+ 2791 5
= 2995 2996
+ 2828 5
+ 2998 1
+ 2836 5
= 2999 3000
all 3001
spec 29 50 111
spec 3002 1 3003
spec 2997 5 3004
refl 2969
law 3006
subst 2994 2968 2973 3005 3007
subst 2972 2974 2930 2993 3008
addS 51 5
law 3010
subst 2967 2969 2930 3009 3011
+ 1 2957
= 2962 3013
refl 2960
law 3015
subst 3014 49 51 111 3016
subst 2963 2964 2930 3012 3017
mulS 6 1
law 3019
subst 2959 2960 2930 3018 3020
intro 3021
gen 3022
mp 2933 2956 3023
gen 3024
mp 54 2928 3025
intro 3026
* 5 45
= 3028 1
+ 581 1
+ 2781 5
= 3031 1
spec 3 1 111
= 3031 13
refl 3030
law 3035
subst 3034 581 0 2898 3036
subst 3032 2 1 3033 3037
mulS 1 0
law 3039
subst 3029 3030 1 3038 3040
gen 3041
mp 48 3027 3042
intro 3043
* 0 2771
= 3045 0
imp 43 3046
all 3047
* 0 0
= 3049 0
ind 43
mul0 0
law 3052
mp 3050 3051 3053
* 0 6
= 3055 1
+ 42 0
+ 2891 0
= 3058 1
add0 42
law 3060
subst 3059 42 0 111 3061
mulS 0 1
law 3063
subst 3056 3057 0 3062 3064
intro 3065
gen 3066
mp 3048 3054 3067
mp 44 3044 3068
intro 3069
+ 17 2771
= 3071 2772
imp 3072 37
imp 38 3073
all 3074
= 2785 2779
= 5 1
imp 3076 3077
ind 38
= 17 1
+ 17 0
= 3081 1
subst 3082 2779 1 2810 111
= 1 3081
add0 5
law 3085
refl 2785
law 3087
subst 3084 2785 5 3086 3088
subst 3080 2785 1 3083 3089
intro 3090
mp 3078 3079 3091
s 25
= 3093 9
inj 25 8
law 3095
+ 82 5
s 3097
= 3098 1
+ 82 6
= 3100 1
subst 3101 2772 9 2871 111
= 1 3100
addS 17 1
law 3104
refl 3071
law 3106
subst 3103 3071 3093 3105 3107
subst 3099 3071 9 3102 3108
mp 3094 3096 3109
mp 36 111 3110
intro 3111
intro 3112
gen 3113
mp 3075 3092 3114
gen 3115
gen 3116
mp 41 3070 3117
intro 3118
+ 82 18
= 3120 1
+ 2724 5
= 3122 1
+ 5 17
+ 3124 1
+ 17 82
+ 3126 1
+ 17 344
= 3127 3128
+ 3097 1
+ 82 8
= 3130 3131
all 3132
spec 23 5 111
spec 3133 17 3134
spec 3129 1 3135
= 3122 13
spec 2150 5 2151
refl 19
law 3139
subst 3137 18 3124 3138 3140
subst 3123 3125 31 3136 3141
= 1 3122
+ 2724 1
+ 82 25
= 3144 3145
spec 1000 5 1001
spec 3146 1 3147
subst 3143 19 20 3148 3140
subst 3121 19 31 3142 3149
gen 3150
gen 3151
gen 3152
mp 35 3119 3153
intro 3154
+ 17 13
+ 3097 17
= 1 3157
spec 1000 1 1001
spec 3132 5 3159
refl 26
law 3161
subst 3158 26 3156 3160 3162
= 3120 344
= 25 2914
spec 15 5 111
spec 3165 1 3166
refl 20
law 3168
subst 3164 8 13 3167 3169
subst 3121 3156 26 3163 3170
subst 3123 20 26 3171 3148
gen 3172
gen 3173
gen 3174
mp 30 3155 3175
intro 3176
+ 18 2771
+ 17 2772
= 3178 3179
imp 21 3180
all 3181
+ 8 0
+ 5 2779
= 3183 3184
ind 21
+ 18 0
= 3187 1
= 18 25
= 1 2785
refl 2779
law 3191
subst 3190 2779 1 2810 3192
refl 8
law 3194
subst 3189 1 2779 3193 3195
add0 8
law 3197
subst 3188 8 3184 3196 3198
mp 3185 3186 3199
+ 2724 6
= 3201 1
s 19
s 3122
= 3204 1
s 20
s 3120
= 3207 1
+ 17 9
+ 82 2820
= 3210 344
= 1 2816
refl 2772
law 3213
subst 3212 2772 9 2871 3214
refl 3209
law 3216
subst 3211 9 2772 3215 3217
= 1 3210
addS 17 8
law 3220
subst 3219 3209 3206 3221 3217
subst 3208 3209 3179 3218 3222
= 3204 2771
refl 3203
law 3225
subst 3224 19 20 111 3226
subst 3205 3206 3179 3223 3227
addS 18 1
law 3229
subst 3202 3203 3179 3228 3230
intro 3231
gen 3232
mp 3182 3200 3233
gen 3234
gen 3235
mp 24 3177 3236
intro 3237
+ 2771 5
= 2772 3239
imp 14 3240
all 3241
= 2779 2
ind 14
= 2785 1
+ 0 5
= 1 3246
refl 2
law 3248
subst 3247 2 1 3033 3249
subst 3245 1 2 3250 2810
mp 3243 3244 3251
= 2816 1
= 2820 1
s 13
+ 6 17
= 1 3256
spec 11 1 111
spec 10 5 3258
refl 3239
law 3260
subst 3257 3239 3255 3259 3261
= 2820 2771
refl 9
law 3264
subst 3263 8 13 111 3265
subst 3254 3255 3239 3262 3266
subst 3253 9 3239 3267 2871
intro 3268
gen 3269
mp 3242 3252 3270
gen 3271
mp 16 3238 3272
intro 3273
+ 6 2771
s 2772
= 3275 3276
imp 10 3277
all 3278
+ 2771 0
s 2779
= 3280 3281
ind 10
+ 6 0
= 3284 1
= 6 2771
refl 2771
law 3287
subst 3286 1 2779 3193 3288
add0 2771
law 3290
subst 3285 2771 3281 3289 3291
mp 3282 3283 3292
+ 2957 6
= 3294 1
s 7
+ 2957 5
s 3297
= 3298 1
s 9
s 2820
= 3301 2771
refl 3300
law 3303
subst 3302 9 2772 3215 3304
= 3298 2771
refl 3296
law 3307
subst 3306 7 9 111 3308
subst 3299 3300 3276 3305 3309
addS 6 1
law 3311
subst 3295 3296 3276 3310 3312
intro 3313
gen 3314
mp 3279 3293 3315
gen 3316
mp 12 3274 3317
intro 3318
+ 0 2771
= 3320 2771
imp 3 3321
all 3322
+ 0 0
= 3324 0
ind 3
add0 0
law 3327
mp 3325 3326 3328
+ 0 6
= 3330 1
s 2
s 3246
= 3333 2771
refl 3332
law 3335
subst 3334 2 1 111 3336
addS 0 1
law 3338
subst 3331 3332 2771 3337 3339
intro 3340
gen 3341
mp 3323 3329 3342
mp 4 3319 3343"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + ((n5 + n1) + ((n1 * n6) + (n0 * n7)))) = (n3 + ((n4 + n0) + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + ((n5 + n1) + ((n1 * n6) + (n0 * n7)))) = (n3 + ((n4 + n0) + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + ((n5 + n1) + ((n1 * n6) + (n0 * n7)))) = (n3 + ((n4 + n0) + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + ((n5 + n1) + ((n1 * n6) + (n0 * n7)))) = (n3 + ((n4 + n0) + ((n0 * n6) + (n1 * n7))))))))))))))) :=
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
