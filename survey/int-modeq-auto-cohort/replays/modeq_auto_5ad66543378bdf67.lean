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
z
v n4
v n1
* 2 3
v n5
v n0
* 5 6
+ 4 7
+ 1 8
+ 0 9
v n2
* 5 3
* 2 6
+ 12 13
+ 1 14
+ 11 15
= 10 16
bot
imp 17 18
all 19
imp 20 18
imp 21 18
all 22
imp 23 18
imp 24 24
all 25
all 26
all 27
all 28"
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
* 74 5
v n5
* 76 1
+ 75 77
+ 0 78
+ 73 79
* 76 5
* 74 1
+ 81 82
+ 0 83
+ 17 84
= 80 85
bot
imp 86 87
all 88
imp 89 87
imp 90 87
all 91
hyp
v n6
* 94 1
+ 81 95
+ 0 96
+ 74 97
* 94 5
+ 99 77
+ 0 100
+ 73 101
= 98 102
imp 103 87
all 104
imp 105 87
imp 106 87
all 107
imp 108 87
v n7
* 110 1
+ 99 111
+ 0 112
+ 76 113
* 110 5
+ 115 95
+ 0 116
+ 74 117
= 114 118
imp 119 87
all 120
imp 121 87
imp 122 87
all 123
imp 124 87
* 76 17
+ 126 95
+ 0 127
+ 74 128
* 94 17
+ 130 77
+ 0 131
+ 73 132
= 129 133
imp 134 87
all 135
imp 136 87
spec 123 5 93
spec 135 1 93
* 80 45
* 85 0
+ 140 141
* 85 45
* 80 0
+ 143 144
= 142 145
+ 80 145
+ 85 145
= 147 148
+ 126 99
+ 0 150
+ 74 151
+ 152 1
+ 130 81
+ 0 154
+ 73 155
+ 156 1
= 153 157
= 152 156
imp 158 159
* 94 73
* 110 17
+ 161 162
+ 0 163
+ 76 164
+ 165 1
= 166 8
= 165 5
imp 167 168
all 169
spec 40 80 93
spec 170 85 171
spec 160 145 172
mp 149 173 93
intro 174
* 156 45
* 152 0
+ 176 177
+ 152 178
= 179 1
+ 85 142
+ 156 178
= 157 182
* 152 45
* 156 0
+ 184 185
= 1 186
refl 142
law 188
subst 187 142 145 93 189
refl 148
law 191
subst 183 145 142 190 192
* 1 74
* 1 76
* 5 74
* 5 76
+ 17 73
+ 197 198
+ 196 199
+ 195 200
+ 194 201
+ 156 186
= 1 203
= 203 1
+ 197 17
+ 194 206
+ 196 73
+ 195 208
+ 207 209
* 17 94
+ 211 73
+ 197 212
* 5 94
* 17 76
+ 215 74
+ 214 216
+ 213 217
= 218 1
+ 206 209
+ 194 220
+ 212 217
+ 197 222
+ 197 1
= 223 224
= 222 1
+ 196 198
+ 195 227
+ 197 228
+ 73 74
+ 215 230
+ 214 231
+ 211 232
= 233 1
+ 197 227
+ 195 235
+ 211 231
+ 214 237
+ 214 1
= 238 239
+ 215 1
+ 211 241
+ 211 1
+ 215 243
= 242 244
* 73 110
+ 246 8
+ 246 1
+ 5 248
= 247 249
all 250
spec 34 197 93
spec 251 196 252
spec 245 198 253
refl 236
law 255
subst 240 235 200 254 256
+ 211 239
+ 214 243
= 258 259
spec 251 195 252
spec 260 227 261
subst 234 236 201 257 262
+ 17 209
+ 197 264
+ 73 217
+ 211 266
= 267 243
= 266 1
+ 17 208
+ 195 270
+ 73 216
+ 214 272
= 273 239
+ 73 241
+ 73 1
+ 215 276
= 275 277
+ 74 8
+ 74 1
+ 5 280
= 279 281
all 282
spec 34 17 93
spec 283 196 284
spec 278 73 285
refl 271
law 287
subst 274 270 227 286 288
+ 73 239
+ 214 276
= 290 291
spec 283 195 284
spec 292 208 293
subst 269 271 228 289 294
refl 265
law 296
subst 268 264 228 295 297
+ 212 1
+ 211 276
= 299 300
+ 246 5
+ 302 1
= 303 247
all 304
spec 23 197 93
spec 305 17 306
spec 301 209 307
subst 226 265 229 298 308
subst 226 229 201 263 309
refl 221
law 311
subst 225 220 201 310 312
+ 213 1
+ 197 299
= 314 315
+ 211 5
+ 317 1
+ 211 8
= 318 319
all 320
spec 23 194 93
spec 321 206 322
spec 316 209 323
subst 219 221 202 313 324
+ 207 142
+ 213 186
= 327 314
= 186 1
+ 209 0
add0 209
law 331
+ 209 141
+ 217 185
+ 217 1
= 334 335
= 185 1
* 207 0
mul0 207
law 339
* 1 0
= 185 341
= 156 1
+ 194 197
+ 17 344
+ 197 211
+ 73 346
= 347 1
+ 17 197
+ 194 349
+ 73 211
+ 197 351
= 352 224
+ 1 73
= 276 354
spec 15 17 93
spec 355 197 356
refl 350
law 358
subst 353 349 206 357 359
+ 73 224
+ 197 276
= 361 362
spec 283 194 284
spec 363 197 364
subst 348 350 207 360 365
= 156 276
= 155 1
+ 0 344
spec 3 344 93
= 155 2
= 154 1
+ 197 194
+ 1 211
= 243 374
spec 15 197 93
spec 375 194 376
+ 197 82
+ 211 81
= 379 243
= 77 195
spec 57 74 93
spec 381 1 382
refl 378
law 384
subst 380 82 194 383 385
+ 1 81
= 154 387
* 1 94
= 95 389
spec 57 76 93
spec 390 5 391
refl 83
law 393
subst 388 81 197 392 394
subst 372 378 373 386 395
subst 372 373 344 377 396
refl 84
law 398
subst 371 83 344 397 399
subst 368 369 344 370 400
refl 85
law 402
subst 367 84 344 401 403
subst 343 345 207 366 404
refl 141
law 406
subst 342 85 207 405 407
subst 337 338 0 340 408
refl 333
law 410
subst 336 141 0 409 411
+ 1 185
= 186 413
= 184 1
* 209 45
* 217 45
= 417 1
* 195 45
* 208 45
+ 419 420
* 214 45
* 216 45
+ 422 423
= 424 1
+ 195 420
+ 214 423
= 427 239
= 423 1
* 196 45
* 73 45
+ 430 431
* 215 45
* 74 45
+ 433 434
= 435 1
+ 196 431
+ 215 434
= 438 241
spec 47 73 93
refl 437
law 441
subst 439 431 73 440 442
+ 1 434
= 435 444
spec 47 196 93
refl 432
law 447
subst 445 430 196 446 448
subst 436 437 208 443 449
* 216 1
* 215 1
+ 452 82
= 451 453
* 73 94
+ 455 5
* 456 1
* 455 1
+ 458 50
= 457 459
all 460
spec 71 196 93
spec 461 73 462
spec 454 45 463
subst 429 432 208 450 464
refl 426
law 466
subst 428 420 208 465 467
+ 1 423
= 424 469
spec 47 195 93
refl 421
law 472
subst 470 419 195 471 473
subst 425 426 209 468 474
* 217 1
* 214 1
+ 477 451
= 476 478
* 17 110
+ 480 5
* 481 1
* 480 1
+ 483 50
= 482 484
all 485
spec 71 195 93
spec 486 208 487
spec 479 45 488
subst 418 421 209 475 489
= 184 46
= 152 1
+ 195 196
+ 73 493
+ 214 215
+ 74 495
= 496 1
+ 73 196
+ 195 498
+ 74 215
+ 214 500
= 501 239
+ 1 74
= 280 503
spec 15 73 93
spec 504 196 505
refl 499
law 507
subst 502 498 208 506 508
+ 74 239
+ 214 280
= 510 511
+ 76 8
+ 76 1
+ 5 514
= 513 515
all 516
spec 34 73 93
spec 517 195 518
spec 512 196 519
subst 497 499 209 509 520
= 152 280
= 151 1
+ 0 493
spec 3 493 93
= 151 2
= 150 1
+ 196 195
+ 1 215
= 241 529
spec 15 196 93
spec 530 195 531
+ 196 77
+ 215 99
= 534 241
spec 390 1 391
refl 533
law 537
subst 535 77 195 536 538
+ 1 99
= 150 540
spec 381 5 382
refl 78
law 543
subst 541 75 196 542 544
subst 527 533 528 539 545
subst 527 528 493 532 546
refl 79
law 548
subst 526 78 493 547 549
subst 523 524 493 525 550
refl 80
law 552
subst 522 79 493 551 553
subst 492 494 209 521 554
refl 140
law 556
subst 491 80 209 555 557
subst 415 416 209 490 558
subst 414 140 209 559 189
subst 329 333 330 412 560
subst 329 330 209 332 561
refl 326
law 563
subst 328 142 209 562 564
+ 1 186
= 203 566
refl 181
law 568
subst 567 85 207 405 569
subst 205 326 210 565 570
subst 205 210 202 325 571
subst 204 181 202 572 569
+ 209 207
+ 217 213
= 575 1
+ 194 200
+ 195 577
+ 214 224
+ 197 239
= 579 580
+ 480 8
+ 480 1
+ 5 583
= 582 584
all 585
spec 34 195 93
spec 586 194 587
spec 581 200 588
+ 208 207
+ 195 590
+ 216 213
+ 214 592
= 593 239
= 592 1
+ 194 199
+ 196 596
+ 215 224
+ 197 241
= 598 599
+ 455 8
+ 455 1
+ 5 602
= 601 603
all 604
spec 34 196 93
spec 605 194 606
spec 600 199 607
+ 73 207
+ 196 609
+ 74 213
+ 215 611
= 612 241
= 611 1
+ 73 206
+ 194 615
+ 74 212
+ 197 617
= 618 224
= 617 1
+ 73 17
+ 197 621
+ 74 73
+ 211 623
= 624 243
spec 504 17 505
refl 622
law 627
subst 625 621 198 626 628
+ 74 243
+ 211 280
= 630 631
spec 517 197 518
spec 632 17 633
subst 620 622 199 629 634
refl 616
law 636
subst 619 615 199 635 637
+ 74 224
+ 197 280
= 639 640
spec 517 194 518
spec 641 206 642
subst 614 616 596 638 643
refl 610
law 645
subst 613 609 596 644 646
+ 216 1
+ 215 280
= 648 649
+ 456 1
= 651 601
all 652
spec 23 196 93
spec 653 73 654
spec 650 207 655
subst 595 610 597 647 656
subst 595 597 577 608 657
refl 591
law 659
subst 594 590 577 658 660
+ 214 648
= 335 662
+ 481 1
= 664 582
all 665
spec 23 195 93
spec 666 208 667
spec 663 207 668
subst 576 591 578 661 669
subst 576 578 202 589 670
+ 209 145
+ 217 178
= 673 335
= 178 1
+ 207 0
add0 207
law 677
+ 207 144
+ 213 177
= 680 314
= 177 1
* 209 0
mul0 209
law 684
= 177 341
refl 144
law 687
subst 686 80 209 555 688
subst 682 683 0 685 689
refl 679
law 691
subst 681 144 0 690 692
+ 1 177
= 178 694
= 176 1
* 207 45
* 213 45
= 698 1
* 194 45
* 206 45
+ 700 701
* 197 45
* 212 45
+ 703 704
= 705 1
+ 194 701
+ 197 704
= 708 224
= 704 1
* 17 45
+ 703 711
* 211 45
+ 713 431
= 714 1
+ 197 711
+ 211 431
= 717 243
spec 47 17 93
refl 716
law 720
subst 718 711 17 719 721
+ 1 431
= 714 723
spec 47 197 93
refl 712
law 726
subst 724 703 197 725 727
subst 715 716 206 722 728
* 212 1
* 211 1
* 73 1
+ 731 732
= 730 733
* 302 1
* 246 1
+ 736 50
= 735 737
all 738
spec 71 197 93
spec 739 17 740
spec 734 45 741
subst 710 712 206 729 742
refl 707
law 744
subst 709 701 206 743 745
+ 1 704
= 705 747
spec 47 194 93
refl 702
law 750
subst 748 700 194 749 751
subst 706 707 207 746 752
* 213 1
* 197 1
+ 755 730
= 754 756
* 317 1
+ 731 50
= 758 759
all 760
spec 71 194 93
spec 761 206 762
spec 757 45 763
subst 699 702 207 753 764
= 176 46
refl 143
law 767
subst 766 85 207 405 768
subst 696 697 207 765 769
refl 145
law 771
subst 695 143 207 770 772
subst 675 679 676 693 773
subst 675 676 207 678 774
refl 672
law 776
subst 674 145 207 775 777
+ 1 178
= 179 779
refl 147
law 781
subst 780 80 209 555 782
subst 180 672 574 778 783
subst 180 574 202 671 784
subst 180 202 181 573 785
subst 180 181 148 193 786
mp 149 175 787
intro 788
+ 46 185
+ 176 341
= 790 791
= 1 152
subst 793 80 85 93 553
+ 143 141
refl 795
law 796
subst 792 85 80 794 797
mp 146 789 798
mp 86 139 799
intro 800
mp 137 138 801
intro 802
mp 125 93 803
intro 804
gen 805
mp 89 93 806
intro 807
dne 808
mp 109 93 809
intro 810
gen 811
mp 92 93 812
intro 813
dne 814
intro 815
gen 816
gen 817
gen 818
gen 819
intro 820
* 621 5
= 822 1
* 1 18
* 5 621
= 825 1
* 1 17
+ 827 55
* 5 73
* 5 17
+ 829 830
= 831 1
+ 61 55
* 73 5
+ 834 830
+ 834 1
= 835 836
spec 57 1 93
spec 56 5 838
refl 833
law 840
subst 837 55 50 839 841
+ 1 830
= 831 843
spec 56 17 838
refl 828
law 846
subst 844 827 61 845 847
subst 832 833 68 842 848
* 5 276
+ 829 50
= 850 851
spec 65 1 93
spec 64 17 853
spec 852 5 854
subst 826 828 68 849 855
* 621 1
* 1 621
= 857 858
spec 57 18 93
spec 859 1 860
subst 823 824 68 856 861
gen 862
gen 863
gen 864
mp 72 821 865
intro 866
s 1
+ 5 868
* 17 869
* 17 868
+ 60 871
= 870 872
imp 63 873
all 874
+ 1 0
* 5 876
* 5 0
+ 50 878
= 877 879
ind 63
+ 5 0
* 17 882
= 883 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 887 888
* 17 0
= 1 890
mul0 5
law 892
refl 878
law 894
subst 891 878 0 893 895
refl 886
law 897
subst 889 0 878 896 898
= 1 887
add0 50
law 901
subst 900 886 50 902 898
subst 885 886 879 899 903
= 883 61
add0 1
law 906
refl 877
law 908
subst 905 876 1 907 909
subst 884 50 879 904 910
mp 880 881 911
+ 17 6
* 73 913
= 914 1
* 17 9
s 18
* 73 917
= 918 1
+ 59 17
* 73 18
+ 921 73
= 922 1
+ 62 17
* 73 17
+ 925 834
+ 926 73
= 927 1
+ 61 17
+ 60 929
+ 834 73
+ 925 931
+ 925 1
= 932 933
* 73 6
= 1 935
mulS 17 1
law 937
refl 871
law 939
subst 936 871 929 938 940
refl 930
law 942
subst 934 929 871 941 943
+ 926 1
+ 925 836
= 945 946
* 74 73
+ 948 5
+ 949 1
+ 948 8
= 950 951
all 952
spec 23 60 93
spec 953 61 954
spec 947 17 955
subst 928 930 872 944 956
= 922 354
refl 920
law 959
subst 958 59 62 93 960
subst 923 924 872 957 961
mulS 17 8
law 963
subst 919 920 872 962 964
= 914 732
addS 5 1
law 967
refl 870
law 969
subst 966 869 9 968 970
subst 915 916 872 965 971
intro 972
gen 973
mp 875 912 974
gen 975
gen 976
mp 66 867 977
intro 978
* 5 868
* 868 5
= 980 981
imp 56 982
all 983
= 341 42
ind 56
= 878 1
* 0 5
= 1 988
spec 43 1 93
refl 42
law 991
subst 989 42 0 990 992
mul0 1
law 994
subst 987 0 42 993 995
mp 985 986 996
* 17 6
= 998 1
+ 50 5
+ 60 17
= 1001 1
+ 55 5
* 6 17
= 1 1004
spec 53 1 93
spec 52 5 1006
refl 981
law 1008
subst 1005 981 1003 1007 1009
+ 1 17
= 1001 1011
refl 1000
law 1013
subst 1012 50 55 93 1014
subst 1002 1003 981 1010 1015
mulS 5 1
law 1017
subst 999 1000 981 1016 1018
intro 1019
gen 1020
mp 984 997 1021
gen 1022
mp 58 979 1023
intro 1024
* 6 868
+ 980 868
= 1026 1027
imp 52 1028
all 1029
* 868 0
+ 341 0
= 1031 1032
ind 52
* 6 0
= 1035 1
= 0 1
+ 878 0
= 1 1038
add0 341
law 1040
refl 1032
law 1042
subst 1039 1032 341 1041 1043
= 1 878
refl 341
law 1046
subst 1045 341 0 995 1047
subst 1037 341 1032 1044 1048
mul0 868
law 1050
subst 1036 0 1032 1049 1051
mp 1033 1034 1052
s 17
* 1054 6
= 1055 1
+ 49 6
* 1054 5
+ 1058 1054
= 1059 1
+ 51 6
+ 60 5
+ 1062 1054
= 1063 1
+ 51 5
s 1065
+ 1062 17
s 1067
= 1068 1
+ 1000 1
s 1070
+ 1001 5
s 1072
= 1073 1
+ 1000 868
+ 1001 6
+ 1 6
= 1076 1077
= 1 998
refl 980
law 1080
subst 1079 980 1000 1018 1081
refl 1075
law 1083
subst 1078 1000 980 1082 1084
= 1 1076
addS 1000 1
law 1087
subst 1086 1075 1071 1088 1084
subst 1074 1075 1027 1085 1089
= 1068 868
+ 1062 1
+ 888 5
= 1092 1093
+ 925 5
+ 1095 1
+ 933 5
= 1096 1097
all 1098
spec 29 50 93
spec 1099 1 1100
spec 1094 5 1101
refl 1066
law 1103
subst 1091 1065 1070 1102 1104
subst 1069 1071 1027 1090 1105
addS 51 5
law 1107
subst 1064 1066 1027 1106 1108
+ 1 1054
= 1059 1110
refl 1057
law 1112
subst 1111 49 51 93 1113
subst 1060 1061 1027 1109 1114
mulS 6 1
law 1116
subst 1056 1057 1027 1115 1117
intro 1118
gen 1119
mp 1030 1053 1120
gen 1121
mp 54 1025 1122
intro 1123
* 5 45
= 1125 1
+ 341 1
+ 878 5
= 1128 1
spec 3 1 93
= 1128 13
refl 1127
law 1132
subst 1131 341 0 995 1133
subst 1129 2 1 1130 1134
mulS 1 0
law 1136
subst 1126 1127 1 1135 1137
gen 1138
mp 48 1124 1139
intro 1140
* 0 868
= 1142 0
imp 43 1143
all 1144
* 0 0
= 1146 0
ind 43
mul0 0
law 1149
mp 1147 1148 1150
* 0 6
= 1152 1
+ 42 0
+ 988 0
= 1155 1
add0 42
law 1157
subst 1156 42 0 93 1158
mulS 0 1
law 1160
subst 1153 1154 0 1159 1161
intro 1162
gen 1163
mp 1145 1151 1164
mp 44 1141 1165
intro 1166
+ 17 868
= 1168 869
imp 1169 37
imp 38 1170
all 1171
= 882 876
= 5 1
imp 1173 1174
ind 38
= 17 1
+ 17 0
= 1178 1
subst 1179 876 1 907 93
= 1 1178
add0 5
law 1182
refl 882
law 1184
subst 1181 882 5 1183 1185
subst 1177 882 1 1180 1186
intro 1187
mp 1175 1176 1188
s 25
= 1190 9
inj 25 8
law 1192
+ 73 5
s 1194
= 1195 1
+ 73 6
= 1197 1
subst 1198 869 9 968 93
= 1 1197
addS 17 1
law 1201
refl 1168
law 1203
subst 1200 1168 1190 1202 1204
subst 1196 1168 9 1199 1205
mp 1191 1193 1206
mp 36 93 1207
intro 1208
intro 1209
gen 1210
mp 1172 1189 1211
gen 1212
gen 1213
mp 41 1167 1214
intro 1215
+ 73 18
= 1217 1
+ 621 5
= 1219 1
+ 5 17
+ 1221 1
+ 198 1
+ 17 276
= 1223 1224
+ 1194 1
+ 73 8
= 1226 1227
all 1228
spec 23 5 93
spec 1229 17 1230
spec 1225 1 1231
= 1219 13
spec 355 5 356
refl 19
law 1235
subst 1233 18 1221 1234 1236
subst 1220 1222 31 1232 1237
= 1 1219
+ 621 1
+ 73 25
= 1240 1241
+ 74 5
+ 1243 1
= 1244 279
all 1245
spec 23 17 93
spec 1246 5 1247
spec 1242 1 1248
subst 1239 19 20 1249 1236
subst 1218 19 31 1238 1250
gen 1251
gen 1252
gen 1253
mp 35 1216 1254
intro 1255
+ 17 13
+ 1194 17
= 1 1258
spec 1246 1 1247
spec 1228 5 1260
refl 26
law 1262
subst 1259 26 1257 1261 1263
= 1217 276
= 25 1011
spec 15 5 93
spec 1266 1 1267
refl 20
law 1269
subst 1265 8 13 1268 1270
subst 1218 1257 26 1264 1271
subst 1220 20 26 1272 1249
gen 1273
gen 1274
gen 1275
mp 30 1256 1276
intro 1277
+ 18 868
+ 17 869
= 1279 1280
imp 21 1281
all 1282
+ 8 0
+ 5 876
= 1284 1285
ind 21
+ 18 0
= 1288 1
= 18 25
= 1 882
refl 876
law 1292
subst 1291 876 1 907 1293
refl 8
law 1295
subst 1290 1 876 1294 1296
add0 8
law 1298
subst 1289 8 1285 1297 1299
mp 1286 1287 1300
+ 621 6
= 1302 1
s 19
s 1219
= 1305 1
s 20
s 1217
= 1308 1
+ 17 9
+ 73 917
= 1311 276
= 1 913
refl 869
law 1314
subst 1313 869 9 968 1315
refl 1310
law 1317
subst 1312 9 869 1316 1318
= 1 1311
addS 17 8
law 1321
subst 1320 1310 1307 1322 1318
subst 1309 1310 1280 1319 1323
= 1305 868
refl 1304
law 1326
subst 1325 19 20 93 1327
subst 1306 1307 1280 1324 1328
addS 18 1
law 1330
subst 1303 1304 1280 1329 1331
intro 1332
gen 1333
mp 1283 1301 1334
gen 1335
gen 1336
mp 24 1278 1337
intro 1338
+ 868 5
= 869 1340
imp 14 1341
all 1342
= 876 2
ind 14
= 882 1
+ 0 5
= 1 1347
refl 2
law 1349
subst 1348 2 1 1130 1350
subst 1346 1 2 1351 907
mp 1344 1345 1352
= 913 1
= 917 1
s 13
+ 6 17
= 1 1357
spec 11 1 93
spec 10 5 1359
refl 1340
law 1361
subst 1358 1340 1356 1360 1362
= 917 868
refl 9
law 1365
subst 1364 8 13 93 1366
subst 1355 1356 1340 1363 1367
subst 1354 9 1340 1368 968
intro 1369
gen 1370
mp 1343 1353 1371
gen 1372
mp 16 1339 1373
intro 1374
+ 6 868
s 869
= 1376 1377
imp 10 1378
all 1379
+ 868 0
s 876
= 1381 1382
ind 10
+ 6 0
= 1385 1
= 6 868
refl 868
law 1388
subst 1387 1 876 1294 1389
add0 868
law 1391
subst 1386 868 1382 1390 1392
mp 1383 1384 1393
+ 1054 6
= 1395 1
s 7
+ 1054 5
s 1398
= 1399 1
s 9
s 917
= 1402 868
refl 1401
law 1404
subst 1403 9 869 1316 1405
= 1399 868
refl 1397
law 1408
subst 1407 7 9 93 1409
subst 1400 1401 1377 1406 1410
addS 6 1
law 1412
subst 1396 1397 1377 1411 1413
intro 1414
gen 1415
mp 1380 1394 1416
gen 1417
mp 12 1375 1418
intro 1419
+ 0 868
= 1421 868
imp 3 1422
all 1423
+ 0 0
= 1425 0
ind 3
add0 0
law 1428
mp 1426 1427 1429
+ 0 6
= 1431 1
s 2
s 1347
= 1434 868
refl 1433
law 1436
subst 1435 2 1 93 1437
addS 0 1
law 1439
subst 1432 1433 868 1438 1440
intro 1441
gen 1442
mp 1424 1430 1443
mp 4 1420 1444"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (0 + ((n1 * n4) + (n0 * n5)))) = (n3 + (0 + ((n0 * n4) + (n1 * n5))))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (0 + ((n1 * n4) + (n0 * n5)))) = (n3 + (0 + ((n0 * n4) + (n1 * n5))))) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (0 + ((n1 * n4) + (n0 * n5)))) = (n3 + (0 + ((n0 * n4) + (n1 * n5))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (0 + ((n1 * n4) + (n0 * n5)))) = (n3 + (0 + ((n0 * n4) + (n1 * n5)))))))))))) :=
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
