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
v n2
+ 0 26
v n3
+ 1 28
+ 29 8
+ 27 30
+ 11 28
+ 12 26
+ 33 15
+ 32 34
= 31 35
imp 36 19
all 37
imp 38 19
imp 39 19
all 40
imp 41 19
imp 25 42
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
v n4
v n8
* 75 5
v n9
* 77 1
+ 76 78
+ 74 79
+ 73 80
v n6
v n5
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
+ 75 97
+ 83 74
v n10
* 100 1
+ 84 101
+ 99 102
+ 98 103
+ 73 74
+ 82 97
* 100 5
+ 107 78
+ 106 108
+ 105 109
= 104 110
imp 111 90
all 112
imp 113 90
imp 114 90
all 115
imp 116 90
+ 77 74
+ 82 83
v n11
* 120 1
+ 107 121
+ 119 122
+ 118 123
+ 75 83
* 120 5
+ 126 101
+ 105 127
+ 125 128
= 124 129
imp 130 90
all 131
imp 132 90
imp 133 90
all 134
imp 135 90
* 77 17
+ 137 101
+ 99 138
+ 98 139
* 100 17
+ 141 78
+ 106 142
+ 105 143
= 140 144
imp 145 90
all 146
imp 147 90
spec 134 5 96
+ 73 17
+ 74 97
+ 151 79
+ 150 152
+ 83 17
+ 154 86
+ 106 155
= 153 156
spec 146 1 96
* 81 45
* 88 0
+ 159 160
* 88 45
* 81 0
+ 162 163
= 161 164
+ 153 164
+ 156 164
= 166 167
+ 137 107
+ 99 169
+ 98 170
+ 171 1
+ 141 84
+ 106 173
+ 105 174
+ 175 1
= 172 176
= 171 175
imp 177 178
* 100 97
* 120 17
+ 180 181
+ 119 182
+ 118 183
+ 184 1
= 185 8
= 184 5
imp 186 187
all 188
spec 40 153 96
spec 189 156 190
spec 179 164 191
mp 168 192 96
intro 193
+ 82 173
+ 73 195
* 196 45
+ 83 169
+ 75 198
* 199 0
+ 197 200
+ 171 201
= 202 1
+ 156 161
+ 175 201
= 176 205
* 199 45
* 196 0
+ 207 208
= 1 209
refl 161
law 211
subst 210 161 164 96 212
refl 167
law 214
subst 206 164 161 213 215
* 1 75
* 1 77
* 5 75
* 5 77
+ 82 73
+ 83 221
+ 74 222
+ 97 223
+ 17 224
+ 220 225
+ 219 226
+ 218 227
+ 217 228
+ 175 209
= 1 230
= 230 1
+ 83 82
+ 97 233
+ 17 234
+ 220 235
+ 217 236
+ 74 73
+ 219 238
+ 218 239
+ 237 240
* 17 100
+ 74 221
+ 97 243
+ 242 244
+ 220 245
* 5 100
* 17 77
+ 83 75
+ 248 249
+ 247 250
+ 246 251
= 252 1
+ 236 240
+ 217 254
+ 245 251
+ 220 256
+ 220 1
= 257 258
= 256 1
+ 219 225
+ 218 261
+ 220 262
+ 73 75
+ 82 264
+ 83 265
+ 74 266
+ 97 267
+ 248 268
+ 247 269
+ 242 270
= 271 1
+ 220 261
+ 218 273
+ 242 269
+ 247 275
+ 247 1
= 276 277
+ 248 1
+ 242 279
+ 242 1
+ 248 281
= 280 282
* 97 120
+ 284 8
+ 284 1
+ 5 286
= 285 287
all 288
spec 34 220 96
spec 289 219 290
spec 283 225 291
refl 274
law 293
subst 278 273 227 292 294
+ 242 277
+ 247 281
= 296 297
spec 289 218 290
spec 298 261 299
subst 272 274 228 295 300
+ 235 240
+ 220 302
+ 244 251
+ 242 304
= 305 281
= 304 1
+ 219 224
+ 218 308
+ 17 309
+ 248 267
+ 247 311
+ 97 312
= 313 1
+ 17 308
+ 218 315
+ 97 311
+ 247 317
= 318 277
+ 97 279
+ 97 1
+ 248 321
= 320 322
+ 74 8
+ 74 1
+ 5 325
= 324 326
all 327
spec 34 17 96
spec 328 219 329
spec 323 224 330
refl 316
law 332
subst 319 315 261 331 333
+ 97 277
+ 247 321
= 335 336
spec 328 218 329
spec 337 308 338
subst 314 316 262 334 339
+ 234 240
+ 17 341
+ 243 251
+ 97 343
= 344 321
= 343 1
+ 219 223
+ 218 347
+ 97 348
+ 248 266
+ 247 350
+ 74 351
= 352 1
+ 97 347
+ 218 354
+ 74 350
+ 247 356
= 357 277
+ 74 279
+ 248 325
= 359 360
+ 83 8
+ 83 1
+ 5 363
= 362 364
all 365
spec 34 97 96
spec 366 219 367
spec 361 223 368
refl 355
law 370
subst 358 354 308 369 371
+ 74 277
+ 247 325
= 373 374
spec 366 218 367
spec 375 347 376
subst 353 355 309 372 377
+ 233 240
+ 97 379
+ 221 251
+ 74 381
= 382 325
= 381 1
+ 219 243
+ 218 385
+ 83 386
+ 83 264
+ 248 388
+ 247 389
+ 82 390
= 391 1
+ 83 385
+ 218 393
+ 82 389
+ 247 395
= 396 277
= 395 1
+ 83 243
+ 219 399
+ 82 388
+ 248 401
= 402 279
+ 82 363
+ 82 1
+ 83 405
= 404 406
+ 73 8
+ 73 1
+ 5 409
= 408 410
all 411
spec 34 83 96
spec 412 74 413
spec 407 221 414
refl 400
law 416
subst 403 399 223 415 417
+ 82 279
+ 248 405
= 419 420
spec 412 219 413
spec 421 243 422
subst 398 400 347 418 423
refl 394
law 425
subst 397 393 347 424 426
+ 82 277
+ 247 405
= 428 429
spec 412 218 413
spec 430 385 431
subst 392 394 348 427 432
+ 82 240
+ 83 434
+ 73 251
+ 82 436
= 437 405
= 436 1
+ 82 239
+ 218 440
+ 73 250
+ 247 442
= 443 277
= 442 1
+ 82 238
+ 219 446
+ 73 249
+ 248 448
= 449 279
+ 73 363
+ 83 409
= 451 452
+ 75 8
+ 75 1
+ 5 455
= 454 456
all 457
spec 34 82 96
spec 458 74 459
spec 453 73 460
refl 447
law 462
subst 450 446 243 461 463
+ 73 279
+ 248 409
= 465 466
spec 458 219 459
spec 467 238 468
subst 445 447 385 464 469
refl 441
law 471
subst 444 440 385 470 472
+ 73 277
+ 247 409
= 474 475
spec 458 218 459
spec 476 239 477
subst 439 441 386 473 478
refl 435
law 480
subst 438 434 386 479 481
+ 221 1
+ 82 409
= 483 484
+ 73 5
+ 486 1
= 487 408
all 488
spec 23 83 96
spec 489 82 490
spec 485 240 491
subst 384 435 387 482 492
subst 384 387 348 433 493
refl 380
law 495
subst 383 379 348 494 496
+ 243 1
+ 74 483
= 498 499
+ 83 5
+ 501 1
= 502 362
all 503
spec 23 97 96
spec 504 233 505
spec 500 240 506
subst 346 380 349 497 507
subst 346 349 309 378 508
refl 342
law 510
subst 345 341 309 509 511
+ 244 1
+ 97 498
= 513 514
+ 74 5
+ 516 1
= 517 324
all 518
spec 23 17 96
spec 519 234 520
spec 515 240 521
subst 307 342 310 512 522
subst 307 310 262 340 523
refl 303
law 525
subst 306 302 262 524 526
+ 245 1
+ 242 513
= 528 529
+ 284 5
+ 531 1
= 532 285
all 533
spec 23 220 96
spec 534 235 535
spec 530 240 536
subst 260 303 263 527 537
subst 260 263 228 301 538
refl 255
law 540
subst 259 254 228 539 541
+ 246 1
+ 220 528
= 543 544
+ 242 5
+ 546 1
+ 242 8
= 547 548
all 549
spec 23 217 96
spec 550 236 551
spec 545 240 552
subst 253 255 229 542 553
+ 237 161
+ 246 209
= 556 543
= 209 1
+ 240 0
add0 240
law 560
+ 240 160
+ 251 208
+ 251 1
= 563 564
= 208 1
+ 220 233
+ 217 567
* 568 0
mul0 568
law 570
* 1 0
= 208 572
= 196 1
+ 220 83
+ 217 575
+ 82 576
+ 242 82
+ 220 578
+ 73 579
= 580 1
+ 82 575
+ 217 582
+ 73 578
+ 220 584
= 585 258
= 584 1
+ 220 119
+ 73 82
+ 242 589
= 590 281
+ 1 73
= 409 592
spec 15 82 96
spec 593 83 594
refl 588
law 596
subst 591 119 233 595 597
+ 73 281
+ 242 409
= 599 600
spec 458 220 459
spec 601 83 602
subst 587 588 567 598 603
refl 583
law 605
subst 586 582 567 604 606
+ 73 258
+ 220 409
= 608 609
spec 458 217 459
spec 610 575 611
subst 581 583 568 607 612
= 196 409
= 195 1
+ 217 220
+ 83 616
+ 220 242
+ 82 618
= 619 1
+ 83 220
+ 217 621
+ 82 242
+ 220 623
= 624 258
+ 1 82
= 405 626
spec 15 83 96
spec 627 220 628
refl 622
law 630
subst 625 621 575 629 631
+ 82 258
+ 220 405
= 633 634
spec 412 217 413
spec 635 220 636
subst 620 622 576 632 637
= 195 405
= 173 1
+ 220 217
+ 1 242
= 281 642
spec 15 220 96
spec 643 217 644
+ 220 85
+ 242 84
= 647 281
= 78 218
spec 57 75 96
spec 649 1 650
refl 646
law 652
subst 648 85 217 651 653
+ 1 84
= 173 655
* 1 100
= 101 657
spec 57 77 96
spec 658 5 659
refl 86
law 661
subst 656 84 220 660 662
subst 640 646 641 654 663
subst 640 641 616 645 664
refl 87
law 666
subst 639 86 616 665 667
subst 615 617 576 638 668
refl 88
law 670
subst 614 87 576 669 671
subst 574 577 568 613 672
refl 160
law 674
subst 573 88 568 673 675
subst 566 569 0 571 676
refl 562
law 678
subst 565 160 0 677 679
+ 1 208
= 209 681
= 207 1
* 240 45
* 251 45
= 685 1
* 218 45
* 239 45
+ 687 688
* 247 45
* 250 45
+ 690 691
= 692 1
+ 218 688
+ 247 691
= 695 277
= 691 1
* 219 45
* 238 45
+ 698 699
* 248 45
* 249 45
+ 701 702
= 703 1
+ 219 699
+ 248 702
= 706 279
= 702 1
* 74 45
* 73 45
+ 709 710
* 83 45
* 75 45
+ 712 713
= 714 1
+ 74 710
+ 83 713
= 717 363
spec 47 73 96
refl 716
law 720
subst 718 710 73 719 721
+ 1 713
= 714 723
spec 47 74 96
refl 711
law 726
subst 724 709 74 725 727
subst 715 716 238 722 728
* 249 1
* 83 1
+ 731 85
= 730 732
+ 82 5
* 734 1
* 82 1
+ 736 50
= 735 737
all 738
spec 71 74 96
spec 739 73 740
spec 733 45 741
subst 708 711 238 729 742
refl 705
law 744
subst 707 699 238 743 745
+ 1 702
= 703 747
spec 47 219 96
refl 700
law 750
subst 748 698 219 749 751
subst 704 705 239 746 752
* 250 1
* 248 1
+ 755 730
= 754 756
* 97 100
+ 758 5
* 759 1
* 758 1
+ 761 50
= 760 762
all 763
spec 71 219 96
spec 764 238 765
spec 757 45 766
subst 697 700 239 753 767
refl 694
law 769
subst 696 688 239 768 770
+ 1 691
= 692 772
spec 47 218 96
refl 689
law 775
subst 773 687 218 774 776
subst 693 694 240 771 777
* 251 1
* 247 1
+ 780 754
= 779 781
* 17 120
+ 783 5
* 784 1
* 783 1
+ 786 50
= 785 787
all 788
spec 71 218 96
spec 789 239 790
spec 782 45 791
subst 686 689 240 778 792
= 207 46
= 199 1
+ 219 74
+ 218 796
+ 73 797
+ 248 83
+ 247 799
+ 75 800
= 801 1
+ 73 796
+ 218 803
+ 75 799
+ 247 805
= 806 277
= 805 1
+ 219 105
+ 248 125
= 810 279
+ 1 75
= 455 812
spec 15 73 96
spec 813 74 814
refl 809
law 816
subst 811 105 238 815 817
+ 75 279
+ 248 455
= 819 820
+ 77 8
+ 77 1
+ 5 823
= 822 824
all 825
spec 34 73 96
spec 826 219 827
spec 821 74 828
subst 808 809 239 818 829
refl 804
law 831
subst 807 803 239 830 832
+ 75 277
+ 247 455
= 834 835
spec 826 218 827
spec 836 796 837
subst 802 804 240 833 838
= 199 455
= 198 1
+ 218 219
+ 74 842
+ 247 248
+ 83 844
= 845 1
+ 74 219
+ 218 847
+ 83 248
+ 247 849
= 850 277
+ 1 83
= 363 852
spec 15 74 96
spec 853 219 854
refl 848
law 856
subst 851 847 796 855 857
+ 83 277
+ 247 363
= 859 860
+ 82 8
+ 5 405
= 862 863
all 864
spec 34 74 96
spec 865 218 866
spec 861 219 867
subst 846 848 797 858 868
= 198 363
= 169 1
+ 219 218
+ 1 248
= 279 873
spec 15 219 96
spec 874 218 875
+ 219 78
+ 248 107
= 878 279
spec 658 1 659
refl 877
law 881
subst 879 78 218 880 882
+ 1 107
= 169 884
spec 649 5 650
refl 79
law 887
subst 885 76 219 886 888
subst 871 877 872 883 889
subst 871 872 842 876 890
refl 80
law 892
subst 870 79 842 891 893
subst 841 843 797 869 894
refl 81
law 896
subst 840 80 797 895 897
subst 795 798 240 839 898
refl 159
law 900
subst 794 81 240 899 901
subst 683 684 240 793 902
subst 682 159 240 903 212
subst 558 562 559 680 904
subst 558 559 240 561 905
refl 555
law 907
subst 557 161 240 906 908
+ 1 209
= 230 910
= 175 1
+ 97 82
+ 17 83
+ 220 914
+ 217 915
+ 913 916
+ 242 913
+ 220 918
+ 238 919
= 920 1
+ 17 233
+ 220 922
+ 217 923
+ 97 924
+ 97 221
+ 242 926
+ 220 927
+ 74 928
= 929 1
+ 97 923
+ 217 931
+ 74 927
+ 220 933
= 934 258
= 933 1
+ 97 922
+ 220 937
+ 74 926
+ 242 939
= 940 281
+ 74 321
+ 97 325
= 942 943
spec 366 17 367
spec 944 233 945
refl 938
law 947
subst 941 937 235 946 948
+ 74 281
+ 242 325
= 950 951
spec 366 220 367
spec 952 922 953
subst 936 938 236 949 954
refl 932
law 956
subst 935 931 236 955 957
+ 74 258
+ 220 325
= 959 960
spec 366 217 367
spec 961 923 962
subst 930 932 237 958 963
+ 82 916
+ 97 965
+ 73 919
+ 74 967
= 968 325
= 967 1
+ 82 915
+ 217 971
+ 73 918
+ 220 973
= 974 258
= 973 1
+ 82 914
+ 220 977
+ 73 913
+ 242 979
= 980 281
= 979 1
+ 17 119
+ 97 589
= 984 321
refl 983
law 986
subst 985 119 233 595 987
+ 73 321
+ 97 409
= 989 990
spec 458 17 459
spec 991 83 992
subst 982 983 922 988 993
refl 978
law 995
subst 981 977 922 994 996
spec 601 914 602
subst 976 978 923 997 998
refl 972
law 1000
subst 975 971 923 999 1001
spec 610 915 611
subst 970 972 924 1002 1003
refl 966
law 1005
subst 969 965 924 1004 1006
+ 238 1
+ 74 409
= 1008 1009
spec 504 82 505
spec 1010 916 1011
subst 921 966 925 1007 1012
subst 921 925 237 964 1013
+ 913 155
+ 238 174
= 1016 1008
= 174 1
+ 914 616
+ 913 618
= 1020 1
+ 17 576
+ 97 579
= 1023 1
+ 17 575
+ 217 1025
+ 97 578
+ 220 1027
= 1028 258
+ 97 281
+ 242 321
= 1030 1031
spec 328 220 329
spec 1032 83 1033
refl 1026
law 1035
subst 1029 1025 915 1034 1036
+ 97 258
+ 220 321
= 1038 1039
spec 328 217 329
spec 1040 575 1041
subst 1024 1026 916 1037 1042
+ 17 617
+ 97 619
= 1045 321
refl 1044
law 1047
subst 1046 617 576 638 1048
+ 913 1
+ 97 405
= 1050 1051
spec 519 83 520
spec 1052 616 1053
subst 1021 1044 1022 1049 1054
subst 1021 1022 916 1043 1055
+ 914 86
+ 913 173
= 1058 1050
refl 1057
law 1060
subst 1059 86 616 665 1061
+ 1 173
= 174 1063
spec 627 17 628
refl 155
law 1066
subst 1064 154 914 1065 1067
subst 1018 1057 1019 1062 1068
subst 1018 1019 916 1056 1069
refl 1015
law 1071
subst 1017 155 916 1070 1072
+ 1 174
= 175 1074
spec 593 97 594
refl 156
law 1077
subst 1075 106 913 1076 1078
subst 912 1015 917 1073 1079
subst 912 917 237 1014 1080
refl 204
law 1082
subst 911 156 237 1081 1083
subst 232 555 241 909 1084
subst 232 241 229 554 1085
subst 231 204 229 1086 1083
+ 97 238
+ 17 1088
+ 219 1089
+ 218 1090
+ 1091 568
+ 74 249
+ 97 1093
+ 248 1094
+ 247 1095
+ 242 221
+ 220 1097
+ 1096 1098
= 1099 1
+ 217 227
+ 218 1101
+ 247 258
+ 220 277
= 1103 1104
+ 783 8
+ 783 1
+ 5 1107
= 1106 1108
all 1109
spec 34 218 96
spec 1110 217 1111
spec 1105 227 1112
+ 1090 568
+ 218 1114
+ 1095 1098
+ 247 1116
= 1117 277
= 1116 1
+ 217 226
+ 219 1120
+ 248 258
+ 220 279
= 1122 1123
+ 758 8
+ 758 1
+ 5 1126
= 1125 1127
all 1128
spec 34 219 96
spec 1129 217 1130
spec 1124 226 1131
+ 1089 568
+ 219 1133
+ 1094 1098
+ 248 1135
= 1136 279
= 1135 1
+ 220 224
+ 217 1139
+ 17 1140
+ 242 267
+ 220 1142
+ 97 1143
= 1144 1
+ 17 1139
+ 217 1146
+ 97 1142
+ 220 1148
= 1149 258
spec 1032 224 1033
refl 1147
law 1152
subst 1150 1146 226 1151 1153
spec 1040 1139 1041
subst 1145 1147 1120 1154 1155
+ 1088 568
+ 17 1157
+ 1093 1098
+ 97 1159
= 1160 321
= 1159 1
+ 220 223
+ 217 1163
+ 97 1164
+ 242 266
+ 220 1166
+ 74 1167
= 1168 1
+ 97 1163
+ 217 1170
+ 74 1166
+ 220 1172
= 1173 258
spec 952 223 953
refl 1171
law 1176
subst 1174 1170 1139 1175 1177
spec 961 1163 962
subst 1169 1171 1140 1178 1179
+ 238 568
+ 97 1181
+ 249 1098
+ 74 1183
= 1184 325
= 1183 1
+ 220 222
+ 217 1187
+ 74 1188
+ 242 265
+ 220 1190
+ 83 1191
= 1192 1
+ 74 1187
+ 217 1194
+ 83 1190
+ 220 1196
= 1197 258
+ 83 281
+ 242 363
= 1199 1200
spec 865 220 866
spec 1201 222 1202
refl 1195
law 1204
subst 1198 1194 1163 1203 1205
+ 83 258
+ 220 363
= 1207 1208
spec 865 217 866
spec 1209 1187 1210
subst 1193 1195 1164 1206 1211
+ 73 568
+ 74 1213
+ 75 1098
+ 83 1215
= 1216 363
= 1215 1
+ 73 567
+ 217 1219
+ 75 1097
+ 220 1221
= 1222 258
= 1221 1
+ 73 233
+ 220 1225
+ 75 221
+ 242 1227
= 1228 281
= 1227 1
+ 83 589
+ 75 73
+ 82 1232
= 1233 405
spec 813 82 814
refl 1231
law 1236
subst 1234 589 221 1235 1237
+ 75 405
+ 82 455
= 1239 1240
spec 826 83 827
spec 1241 82 1242
subst 1230 1231 222 1238 1243
refl 1226
law 1245
subst 1229 1225 222 1244 1246
+ 75 281
+ 242 455
= 1248 1249
spec 826 220 827
spec 1250 233 1251
subst 1224 1226 1187 1247 1252
refl 1220
law 1254
subst 1223 1219 1187 1253 1255
+ 75 258
+ 220 455
= 1257 1258
spec 826 217 827
spec 1259 567 1260
subst 1218 1220 1188 1256 1261
refl 1214
law 1263
subst 1217 1213 1188 1262 1264
+ 249 1
+ 83 455
= 1266 1267
+ 734 1
= 1269 862
all 1270
spec 23 74 96
spec 1271 73 1272
spec 1268 568 1273
subst 1186 1214 1189 1265 1274
subst 1186 1189 1164 1212 1275
refl 1182
law 1277
subst 1185 1181 1164 1276 1278
+ 1093 1
+ 74 1266
= 1280 1281
spec 504 238 505
spec 1282 568 1283
subst 1162 1182 1165 1279 1284
subst 1162 1165 1140 1180 1285
refl 1158
law 1287
subst 1161 1157 1140 1286 1288
+ 1094 1
+ 97 1280
= 1290 1291
spec 519 1088 520
spec 1292 568 1293
subst 1138 1158 1141 1289 1294
subst 1138 1141 1120 1156 1295
refl 1134
law 1297
subst 1137 1133 1120 1296 1298
+ 1095 1
+ 248 1290
= 1300 1301
+ 759 1
= 1303 1125
all 1304
spec 23 219 96
spec 1305 1089 1306
spec 1302 568 1307
subst 1119 1134 1121 1299 1308
subst 1119 1121 1101 1132 1309
refl 1115
law 1311
subst 1118 1114 1101 1310 1312
+ 1096 1
+ 247 1300
= 1314 1315
+ 784 1
= 1317 1106
all 1318
spec 23 218 96
spec 1319 1090 1320
spec 1316 568 1321
subst 1100 1115 1102 1313 1322
subst 1100 1102 229 1113 1323
+ 1091 164
+ 1096 201
= 1326 1314
= 201 1
+ 568 0
add0 568
law 1330
+ 568 163
+ 1098 200
+ 1098 1
= 1333 1334
= 200 1
* 240 0
mul0 240
law 1338
= 200 572
refl 163
law 1341
subst 1340 81 240 899 1342
subst 1336 1337 0 1339 1343
refl 1332
law 1345
subst 1335 163 0 1344 1346
+ 1 200
= 201 1348
= 197 1
* 568 45
* 1098 45
= 1352 1
* 217 45
* 567 45
+ 1354 1355
* 220 45
* 1097 45
+ 1357 1358
= 1359 1
+ 217 1355
+ 220 1358
= 1362 258
= 1358 1
* 233 45
+ 1357 1365
* 242 45
* 221 45
+ 1367 1368
= 1369 1
+ 220 1365
+ 242 1368
= 1372 281
= 1368 1
* 82 45
+ 712 1375
+ 1375 710
= 1377 1
+ 83 1375
+ 82 710
= 1380 405
spec 47 82 96
refl 1379
law 1383
subst 1381 1375 82 1382 1384
+ 1 710
= 1377 1386
spec 47 83 96
refl 1376
law 1389
subst 1387 712 83 1388 1390
subst 1378 1379 233 1385 1391
* 221 1
* 73 1
+ 736 1394
= 1393 1395
* 486 1
+ 1394 50
= 1397 1398
all 1399
spec 71 83 96
spec 1400 82 1401
spec 1396 45 1402
subst 1374 1376 233 1392 1403
refl 1371
law 1405
subst 1373 1365 233 1404 1406
+ 1 1368
= 1369 1408
spec 47 220 96
refl 1366
law 1411
subst 1409 1357 220 1410 1412
subst 1370 1371 567 1407 1413
* 1097 1
* 242 1
+ 1416 1393
= 1415 1417
* 531 1
* 284 1
+ 1420 50
= 1419 1421
all 1422
spec 71 220 96
spec 1423 233 1424
spec 1418 45 1425
subst 1364 1366 567 1414 1426
refl 1361
law 1428
subst 1363 1355 567 1427 1429
+ 1 1358
= 1359 1431
spec 47 217 96
refl 1356
law 1434
subst 1432 1354 217 1433 1435
subst 1360 1361 568 1430 1436
* 1098 1
* 220 1
+ 1439 1415
= 1438 1440
* 546 1
+ 1416 50
= 1442 1443
all 1444
spec 71 217 96
spec 1445 567 1446
spec 1441 45 1447
subst 1353 1356 568 1437 1448
= 197 46
refl 162
law 1451
subst 1450 88 568 673 1452
subst 1350 1351 568 1449 1453
refl 164
law 1455
subst 1349 162 568 1454 1456
subst 1328 1332 1329 1347 1457
subst 1328 1329 568 1331 1458
refl 1325
law 1460
subst 1327 164 568 1459 1461
+ 1 201
= 202 1463
= 171 1
+ 17 73
+ 97 74
+ 219 1467
+ 218 1468
+ 1466 1469
+ 97 75
+ 74 83
+ 248 1472
+ 247 1473
+ 1471 1474
= 1475 1
+ 219 1088
+ 218 1477
+ 17 1478
+ 248 1093
+ 247 1480
+ 97 1481
= 1482 1
+ 17 1477
+ 218 1484
+ 97 1480
+ 247 1486
= 1487 277
spec 323 1088 330
refl 1485
law 1490
subst 1488 1484 1090 1489 1491
spec 337 1477 338
subst 1483 1485 1091 1492 1493
+ 73 1469
+ 17 1495
+ 75 1474
+ 97 1497
= 1498 321
= 1497 1
+ 73 1468
+ 218 1501
+ 75 1473
+ 247 1503
= 1504 277
= 1503 1
+ 73 1467
+ 219 1507
+ 75 1472
+ 248 1509
= 1510 279
= 1509 1
+ 97 105
+ 74 125
= 1514 325
refl 1513
law 1516
subst 1515 105 238 815 1517
+ 75 325
+ 74 455
= 1519 1520
spec 826 97 827
spec 1521 74 1522
subst 1512 1513 1088 1518 1523
refl 1508
law 1525
subst 1511 1507 1088 1524 1526
spec 821 1467 828
subst 1506 1508 1477 1527 1528
refl 1502
law 1530
subst 1505 1501 1477 1529 1531
spec 836 1468 837
subst 1500 1502 1478 1532 1533
refl 1496
law 1535
subst 1499 1495 1478 1534 1536
+ 1471 1
+ 97 455
= 1538 1539
spec 519 73 520
spec 1540 1469 1541
subst 1476 1496 1479 1537 1542
subst 1476 1479 1091 1494 1543
+ 1466 152
+ 1471 170
= 1546 1538
= 170 1
+ 1467 842
+ 1472 844
= 1550 1
+ 97 797
+ 74 800
= 1553 1
+ 97 796
+ 218 1555
+ 74 799
+ 247 1557
= 1558 277
spec 361 74 368
refl 1556
law 1561
subst 1559 1555 1468 1560 1562
spec 375 796 376
subst 1554 1556 1469 1563 1564
+ 97 843
+ 74 845
= 1567 325
refl 1566
law 1569
subst 1568 843 797 869 1570
+ 1472 1
+ 74 363
= 1572 1573
spec 504 74 505
spec 1574 842 1575
subst 1551 1566 1552 1571 1576
subst 1551 1552 1469 1565 1577
+ 1467 79
+ 1472 169
= 1580 1572
refl 1579
law 1582
subst 1581 79 842 891 1583
+ 1 169
= 170 1585
spec 853 97 854
refl 152
law 1588
subst 1586 151 1467 1587 1589
subst 1548 1579 1549 1584 1590
subst 1548 1549 1469 1578 1591
refl 1545
law 1593
subst 1547 152 1469 1592 1594
+ 1 170
= 171 1596
spec 813 17 814
refl 153
law 1599
subst 1597 150 1466 1598 1600
subst 1465 1545 1470 1595 1601
subst 1465 1470 1091 1544 1602
refl 166
law 1604
subst 1464 153 1091 1603 1605
subst 203 1325 1092 1462 1606
subst 203 1092 229 1324 1607
subst 203 229 204 1087 1608
subst 203 204 167 216 1609
mp 168 194 1610
intro 1611
+ 46 208
+ 197 572
= 1613 1614
= 1 199
subst 1616 81 88 96 897
+ 162 160
refl 1618
law 1619
subst 1615 88 81 1617 1620
mp 165 1612 1621
mp 157 158 1622
intro 1623
mp 148 149 1624
intro 1625
mp 136 96 1626
intro 1627
gen 1628
mp 92 96 1629
intro 1630
dne 1631
mp 117 96 1632
intro 1633
gen 1634
mp 95 96 1635
intro 1636
dne 1637
intro 1638
gen 1639
gen 1640
gen 1641
gen 1642
gen 1643
gen 1644
gen 1645
gen 1646
intro 1647
+ 97 17
* 1649 5
= 1650 1
* 1 18
* 5 1649
= 1653 1
* 1 17
+ 1655 55
* 5 97
* 5 17
+ 1657 1658
= 1659 1
+ 61 55
* 97 5
+ 1662 1658
+ 1662 1
= 1663 1664
spec 57 1 96
spec 56 5 1666
refl 1661
law 1668
subst 1665 55 50 1667 1669
+ 1 1658
= 1659 1671
spec 56 17 1666
refl 1656
law 1674
subst 1672 1655 61 1673 1675
subst 1660 1661 68 1670 1676
* 5 321
+ 1657 50
= 1678 1679
spec 65 1 96
spec 64 17 1681
spec 1680 5 1682
subst 1654 1656 68 1677 1683
* 1649 1
* 1 1649
= 1685 1686
spec 57 18 96
spec 1687 1 1688
subst 1651 1652 68 1684 1689
gen 1690
gen 1691
gen 1692
mp 72 1648 1693
intro 1694
s 1
+ 5 1696
* 17 1697
* 17 1696
+ 60 1699
= 1698 1700
imp 63 1701
all 1702
+ 1 0
* 5 1704
* 5 0
+ 50 1706
= 1705 1707
ind 63
+ 5 0
* 17 1710
= 1711 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 1715 1716
* 17 0
= 1 1718
mul0 5
law 1720
refl 1706
law 1722
subst 1719 1706 0 1721 1723
refl 1714
law 1725
subst 1717 0 1706 1724 1726
= 1 1715
add0 50
law 1729
subst 1728 1714 50 1730 1726
subst 1713 1714 1707 1727 1731
= 1711 61
add0 1
law 1734
refl 1705
law 1736
subst 1733 1704 1 1735 1737
subst 1712 50 1707 1732 1738
mp 1708 1709 1739
+ 17 6
* 97 1741
= 1742 1
* 17 9
s 18
* 97 1745
= 1746 1
+ 59 17
* 97 18
+ 1749 97
= 1750 1
+ 62 17
* 97 17
+ 1753 1662
+ 1754 97
= 1755 1
+ 61 17
+ 60 1757
+ 1662 97
+ 1753 1759
+ 1753 1
= 1760 1761
* 97 6
= 1 1763
mulS 17 1
law 1765
refl 1699
law 1767
subst 1764 1699 1757 1766 1768
refl 1758
law 1770
subst 1762 1757 1699 1769 1771
+ 1754 1
+ 1753 1664
= 1773 1774
* 74 97
+ 1776 5
+ 1777 1
+ 1776 8
= 1778 1779
all 1780
spec 23 60 96
spec 1781 61 1782
spec 1775 17 1783
subst 1756 1758 1700 1772 1784
+ 1 97
= 1750 1786
refl 1748
law 1788
subst 1787 59 62 96 1789
subst 1751 1752 1700 1785 1790
mulS 17 8
law 1792
subst 1747 1748 1700 1791 1793
* 97 1
= 1742 1795
addS 5 1
law 1797
refl 1698
law 1799
subst 1796 1697 9 1798 1800
subst 1743 1744 1700 1794 1801
intro 1802
gen 1803
mp 1703 1740 1804
gen 1805
gen 1806
mp 66 1695 1807
intro 1808
* 5 1696
* 1696 5
= 1810 1811
imp 56 1812
all 1813
= 572 42
ind 56
= 1706 1
* 0 5
= 1 1818
spec 43 1 96
refl 42
law 1821
subst 1819 42 0 1820 1822
mul0 1
law 1824
subst 1817 0 42 1823 1825
mp 1815 1816 1826
* 17 6
= 1828 1
+ 50 5
+ 60 17
= 1831 1
+ 55 5
* 6 17
= 1 1834
spec 53 1 96
spec 52 5 1836
refl 1811
law 1838
subst 1835 1811 1833 1837 1839
+ 1 17
= 1831 1841
refl 1830
law 1843
subst 1842 50 55 96 1844
subst 1832 1833 1811 1840 1845
mulS 5 1
law 1847
subst 1829 1830 1811 1846 1848
intro 1849
gen 1850
mp 1814 1827 1851
gen 1852
mp 58 1809 1853
intro 1854
* 6 1696
+ 1810 1696
= 1856 1857
imp 52 1858
all 1859
* 1696 0
+ 572 0
= 1861 1862
ind 52
* 6 0
= 1865 1
= 0 1
+ 1706 0
= 1 1868
add0 572
law 1870
refl 1862
law 1872
subst 1869 1862 572 1871 1873
= 1 1706
refl 572
law 1876
subst 1875 572 0 1825 1877
subst 1867 572 1862 1874 1878
mul0 1696
law 1880
subst 1866 0 1862 1879 1881
mp 1863 1864 1882
s 17
* 1884 6
= 1885 1
+ 49 6
* 1884 5
+ 1888 1884
= 1889 1
+ 51 6
+ 60 5
+ 1892 1884
= 1893 1
+ 51 5
s 1895
+ 1892 17
s 1897
= 1898 1
+ 1830 1
s 1900
+ 1831 5
s 1902
= 1903 1
+ 1830 1696
+ 1831 6
+ 1 6
= 1906 1907
= 1 1828
refl 1810
law 1910
subst 1909 1810 1830 1848 1911
refl 1905
law 1913
subst 1908 1830 1810 1912 1914
= 1 1906
addS 1830 1
law 1917
subst 1916 1905 1901 1918 1914
subst 1904 1905 1857 1915 1919
= 1898 1696
+ 1892 1
+ 1716 5
= 1922 1923
+ 1753 5
+ 1925 1
+ 1761 5
= 1926 1927
all 1928
spec 29 50 96
spec 1929 1 1930
spec 1924 5 1931
refl 1896
law 1933
subst 1921 1895 1900 1932 1934
subst 1899 1901 1857 1920 1935
addS 51 5
law 1937
subst 1894 1896 1857 1936 1938
+ 1 1884
= 1889 1940
refl 1887
law 1942
subst 1941 49 51 96 1943
subst 1890 1891 1857 1939 1944
mulS 6 1
law 1946
subst 1886 1887 1857 1945 1947
intro 1948
gen 1949
mp 1860 1883 1950
gen 1951
mp 54 1855 1952
intro 1953
* 5 45
= 1955 1
+ 572 1
+ 1706 5
= 1958 1
spec 3 1 96
= 1958 13
refl 1957
law 1962
subst 1961 572 0 1825 1963
subst 1959 2 1 1960 1964
mulS 1 0
law 1966
subst 1956 1957 1 1965 1967
gen 1968
mp 48 1954 1969
intro 1970
* 0 1696
= 1972 0
imp 43 1973
all 1974
* 0 0
= 1976 0
ind 43
mul0 0
law 1979
mp 1977 1978 1980
* 0 6
= 1982 1
+ 42 0
+ 1818 0
= 1985 1
add0 42
law 1987
subst 1986 42 0 96 1988
mulS 0 1
law 1990
subst 1983 1984 0 1989 1991
intro 1992
gen 1993
mp 1975 1981 1994
mp 44 1971 1995
intro 1996
+ 17 1696
= 1998 1697
imp 1999 37
imp 38 2000
all 2001
= 1710 1704
= 5 1
imp 2003 2004
ind 38
= 17 1
+ 17 0
= 2008 1
subst 2009 1704 1 1735 96
= 1 2008
add0 5
law 2012
refl 1710
law 2014
subst 2011 1710 5 2013 2015
subst 2007 1710 1 2010 2016
intro 2017
mp 2005 2006 2018
s 25
= 2020 9
inj 25 8
law 2022
+ 97 5
s 2024
= 2025 1
+ 97 6
= 2027 1
subst 2028 1697 9 1798 96
= 1 2027
addS 17 1
law 2031
refl 1998
law 2033
subst 2030 1998 2020 2032 2034
subst 2026 1998 9 2029 2035
mp 2021 2023 2036
mp 36 96 2037
intro 2038
intro 2039
gen 2040
mp 2002 2019 2041
gen 2042
gen 2043
mp 41 1997 2044
intro 2045
+ 97 18
= 2047 1
+ 1649 5
= 2049 1
+ 5 17
+ 2051 1
+ 17 97
+ 2053 1
+ 17 321
= 2054 2055
+ 2024 1
+ 97 8
= 2057 2058
all 2059
spec 23 5 96
spec 2060 17 2061
spec 2056 1 2062
= 2049 13
= 321 1786
spec 15 17 96
spec 2065 5 2066
refl 19
law 2068
subst 2064 18 2051 2067 2069
subst 2050 2052 31 2063 2070
= 1 2049
+ 1649 1
+ 97 25
= 2073 2074
spec 519 5 520
spec 2075 1 2076
subst 2072 19 20 2077 2069
subst 2048 19 31 2071 2078
gen 2079
gen 2080
gen 2081
mp 35 2046 2082
intro 2083
+ 17 13
+ 2024 17
= 1 2086
spec 519 1 520
spec 2059 5 2088
refl 26
law 2090
subst 2087 26 2085 2089 2091
= 2047 321
= 25 1841
spec 15 5 96
spec 2094 1 2095
refl 20
law 2097
subst 2093 8 13 2096 2098
subst 2048 2085 26 2092 2099
subst 2050 20 26 2100 2077
gen 2101
gen 2102
gen 2103
mp 30 2084 2104
intro 2105
+ 18 1696
+ 17 1697
= 2107 2108
imp 21 2109
all 2110
+ 8 0
+ 5 1704
= 2112 2113
ind 21
+ 18 0
= 2116 1
= 18 25
= 1 1710
refl 1704
law 2120
subst 2119 1704 1 1735 2121
refl 8
law 2123
subst 2118 1 1704 2122 2124
add0 8
law 2126
subst 2117 8 2113 2125 2127
mp 2114 2115 2128
+ 1649 6
= 2130 1
s 19
s 2049
= 2133 1
s 20
s 2047
= 2136 1
+ 17 9
+ 97 1745
= 2139 321
= 1 1741
refl 1697
law 2142
subst 2141 1697 9 1798 2143
refl 2138
law 2145
subst 2140 9 1697 2144 2146
= 1 2139
addS 17 8
law 2149
subst 2148 2138 2135 2150 2146
subst 2137 2138 2108 2147 2151
= 2133 1696
refl 2132
law 2154
subst 2153 19 20 96 2155
subst 2134 2135 2108 2152 2156
addS 18 1
law 2158
subst 2131 2132 2108 2157 2159
intro 2160
gen 2161
mp 2111 2129 2162
gen 2163
gen 2164
mp 24 2106 2165
intro 2166
+ 1696 5
= 1697 2168
imp 14 2169
all 2170
= 1704 2
ind 14
= 1710 1
+ 0 5
= 1 2175
refl 2
law 2177
subst 2176 2 1 1960 2178
subst 2174 1 2 2179 1735
mp 2172 2173 2180
= 1741 1
= 1745 1
s 13
+ 6 17
= 1 2185
spec 11 1 96
spec 10 5 2187
refl 2168
law 2189
subst 2186 2168 2184 2188 2190
= 1745 1696
refl 9
law 2193
subst 2192 8 13 96 2194
subst 2183 2184 2168 2191 2195
subst 2182 9 2168 2196 1798
intro 2197
gen 2198
mp 2171 2181 2199
gen 2200
mp 16 2167 2201
intro 2202
+ 6 1696
s 1697
= 2204 2205
imp 10 2206
all 2207
+ 1696 0
s 1704
= 2209 2210
ind 10
+ 6 0
= 2213 1
= 6 1696
refl 1696
law 2216
subst 2215 1 1704 2122 2217
add0 1696
law 2219
subst 2214 1696 2210 2218 2220
mp 2211 2212 2221
+ 1884 6
= 2223 1
s 7
+ 1884 5
s 2226
= 2227 1
s 9
s 1745
= 2230 1696
refl 2229
law 2232
subst 2231 9 1697 2144 2233
= 2227 1696
refl 2225
law 2236
subst 2235 7 9 96 2237
subst 2228 2229 2205 2234 2238
addS 6 1
law 2240
subst 2224 2225 2205 2239 2241
intro 2242
gen 2243
mp 2208 2222 2244
gen 2245
mp 12 2203 2246
intro 2247
+ 0 1696
= 2249 1696
imp 3 2250
all 2251
+ 0 0
= 2253 0
ind 3
add0 0
law 2256
mp 2254 2255 2257
+ 0 6
= 2259 1
s 2
s 2175
= 2262 1696
refl 2261
law 2264
subst 2263 2 1 96 2265
addS 0 1
law 2267
subst 2260 2261 1696 2266 2268
intro 2269
gen 2270
mp 2252 2258 2271
mp 4 2248 2272"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((n2 + n7) + ((n5 + n6) + ((n1 * n8) + (n0 * n9)))) = ((n3 + n6) + ((n4 + n7) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (((n2 + n7) + ((n5 + n6) + ((n1 * n8) + (n0 * n9)))) = ((n3 + n6) + ((n4 + n7) + ((n0 * n8) + (n1 * n9)))))))))))))))) :=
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
