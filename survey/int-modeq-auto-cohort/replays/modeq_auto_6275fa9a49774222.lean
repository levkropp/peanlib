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
z
+ 26 8
+ 0 27
+ 26 15
+ 11 29
= 28 30
imp 31 19
all 32
imp 33 19
imp 34 19
all 35
imp 36 19
+ 12 27
+ 1 29
= 38 39
imp 40 19
all 41
imp 42 19
imp 43 19
all 44
imp 45 19
imp 37 46
imp 46 37
imp 48 19
imp 47 49
imp 50 19
imp 25 51
all 52
all 53
all 54
all 55
all 56
all 57"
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
hyp
v n8
* 96 1
+ 83 97
+ 0 98
+ 74 99
* 96 5
+ 101 77
+ 0 102
+ 73 103
= 100 104
imp 105 89
all 106
imp 107 89
imp 108 89
all 109
imp 110 89
+ 81 99
+ 82 103
= 112 113
imp 114 89
all 115
imp 116 89
imp 117 89
all 118
imp 119 89
imp 111 120
imp 120 111
imp 122 89
imp 121 123
imp 124 89
v n9
* 126 1
+ 101 127
+ 0 128
+ 76 129
* 126 5
+ 131 97
+ 0 132
+ 74 133
= 130 134
imp 135 89
all 136
imp 137 89
imp 138 89
all 139
imp 140 89
+ 73 129
+ 81 133
= 142 143
imp 144 89
all 145
imp 146 89
imp 147 89
all 148
imp 149 89
imp 141 150
imp 150 141
imp 152 89
imp 151 153
imp 154 89
v n10
* 156 1
+ 131 157
+ 0 158
+ 74 159
* 156 5
+ 161 127
+ 0 162
+ 73 163
= 160 164
imp 165 89
all 166
imp 167 89
imp 168 89
all 169
imp 170 89
v n11
* 172 1
+ 161 173
+ 0 174
+ 76 175
* 172 5
+ 177 157
+ 0 178
+ 74 179
= 176 180
imp 181 89
all 182
imp 183 89
imp 184 89
all 185
imp 186 89
+ 17 82
* 126 188
+ 189 157
+ 0 190
+ 74 191
* 156 188
+ 193 127
+ 0 194
+ 73 195
= 192 196
imp 197 89
all 198
imp 199 89
+ 5 17
spec 185 201 95
* 96 201
+ 82 1
* 126 204
+ 203 205
+ 0 206
+ 73 207
* 126 201
* 96 204
+ 209 210
+ 0 211
+ 81 212
= 208 213
spec 198 204 95
* 96 82
* 126 17
+ 216 217
+ 81 218
+ 76 219
* 220 0
* 126 82
* 96 17
+ 222 223
+ 73 224
+ 74 225
* 226 45
+ 221 227
* 130 45
* 134 0
+ 229 230
+ 228 231
* 226 0
* 220 45
+ 233 234
* 134 45
* 130 0
+ 236 237
+ 235 238
= 232 239
+ 208 239
+ 213 239
= 241 242
+ 81 5
* 156 244
+ 189 245
+ 0 246
+ 74 247
+ 248 1
* 126 244
+ 193 250
+ 0 251
+ 73 252
+ 253 1
= 249 254
= 248 253
imp 255 256
+ 82 81
* 156 258
+ 73 17
* 172 260
+ 259 261
+ 0 262
+ 76 263
+ 264 1
= 265 8
= 264 5
imp 266 267
all 268
spec 40 208 95
spec 269 213 270
spec 257 239 271
mp 243 272 95
intro 273
* 156 81
+ 275 222
+ 74 276
+ 76 277
* 278 0
* 126 81
* 156 82
+ 280 281
+ 73 282
+ 96 283
* 284 45
+ 279 285
* 156 17
+ 287 131
+ 0 288
+ 76 289
* 290 45
+ 217 161
+ 0 292
+ 96 293
* 294 0
+ 291 295
+ 286 296
+ 248 297
= 298 1
+ 213 232
+ 253 297
= 254 301
* 284 0
* 278 45
+ 303 304
* 294 45
* 290 0
+ 306 307
+ 305 308
= 1 309
refl 232
law 311
subst 310 232 239 95 312
refl 242
law 314
subst 302 239 232 313 315
* 1 96
* 1 126
* 5 96
* 5 126
* 17 96
* 17 126
* 82 96
* 82 126
+ 74 76
+ 73 325
+ 81 326
+ 324 327
+ 323 328
+ 322 329
+ 321 330
+ 320 331
+ 319 332
+ 318 333
+ 317 334
+ 253 309
= 1 336
= 336 1
+ 323 81
+ 322 339
+ 320 340
+ 317 341
+ 324 326
+ 321 343
+ 319 344
+ 318 345
+ 342 346
* 17 156
* 82 156
* 81 126
+ 350 73
+ 349 351
+ 348 352
+ 320 353
* 5 156
* 81 156
+ 76 96
+ 74 357
+ 356 358
+ 324 359
+ 322 360
+ 355 361
+ 354 362
= 363 1
+ 341 346
+ 317 365
+ 353 362
+ 320 367
+ 320 1
= 368 369
= 367 1
+ 319 331
+ 318 372
+ 320 373
+ 73 358
+ 356 375
+ 350 376
+ 349 377
+ 324 378
+ 322 379
+ 355 380
+ 348 381
= 382 1
+ 320 372
+ 318 384
+ 348 380
+ 355 386
+ 355 1
= 387 388
+ 322 1
+ 348 390
+ 348 1
+ 322 392
= 391 393
* 82 172
+ 395 8
+ 395 1
+ 5 397
= 396 398
all 399
spec 34 320 95
spec 400 319 401
spec 394 331 402
refl 385
law 404
subst 389 384 333 403 405
+ 348 388
+ 355 392
= 407 408
spec 400 318 401
spec 409 372 410
subst 383 385 334 406 411
+ 340 346
+ 320 413
+ 352 362
+ 348 415
= 416 392
= 415 1
+ 321 329
+ 319 419
+ 318 420
+ 322 421
+ 324 377
+ 322 423
+ 355 424
+ 349 425
= 426 1
+ 322 420
+ 318 428
+ 349 424
+ 355 430
= 431 388
= 430 1
+ 322 419
+ 319 434
+ 349 423
+ 322 436
= 437 390
+ 324 1
+ 349 439
+ 349 1
+ 324 441
= 440 442
* 81 172
+ 444 8
+ 444 1
+ 5 446
= 445 447
all 448
spec 34 322 95
spec 449 321 450
spec 443 329 451
refl 435
law 453
subst 438 434 331 452 454
+ 349 390
+ 322 441
= 456 457
spec 449 319 450
spec 458 419 459
subst 433 435 372 455 460
refl 429
law 462
subst 432 428 372 461 463
+ 349 388
+ 355 441
= 465 466
spec 449 318 450
spec 467 420 468
subst 427 429 373 464 469
+ 339 346
+ 322 471
+ 351 362
+ 349 473
= 474 441
= 473 1
+ 321 328
+ 319 477
+ 318 478
+ 323 479
+ 324 376
+ 322 481
+ 355 482
+ 350 483
= 484 1
+ 323 478
+ 318 486
+ 350 482
+ 355 488
= 489 388
= 488 1
+ 323 477
+ 319 492
+ 350 481
+ 322 494
= 495 390
+ 350 439
+ 350 1
+ 324 498
= 497 499
* 73 156
+ 501 8
+ 501 1
+ 5 503
= 502 504
all 505
spec 34 323 95
spec 506 321 507
spec 500 328 508
refl 493
law 510
subst 496 492 419 509 511
+ 350 390
+ 322 498
= 513 514
spec 506 319 507
spec 515 477 516
subst 491 493 420 512 517
refl 487
law 519
subst 490 486 420 518 520
+ 350 388
+ 355 498
= 522 523
spec 506 318 507
spec 524 478 525
subst 485 487 421 521 526
+ 81 346
+ 323 528
+ 73 362
+ 350 530
= 531 498
= 530 1
+ 81 345
+ 318 534
+ 73 361
+ 355 536
= 537 388
= 536 1
+ 81 344
+ 319 540
+ 73 360
+ 322 542
= 543 390
= 542 1
+ 81 343
+ 321 546
+ 73 359
+ 324 548
= 549 439
+ 356 1
+ 73 551
+ 73 1
+ 356 553
= 552 554
+ 74 8
+ 74 1
+ 5 557
= 556 558
all 559
spec 34 81 95
spec 560 324 561
spec 555 326 562
refl 547
law 564
subst 550 546 328 563 565
+ 73 439
+ 324 553
= 567 568
spec 560 321 561
spec 569 343 570
subst 545 547 477 566 571
refl 541
law 573
subst 544 540 477 572 574
+ 73 390
+ 322 553
= 576 577
spec 560 319 561
spec 578 344 579
subst 539 541 478 575 580
refl 535
law 582
subst 538 534 478 581 583
+ 73 388
+ 355 553
= 585 586
spec 560 318 561
spec 587 345 588
subst 533 535 479 584 589
refl 529
law 591
subst 532 528 479 590 592
+ 351 1
+ 350 553
= 594 595
+ 501 5
+ 597 1
= 598 502
all 599
spec 23 323 95
spec 600 81 601
spec 596 346 602
subst 476 529 480 593 603
subst 476 480 421 527 604
refl 472
law 606
subst 475 471 421 605 607
+ 352 1
+ 349 594
= 609 610
+ 444 5
+ 612 1
= 613 445
all 614
spec 23 322 95
spec 615 339 616
spec 611 346 617
subst 418 472 422 608 618
subst 418 422 373 470 619
refl 414
law 621
subst 417 413 373 620 622
+ 353 1
+ 348 609
= 624 625
+ 395 5
+ 627 1
= 628 396
all 629
spec 23 320 95
spec 630 340 631
spec 626 346 632
subst 371 414 374 623 633
subst 371 374 334 412 634
refl 366
law 636
subst 370 365 334 635 637
+ 354 1
+ 320 624
= 639 640
+ 348 5
+ 642 1
+ 348 8
= 643 644
all 645
spec 23 317 95
spec 646 341 647
spec 641 346 648
subst 364 366 335 638 649
+ 342 232
+ 354 309
= 652 639
= 309 1
+ 73 74
+ 324 655
+ 321 656
+ 319 76
+ 318 658
+ 657 659
+ 356 325
+ 324 661
+ 322 96
+ 355 663
+ 662 664
= 665 1
+ 319 343
+ 318 667
+ 321 668
+ 322 359
+ 355 670
+ 324 671
= 672 1
+ 321 667
+ 318 674
+ 324 670
+ 355 676
= 677 388
+ 324 390
+ 322 439
= 679 680
+ 356 8
+ 5 551
= 682 683
all 684
spec 34 321 95
spec 685 319 686
spec 681 343 687
refl 675
law 689
subst 678 674 345 688 690
+ 324 388
+ 355 439
= 692 693
spec 685 318 686
spec 694 667 695
subst 673 675 346 691 696
+ 656 659
+ 321 698
+ 661 664
+ 324 700
= 701 439
= 700 1
+ 319 326
+ 318 704
+ 324 705
+ 322 358
+ 355 707
+ 356 708
= 709 1
+ 324 704
+ 318 711
+ 356 707
+ 355 713
= 714 388
+ 356 390
+ 322 551
= 716 717
* 73 172
+ 719 8
+ 719 1
+ 5 721
= 720 722
all 723
spec 34 324 95
spec 724 319 725
spec 718 326 726
refl 712
law 728
subst 715 711 667 727 729
+ 356 388
+ 355 551
= 731 732
spec 724 318 725
spec 733 704 734
subst 710 712 668 730 735
+ 655 659
+ 324 737
+ 325 664
+ 356 739
= 740 551
= 739 1
+ 319 325
+ 318 743
+ 73 744
+ 322 357
+ 355 746
+ 74 747
= 748 1
+ 73 743
+ 318 750
+ 74 746
+ 355 752
= 753 388
+ 74 390
+ 322 557
= 755 756
+ 76 8
+ 76 1
+ 5 759
= 758 760
all 761
spec 34 73 95
spec 762 319 763
spec 757 325 764
refl 751
law 766
subst 754 750 704 765 767
+ 74 388
+ 355 557
= 769 770
spec 762 318 763
spec 771 743 772
subst 749 751 705 768 773
+ 74 659
+ 73 775
+ 76 664
+ 74 777
= 778 557
= 777 1
+ 74 658
+ 318 781
+ 76 663
+ 355 783
= 784 388
+ 76 390
+ 322 759
= 786 787
+ 96 8
+ 96 1
+ 5 790
= 789 791
all 792
spec 34 74 95
spec 793 319 794
spec 788 76 795
refl 782
law 797
subst 785 781 743 796 798
+ 76 388
+ 355 759
= 800 801
spec 793 318 794
spec 802 658 803
subst 780 782 744 799 804
refl 776
law 806
subst 779 775 744 805 807
+ 325 1
+ 74 759
= 809 810
+ 76 5
+ 812 1
= 813 758
all 814
spec 23 73 95
spec 815 74 816
spec 811 659 817
subst 742 776 745 808 818
subst 742 745 705 774 819
refl 738
law 821
subst 741 737 705 820 822
+ 661 1
+ 356 809
= 824 825
+ 719 5
+ 827 1
= 828 720
all 829
spec 23 324 95
spec 830 655 831
spec 826 659 832
subst 703 738 706 823 833
subst 703 706 668 736 834
refl 699
law 836
subst 702 698 668 835 837
+ 662 1
+ 324 824
= 839 840
+ 356 5
+ 842 1
= 843 682
all 844
spec 23 321 95
spec 845 656 846
spec 841 659 847
subst 666 699 669 838 848
subst 666 669 346 697 849
+ 657 231
+ 662 308
= 852 839
= 308 1
+ 659 0
add0 659
law 856
+ 659 230
+ 664 307
+ 664 1
= 859 860
= 307 1
+ 320 74
+ 317 863
* 864 0
mul0 864
law 866
* 1 0
= 307 868
= 290 1
+ 317 320
+ 74 871
+ 320 348
+ 76 873
= 874 1
+ 74 320
+ 317 876
+ 76 348
+ 320 878
= 879 369
+ 1 76
= 759 881
spec 15 74 95
spec 882 320 883
refl 877
law 885
subst 880 876 863 884 886
+ 76 369
+ 320 759
= 888 889
spec 793 317 794
spec 890 320 891
subst 875 877 864 887 892
= 290 759
= 289 1
+ 0 871
spec 3 871 95
= 289 2
= 288 1
+ 320 317
+ 1 348
= 392 901
spec 15 320 95
spec 902 317 903
+ 320 97
+ 348 131
= 906 392
= 127 318
spec 57 96 95
spec 908 1 909
refl 905
law 911
subst 907 97 317 910 912
+ 1 131
= 288 914
* 1 156
= 157 916
spec 57 126 95
spec 917 5 918
refl 132
law 920
subst 915 131 320 919 921
subst 899 905 900 913 922
subst 899 900 871 904 923
refl 133
law 925
subst 898 132 871 924 926
subst 895 896 871 897 927
refl 134
law 929
subst 894 133 871 928 930
subst 870 872 864 893 931
refl 230
law 933
subst 869 134 864 932 934
subst 862 865 0 867 935
refl 858
law 937
subst 861 230 0 936 938
+ 1 307
= 308 940
= 306 1
* 659 45
* 664 45
= 944 1
* 318 45
* 658 45
+ 946 947
* 355 45
* 663 45
+ 949 950
= 951 1
+ 318 947
+ 355 950
= 954 388
= 950 1
* 319 45
* 76 45
+ 957 958
* 322 45
* 96 45
+ 960 961
= 962 1
+ 319 958
+ 322 961
= 965 390
spec 47 76 95
refl 964
law 968
subst 966 958 76 967 969
+ 1 961
= 962 971
spec 47 319 95
refl 959
law 974
subst 972 957 319 973 975
subst 963 964 658 970 976
* 663 1
* 322 1
+ 979 97
= 978 980
+ 349 5
* 982 1
* 349 1
+ 984 50
= 983 985
all 986
spec 71 319 95
spec 987 76 988
spec 981 45 989
subst 956 959 658 977 990
refl 953
law 992
subst 955 947 658 991 993
+ 1 950
= 951 995
spec 47 318 95
refl 948
law 998
subst 996 946 318 997 999
subst 952 953 659 994 1000
* 664 1
* 355 1
+ 1003 978
= 1002 1004
* 17 172
+ 1006 5
* 1007 1
* 1006 1
+ 1009 50
= 1008 1010
all 1011
spec 71 318 95
spec 1012 658 1013
spec 1005 45 1014
subst 945 948 659 1001 1015
= 306 46
= 294 1
+ 318 319
+ 76 1019
+ 355 322
+ 96 1021
= 1022 1
+ 76 319
+ 318 1024
+ 96 322
+ 355 1026
= 1027 388
+ 1 96
= 790 1029
spec 15 76 95
spec 1030 319 1031
refl 1025
law 1033
subst 1028 1024 658 1032 1034
+ 96 388
+ 355 790
= 1036 1037
+ 126 8
+ 126 1
+ 5 1040
= 1039 1041
all 1042
spec 34 76 95
spec 1043 318 1044
spec 1038 319 1045
subst 1023 1025 659 1035 1046
= 294 790
= 293 1
+ 0 1019
spec 3 1019 95
= 293 2
= 292 1
+ 319 318
+ 1 322
= 390 1055
spec 15 319 95
spec 1056 318 1057
+ 319 127
+ 322 161
= 1060 390
spec 917 1 918
refl 1059
law 1063
subst 1061 127 318 1062 1064
+ 1 161
= 292 1066
spec 908 5 909
refl 128
law 1069
subst 1067 101 319 1068 1070
subst 1053 1059 1054 1065 1071
subst 1053 1054 1019 1058 1072
refl 129
law 1074
subst 1052 128 1019 1073 1075
subst 1049 1050 1019 1051 1076
refl 130
law 1078
subst 1048 129 1019 1077 1079
subst 1018 1020 659 1047 1080
refl 229
law 1082
subst 1017 130 659 1081 1083
subst 942 943 659 1016 1084
refl 231
law 1086
subst 941 229 659 1085 1087
subst 854 858 855 939 1088
subst 854 855 659 857 1089
refl 851
law 1091
subst 853 231 659 1090 1092
+ 1 308
= 309 1094
= 305 1
+ 0 657
spec 3 657 95
+ 0 227
+ 0 304
= 1100 2
= 304 1
* 657 45
* 662 45
= 1104 1
* 321 45
* 656 45
+ 1106 1107
* 324 45
* 661 45
+ 1109 1110
= 1111 1
+ 321 1107
+ 324 1110
= 1114 439
= 1110 1
* 655 45
+ 1109 1117
* 356 45
* 325 45
+ 1119 1120
= 1121 1
+ 324 1117
+ 356 1120
= 1124 551
= 1120 1
* 73 45
* 74 45
+ 1127 1128
+ 1128 958
= 1130 1
+ 73 1128
+ 74 958
= 1133 557
spec 47 74 95
refl 1132
law 1136
subst 1134 1128 74 1135 1137
+ 1 958
= 1130 1139
spec 47 73 95
refl 1129
law 1142
subst 1140 1127 73 1141 1143
subst 1131 1132 655 1138 1144
* 325 1
+ 84 77
= 1146 1147
* 812 1
+ 77 50
= 1149 1150
all 1151
spec 71 73 95
spec 1152 74 1153
spec 1148 45 1154
subst 1126 1129 655 1145 1155
refl 1123
law 1157
subst 1125 1117 655 1156 1158
+ 1 1120
= 1121 1160
spec 47 324 95
refl 1118
law 1163
subst 1161 1109 324 1162 1164
subst 1122 1123 656 1159 1165
* 661 1
* 356 1
+ 1168 1146
= 1167 1169
* 827 1
* 719 1
+ 1172 50
= 1171 1173
all 1174
spec 71 324 95
spec 1175 655 1176
spec 1170 45 1177
subst 1116 1118 656 1166 1178
refl 1113
law 1180
subst 1115 1107 656 1179 1181
+ 1 1110
= 1111 1183
spec 47 321 95
refl 1108
law 1186
subst 1184 1106 321 1185 1187
subst 1112 1113 657 1182 1188
* 662 1
* 324 1
+ 1191 1167
= 1190 1192
* 842 1
+ 1168 50
= 1194 1195
all 1196
spec 71 321 95
spec 1197 656 1198
spec 1193 45 1199
subst 1105 1108 657 1189 1200
= 304 46
= 278 1
+ 324 73
+ 321 1204
+ 74 1205
+ 356 74
+ 324 1207
+ 76 1208
= 1209 1
+ 74 1204
+ 321 1211
+ 76 1207
+ 324 1213
= 1214 439
= 1213 1
+ 74 73
+ 324 1217
+ 76 74
+ 356 1219
= 1220 551
spec 882 73 883
refl 1218
law 1223
subst 1221 1217 655 1222 1224
+ 76 551
+ 356 759
= 1226 1227
spec 793 324 794
spec 1228 73 1229
subst 1216 1218 656 1225 1230
refl 1212
law 1232
subst 1215 1211 656 1231 1233
+ 76 439
+ 324 759
= 1235 1236
spec 793 321 794
spec 1237 1204 1238
subst 1210 1212 657 1234 1239
= 278 759
= 277 1
+ 321 324
+ 73 1243
+ 324 356
+ 74 1245
= 1246 1
+ 73 324
+ 321 1248
+ 74 356
+ 324 1250
= 1251 439
+ 1 74
= 557 1253
spec 15 73 95
spec 1254 324 1255
refl 1249
law 1257
subst 1252 1248 1204 1256 1258
+ 74 439
+ 324 557
= 1260 1261
spec 762 321 763
spec 1262 324 1263
subst 1247 1249 1205 1259 1264
= 277 557
= 276 1
+ 324 321
+ 1 356
= 551 1269
spec 15 324 95
spec 1270 321 1271
+ 324 223
+ 356 222
= 1274 551
spec 908 17 909
refl 1273
law 1277
subst 1275 223 321 1276 1278
+ 1 222
= 276 1280
spec 917 82 918
refl 224
law 1283
subst 1281 222 324 1282 1284
subst 1267 1273 1268 1279 1285
subst 1267 1268 1243 1272 1286
refl 225
law 1288
subst 1266 224 1243 1287 1289
subst 1242 1244 1205 1265 1290
refl 226
law 1292
subst 1241 225 1205 1291 1293
subst 1203 1206 657 1240 1294
refl 227
law 1296
subst 1202 226 657 1295 1297
subst 1102 1103 657 1201 1298
refl 1099
law 1300
subst 1101 227 657 1299 1301
+ 1 304
= 305 1303
= 303 1
+ 81 76
+ 323 1306
+ 322 1307
* 1308 0
mul0 1308
law 1310
= 303 868
= 284 1
+ 76 340
+ 96 352
= 1315 1
+ 76 339
+ 322 1317
+ 96 351
+ 349 1319
= 1320 441
= 1319 1
+ 76 81
+ 323 1323
+ 96 73
+ 350 1325
= 1326 498
spec 1030 81 1031
refl 1324
law 1329
subst 1327 1323 1306 1328 1330
+ 96 498
+ 350 790
= 1332 1333
spec 1043 323 1044
spec 1334 81 1335
subst 1322 1324 1307 1331 1336
refl 1318
law 1338
subst 1321 1317 1307 1337 1339
+ 96 441
+ 349 790
= 1341 1342
spec 1043 322 1044
spec 1343 339 1344
subst 1316 1318 1308 1340 1345
= 284 790
= 283 1
+ 322 323
+ 81 1349
+ 349 350
+ 73 1351
= 1352 1
+ 81 323
+ 322 1354
+ 73 350
+ 349 1356
= 1357 441
+ 1 73
= 553 1359
spec 15 81 95
spec 1360 323 1361
refl 1355
law 1363
subst 1358 1354 339 1362 1364
+ 73 441
+ 349 553
= 1366 1367
spec 560 322 561
spec 1368 323 1369
subst 1353 1355 340 1365 1370
= 283 553
= 282 1
+ 323 322
+ 1 350
= 498 1375
spec 15 323 95
spec 1376 322 1377
+ 323 217
+ 350 281
= 1380 498
spec 917 17 918
refl 1379
law 1383
subst 1381 217 322 1382 1384
+ 1 281
= 282 1386
spec 908 82 909
refl 218
law 1389
subst 1387 216 323 1388 1390
subst 1373 1379 1374 1385 1391
subst 1373 1374 1349 1378 1392
refl 219
law 1394
subst 1372 218 1349 1393 1395
subst 1348 1350 340 1371 1396
refl 220
law 1398
subst 1347 219 340 1397 1399
subst 1313 1314 1308 1346 1400
refl 221
law 1402
subst 1312 220 1308 1401 1403
subst 1305 1309 0 1311 1404
refl 228
law 1406
subst 1304 221 0 1405 1407
subst 1096 1099 1097 1302 1408
subst 1096 1097 657 1098 1409
subst 1095 228 657 1410 312
subst 654 851 660 1093 1411
subst 654 660 346 850 1412
refl 651
law 1414
subst 653 232 346 1413 1415
+ 1 309
= 336 1417
= 253 1
+ 320 1349
+ 317 1420
+ 81 1421
+ 348 1351
+ 320 1423
+ 73 1424
= 1425 1
+ 81 1420
+ 317 1427
+ 73 1423
+ 320 1429
= 1430 369
= 1429 1
+ 320 1350
+ 348 1352
= 1434 392
refl 1433
law 1436
subst 1435 1350 340 1371 1437
+ 73 392
+ 348 553
= 1439 1440
spec 560 320 561
spec 1441 1349 1442
subst 1432 1433 341 1438 1443
refl 1428
law 1445
subst 1431 1427 341 1444 1446
+ 73 369
+ 320 553
= 1448 1449
spec 560 317 561
spec 1450 1420 1451
subst 1426 1428 342 1447 1452
= 253 553
= 252 1
+ 0 1421
spec 3 1421 95
= 252 2
= 251 1
+ 320 322
+ 317 323
+ 1460 1461
+ 348 349
+ 320 350
+ 1463 1464
= 1465 1
+ 317 1349
+ 320 1467
+ 348 369
+ 320 392
= 1469 1470
spec 400 317 401
spec 1471 1349 1472
+ 322 1461
+ 320 1474
+ 349 1464
+ 348 1476
= 1477 392
+ 349 369
+ 320 441
= 1479 1480
spec 449 317 450
spec 1481 323 1482
refl 1475
law 1484
subst 1478 1474 1467 1483 1485
+ 1463 1
+ 348 441
= 1487 1488
spec 630 322 631
spec 1489 1461 1490
subst 1466 1475 1468 1486 1491
subst 1466 1468 1421 1473 1492
+ 1460 210
+ 1463 250
= 1495 1487
= 250 1
+ 1 82
* 96 1498
+ 5 81
* 126 1500
= 1501 1
+ 97 216
+ 131 280
= 1504 1
+ 317 216
+ 320 280
= 1507 369
refl 1506
law 1509
subst 1508 216 323 1388 1510
+ 1 280
= 1504 1512
refl 1503
law 1514
subst 1513 97 317 910 1515
subst 1505 1506 1461 1511 1516
* 126 8
+ 131 127
= 1518 1519
* 156 8
+ 161 157
= 1521 1522
all 1523
spec 65 96 95
spec 1524 1 1525
spec 1520 82 1526
subst 1502 1503 1461 1517 1527
= 250 127
+ 81 1
+ 1 81
= 1530 1531
spec 15 82 95
spec 1532 1 1533
refl 210
law 1535
subst 1529 204 1498 1534 1536
subst 1497 1499 1461 1528 1537
refl 1494
law 1539
subst 1496 210 1461 1538 1540
+ 1 250
= 251 1542
= 193 1
+ 131 217
+ 287 281
= 1546 1
+ 320 217
+ 348 281
= 1549 392
refl 1548
law 1551
subst 1550 217 322 1382 1552
= 1546 1386
refl 1545
law 1555
subst 1554 131 320 919 1556
subst 1547 1548 1460 1553 1557
* 156 25
+ 287 157
= 1559 1560
* 172 8
+ 177 173
= 1562 1563
all 1564
spec 65 126 95
spec 1565 5 1566
spec 1561 17 1567
subst 1544 1545 1460 1558 1568
refl 211
law 1570
subst 1543 209 1460 1569 1571
subst 1459 1494 1462 1541 1572
subst 1459 1462 1421 1493 1573
refl 212
law 1575
subst 1458 211 1421 1574 1576
subst 1455 1456 1421 1457 1577
refl 213
law 1579
subst 1454 212 1421 1578 1580
subst 1419 1422 342 1453 1581
refl 300
law 1583
subst 1418 213 342 1582 1584
subst 338 651 347 1416 1585
subst 338 347 335 650 1586
subst 337 300 335 1587 1584
+ 319 1205
+ 318 1589
+ 81 325
+ 323 1591
+ 322 1592
+ 320 1593
+ 317 1594
+ 1590 1595
+ 322 1208
+ 355 1597
+ 73 357
+ 350 1599
+ 349 1600
+ 348 1601
+ 320 1602
+ 1598 1603
= 1604 1
+ 317 333
+ 318 1606
+ 355 369
+ 320 388
= 1608 1609
+ 1006 8
+ 1006 1
+ 5 1612
= 1611 1613
all 1614
spec 34 318 95
spec 1615 317 1616
spec 1610 333 1617
+ 1589 1595
+ 318 1619
+ 1597 1603
+ 355 1621
= 1622 388
= 1621 1
+ 317 332
+ 319 1625
+ 322 369
+ 320 390
= 1627 1628
+ 349 8
+ 5 441
= 1630 1631
all 1632
spec 34 319 95
spec 1633 317 1634
spec 1629 332 1635
+ 1205 1595
+ 319 1637
+ 1208 1603
+ 322 1639
= 1640 390
= 1639 1
+ 320 330
+ 317 1643
+ 321 1644
+ 348 378
+ 320 1646
+ 324 1647
= 1648 1
+ 321 1643
+ 317 1650
+ 324 1646
+ 320 1652
= 1653 369
+ 324 392
+ 348 439
= 1655 1656
spec 685 320 686
spec 1657 330 1658
refl 1651
law 1660
subst 1654 1650 332 1659 1661
+ 324 369
+ 320 439
= 1663 1664
spec 685 317 686
spec 1665 1643 1666
subst 1649 1651 1625 1662 1667
+ 1204 1595
+ 321 1669
+ 1207 1603
+ 324 1671
= 1672 439
= 1671 1
+ 323 327
+ 322 1675
+ 320 1676
+ 317 1677
+ 324 1678
+ 350 375
+ 349 1680
+ 348 1681
+ 320 1682
+ 356 1683
= 1684 1
+ 324 1677
+ 317 1686
+ 356 1682
+ 320 1688
= 1689 369
= 1688 1
+ 324 1676
+ 320 1692
+ 356 1681
+ 348 1694
= 1695 392
= 1694 1
+ 324 1675
+ 322 1698
+ 356 1680
+ 349 1700
= 1701 441
+ 356 498
+ 350 551
= 1703 1704
spec 724 323 725
spec 1705 327 1706
refl 1699
law 1708
subst 1702 1698 329 1707 1709
+ 356 441
+ 349 551
= 1711 1712
spec 724 322 725
spec 1713 1675 1714
subst 1697 1699 330 1710 1715
refl 1693
law 1717
subst 1696 1692 330 1716 1718
+ 356 392
+ 348 551
= 1720 1721
spec 724 320 725
spec 1722 1676 1723
subst 1691 1693 1643 1719 1724
refl 1687
law 1726
subst 1690 1686 1643 1725 1727
+ 356 369
+ 320 551
= 1729 1730
spec 724 317 725
spec 1731 1677 1732
subst 1685 1687 1644 1728 1733
+ 73 1595
+ 324 1735
+ 74 1603
+ 356 1737
= 1738 551
= 1737 1
+ 73 1594
+ 317 1741
+ 74 1602
+ 320 1743
= 1744 369
= 1743 1
+ 73 1593
+ 320 1747
+ 74 1601
+ 348 1749
= 1750 392
= 1749 1
+ 73 1592
+ 322 1753
+ 74 1600
+ 349 1755
= 1756 441
= 1755 1
+ 73 1591
+ 323 1759
+ 74 1599
+ 350 1761
= 1762 498
+ 74 553
+ 73 557
= 1764 1765
spec 762 81 763
spec 1766 325 1767
refl 1760
law 1769
subst 1763 1759 327 1768 1770
+ 74 498
+ 350 557
= 1772 1773
spec 762 323 763
spec 1774 1591 1775
subst 1758 1760 1675 1771 1776
refl 1754
law 1778
subst 1757 1753 1675 1777 1779
+ 74 441
+ 349 557
= 1781 1782
spec 762 322 763
spec 1783 1592 1784
subst 1752 1754 1676 1780 1785
refl 1748
law 1787
subst 1751 1747 1676 1786 1788
+ 74 392
+ 348 557
= 1790 1791
spec 762 320 763
spec 1792 1593 1793
subst 1746 1748 1677 1789 1794
refl 1742
law 1796
subst 1745 1741 1677 1795 1797
+ 74 369
+ 320 557
= 1799 1800
spec 762 317 763
spec 1801 1594 1802
subst 1740 1742 1678 1798 1803
refl 1736
law 1805
subst 1739 1735 1678 1804 1806
+ 1207 1
+ 356 557
= 1808 1809
spec 830 73 831
spec 1810 1595 1811
subst 1674 1736 1679 1807 1812
subst 1674 1679 1644 1734 1813
refl 1670
law 1815
subst 1673 1669 1644 1814 1816
+ 1208 1
+ 324 1808
= 1818 1819
spec 845 1204 846
spec 1820 1595 1821
subst 1642 1670 1645 1817 1822
subst 1642 1645 1625 1668 1823
refl 1638
law 1825
subst 1641 1637 1625 1824 1826
+ 1597 1
+ 322 1818
= 1828 1829
+ 982 1
= 1831 1630
all 1832
spec 23 319 95
spec 1833 1205 1834
spec 1830 1595 1835
subst 1624 1638 1626 1827 1836
subst 1624 1626 1606 1636 1837
refl 1620
law 1839
subst 1623 1619 1606 1838 1840
+ 1598 1
+ 355 1828
= 1842 1843
+ 1007 1
= 1845 1611
all 1846
spec 23 318 95
spec 1847 1589 1848
spec 1844 1595 1849
subst 1605 1620 1607 1841 1850
subst 1605 1607 335 1618 1851
+ 1590 239
+ 1598 297
= 1854 1842
= 297 1
+ 1308 864
+ 73 96
+ 350 1858
+ 349 1859
+ 348 76
+ 320 1861
+ 1860 1862
= 1863 1
+ 320 1592
+ 317 1865
+ 322 1866
+ 348 1600
+ 320 1868
+ 349 1869
= 1870 1
+ 322 1865
+ 317 1872
+ 349 1868
+ 320 1874
= 1875 369
+ 349 392
= 1877 1488
spec 449 320 450
spec 1878 1592 1879
refl 1873
law 1881
subst 1876 1872 1594 1880 1882
spec 1481 1865 1482
subst 1871 1873 1595 1883 1884
+ 1307 864
+ 322 1886
+ 1859 1862
+ 349 1888
= 1889 441
= 1888 1
+ 320 1591
+ 317 1892
+ 323 1893
+ 348 1599
+ 320 1895
+ 350 1896
= 1897 1
+ 323 1892
+ 317 1899
+ 350 1895
+ 320 1901
= 1902 369
+ 350 392
+ 348 498
= 1904 1905
spec 506 320 507
spec 1906 1591 1907
refl 1900
law 1909
subst 1903 1899 1865 1908 1910
+ 350 369
+ 320 498
= 1912 1913
spec 506 317 507
spec 1914 1892 1915
subst 1898 1900 1866 1911 1916
+ 1306 864
+ 323 1918
+ 1858 1862
+ 350 1920
= 1921 498
= 1920 1
+ 320 325
+ 317 1924
+ 81 1925
+ 348 357
+ 320 1927
+ 73 1928
= 1929 1
+ 81 1924
+ 317 1931
+ 73 1927
+ 320 1933
= 1934 369
spec 1441 325 1442
refl 1932
law 1937
subst 1935 1931 1892 1936 1938
spec 1450 1924 1451
subst 1930 1932 1893 1939 1940
+ 76 864
+ 81 1942
+ 96 1862
+ 73 1944
= 1945 553
= 1944 1
+ 76 863
+ 317 1948
+ 96 1861
+ 320 1950
= 1951 369
= 1950 1
+ 320 1219
+ 96 76
+ 348 1955
= 1956 392
spec 1030 74 1031
refl 1954
law 1959
subst 1957 1219 325 1958 1960
+ 96 392
+ 348 790
= 1962 1963
spec 1043 320 1044
spec 1964 74 1965
subst 1953 1954 1924 1961 1966
refl 1949
law 1968
subst 1952 1948 1924 1967 1969
+ 96 369
+ 320 790
= 1971 1972
spec 1043 317 1044
spec 1973 863 1974
subst 1947 1949 1925 1970 1975
refl 1943
law 1977
subst 1946 1942 1925 1976 1978
+ 1858 1
+ 73 790
= 1980 1981
+ 74 5
+ 1983 1
= 1984 556
all 1985
spec 23 81 95
spec 1986 76 1987
spec 1982 864 1988
subst 1923 1943 1926 1979 1989
subst 1923 1926 1893 1941 1990
refl 1919
law 1992
subst 1922 1918 1893 1991 1993
+ 1859 1
+ 350 1980
= 1995 1996
spec 600 1306 601
spec 1997 864 1998
subst 1891 1919 1894 1994 1999
subst 1891 1894 1866 1917 2000
refl 1887
law 2002
subst 1890 1886 1866 2001 2003
+ 1860 1
+ 349 1995
= 2005 2006
spec 615 1307 616
spec 2007 864 2008
subst 1864 1887 1867 2004 2009
subst 1864 1867 1595 1885 2010
+ 1308 238
+ 1860 296
= 2013 2005
= 296 1
+ 864 0
add0 864
law 2017
+ 864 237
+ 1862 295
+ 1862 1
= 2020 2021
= 295 1
* 659 0
mul0 659
law 2025
= 295 868
refl 237
law 2028
subst 2027 130 659 1081 2029
subst 2023 2024 0 2026 2030
refl 2019
law 2032
subst 2022 237 0 2031 2033
+ 1 295
= 296 2035
= 291 1
* 864 45
* 1862 45
= 2039 1
* 317 45
* 863 45
+ 2041 2042
* 320 45
* 1861 45
+ 2044 2045
= 2046 1
+ 317 2042
+ 320 2045
= 2049 369
= 2045 1
+ 2044 1128
* 348 45
+ 2053 958
= 2054 1
+ 320 1128
+ 348 958
= 2057 392
refl 2056
law 2059
subst 2058 1128 74 1135 2060
= 2054 1139
spec 47 320 95
refl 2052
law 2064
subst 2062 2044 320 2063 2065
subst 2055 2056 863 2061 2066
* 1861 1
* 348 1
+ 2069 77
= 2068 2070
* 627 1
* 395 1
+ 2073 50
= 2072 2074
all 2075
spec 71 320 95
spec 2076 74 2077
spec 2071 45 2078
subst 2051 2052 863 2067 2079
refl 2048
law 2081
subst 2050 2042 863 2080 2082
+ 1 2045
= 2046 2084
spec 47 317 95
refl 2043
law 2087
subst 2085 2041 317 2086 2088
subst 2047 2048 864 2083 2089
* 1862 1
* 320 1
+ 2092 2068
= 2091 2093
* 642 1
+ 2069 50
= 2095 2096
all 2097
spec 71 317 95
spec 2098 863 2099
spec 2094 45 2100
subst 2040 2043 864 2090 2101
= 291 46
refl 236
law 2104
subst 2103 134 864 932 2105
subst 2037 2038 864 2102 2106
refl 238
law 2108
subst 2036 236 864 2107 2109
subst 2015 2019 2016 2034 2110
subst 2015 2016 864 2018 2111
refl 2012
law 2113
subst 2014 238 864 2112 2114
+ 1 296
= 297 2116
= 286 1
+ 0 1308
spec 3 1308 95
+ 0 234
+ 0 285
= 2122 2
= 285 1
* 1308 45
* 1860 45
= 2126 1
* 1307 45
+ 960 2128
* 349 45
* 1859 45
+ 2130 2131
= 2132 1
+ 322 2128
+ 349 2131
= 2135 441
= 2131 1
* 323 45
* 1306 45
+ 2138 2139
* 350 45
* 1858 45
+ 2141 2142
= 2143 1
+ 323 2139
+ 350 2142
= 2146 498
= 2142 1
* 81 45
+ 2149 958
+ 1127 961
= 2151 1
+ 81 958
+ 73 961
= 2154 553
refl 2153
law 2156
subst 2155 958 76 967 2157
= 2151 971
spec 47 81 95
refl 2150
law 2161
subst 2159 2149 81 2160 2162
subst 2152 2153 1306 2158 2163
* 1858 1
* 73 1
+ 2166 97
= 2165 2167
* 1983 1
+ 84 50
= 2169 2170
all 2171
spec 71 81 95
spec 2172 76 2173
spec 2168 45 2174
subst 2148 2150 1306 2164 2175
refl 2145
law 2177
subst 2147 2139 1306 2176 2178
+ 1 2142
= 2143 2180
spec 47 323 95
refl 2140
law 2183
subst 2181 2138 323 2182 2184
subst 2144 2145 1307 2179 2185
* 1859 1
* 350 1
+ 2188 2165
= 2187 2189
* 597 1
* 501 1
+ 2192 50
= 2191 2193
all 2194
spec 71 323 95
spec 2195 1306 2196
spec 2190 45 2197
subst 2137 2140 1307 2186 2198
refl 2134
law 2200
subst 2136 2128 1307 2199 2201
+ 1 2131
= 2132 2203
spec 47 322 95
refl 2129
law 2206
subst 2204 960 322 2205 2207
subst 2133 2134 1308 2202 2208
* 1860 1
+ 984 2187
= 2210 2211
* 612 1
* 444 1
+ 2214 50
= 2213 2215
all 2216
spec 71 322 95
spec 2217 1307 2218
spec 2212 45 2219
subst 2127 2129 1308 2209 2220
= 285 46
refl 234
law 2223
subst 2222 220 1308 1401 2224
subst 2124 2125 1308 2221 2225
refl 2121
law 2227
subst 2123 234 1308 2226 2228
+ 1 285
= 286 2230
= 279 1
* 657 0
mul0 657
law 2234
= 279 868
refl 233
law 2237
subst 2236 226 657 1295 2238
subst 2232 2233 0 2235 2239
refl 235
law 2241
subst 2231 233 0 2240 2242
subst 2118 2121 2119 2229 2243
subst 2118 2119 1308 2120 2244
refl 239
law 2246
subst 2117 235 1308 2245 2247
subst 1856 2012 1857 2115 2248
subst 1856 1857 1595 2011 2249
refl 1853
law 2251
subst 1855 239 1595 2250 2252
+ 1 297
= 298 2254
= 248 1
+ 319 1243
+ 318 2257
+ 73 2258
+ 322 1245
+ 355 2260
+ 74 2261
= 2262 1
+ 73 2257
+ 318 2264
+ 74 2260
+ 355 2266
= 2267 388
= 2266 1
+ 319 1244
+ 322 1246
= 2271 390
refl 2270
law 2273
subst 2272 1244 1205 1265 2274
spec 757 1243 764
subst 2269 2270 1589 2275 2276
refl 2265
law 2278
subst 2268 2264 1589 2277 2279
spec 771 2257 772
subst 2263 2265 1590 2280 2281
= 248 557
= 247 1
+ 0 2258
spec 3 2258 95
= 247 2
= 246 1
+ 319 321
+ 318 324
+ 2289 2290
+ 322 324
+ 355 356
+ 2292 2293
= 2294 1
+ 318 1243
+ 319 2296
+ 322 388
+ 355 390
= 2298 2299
spec 1633 318 1634
spec 2300 1243 2301
+ 321 2290
+ 319 2303
+ 324 2293
+ 322 2305
= 2306 390
spec 694 324 695
refl 2304
law 2309
subst 2307 2303 2296 2308 2310
+ 2292 1
= 2312 680
spec 1833 321 1834
spec 2313 2290 2314
subst 2295 2304 2297 2311 2315
subst 2295 2297 2258 2302 2316
+ 2289 205
+ 2292 245
= 2319 2312
= 245 1
* 126 1498
* 156 1500
= 2323 1
+ 127 222
+ 161 275
= 2326 1
+ 318 222
+ 355 275
= 2329 388
refl 2328
law 2331
subst 2330 222 324 1282 2332
+ 1 275
= 2326 2334
refl 2325
law 2336
subst 2335 127 318 1062 2337
subst 2327 2328 2290 2333 2338
spec 1565 1 1566
spec 1523 82 2340
subst 2324 2325 2290 2339 2341
= 245 157
refl 205
law 2344
subst 2343 204 1498 1534 2345
subst 2321 2322 2290 2342 2346
refl 2318
law 2348
subst 2320 205 2290 2347 2349
+ 1 245
= 246 2351
= 189 1
+ 101 223
+ 217 222
= 2355 1
+ 319 223
+ 322 222
= 2358 390
refl 2357
law 2360
subst 2359 223 321 1276 2361
= 2355 1280
refl 2354
law 2364
subst 2363 101 319 1068 2365
subst 2356 2357 2289 2362 2366
* 126 25
+ 217 127
= 2368 2369
spec 1524 5 1525
spec 2370 17 2371
subst 2353 2354 2289 2367 2372
refl 206
law 2374
subst 2352 203 2289 2373 2375
subst 2288 2318 2291 2350 2376
subst 2288 2291 2258 2317 2377
refl 207
law 2379
subst 2287 206 2258 2378 2380
subst 2284 2285 2258 2286 2381
refl 208
law 2383
subst 2283 207 2258 2382 2384
subst 2256 2259 1590 2282 2385
refl 241
law 2387
subst 2255 208 1590 2386 2388
subst 299 1853 1596 2253 2389
subst 299 1596 335 1852 2390
subst 299 335 300 1588 2391
subst 299 300 242 316 2392
mp 243 274 2393
intro 2394
+ 46 307
+ 305 2396
+ 291 868
+ 286 2398
= 2397 2399
= 1 294
subst 2401 130 134 95 1079
+ 868 304
+ 291 307
+ 2403 2404
+ 279 46
+ 2406 2404
= 2405 2407
= 1 284
subst 2409 220 226 95 1399
+ 233 227
+ 236 230
+ 2411 2412
refl 2413
law 2414
subst 2408 226 220 2410 2415
subst 2400 134 130 2402 2416
mp 240 2395 2417
mp 214 215 2418
intro 2419
mp 200 202 2420
intro 2421
mp 187 95 2422
intro 2423
gen 2424
mp 137 95 2425
intro 2426
dne 2427
mp 171 95 2428
intro 2429
gen 2430
mp 140 95 2431
intro 2432
dne 2433
intro 2434
mp 151 95 2435
+ 96 159
+ 76 163
= 2437 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
+ 126 175
+ 96 179
= 2446 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
+ 81 17
* 126 2455
+ 2456 157
+ 0 2457
+ 96 2458
* 156 2455
+ 2460 127
+ 0 2461
+ 76 2462
= 2459 2463
imp 2464 89
all 2465
imp 2466 89
+ 82 5
spec 2452 2468 95
* 96 2468
+ 2470 2368
+ 0 2471
+ 76 2472
* 126 2468
* 96 25
+ 2474 2475
+ 0 2476
+ 74 2477
= 2473 2478
spec 2465 25 95
+ 234 233
* 142 45
* 143 0
+ 2482 2483
+ 2481 2484
+ 227 221
* 143 45
* 142 0
+ 2487 2488
+ 2486 2489
= 2485 2490
+ 2473 2490
+ 2478 2490
= 2492 2493
* 156 2468
+ 2456 2495
+ 0 2496
+ 96 2497
+ 2498 1
+ 2460 2474
+ 0 2500
+ 76 2501
+ 2502 1
= 2499 2503
= 2498 2502
imp 2504 2505
+ 73 82
* 156 2507
* 172 2455
+ 2508 2509
+ 0 2510
+ 126 2511
+ 2512 1
= 2513 8
= 2512 5
imp 2514 2515
all 2516
spec 40 2473 95
spec 2517 2478 2518
spec 2506 2490 2519
mp 2494 2520 95
intro 2521
+ 304 303
+ 73 289
* 2524 45
+ 74 293
* 2526 0
+ 2525 2527
+ 2523 2528
+ 2498 2529
= 2530 1
+ 2478 2485
+ 2502 2529
= 2503 2533
+ 285 279
* 2526 45
* 2524 0
+ 2536 2537
+ 2535 2538
= 1 2539
refl 2485
law 2541
subst 2540 2485 2490 95 2542
refl 2493
law 2544
subst 2534 2490 2485 2543 2545
+ 2502 2539
= 1 2547
= 2547 1
+ 324 74
+ 321 2550
+ 320 2551
+ 317 2552
+ 73 76
+ 81 2554
+ 323 2555
+ 322 2556
+ 319 2557
+ 318 2558
+ 2553 2559
+ 356 76
+ 324 2561
+ 348 2562
+ 320 2563
+ 74 96
+ 73 2565
+ 350 2566
+ 349 2567
+ 322 2568
+ 355 2569
+ 2564 2570
= 2571 1
+ 2552 2559
+ 317 2573
+ 2563 2570
+ 320 2575
= 2576 369
= 2575 1
+ 2551 2559
+ 320 2579
+ 2562 2570
+ 348 2581
= 2582 392
= 2581 1
+ 319 330
+ 318 2585
+ 321 2586
+ 322 378
+ 355 2588
+ 324 2589
= 2590 1
+ 321 2585
+ 318 2592
+ 324 2588
+ 355 2594
= 2595 388
spec 681 330 687
refl 2593
law 2598
subst 2596 2592 372 2597 2599
spec 694 2585 695
subst 2591 2593 373 2600 2601
+ 2550 2559
+ 321 2603
+ 2561 2570
+ 324 2605
= 2606 439
= 2605 1
+ 319 1676
+ 318 2609
+ 324 2610
+ 322 1681
+ 355 2612
+ 356 2613
= 2614 1
+ 324 2609
+ 318 2616
+ 356 2612
+ 355 2618
= 2619 388
= 2618 1
+ 319 1692
+ 322 1694
= 2623 390
refl 2622
law 2625
subst 2624 1692 330 1716 2626
spec 718 1676 726
subst 2621 2622 2585 2627 2628
refl 2617
law 2630
subst 2620 2616 2585 2629 2631
spec 733 2609 734
subst 2615 2617 2586 2632 2633
+ 74 2559
+ 324 2635
+ 76 2570
+ 356 2637
= 2638 551
= 2637 1
+ 74 2558
+ 318 2641
+ 76 2569
+ 355 2643
= 2644 388
= 2643 1
+ 74 2557
+ 319 2647
+ 76 2568
+ 322 2649
= 2650 390
= 2649 1
+ 74 2556
+ 322 2653
+ 76 2567
+ 349 2655
= 2656 441
= 2655 1
+ 74 2555
+ 323 2659
+ 76 2566
+ 350 2661
= 2662 498
= 2661 1
+ 74 2554
+ 81 2665
+ 76 2565
+ 73 2667
= 2668 553
+ 76 557
= 2670 810
spec 793 73 794
spec 2671 76 2672
refl 2666
law 2674
subst 2669 2665 326 2673 2675
+ 76 553
+ 73 759
= 2677 2678
spec 793 81 794
spec 2679 2554 2680
subst 2664 2666 327 2676 2681
refl 2660
law 2683
subst 2663 2659 327 2682 2684
+ 76 498
+ 350 759
= 2686 2687
spec 793 323 794
spec 2688 2555 2689
subst 2658 2660 1675 2685 2690
refl 2654
law 2692
subst 2657 2653 1675 2691 2693
+ 76 441
+ 349 759
= 2695 2696
spec 793 322 794
spec 2697 2556 2698
subst 2652 2654 1676 2694 2699
refl 2648
law 2701
subst 2651 2647 1676 2700 2702
spec 788 2557 795
subst 2646 2648 2609 2703 2704
refl 2642
law 2706
subst 2645 2641 2609 2705 2707
spec 802 2558 803
subst 2640 2642 2610 2708 2709
refl 2636
law 2711
subst 2639 2635 2610 2710 2712
+ 2561 1
= 2714 1227
spec 830 74 831
spec 2715 2559 2716
subst 2608 2636 2611 2713 2717
subst 2608 2611 2586 2634 2718
refl 2604
law 2720
subst 2607 2603 2586 2719 2721
+ 2562 1
+ 324 2714
= 2723 2724
spec 845 2550 846
spec 2725 2559 2726
subst 2584 2604 2587 2722 2727
subst 2584 2587 373 2602 2728
refl 2580
law 2730
subst 2583 2579 373 2729 2731
+ 2563 1
+ 348 2723
= 2733 2734
spec 630 2551 631
spec 2735 2559 2736
subst 2578 2580 374 2732 2737
subst 2578 374 334 412 2738
refl 2574
law 2740
subst 2577 2573 334 2739 2741
+ 2564 1
+ 320 2733
= 2743 2744
spec 646 2552 647
spec 2745 2559 2746
subst 2572 2574 335 2742 2747
+ 2553 2485
+ 2564 2539
= 2750 2743
= 2539 1
+ 319 73
+ 318 2753
+ 1308 2754
+ 322 74
+ 355 2756
+ 1860 2757
= 2758 1
+ 319 2556
+ 318 2760
+ 322 2761
+ 322 2567
+ 355 2763
+ 349 2764
= 2765 1
+ 322 2760
+ 318 2767
+ 349 2763
+ 355 2769
= 2770 388
spec 458 2556 459
refl 2768
law 2773
subst 2771 2767 2558 2772 2774
spec 467 2760 468
subst 2766 2768 2559 2775 2776
+ 1307 2754
+ 322 2778
+ 1859 2757
+ 349 2780
= 2781 441
= 2780 1
+ 319 2555
+ 318 2784
+ 323 2785
+ 322 2566
+ 355 2787
+ 350 2788
= 2789 1
+ 323 2784
+ 318 2791
+ 350 2787
+ 355 2793
= 2794 388
spec 515 2555 516
refl 2792
law 2797
subst 2795 2791 2760 2796 2798
spec 524 2784 525
subst 2790 2792 2761 2799 2800
+ 1306 2754
+ 323 2802
+ 1858 2757
+ 350 2804
= 2805 498
= 2804 1
+ 319 2554
+ 318 2808
+ 81 2809
+ 322 2565
+ 355 2811
+ 73 2812
= 2813 1
+ 81 2808
+ 318 2815
+ 73 2811
+ 355 2817
= 2818 388
spec 578 2554 579
refl 2816
law 2821
subst 2819 2815 2784 2820 2822
spec 587 2808 588
subst 2814 2816 2785 2823 2824
+ 76 2754
+ 81 2826
+ 96 2757
+ 73 2828
= 2829 553
= 2828 1
+ 76 2753
+ 318 2832
+ 96 2756
+ 355 2834
= 2835 388
= 2834 1
+ 76 73
+ 319 2838
+ 96 74
+ 322 2840
= 2841 390
spec 1030 73 1031
refl 2839
law 2844
subst 2842 2838 2554 2843 2845
+ 96 390
+ 322 790
= 2847 2848
spec 1043 319 1044
spec 2849 73 2850
subst 2837 2839 2808 2846 2851
refl 2833
law 2853
subst 2836 2832 2808 2852 2854
spec 1038 2753 1045
subst 2831 2833 2809 2855 2856
refl 2827
law 2858
subst 2830 2826 2809 2857 2859
spec 1982 2754 1988
subst 2807 2827 2810 2860 2861
subst 2807 2810 2785 2825 2862
refl 2803
law 2864
subst 2806 2802 2785 2863 2865
spec 1997 2754 1998
subst 2783 2803 2786 2866 2867
subst 2783 2786 2761 2801 2868
refl 2779
law 2870
subst 2782 2778 2761 2869 2871
spec 2007 2754 2008
subst 2759 2779 2762 2872 2873
subst 2759 2762 2559 2777 2874
+ 1308 2484
+ 1860 2538
= 2877 2005
= 2538 1
+ 2754 0
add0 2754
law 2881
+ 2754 2483
+ 2757 2537
+ 2757 1
= 2884 2885
= 2537 1
+ 320 81
+ 317 2888
* 2889 0
mul0 2889
law 2891
= 2537 868
= 2524 1
+ 81 871
+ 73 873
= 2896 1
+ 81 320
+ 317 2898
+ 73 348
+ 320 2900
= 2901 369
spec 1360 320 1361
refl 2899
law 2904
subst 2902 2898 2888 2903 2905
spec 1450 320 1451
subst 2897 2899 2889 2906 2907
= 2524 553
refl 143
law 2910
subst 2909 133 871 928 2911
subst 2894 2895 2889 2908 2912
refl 2483
law 2914
subst 2893 143 2889 2913 2915
subst 2887 2890 0 2892 2916
refl 2883
law 2918
subst 2886 2483 0 2917 2919
+ 1 2537
= 2538 2921
= 2536 1
* 2754 45
* 2757 45
= 2925 1
* 2753 45
+ 946 2927
* 2756 45
+ 949 2929
= 2930 1
+ 318 2927
+ 355 2929
= 2933 388
= 2929 1
+ 957 1127
+ 960 1128
= 2937 1
+ 319 1127
+ 322 1128
= 2940 390
refl 2939
law 2942
subst 2941 1127 73 1141 2943
+ 1 1128
= 2937 2945
refl 2936
law 2947
subst 2946 957 319 973 2948
subst 2938 2939 2753 2944 2949
* 2756 1
+ 979 84
= 2951 2952
spec 987 73 988
spec 2953 45 2954
subst 2935 2936 2753 2950 2955
refl 2932
law 2957
subst 2934 2927 2753 2956 2958
+ 1 2929
= 2930 2960
refl 2928
law 2962
subst 2961 946 318 997 2963
subst 2931 2932 2754 2959 2964
* 2757 1
+ 1003 2951
= 2966 2967
spec 1012 2753 1013
spec 2968 45 2969
subst 2926 2928 2754 2965 2970
= 2536 46
= 2526 1
+ 73 1019
+ 74 1021
= 2975 1
+ 73 319
+ 318 2977
+ 74 322
+ 355 2979
= 2980 388
spec 1254 319 1255
refl 2978
law 2983
subst 2981 2977 2753 2982 2984
spec 771 319 772
subst 2976 2978 2754 2985 2986
= 2526 557
refl 142
law 2989
subst 2988 129 1019 1077 2990
subst 2973 2974 2754 2987 2991
refl 2482
law 2993
subst 2972 142 2754 2992 2994
subst 2923 2924 2754 2971 2995
refl 2484
law 2997
subst 2922 2482 2754 2996 2998
subst 2879 2883 2880 2920 2999
subst 2879 2880 2754 2882 3000
refl 2876
law 3002
subst 2878 2484 2754 3001 3003
+ 1 2538
= 2539 3005
= 2535 1
+ 1308 0
add0 1308
law 3009
+ 1308 233
+ 1860 279
= 3012 2005
refl 3011
law 3014
subst 3013 233 0 2240 3015
+ 1 279
= 2535 3017
refl 2481
law 3019
subst 3018 234 1308 2226 3020
subst 3007 3011 3008 3016 3021
subst 3007 3008 1308 3010 3022
subst 3006 2481 1308 3023 2542
subst 2752 2876 2755 3004 3024
subst 2752 2755 2559 2875 3025
refl 2749
law 3027
subst 2751 2485 2559 3026 3028
+ 1 2539
= 2547 3030
= 2502 1
+ 320 1243
+ 317 3033
+ 74 3034
+ 348 1245
+ 320 3036
+ 76 3037
= 3038 1
+ 74 3033
+ 317 3040
+ 76 3036
+ 320 3042
= 3043 369
= 3042 1
+ 74 1243
+ 320 3046
+ 76 1245
+ 348 3048
= 3049 392
= 3048 1
+ 74 324
+ 321 3052
+ 76 356
+ 324 3054
= 3055 439
spec 882 324 883
refl 3053
law 3058
subst 3056 3052 2550 3057 3059
spec 1237 324 1238
subst 3051 3053 2551 3060 3061
refl 3047
law 3063
subst 3050 3046 2551 3062 3064
+ 76 392
+ 348 759
= 3066 3067
spec 793 320 794
spec 3068 1243 3069
subst 3045 3047 2552 3065 3070
refl 3041
law 3072
subst 3044 3040 2552 3071 3073
spec 890 3033 891
subst 3039 3041 2553 3074 3075
= 2502 759
= 2501 1
+ 0 3034
spec 3 3034 95
= 2501 2
= 2500 1
+ 320 324
+ 317 321
+ 3083 3084
+ 348 356
+ 3086 3083
= 3087 1
+ 317 1243
+ 320 3089
spec 1471 1243 1472
+ 324 3084
+ 320 3092
+ 356 3083
+ 348 3094
= 3095 392
= 3094 1
+ 317 1268
+ 356 324
+ 320 3099
= 3100 369
refl 3098
law 3102
subst 3101 1268 1243 1272 3103
spec 1731 321 1732
subst 3097 3098 3089 3104 3105
refl 3093
law 3107
subst 3096 3092 3089 3106 3108
+ 3086 1
= 3110 1721
spec 630 324 631
spec 3111 3084 3112
subst 3088 3093 3090 3109 3113
subst 3088 3090 3034 3091 3114
+ 3083 2475
+ 3086 2474
= 3117 3110
= 2474 1
+ 1 17
* 96 3120
+ 5 82
* 126 3122
= 3123 1
+ 97 223
+ 131 222
= 3126 1
+ 317 223
+ 320 222
= 3129 369
refl 3128
law 3131
subst 3130 223 321 1276 3132
= 3126 1280
refl 3125
law 3135
subst 3134 97 317 910 3136
subst 3127 3128 3084 3133 3137
spec 1520 17 1526
subst 3124 3125 3084 3138 3139
= 2474 127
= 204 1498
spec 15 17 95
spec 3142 1 3143
refl 2475
law 3145
subst 3141 25 3120 3144 3146
subst 3119 3121 3084 3140 3147
refl 3116
law 3149
subst 3118 2475 3084 3148 3150
+ 1 2474
= 2500 3152
= 2460 1
+ 17 81
* 156 3155
= 3156 1
+ 287 275
= 3158 1
+ 348 275
= 3160 392
refl 3129
law 3162
subst 3161 222 324 1282 3163
= 3158 2334
refl 3126
law 3166
subst 3165 131 320 919 3167
subst 3159 3129 3083 3164 3168
spec 1561 82 1567
subst 3157 3126 3083 3169 3170
= 2460 157
spec 1532 5 1533
refl 2474
law 3174
subst 3172 2468 3122 3173 3175
subst 3154 3123 3083 3171 3176
refl 2476
law 3178
subst 3153 2474 3083 3177 3179
subst 3082 3116 3085 3151 3180
subst 3082 3085 3034 3115 3181
refl 2477
law 3183
subst 3081 2476 3034 3182 3184
subst 3078 3079 3034 3080 3185
refl 2478
law 3187
subst 3077 2477 3034 3186 3188
subst 3032 3035 2553 3076 3189
refl 2532
law 3191
subst 3031 2478 2553 3190 3192
subst 2549 2749 2560 3029 3193
subst 2549 2560 335 2748 3194
subst 2548 2532 335 3195 3192
+ 323 76
+ 322 3197
+ 319 3198
+ 318 3199
+ 81 655
+ 324 3201
+ 321 3202
+ 320 3203
+ 317 3204
+ 3200 3205
+ 350 96
+ 349 3207
+ 322 3208
+ 355 3209
+ 356 326
+ 324 3211
+ 348 3212
+ 320 3213
+ 3210 3214
= 3215 1
+ 3199 3205
+ 318 3217
+ 3209 3214
+ 355 3219
= 3220 388
= 3219 1
+ 3198 3205
+ 319 3223
+ 3208 3214
+ 322 3225
= 3226 390
= 3225 1
+ 320 419
+ 317 3229
+ 322 3230
+ 348 423
+ 320 3232
+ 349 3233
= 3234 1
+ 322 3229
+ 317 3236
+ 349 3232
+ 320 3238
= 3239 369
= 3238 1
+ 320 434
+ 348 436
= 3243 392
refl 3242
law 3245
subst 3244 434 331 452 3246
spec 1878 419 1879
subst 3241 3242 332 3247 3248
refl 3237
law 3250
subst 3240 3236 332 3249 3251
spec 1481 3229 1482
subst 3235 3237 1625 3252 3253
+ 3197 3205
+ 322 3255
+ 3207 3214
+ 349 3257
= 3258 441
= 3257 1
+ 320 477
+ 317 3261
+ 323 3262
+ 348 481
+ 320 3264
+ 350 3265
= 3266 1
+ 323 3261
+ 317 3268
+ 350 3264
+ 320 3270
= 3271 369
= 3270 1
+ 320 492
+ 348 494
= 3275 392
refl 3274
law 3277
subst 3276 492 419 509 3278
spec 1906 477 1907
subst 3273 3274 3229 3279 3280
refl 3269
law 3282
subst 3272 3268 3229 3281 3283
spec 1914 3261 1915
subst 3267 3269 3230 3284 3285
+ 76 3205
+ 323 3287
+ 96 3214
+ 350 3289
= 3290 498
= 3289 1
+ 76 3204
+ 317 3293
+ 96 3213
+ 320 3295
= 3296 369
= 3295 1
+ 76 3203
+ 320 3299
+ 96 3212
+ 348 3301
= 3302 392
= 3301 1
+ 76 3202
+ 321 3305
+ 96 3211
+ 324 3307
= 3308 439
= 3307 1
+ 76 3201
+ 324 3311
+ 96 326
+ 356 3313
= 3314 551
= 3313 1
+ 76 655
+ 81 3317
+ 96 325
+ 73 3319
= 3320 553
= 3319 1
+ 73 1219
+ 74 1955
= 3324 557
refl 3323
law 3326
subst 3325 1219 325 1958 3327
+ 96 557
+ 74 790
= 3329 3330
spec 1043 73 1044
spec 3331 74 3332
subst 3322 3323 326 3328 3333
refl 3318
law 3335
subst 3321 3317 326 3334 3336
+ 96 553
= 3338 1981
spec 1043 81 1044
spec 3339 655 3340
subst 3316 3318 327 3337 3341
refl 3312
law 3343
subst 3315 3311 327 3342 3344
+ 96 551
+ 356 790
= 3346 3347
spec 1043 324 1044
spec 3348 3201 3349
subst 3310 3312 328 3345 3350
refl 3306
law 3352
subst 3309 3305 328 3351 3353
+ 96 439
+ 324 790
= 3355 3356
spec 1043 321 1044
spec 3357 3202 3358
subst 3304 3306 477 3354 3359
refl 3300
law 3361
subst 3303 3299 477 3360 3362
spec 1964 3203 1965
subst 3298 3300 3261 3363 3364
refl 3294
law 3366
subst 3297 3293 3261 3365 3367
spec 1973 3204 1974
subst 3292 3294 3262 3368 3369
refl 3288
law 3371
subst 3291 3287 3262 3370 3372
+ 3207 1
= 3374 1333
spec 600 76 601
spec 3375 3205 3376
subst 3260 3288 3263 3373 3377
subst 3260 3263 3230 3286 3378
refl 3256
law 3380
subst 3259 3255 3230 3379 3381
+ 3208 1
+ 349 3374
= 3383 3384
spec 615 3197 616
spec 3385 3205 3386
subst 3228 3256 3231 3382 3387
subst 3228 3231 1625 3254 3388
refl 3224
law 3390
subst 3227 3223 1625 3389 3391
+ 3209 1
+ 322 3383
= 3393 3394
spec 1833 3198 1834
spec 3395 3205 3396
subst 3222 3224 1626 3392 3397
subst 3222 1626 1606 1636 3398
refl 3218
law 3400
subst 3221 3217 1606 3399 3401
+ 3210 1
+ 355 3393
= 3403 3404
spec 1847 3199 1848
spec 3405 3205 3406
subst 3216 3218 1607 3402 3407
subst 3216 1607 335 1618 3408
+ 3200 2490
+ 3210 2529
= 3411 3403
= 2529 1
+ 657 2889
+ 348 73
+ 320 3415
+ 662 3416
= 3417 1
+ 320 3202
+ 317 3419
+ 321 3420
+ 348 3211
+ 320 3422
+ 324 3423
= 3424 1
+ 321 3419
+ 317 3426
+ 324 3422
+ 320 3428
= 3429 369
spec 1657 3202 1658
refl 3427
law 3432
subst 3430 3426 3204 3431 3433
spec 1665 3419 1666
subst 3425 3427 3205 3434 3435
+ 656 2889
+ 321 3437
+ 661 3416
+ 324 3439
= 3440 439
= 3439 1
+ 320 3201
+ 317 3443
+ 324 3444
+ 348 326
+ 320 3446
+ 356 3447
= 3448 1
+ 324 3443
+ 317 3450
+ 356 3446
+ 320 3452
= 3453 369
spec 1722 3201 1723
refl 3451
law 3456
subst 3454 3450 3419 3455 3457
spec 1731 3443 1732
subst 3449 3451 3420 3458 3459
+ 655 2889
+ 324 3461
+ 325 3416
+ 356 3463
= 3464 551
= 3463 1
+ 81 74
+ 320 3467
+ 317 3468
+ 73 3469
+ 348 2554
+ 320 3471
+ 74 3472
= 3473 1
+ 73 3468
+ 317 3475
+ 74 3471
+ 320 3477
= 3478 369
= 3477 1
+ 73 3467
+ 320 3481
+ 348 2665
= 3483 392
spec 1766 74 1767
refl 3482
law 3486
subst 3484 3481 3201 3485 3487
spec 1792 3467 1793
subst 3480 3482 3443 3488 3489
refl 3476
law 3491
subst 3479 3475 3443 3490 3492
spec 1801 3468 1802
subst 3474 3476 3444 3493 3494
+ 74 2889
+ 73 3496
+ 76 3416
+ 74 3498
= 3499 557
= 3498 1
+ 74 2888
+ 317 3502
+ 76 3415
+ 320 3504
= 3505 369
= 3504 1
+ 74 81
+ 320 3508
+ 348 2838
= 3510 392
spec 882 81 883
refl 3509
law 3513
subst 3511 3508 3467 3512 3514
spec 3068 81 3069
subst 3507 3509 3468 3515 3516
refl 3503
law 3518
subst 3506 3502 3468 3517 3519
spec 890 2888 891
subst 3501 3503 3469 3520 3521
refl 3497
law 3523
subst 3500 3496 3469 3522 3524
spec 811 2889 817
subst 3466 3497 3470 3525 3526
subst 3466 3470 3444 3495 3527
refl 3462
law 3529
subst 3465 3461 3444 3528 3530
spec 826 2889 832
subst 3442 3462 3445 3531 3532
subst 3442 3445 3420 3460 3533
refl 3438
law 3535
subst 3441 3437 3420 3534 3536
spec 841 2889 847
subst 3418 3438 3421 3537 3538
subst 3418 3421 3205 3436 3539
+ 657 2489
+ 662 2528
= 3542 839
= 2528 1
+ 2889 0
add0 2889
law 3546
+ 2889 2488
+ 3416 2527
+ 3416 1
= 3549 3550
= 2527 1
* 2754 0
mul0 2754
law 3554
= 2527 868
refl 2488
law 3557
subst 3556 142 2754 2992 3558
subst 3552 3553 0 3555 3559
refl 3548
law 3561
subst 3551 2488 0 3560 3562
+ 1 2527
= 2528 3564
= 2525 1
* 2889 45
* 3416 45
= 3568 1
* 2888 45
+ 2041 3570
* 3415 45
+ 2044 3572
= 3573 1
+ 317 3570
+ 320 3572
= 3576 369
= 3572 1
+ 2044 2149
+ 2053 1127
= 3580 1
+ 320 2149
+ 348 1127
= 3583 392
refl 3582
law 3585
subst 3584 2149 81 2160 3586
+ 1 1127
= 3580 3588
refl 3579
law 3590
subst 3589 2044 320 2063 3591
subst 3581 3582 2888 3587 3592
* 3415 1
+ 2069 2166
= 3594 3595
spec 2076 81 2077
spec 3596 45 3597
subst 3578 3579 2888 3593 3598
refl 3575
law 3600
subst 3577 3570 2888 3599 3601
+ 1 3572
= 3573 3603
refl 3571
law 3605
subst 3604 2041 317 2086 3606
subst 3574 3575 2889 3602 3607
* 3416 1
+ 2092 3594
= 3609 3610
spec 2098 2888 2099
spec 3611 45 3612
subst 3569 3571 2889 3608 3613
= 2525 46
refl 2487
law 3616
subst 3615 143 2889 2913 3617
subst 3566 3567 2889 3614 3618
refl 2489
law 3620
subst 3565 2487 2889 3619 3621
subst 3544 3548 3545 3563 3622
subst 3544 3545 2889 3547 3623
refl 3541
law 3625
subst 3543 2489 2889 3624 3626
+ 1 2528
= 2529 3628
= 2523 1
+ 657 0
add0 657
law 3632
+ 657 221
+ 662 303
= 3635 839
refl 3634
law 3637
subst 3636 221 0 1405 3638
+ 1 303
= 2523 3640
refl 2486
law 3642
subst 3641 227 657 1299 3643
subst 3630 3634 3631 3639 3644
subst 3630 3631 657 3633 3645
refl 2490
law 3647
subst 3629 2486 657 3646 3648
subst 3413 3541 3414 3627 3649
subst 3413 3414 3205 3540 3650
refl 3410
law 3652
subst 3412 2490 3205 3651 3653
+ 1 2529
= 2530 3655
= 2498 1
+ 319 1349
+ 318 3658
+ 76 3659
+ 322 1351
+ 355 3661
+ 96 3662
= 3663 1
+ 76 3658
+ 318 3665
+ 96 3661
+ 355 3667
= 3668 388
= 3667 1
+ 76 1349
+ 319 3671
+ 96 1351
+ 322 3673
= 3674 390
= 3673 1
+ 76 323
+ 322 3677
+ 96 350
+ 349 3679
= 3680 441
spec 1030 323 1031
refl 3678
law 3683
subst 3681 3677 3197 3682 3684
spec 1343 323 1344
subst 3676 3678 3198 3685 3686
refl 3672
law 3688
subst 3675 3671 3198 3687 3689
spec 2849 1349 2850
subst 3670 3672 3199 3690 3691
refl 3666
law 3693
subst 3669 3665 3199 3692 3694
spec 1038 3658 1045
subst 3664 3666 3200 3695 3696
= 2498 790
= 2497 1
+ 0 3659
spec 3 3659 95
= 2497 2
= 2496 1
+ 319 323
+ 318 322
+ 3704 3705
+ 322 350
+ 355 349
+ 3707 3708
= 3709 1
+ 318 1349
+ 319 3711
spec 2300 1349 2301
+ 323 3705
+ 319 3714
+ 350 3708
+ 322 3716
= 3717 390
= 3716 1
+ 318 1374
+ 350 349
+ 355 3721
= 3722 388
refl 3720
law 3724
subst 3723 1374 1349 1378 3725
spec 524 322 525
subst 3719 3720 3711 3726 3727
refl 3715
law 3729
subst 3718 3714 3711 3728 3730
+ 3707 1
= 3732 514
spec 1833 323 1834
spec 3733 3705 3734
subst 3710 3715 3712 3731 3735
subst 3710 3712 3659 3713 3736
+ 3704 2368
+ 3707 2495
= 3739 3732
= 2495 1
* 126 3120
* 156 3122
= 3743 1
+ 127 217
+ 161 281
= 3746 1
+ 318 217
+ 355 281
= 3749 388
refl 3748
law 3751
subst 3750 217 322 1382 3752
= 3746 1386
refl 3745
law 3755
subst 3754 127 318 1062 3756
subst 3747 3748 3705 3753 3757
spec 1523 17 2340
subst 3744 3745 3705 3758 3759
= 2495 157
refl 2368
law 3762
subst 3761 25 3120 3144 3763
subst 3741 3742 3705 3760 3764
refl 3738
law 3766
subst 3740 2368 3705 3765 3767
+ 1 2495
= 2496 3769
= 2456 1
* 96 3122
* 126 3155
= 3773 1
+ 101 216
+ 217 280
= 3776 1
+ 319 216
+ 322 280
= 3779 390
refl 3778
law 3781
subst 3780 216 323 1388 3782
= 3776 1512
refl 3775
law 3785
subst 3784 101 319 1068 3786
subst 3777 3778 3704 3783 3787
spec 2370 82 2371
subst 3774 3775 3704 3788 3789
= 2456 127
refl 2470
law 3792
subst 3791 2468 3122 3173 3793
subst 3771 3772 3704 3790 3794
refl 2471
law 3796
subst 3770 2470 3704 3795 3797
subst 3703 3738 3706 3768 3798
subst 3703 3706 3659 3737 3799
refl 2472
law 3801
subst 3702 2471 3659 3800 3802
subst 3699 3700 3659 3701 3803
refl 2473
law 3805
subst 3698 2472 3659 3804 3806
subst 3657 3660 3200 3697 3807
refl 2492
law 3809
subst 3656 2473 3200 3808 3810
subst 2531 3410 3206 3654 3811
subst 2531 3206 335 3409 3812
subst 2531 335 2532 3196 3813
subst 2531 2532 2493 2546 3814
mp 2494 2522 3815
intro 3816
+ 46 2537
+ 2535 3818
+ 2525 868
+ 2523 3820
= 3819 3821
= 1 2526
subst 3823 142 143 95 2990
+ 46 279
+ 2525 2537
+ 3825 3826
+ 304 868
+ 3828 3826
= 3827 3829
+ 227 233
+ 2487 2483
+ 3831 3832
refl 3833
law 3834
subst 3830 226 220 2410 3835
subst 3822 143 142 3824 3836
mp 2491 3817 3837
mp 2479 2480 3838
intro 3839
mp 2467 2469 3840
intro 3841
mp 2454 95 3842
intro 3843
gen 3844
mp 146 95 3845
intro 3846
dne 3847
mp 2445 95 3848
intro 3849
gen 3850
mp 149 95 3851
intro 3852
dne 3853
intro 3854
mp 152 2436 3855
intro 3856
mp 155 95 3857
intro 3858
gen 3859
mp 91 95 3860
intro 3861
dne 3862
mp 125 95 3863
intro 3864
gen 3865
mp 94 95 3866
intro 3867
dne 3868
intro 3869
gen 3870
gen 3871
gen 3872
gen 3873
gen 3874
gen 3875
intro 3876
+ 82 17
* 3878 5
= 3879 1
* 1 18
* 5 3878
= 3882 1
* 1 17
+ 3884 55
* 5 82
* 5 17
+ 3886 3887
= 3888 1
+ 61 55
* 82 5
+ 3891 3887
+ 3891 1
= 3892 3893
spec 57 1 95
spec 56 5 3895
refl 3890
law 3897
subst 3894 55 50 3896 3898
+ 1 3887
= 3888 3900
spec 56 17 3895
refl 3885
law 3903
subst 3901 3884 61 3902 3904
subst 3889 3890 68 3899 3905
* 5 204
+ 3886 50
= 3907 3908
spec 65 1 95
spec 64 17 3910
spec 3909 5 3911
subst 3883 3885 68 3906 3912
* 3878 1
* 1 3878
= 3914 3915
spec 57 18 95
spec 3916 1 3917
subst 3880 3881 68 3913 3918
gen 3919
gen 3920
gen 3921
mp 72 3877 3922
intro 3923
s 1
+ 5 3925
* 17 3926
* 17 3925
+ 60 3928
= 3927 3929
imp 63 3930
all 3931
+ 1 0
* 5 3933
* 5 0
+ 50 3935
= 3934 3936
ind 63
+ 5 0
* 17 3939
= 3940 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 3944 3945
* 17 0
= 1 3947
mul0 5
law 3949
refl 3935
law 3951
subst 3948 3935 0 3950 3952
refl 3943
law 3954
subst 3946 0 3935 3953 3955
= 1 3944
add0 50
law 3958
subst 3957 3943 50 3959 3955
subst 3942 3943 3936 3956 3960
= 3940 61
add0 1
law 3963
refl 3934
law 3965
subst 3962 3933 1 3964 3966
subst 3941 50 3936 3961 3967
mp 3937 3938 3968
+ 17 6
* 82 3970
= 3971 1
* 17 9
s 18
* 82 3974
= 3975 1
+ 59 17
* 82 18
+ 3978 82
= 3979 1
+ 62 17
* 82 17
+ 3982 3891
+ 3983 82
= 3984 1
+ 61 17
+ 60 3986
+ 3891 82
+ 3982 3988
+ 3982 1
= 3989 3990
* 82 6
= 1 3992
mulS 17 1
law 3994
refl 3928
law 3996
subst 3993 3928 3986 3995 3997
refl 3987
law 3999
subst 3991 3986 3928 3998 4000
+ 3983 1
+ 3982 3893
= 4002 4003
* 81 82
+ 4005 5
+ 4006 1
+ 4005 8
= 4007 4008
all 4009
spec 23 60 95
spec 4010 61 4011
spec 4004 17 4012
subst 3985 3987 3929 4001 4013
= 3979 1498
refl 3977
law 4016
subst 4015 59 62 95 4017
subst 3980 3981 3929 4014 4018
mulS 17 8
law 4020
subst 3976 3977 3929 4019 4021
* 82 1
= 3971 4023
addS 5 1
law 4025
refl 3927
law 4027
subst 4024 3926 9 4026 4028
subst 3972 3973 3929 4022 4029
intro 4030
gen 4031
mp 3932 3969 4032
gen 4033
gen 4034
mp 66 3924 4035
intro 4036
* 5 3925
* 3925 5
= 4038 4039
imp 56 4040
all 4041
= 868 42
ind 56
= 3935 1
* 0 5
= 1 4046
spec 43 1 95
refl 42
law 4049
subst 4047 42 0 4048 4050
mul0 1
law 4052
subst 4045 0 42 4051 4053
mp 4043 4044 4054
* 17 6
= 4056 1
+ 50 5
+ 60 17
= 4059 1
+ 55 5
* 6 17
= 1 4062
spec 53 1 95
spec 52 5 4064
refl 4039
law 4066
subst 4063 4039 4061 4065 4067
= 4059 3120
refl 4058
law 4070
subst 4069 50 55 95 4071
subst 4060 4061 4039 4068 4072
mulS 5 1
law 4074
subst 4057 4058 4039 4073 4075
intro 4076
gen 4077
mp 4042 4055 4078
gen 4079
mp 58 4037 4080
intro 4081
* 6 3925
+ 4038 3925
= 4083 4084
imp 52 4085
all 4086
* 3925 0
+ 868 0
= 4088 4089
ind 52
* 6 0
= 4092 1
= 0 1
+ 3935 0
= 1 4095
add0 868
law 4097
refl 4089
law 4099
subst 4096 4089 868 4098 4100
= 1 3935
refl 868
law 4103
subst 4102 868 0 4053 4104
subst 4094 868 4089 4101 4105
mul0 3925
law 4107
subst 4093 0 4089 4106 4108
mp 4090 4091 4109
s 17
* 4111 6
= 4112 1
+ 49 6
* 4111 5
+ 4115 4111
= 4116 1
+ 51 6
+ 60 5
+ 4119 4111
= 4120 1
+ 51 5
s 4122
+ 4119 17
s 4124
= 4125 1
+ 4058 1
s 4127
+ 4059 5
s 4129
= 4130 1
+ 4058 3925
+ 4059 6
+ 1 6
= 4133 4134
= 1 4056
refl 4038
law 4137
subst 4136 4038 4058 4075 4138
refl 4132
law 4140
subst 4135 4058 4038 4139 4141
= 1 4133
addS 4058 1
law 4144
subst 4143 4132 4128 4145 4141
subst 4131 4132 4084 4142 4146
= 4125 3925
+ 4119 1
+ 3945 5
= 4149 4150
+ 3982 5
+ 4152 1
+ 3990 5
= 4153 4154
all 4155
spec 29 50 95
spec 4156 1 4157
spec 4151 5 4158
refl 4123
law 4160
subst 4148 4122 4127 4159 4161
subst 4126 4128 4084 4147 4162
addS 51 5
law 4164
subst 4121 4123 4084 4163 4165
+ 1 4111
= 4116 4167
refl 4114
law 4169
subst 4168 49 51 95 4170
subst 4117 4118 4084 4166 4171
mulS 6 1
law 4173
subst 4113 4114 4084 4172 4174
intro 4175
gen 4176
mp 4087 4110 4177
gen 4178
mp 54 4082 4179
intro 4180
* 5 45
= 4182 1
+ 868 1
+ 3935 5
= 4185 1
spec 3 1 95
= 4185 13
refl 4184
law 4189
subst 4188 868 0 4053 4190
subst 4186 2 1 4187 4191
mulS 1 0
law 4193
subst 4183 4184 1 4192 4194
gen 4195
mp 48 4181 4196
intro 4197
* 0 3925
= 4199 0
imp 43 4200
all 4201
* 0 0
= 4203 0
ind 43
mul0 0
law 4206
mp 4204 4205 4207
* 0 6
= 4209 1
+ 42 0
+ 4046 0
= 4212 1
add0 42
law 4214
subst 4213 42 0 95 4215
mulS 0 1
law 4217
subst 4210 4211 0 4216 4218
intro 4219
gen 4220
mp 4202 4208 4221
mp 44 4198 4222
intro 4223
+ 17 3925
= 4225 3926
imp 4226 37
imp 38 4227
all 4228
= 3939 3933
= 5 1
imp 4230 4231
ind 38
= 17 1
+ 17 0
= 4235 1
subst 4236 3933 1 3964 95
= 1 4235
add0 5
law 4239
refl 3939
law 4241
subst 4238 3939 5 4240 4242
subst 4234 3939 1 4237 4243
intro 4244
mp 4232 4233 4245
s 25
= 4247 9
inj 25 8
law 4249
s 2468
= 4251 1
+ 82 6
= 4253 1
subst 4254 3926 9 4026 95
= 1 4253
addS 17 1
law 4257
refl 4225
law 4259
subst 4256 4225 4247 4258 4260
subst 4252 4225 9 4255 4261
mp 4248 4250 4262
mp 36 95 4263
intro 4264
intro 4265
gen 4266
mp 4229 4246 4267
gen 4268
gen 4269
mp 41 4224 4270
intro 4271
+ 82 18
= 4273 1
+ 3878 5
= 4275 1
+ 201 1
+ 188 1
+ 17 204
= 4278 4279
+ 2468 1
+ 82 8
= 4281 4282
all 4283
spec 23 5 95
spec 4284 17 4285
spec 4280 1 4286
= 4275 13
spec 3142 5 3143
refl 19
law 4290
subst 4288 18 201 4289 4291
subst 4276 4277 31 4287 4292
= 1 4275
+ 3878 1
+ 82 25
= 4295 4296
+ 244 1
+ 81 8
= 4298 4299
all 4300
spec 23 17 95
spec 4301 5 4302
spec 4297 1 4303
subst 4294 19 20 4304 4291
subst 4274 19 31 4293 4305
gen 4306
gen 4307
gen 4308
mp 35 4272 4309
intro 4310
+ 17 13
+ 2468 17
= 1 4313
spec 4301 1 4302
spec 4283 5 4315
refl 26
law 4317
subst 4314 26 4312 4316 4318
= 4273 204
= 25 3120
spec 15 5 95
spec 4321 1 4322
refl 20
law 4324
subst 4320 8 13 4323 4325
subst 4274 4312 26 4319 4326
subst 4276 20 26 4327 4304
gen 4328
gen 4329
gen 4330
mp 30 4311 4331
intro 4332
+ 18 3925
+ 17 3926
= 4334 4335
imp 21 4336
all 4337
+ 8 0
+ 5 3933
= 4339 4340
ind 21
+ 18 0
= 4343 1
= 18 25
= 1 3939
refl 3933
law 4347
subst 4346 3933 1 3964 4348
refl 8
law 4350
subst 4345 1 3933 4349 4351
add0 8
law 4353
subst 4344 8 4340 4352 4354
mp 4341 4342 4355
+ 3878 6
= 4357 1
s 19
s 4275
= 4360 1
s 20
s 4273
= 4363 1
+ 17 9
+ 82 3974
= 4366 204
= 1 3970
refl 3926
law 4369
subst 4368 3926 9 4026 4370
refl 4365
law 4372
subst 4367 9 3926 4371 4373
= 1 4366
addS 17 8
law 4376
subst 4375 4365 4362 4377 4373
subst 4364 4365 4335 4374 4378
= 4360 3925
refl 4359
law 4381
subst 4380 19 20 95 4382
subst 4361 4362 4335 4379 4383
addS 18 1
law 4385
subst 4358 4359 4335 4384 4386
intro 4387
gen 4388
mp 4338 4356 4389
gen 4390
gen 4391
mp 24 4333 4392
intro 4393
+ 3925 5
= 3926 4395
imp 14 4396
all 4397
= 3933 2
ind 14
= 3939 1
+ 0 5
= 1 4402
refl 2
law 4404
subst 4403 2 1 4187 4405
subst 4401 1 2 4406 3964
mp 4399 4400 4407
= 3970 1
= 3974 1
s 13
+ 6 17
= 1 4412
spec 11 1 95
spec 10 5 4414
refl 4395
law 4416
subst 4413 4395 4411 4415 4417
= 3974 3925
refl 9
law 4420
subst 4419 8 13 95 4421
subst 4410 4411 4395 4418 4422
subst 4409 9 4395 4423 4026
intro 4424
gen 4425
mp 4398 4408 4426
gen 4427
mp 16 4394 4428
intro 4429
+ 6 3925
s 3926
= 4431 4432
imp 10 4433
all 4434
+ 3925 0
s 3933
= 4436 4437
ind 10
+ 6 0
= 4440 1
= 6 3925
refl 3925
law 4443
subst 4442 1 3933 4349 4444
add0 3925
law 4446
subst 4441 3925 4437 4445 4447
mp 4438 4439 4448
+ 4111 6
= 4450 1
s 7
+ 4111 5
s 4453
= 4454 1
s 9
s 3974
= 4457 3925
refl 4456
law 4459
subst 4458 9 3926 4371 4460
= 4454 3925
refl 4452
law 4463
subst 4462 7 9 95 4464
subst 4455 4456 4432 4461 4465
addS 6 1
law 4467
subst 4451 4452 4432 4466 4468
intro 4469
gen 4470
mp 4435 4449 4471
gen 4472
mp 12 4430 4473
intro 4474
+ 0 3925
= 4476 3925
imp 3 4477
all 4478
+ 0 0
= 4480 0
ind 3
add0 0
law 4483
mp 4481 4482 4484
+ 0 6
= 4486 1
s 2
s 4402
= 4489 3925
refl 4488
law 4491
subst 4490 2 1 95 4492
addS 0 1
law 4494
subst 4487 4488 3925 4493 4495
intro 4496
gen 4497
mp 4479 4485 4498
mp 4 4475 4499"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (0 + ((n1 * n6) + (n0 * n7)))) = (n3 + (0 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (0 + ((n1 * n6) + (n0 * n7)))) = (n5 + (0 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (0 + ((n1 * n6) + (n0 * n7)))) = (n5 + (0 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (0 + ((n1 * n6) + (n0 * n7)))) = (n3 + (0 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))))) → (((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (0 + ((n1 * n6) + (n0 * n7)))) = (n3 + (0 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (0 + ((n1 * n6) + (n0 * n7)))) = (n5 + (0 + ((n0 * n6) + (n1 * n7)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (0 + ((n1 * n6) + (n0 * n7)))) = (n5 + (0 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (0 + ((n1 * n6) + (n0 * n7)))) = (n3 + (0 + ((n0 * n6) + (n1 * n7)))))))))))))))) :=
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
