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
v n2
v n9
* 2 3
v n3
v n8
* 5 6
+ 4 7
+ 1 8
v n1
* 6 10
v n0
* 3 12
+ 11 13
+ 9 14
+ 0 15
v n6
v n5
* 5 3
* 2 6
+ 19 20
+ 18 21
* 3 10
* 6 12
+ 23 24
+ 22 25
+ 17 26
= 16 27
bot
imp 28 29
all 30
imp 31 29
imp 32 29
all 33
imp 34 29
+ 1 14
+ 0 36
+ 18 25
+ 17 38
= 37 39
imp 40 29
all 41
imp 42 29
imp 43 29
all 44
imp 45 29
imp 35 46
imp 46 35
imp 48 29
imp 47 49
imp 50 29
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
imp 95 90
* 17 77
v n3
* 98 75
+ 97 99
+ 74 100
+ 101 79
+ 73 102
* 98 77
* 17 75
+ 104 105
+ 83 106
+ 107 86
+ 82 108
= 103 109
imp 110 90
all 111
imp 112 90
imp 113 90
all 114
imp 115 90
imp 96 116
imp 116 96
hyp
v n10
* 120 1
+ 84 121
+ 83 122
+ 75 123
* 120 5
+ 125 78
+ 82 126
+ 73 127
= 124 128
imp 129 90
all 130
imp 131 90
imp 132 90
all 133
imp 134 90
v n11
* 136 1
+ 125 137
+ 82 138
+ 77 139
* 136 5
+ 141 121
+ 73 142
+ 75 143
= 140 144
imp 145 90
all 146
imp 147 90
imp 148 90
all 149
imp 150 90
+ 74 17
* 77 152
+ 153 121
+ 83 154
+ 75 155
* 120 152
+ 157 78
+ 82 158
+ 73 159
= 156 160
imp 161 90
all 162
imp 163 90
+ 98 5
spec 149 165 119
* 75 165
* 77 25
+ 167 168
+ 74 169
+ 73 170
* 77 165
* 75 25
+ 172 173
+ 83 174
+ 82 175
= 171 176
spec 162 25 119
* 103 45
* 109 0
+ 179 180
* 109 45
* 103 0
+ 182 183
= 181 184
+ 171 184
+ 176 184
= 186 187
* 120 165
+ 153 189
+ 83 190
+ 75 191
+ 192 1
+ 157 172
+ 82 194
+ 73 195
+ 196 1
= 193 197
= 192 196
imp 198 199
+ 83 98
* 120 201
* 136 152
+ 202 203
+ 82 204
+ 77 205
+ 206 1
= 207 8
= 206 5
imp 208 209
all 210
spec 40 171 119
spec 211 176 212
spec 200 184 213
mp 188 214 119
intro 215
* 74 120
+ 217 104
+ 82 218
* 120 17
+ 220 84
+ 219 221
+ 73 222
* 223 45
* 98 120
* 74 77
+ 225 226
+ 83 227
* 77 17
+ 229 125
+ 228 230
+ 75 231
* 232 0
+ 224 233
+ 192 234
= 235 1
+ 176 181
+ 196 234
= 197 238
* 232 45
* 223 0
+ 240 241
= 1 242
refl 181
law 244
subst 243 181 184 119 245
refl 187
law 247
subst 239 184 181 246 248
* 1 75
* 1 77
* 5 75
* 5 77
+ 82 73
+ 83 254
+ 74 255
+ 104 256
+ 99 257
+ 97 258
+ 105 259
+ 253 260
+ 252 261
+ 251 262
+ 250 263
+ 196 242
= 1 265
= 265 1
+ 83 82
+ 104 268
+ 105 269
+ 253 270
+ 250 271
+ 74 73
+ 99 273
+ 97 274
+ 252 275
+ 251 276
+ 272 277
* 17 120
+ 217 254
+ 104 280
+ 279 281
+ 253 282
* 5 120
+ 83 75
+ 226 285
+ 225 286
+ 97 287
+ 284 288
+ 283 289
= 290 1
+ 271 277
+ 250 292
+ 282 289
+ 253 294
+ 253 1
= 295 296
= 294 1
+ 252 260
+ 251 299
+ 253 300
+ 73 75
+ 82 302
+ 83 303
+ 217 304
+ 226 305
+ 225 306
+ 104 307
+ 97 308
+ 284 309
+ 279 310
= 311 1
+ 253 299
+ 251 313
+ 279 309
+ 284 315
+ 284 1
= 316 317
+ 97 1
+ 279 319
+ 279 1
+ 97 321
= 320 322
* 98 136
+ 324 8
+ 324 1
+ 5 326
= 325 327
all 328
spec 34 253 119
spec 329 252 330
spec 323 260 331
refl 314
law 333
subst 318 313 262 332 334
+ 279 317
+ 284 321
= 336 337
spec 329 251 330
spec 338 299 339
subst 312 314 263 335 340
+ 270 277
+ 253 342
+ 281 289
+ 279 344
= 345 321
= 344 1
+ 252 259
+ 251 348
+ 105 349
+ 97 307
+ 284 351
+ 104 352
= 353 1
+ 105 348
+ 251 355
+ 104 351
+ 284 357
= 358 317
+ 104 319
+ 104 1
+ 97 361
= 360 362
+ 217 8
+ 217 1
+ 5 365
= 364 366
all 367
spec 34 105 119
spec 368 252 369
spec 363 259 370
refl 356
law 372
subst 359 355 299 371 373
+ 104 317
+ 284 361
= 375 376
spec 368 251 369
spec 377 348 378
subst 354 356 300 374 379
+ 269 277
+ 105 381
+ 280 289
+ 104 383
= 384 361
= 383 1
+ 99 256
+ 97 387
+ 252 388
+ 251 389
+ 104 390
+ 226 304
+ 225 392
+ 97 393
+ 284 394
+ 217 395
= 396 1
+ 104 389
+ 251 398
+ 217 394
+ 284 400
= 401 317
= 400 1
+ 104 388
+ 252 404
+ 217 393
+ 97 406
= 407 319
= 406 1
+ 104 387
+ 97 410
+ 217 392
+ 225 412
+ 225 1
= 413 414
+ 226 1
+ 217 416
+ 226 365
= 417 418
* 83 136
+ 420 8
+ 420 1
+ 5 422
= 421 423
all 424
spec 34 104 119
spec 425 99 426
spec 419 256 427
refl 411
law 429
subst 415 410 258 428 430
+ 217 414
+ 225 365
= 432 433
spec 425 97 426
spec 434 387 435
subst 409 411 259 431 436
refl 405
law 438
subst 408 404 259 437 439
+ 217 319
+ 97 365
= 441 442
spec 425 252 426
spec 443 388 444
subst 403 405 348 440 445
refl 399
law 447
subst 402 398 348 446 448
+ 217 317
+ 284 365
= 450 451
spec 425 251 426
spec 452 389 453
subst 397 399 349 449 454
+ 268 277
+ 104 456
+ 254 289
+ 217 458
= 459 365
= 458 1
+ 74 254
+ 99 462
+ 97 463
+ 252 464
+ 251 465
+ 83 466
+ 83 302
+ 226 468
+ 225 469
+ 97 470
+ 284 471
+ 82 472
= 473 1
+ 83 465
+ 251 475
+ 82 471
+ 284 477
= 478 317
= 477 1
+ 83 464
+ 252 481
+ 82 470
+ 97 483
= 484 319
= 483 1
+ 83 463
+ 97 487
+ 82 469
+ 225 489
= 490 414
= 489 1
+ 83 462
+ 99 493
+ 82 468
+ 226 495
= 496 416
+ 83 1
+ 82 498
+ 82 1
+ 83 500
= 499 501
+ 73 8
+ 73 1
+ 5 504
= 503 505
all 506
spec 34 83 119
spec 507 74 508
spec 502 254 509
refl 494
law 511
subst 497 493 256 510 512
+ 82 416
+ 226 500
= 514 515
spec 507 99 508
spec 516 462 517
subst 492 494 387 513 518
refl 488
law 520
subst 491 487 387 519 521
+ 82 414
+ 225 500
= 523 524
spec 507 97 508
spec 525 463 526
subst 486 488 388 522 527
refl 482
law 529
subst 485 481 388 528 530
+ 82 319
+ 97 500
= 532 533
spec 507 252 508
spec 534 464 535
subst 480 482 389 531 536
refl 476
law 538
subst 479 475 389 537 539
+ 82 317
+ 284 500
= 541 542
spec 507 251 508
spec 543 465 544
subst 474 476 390 540 545
+ 82 277
+ 83 547
+ 73 289
+ 82 549
= 550 500
= 549 1
+ 82 276
+ 251 553
+ 73 288
+ 284 555
= 556 317
= 555 1
+ 82 275
+ 252 559
+ 73 287
+ 97 561
= 562 319
= 561 1
+ 82 274
+ 97 565
+ 73 286
+ 225 567
= 568 414
= 567 1
+ 82 273
+ 99 571
+ 73 285
+ 226 573
= 574 416
+ 73 498
+ 83 504
= 576 577
+ 75 8
+ 75 1
+ 5 580
= 579 581
all 582
spec 34 82 119
spec 583 74 584
spec 578 73 585
refl 572
law 587
subst 575 571 462 586 588
+ 73 416
+ 226 504
= 590 591
spec 583 99 584
spec 592 273 593
subst 570 572 463 589 594
refl 566
law 596
subst 569 565 463 595 597
+ 73 414
+ 225 504
= 599 600
spec 583 97 584
spec 601 274 602
subst 564 566 464 598 603
refl 560
law 605
subst 563 559 464 604 606
+ 73 319
+ 97 504
= 608 609
spec 583 252 584
spec 610 275 611
subst 558 560 465 607 612
refl 554
law 614
subst 557 553 465 613 615
+ 73 317
+ 284 504
= 617 618
spec 583 251 584
spec 619 276 620
subst 552 554 466 616 621
refl 548
law 623
subst 551 547 466 622 624
+ 254 1
+ 82 504
= 626 627
+ 73 5
+ 629 1
= 630 503
all 631
spec 23 83 119
spec 632 82 633
spec 628 277 634
subst 461 548 467 625 635
subst 461 467 390 546 636
refl 457
law 638
subst 460 456 390 637 639
+ 280 1
+ 217 626
= 641 642
+ 420 5
+ 644 1
= 645 421
all 646
spec 23 104 119
spec 647 268 648
spec 643 277 649
subst 386 457 391 640 650
subst 386 391 349 455 651
refl 382
law 653
subst 385 381 349 652 654
+ 281 1
+ 104 641
= 656 657
+ 217 5
+ 659 1
= 660 364
all 661
spec 23 105 119
spec 662 269 663
spec 658 277 664
subst 347 382 350 655 665
subst 347 350 300 380 666
refl 343
law 668
subst 346 342 300 667 669
+ 282 1
+ 279 656
= 671 672
+ 324 5
+ 674 1
= 675 325
all 676
spec 23 253 119
spec 677 270 678
spec 673 277 679
subst 298 343 301 670 680
subst 298 301 263 341 681
refl 293
law 683
subst 297 292 263 682 684
+ 283 1
+ 253 671
= 686 687
+ 279 5
+ 689 1
+ 279 8
= 690 691
all 692
spec 23 250 119
spec 693 271 694
spec 688 277 695
subst 291 293 264 685 696
+ 272 181
+ 283 242
= 699 686
= 242 1
+ 277 0
add0 277
law 703
+ 277 180
+ 289 241
+ 289 1
= 706 707
= 241 1
* 272 0
mul0 272
law 711
* 1 0
= 241 713
= 223 1
+ 104 83
+ 105 716
+ 253 717
+ 250 718
+ 82 719
+ 217 82
+ 104 721
+ 279 722
+ 253 723
+ 73 724
= 725 1
+ 82 718
+ 250 727
+ 73 723
+ 253 729
= 730 296
= 729 1
+ 82 717
+ 253 733
+ 73 722
+ 279 735
= 736 321
= 735 1
+ 82 716
+ 105 739
+ 73 721
+ 104 741
= 742 361
= 741 1
+ 82 83
+ 104 745
+ 73 82
+ 217 747
= 748 365
+ 1 73
= 504 750
spec 15 82 119
spec 751 83 752
refl 746
law 754
subst 749 745 268 753 755
+ 73 365
+ 217 504
= 757 758
spec 583 104 584
spec 759 83 760
subst 744 746 269 756 761
refl 740
law 763
subst 743 739 269 762 764
+ 73 361
+ 104 504
= 766 767
spec 583 105 584
spec 768 716 769
subst 738 740 270 765 770
refl 734
law 772
subst 737 733 270 771 773
+ 73 321
+ 279 504
= 775 776
spec 583 253 584
spec 777 717 778
subst 732 734 271 774 779
refl 728
law 781
subst 731 727 271 780 782
+ 73 296
+ 253 504
= 784 785
spec 583 250 584
spec 786 718 787
subst 726 728 272 783 788
= 223 504
= 222 1
+ 250 253
+ 717 792
+ 253 279
+ 722 794
= 795 1
+ 253 716
+ 250 797
+ 105 798
+ 279 721
+ 253 800
+ 104 801
= 802 1
+ 105 797
+ 250 804
+ 104 800
+ 253 806
= 807 296
+ 104 321
+ 279 361
= 809 810
spec 368 253 369
spec 811 716 812
refl 805
law 814
subst 808 804 718 813 815
+ 104 296
+ 253 361
= 817 818
spec 368 250 369
spec 819 797 820
subst 803 805 719 816 821
+ 716 792
+ 105 823
+ 721 794
+ 104 825
= 826 361
= 825 1
+ 253 83
+ 250 829
+ 104 830
+ 279 82
+ 253 832
+ 217 833
= 834 1
+ 104 829
+ 250 836
+ 217 832
+ 253 838
= 839 296
+ 217 321
+ 279 365
= 841 842
spec 425 253 426
spec 843 83 844
refl 837
law 846
subst 840 836 797 845 847
+ 217 296
+ 253 365
= 849 850
spec 425 250 426
spec 851 829 852
subst 835 837 798 848 853
+ 83 792
+ 104 855
+ 82 794
+ 217 857
= 858 365
= 857 1
+ 83 253
+ 250 861
+ 82 279
+ 253 863
= 864 296
+ 1 82
= 500 866
spec 15 83 119
spec 867 253 868
refl 862
law 870
subst 865 861 829 869 871
+ 82 296
+ 253 500
= 873 874
spec 507 250 508
spec 875 253 876
subst 860 862 830 872 877
refl 856
law 879
subst 859 855 830 878 880
+ 721 1
+ 217 500
= 882 883
spec 647 83 648
spec 884 792 885
subst 828 856 831 881 886
subst 828 831 798 854 887
refl 824
law 889
subst 827 823 798 888 890
+ 722 1
+ 104 882
= 892 893
spec 662 716 663
spec 894 792 895
subst 796 824 799 891 896
subst 796 799 719 822 897
+ 717 86
+ 722 221
= 900 892
= 221 1
+ 253 250
+ 1 279
= 321 904
spec 15 253 119
spec 905 250 906
+ 253 85
+ 279 84
= 909 321
= 78 251
spec 57 75 119
spec 911 1 912
refl 908
law 914
subst 910 85 250 913 915
+ 1 84
= 221 917
* 1 120
= 121 919
spec 57 77 119
spec 920 5 921
refl 86
law 923
subst 918 84 253 922 924
subst 902 908 903 916 925
subst 902 903 792 907 926
refl 899
law 928
subst 901 86 792 927 929
+ 1 221
= 222 931
= 219 1
+ 105 104
+ 83 934
+ 104 217
+ 82 936
= 937 1
+ 83 104
+ 105 939
+ 82 217
+ 104 941
= 942 361
spec 867 104 868
refl 940
law 945
subst 943 939 716 944 946
+ 82 361
+ 104 500
= 948 949
spec 507 105 508
spec 950 104 951
subst 938 940 717 947 952
= 219 500
+ 1 217
= 365 955
spec 15 104 119
spec 956 105 957
refl 107
law 959
subst 954 106 934 958 960
subst 933 935 717 953 961
refl 108
law 963
subst 932 107 717 962 964
subst 791 899 793 930 965
subst 791 793 719 898 966
refl 109
law 968
subst 790 108 719 967 969
subst 715 720 272 789 970
refl 180
law 972
subst 714 109 272 971 973
subst 709 710 0 712 974
refl 705
law 976
subst 708 180 0 975 977
+ 1 241
= 242 979
= 240 1
* 277 45
* 289 45
= 983 1
* 251 45
* 276 45
+ 985 986
* 284 45
* 288 45
+ 988 989
= 990 1
+ 251 986
+ 284 989
= 993 317
= 989 1
* 252 45
* 275 45
+ 996 997
* 97 45
* 287 45
+ 999 1000
= 1001 1
+ 252 997
+ 97 1000
= 1004 319
= 1000 1
* 274 45
+ 999 1007
* 225 45
* 286 45
+ 1009 1010
= 1011 1
+ 97 1007
+ 225 1010
= 1014 414
= 1010 1
* 99 45
* 273 45
+ 1017 1018
* 226 45
* 285 45
+ 1020 1021
= 1022 1
+ 99 1018
+ 226 1021
= 1025 416
= 1021 1
* 74 45
* 73 45
+ 1028 1029
* 83 45
* 75 45
+ 1031 1032
= 1033 1
+ 74 1029
+ 83 1032
= 1036 498
spec 47 73 119
refl 1035
law 1039
subst 1037 1029 73 1038 1040
+ 1 1032
= 1033 1042
spec 47 74 119
refl 1030
law 1045
subst 1043 1028 74 1044 1046
subst 1034 1035 273 1041 1047
* 285 1
* 83 1
+ 1050 85
= 1049 1051
+ 82 5
* 1053 1
* 82 1
+ 1055 50
= 1054 1056
all 1057
spec 71 74 119
spec 1058 73 1059
spec 1052 45 1060
subst 1027 1030 273 1048 1061
refl 1024
law 1063
subst 1026 1018 273 1062 1064
+ 1 1021
= 1022 1066
spec 47 99 119
refl 1019
law 1069
subst 1067 1017 99 1068 1070
subst 1023 1024 274 1065 1071
* 286 1
* 226 1
+ 1074 1049
= 1073 1075
* 83 120
+ 1077 5
* 1078 1
* 1077 1
+ 1080 50
= 1079 1081
all 1082
spec 71 99 119
spec 1083 273 1084
spec 1076 45 1085
subst 1016 1019 274 1072 1086
refl 1013
law 1088
subst 1015 1007 274 1087 1089
+ 1 1010
= 1011 1091
spec 47 97 119
refl 1008
law 1094
subst 1092 999 97 1093 1095
subst 1012 1013 275 1090 1096
* 287 1
* 225 1
+ 1099 1073
= 1098 1100
* 74 136
+ 1102 5
* 1103 1
* 1102 1
+ 1105 50
= 1104 1106
all 1107
spec 71 97 119
spec 1108 274 1109
spec 1101 45 1110
subst 1006 1008 275 1097 1111
refl 1003
law 1113
subst 1005 997 275 1112 1114
+ 1 1000
= 1001 1116
spec 47 252 119
refl 998
law 1119
subst 1117 996 252 1118 1120
subst 1002 1003 276 1115 1121
* 288 1
* 97 1
+ 1124 1098
= 1123 1125
+ 225 5
* 1127 1
+ 1099 50
= 1128 1129
all 1130
spec 71 252 119
spec 1131 275 1132
spec 1126 45 1133
subst 995 998 276 1122 1134
refl 992
law 1136
subst 994 986 276 1135 1137
+ 1 989
= 990 1139
spec 47 251 119
refl 987
law 1142
subst 1140 985 251 1141 1143
subst 991 992 277 1138 1144
* 289 1
* 284 1
+ 1147 1123
= 1146 1148
* 17 136
+ 1150 5
* 1151 1
* 1150 1
+ 1153 50
= 1152 1154
all 1155
spec 71 251 119
spec 1156 276 1157
spec 1149 45 1158
subst 984 987 277 1145 1159
= 240 46
= 232 1
+ 99 74
+ 97 1163
+ 252 1164
+ 251 1165
+ 73 1166
+ 226 83
+ 225 1168
+ 97 1169
+ 284 1170
+ 75 1171
= 1172 1
+ 73 1165
+ 251 1174
+ 75 1170
+ 284 1176
= 1177 317
= 1176 1
+ 73 1164
+ 252 1180
+ 75 1169
+ 97 1182
= 1183 319
= 1182 1
+ 73 1163
+ 97 1186
+ 75 1168
+ 225 1188
= 1189 414
= 1188 1
+ 73 74
+ 99 1192
+ 75 83
+ 226 1194
= 1195 416
+ 1 75
= 580 1197
spec 15 73 119
spec 1198 74 1199
refl 1193
law 1201
subst 1196 1192 273 1200 1202
+ 75 416
+ 226 580
= 1204 1205
+ 77 8
+ 77 1
+ 5 1208
= 1207 1209
all 1210
spec 34 73 119
spec 1211 99 1212
spec 1206 74 1213
subst 1191 1193 274 1203 1214
refl 1187
law 1216
subst 1190 1186 274 1215 1217
+ 75 414
+ 225 580
= 1219 1220
spec 1211 97 1212
spec 1221 1163 1222
subst 1185 1187 275 1218 1223
refl 1181
law 1225
subst 1184 1180 275 1224 1226
+ 75 319
+ 97 580
= 1228 1229
spec 1211 252 1212
spec 1230 1164 1231
subst 1179 1181 276 1227 1232
refl 1175
law 1234
subst 1178 1174 276 1233 1235
+ 75 317
+ 284 580
= 1237 1238
spec 1211 251 1212
spec 1239 1165 1240
subst 1173 1175 277 1236 1241
= 232 580
= 231 1
+ 251 252
+ 1164 1245
+ 284 97
+ 1169 1247
= 1248 1
+ 252 1163
+ 251 1250
+ 97 1251
+ 97 1168
+ 284 1253
+ 225 1254
= 1255 1
+ 97 1250
+ 251 1257
+ 225 1253
+ 284 1259
= 1260 317
+ 225 319
+ 97 414
= 1262 1263
+ 1102 8
+ 1102 1
+ 5 1266
= 1265 1267
all 1268
spec 34 97 119
spec 1269 252 1270
spec 1264 1163 1271
refl 1258
law 1273
subst 1261 1257 1165 1272 1274
+ 225 317
+ 284 414
= 1276 1277
spec 1269 251 1270
spec 1278 1250 1279
subst 1256 1258 1166 1275 1280
+ 1163 1245
+ 97 1282
+ 1168 1247
+ 225 1284
= 1285 414
= 1284 1
+ 252 74
+ 251 1288
+ 99 1289
+ 97 83
+ 284 1291
+ 226 1292
= 1293 1
+ 99 1288
+ 251 1295
+ 226 1291
+ 284 1297
= 1298 317
+ 226 319
+ 97 416
= 1300 1301
+ 1077 8
+ 1077 1
+ 5 1304
= 1303 1305
all 1306
spec 34 99 119
spec 1307 252 1308
spec 1302 74 1309
refl 1296
law 1311
subst 1299 1295 1250 1310 1312
+ 226 317
+ 284 416
= 1314 1315
spec 1307 251 1308
spec 1316 1288 1317
subst 1294 1296 1251 1313 1318
+ 74 1245
+ 99 1320
+ 83 1247
+ 226 1322
= 1323 416
= 1322 1
+ 74 252
+ 251 1326
+ 83 97
+ 284 1328
= 1329 317
+ 1 83
= 498 1331
spec 15 74 119
spec 1332 252 1333
refl 1327
law 1335
subst 1330 1326 1288 1334 1336
+ 83 317
+ 284 498
= 1338 1339
+ 82 8
+ 5 500
= 1341 1342
all 1343
spec 34 74 119
spec 1344 251 1345
spec 1340 252 1346
subst 1325 1327 1289 1337 1347
refl 1321
law 1349
subst 1324 1320 1289 1348 1350
+ 1168 1
+ 226 498
= 1352 1353
+ 1078 1
= 1355 1303
all 1356
spec 23 99 119
spec 1357 74 1358
spec 1354 1245 1359
subst 1287 1321 1290 1351 1360
subst 1287 1290 1251 1319 1361
refl 1283
law 1363
subst 1286 1282 1251 1362 1364
+ 1169 1
+ 225 1352
= 1366 1367
+ 1103 1
= 1369 1265
all 1370
spec 23 97 119
spec 1371 1163 1372
spec 1368 1245 1373
subst 1249 1283 1252 1365 1374
subst 1249 1252 1166 1281 1375
+ 1164 79
+ 1169 230
= 1378 1366
= 230 1
+ 252 251
+ 1 97
= 319 1382
spec 15 252 119
spec 1383 251 1384
+ 252 78
+ 97 125
= 1387 319
spec 920 1 921
refl 1386
law 1390
subst 1388 78 251 1389 1391
+ 1 125
= 230 1393
spec 911 5 912
refl 79
law 1396
subst 1394 76 252 1395 1397
subst 1380 1386 1381 1392 1398
subst 1380 1381 1245 1385 1399
refl 1377
law 1401
subst 1379 79 1245 1400 1402
+ 1 230
= 231 1404
= 228 1
+ 74 99
+ 97 1407
+ 83 226
+ 225 1409
= 1410 414
spec 1332 99 1333
refl 1408
law 1413
subst 1411 1407 1163 1412 1414
+ 83 414
+ 225 498
= 1416 1417
spec 1344 97 1345
spec 1418 99 1419
subst 1406 1408 1164 1415 1420
refl 102
law 1422
subst 1405 101 1164 1421 1423
subst 1244 1377 1246 1403 1424
subst 1244 1246 1166 1376 1425
refl 103
law 1427
subst 1243 102 1166 1426 1428
subst 1162 1167 277 1242 1429
refl 179
law 1431
subst 1161 103 277 1430 1432
subst 981 982 277 1160 1433
subst 980 179 277 1434 245
subst 701 705 702 978 1435
subst 701 702 277 704 1436
refl 698
law 1438
subst 700 181 277 1437 1439
+ 1 242
= 265 1441
= 196 1
= 196 504
= 195 1
+ 253 934
+ 250 1446
+ 83 1447
+ 279 936
+ 253 1449
+ 82 1450
= 1451 1
+ 83 1446
+ 250 1453
+ 82 1449
+ 253 1455
= 1456 296
= 1455 1
+ 253 935
+ 279 937
= 1460 321
refl 1459
law 1462
subst 1461 935 717 953 1463
+ 82 321
+ 279 500
= 1465 1466
spec 507 253 508
spec 1467 934 1468
subst 1458 1459 718 1464 1469
refl 1454
law 1471
subst 1457 1453 718 1470 1472
spec 875 1446 876
subst 1452 1454 719 1473 1474
= 195 500
= 194 1
+ 253 104
+ 250 105
+ 1478 1479
+ 279 217
+ 1481 1478
= 1482 1
+ 250 934
+ 253 1484
+ 279 296
+ 253 321
= 1486 1487
spec 329 250 330
spec 1488 934 1489
+ 104 1479
+ 253 1491
+ 217 1478
+ 279 1493
= 1494 321
= 1493 1
+ 250 106
+ 253 218
= 1498 296
refl 1497
law 1500
subst 1499 106 934 958 1501
spec 851 105 852
subst 1496 1497 1484 1502 1503
refl 1492
law 1505
subst 1495 1491 1484 1504 1506
+ 1481 1
= 1508 842
spec 677 104 678
spec 1509 1479 1510
subst 1483 1492 1485 1507 1511
subst 1483 1485 1447 1490 1512
+ 1478 173
+ 1481 172
= 1515 1508
= 172 1
+ 1 17
* 75 1518
+ 5 98
* 77 1520
= 1521 1
* 75 17
+ 85 1523
* 77 98
+ 84 1525
= 1526 1
+ 250 1523
+ 253 1525
= 1529 296
spec 911 17 912
refl 1528
law 1532
subst 1530 1523 105 1531 1533
+ 1 1525
= 1526 1535
refl 1524
law 1537
subst 1536 85 250 913 1538
subst 1527 1528 1479 1534 1539
* 77 8
+ 84 78
= 1541 1542
* 120 8
+ 125 121
= 1544 1545
all 1546
spec 65 75 119
spec 1547 1 1548
spec 1543 17 1549
subst 1522 1524 1479 1540 1550
= 172 78
+ 98 1
+ 1 98
= 1553 1554
spec 15 17 119
spec 1555 1 1556
refl 173
law 1558
subst 1552 25 1518 1557 1559
subst 1517 1519 1479 1551 1560
refl 1514
law 1562
subst 1516 173 1479 1561 1563
+ 1 172
= 194 1565
= 157 1
+ 17 74
* 120 1568
= 1569 1
* 120 74
+ 220 1571
= 1572 1
+ 279 1571
= 1574 321
spec 920 98 921
refl 1529
law 1577
subst 1575 1525 104 1576 1578
+ 1 1571
= 1572 1580
refl 1526
law 1582
subst 1581 84 253 922 1583
subst 1573 1529 1478 1579 1584
* 120 25
+ 220 121
= 1586 1587
* 136 8
+ 141 137
= 1589 1590
all 1591
spec 65 77 119
spec 1592 5 1593
spec 1588 98 1594
subst 1570 1526 1478 1585 1595
= 157 121
+ 74 1
+ 1 74
= 1598 1599
spec 15 98 119
spec 1600 5 1601
refl 172
law 1603
subst 1597 165 1520 1602 1604
subst 1567 1521 1478 1596 1605
refl 174
law 1607
subst 1566 172 1478 1606 1608
subst 1477 1514 1480 1564 1609
subst 1477 1480 1447 1513 1610
refl 175
law 1612
subst 1476 174 1447 1611 1613
subst 1445 1448 719 1475 1614
refl 176
law 1616
subst 1444 175 719 1615 1617
subst 1443 720 272 789 1618
refl 237
law 1620
subst 1442 176 272 1619 1621
subst 267 698 278 1440 1622
subst 267 278 264 697 1623
subst 266 237 264 1624 1621
+ 277 272
+ 289 283
= 1627 1
+ 250 262
+ 251 1629
+ 284 296
+ 253 317
= 1631 1632
+ 1150 8
+ 1150 1
+ 5 1635
= 1634 1636
all 1637
spec 34 251 119
spec 1638 250 1639
spec 1633 262 1640
+ 276 272
+ 251 1642
+ 288 283
+ 284 1644
= 1645 317
= 1644 1
+ 250 261
+ 252 1648
+ 97 296
+ 253 319
= 1650 1651
+ 225 8
+ 5 414
= 1653 1654
all 1655
spec 34 252 119
spec 1656 250 1657
spec 1652 261 1658
+ 275 272
+ 252 1660
+ 287 283
+ 97 1662
= 1663 319
= 1662 1
+ 105 258
+ 253 1666
+ 250 1667
+ 97 1668
+ 104 306
+ 279 1670
+ 253 1671
+ 225 1672
= 1673 1
+ 97 1667
+ 250 1675
+ 225 1671
+ 253 1677
= 1678 296
= 1677 1
+ 97 1666
+ 253 1681
+ 225 1670
+ 279 1683
= 1684 321
+ 225 361
+ 104 414
= 1686 1687
spec 1269 105 1270
spec 1688 258 1689
refl 1682
law 1691
subst 1685 1681 260 1690 1692
+ 225 321
+ 279 414
= 1694 1695
spec 1269 253 1270
spec 1696 1666 1697
subst 1680 1682 261 1693 1698
refl 1676
law 1700
subst 1679 1675 261 1699 1701
+ 225 296
+ 253 414
= 1703 1704
spec 1269 250 1270
spec 1705 1667 1706
subst 1674 1676 1648 1702 1707
+ 274 272
+ 97 1709
+ 286 283
+ 225 1711
= 1712 414
= 1711 1
+ 105 257
+ 253 1715
+ 250 1716
+ 99 1717
+ 104 305
+ 279 1719
+ 253 1720
+ 226 1721
= 1722 1
+ 99 1716
+ 250 1724
+ 226 1720
+ 253 1726
= 1727 296
= 1726 1
+ 99 1715
+ 253 1730
+ 226 1719
+ 279 1732
= 1733 321
+ 226 361
+ 104 416
= 1735 1736
spec 1307 105 1308
spec 1737 257 1738
refl 1731
law 1740
subst 1734 1730 1666 1739 1741
+ 226 321
+ 279 416
= 1743 1744
spec 1307 253 1308
spec 1745 1715 1746
subst 1729 1731 1667 1742 1747
refl 1725
law 1749
subst 1728 1724 1667 1748 1750
+ 226 296
+ 253 416
= 1752 1753
spec 1307 250 1308
spec 1754 1716 1755
subst 1723 1725 1668 1751 1756
+ 273 272
+ 99 1758
+ 285 283
+ 226 1760
= 1761 416
= 1760 1
+ 104 255
+ 105 1764
+ 253 1765
+ 250 1766
+ 74 1767
+ 217 303
+ 104 1769
+ 279 1770
+ 253 1771
+ 83 1772
= 1773 1
+ 74 1766
+ 250 1775
+ 83 1771
+ 253 1777
= 1778 296
= 1777 1
+ 74 1765
+ 253 1781
+ 83 1770
+ 279 1783
= 1784 321
= 1783 1
+ 74 1764
+ 105 1787
+ 83 1769
+ 104 1789
= 1790 361
+ 83 365
+ 217 498
= 1792 1793
spec 1344 104 1345
spec 1794 255 1795
refl 1788
law 1797
subst 1791 1787 257 1796 1798
+ 83 361
+ 104 498
= 1800 1801
spec 1344 105 1345
spec 1802 1764 1803
subst 1786 1788 1715 1799 1804
refl 1782
law 1806
subst 1785 1781 1715 1805 1807
+ 83 321
+ 279 498
= 1809 1810
spec 1344 253 1345
spec 1811 1765 1812
subst 1780 1782 1716 1808 1813
refl 1776
law 1815
subst 1779 1775 1716 1814 1816
+ 83 296
+ 253 498
= 1818 1819
spec 1344 250 1345
spec 1820 1766 1821
subst 1774 1776 1717 1817 1822
+ 73 272
+ 74 1824
+ 75 283
+ 83 1826
= 1827 498
= 1826 1
+ 73 271
+ 250 1830
+ 75 282
+ 253 1832
= 1833 296
= 1832 1
+ 73 270
+ 253 1836
+ 75 281
+ 279 1838
= 1839 321
= 1838 1
+ 73 269
+ 105 1842
+ 75 280
+ 104 1844
= 1845 361
= 1844 1
+ 73 268
+ 104 1848
+ 75 254
+ 217 1850
= 1851 365
= 1850 1
+ 83 747
+ 75 73
+ 82 1855
= 1856 500
spec 1198 82 1199
refl 1854
law 1859
subst 1857 747 254 1858 1860
+ 75 500
+ 82 580
= 1862 1863
spec 1211 83 1212
spec 1864 82 1865
subst 1853 1854 255 1861 1866
refl 1849
law 1868
subst 1852 1848 255 1867 1869
+ 75 365
+ 217 580
= 1871 1872
spec 1211 104 1212
spec 1873 268 1874
subst 1847 1849 1764 1870 1875
refl 1843
law 1877
subst 1846 1842 1764 1876 1878
+ 75 361
+ 104 580
= 1880 1881
spec 1211 105 1212
spec 1882 269 1883
subst 1841 1843 1765 1879 1884
refl 1837
law 1886
subst 1840 1836 1765 1885 1887
+ 75 321
+ 279 580
= 1889 1890
spec 1211 253 1212
spec 1891 270 1892
subst 1835 1837 1766 1888 1893
refl 1831
law 1895
subst 1834 1830 1766 1894 1896
+ 75 296
+ 253 580
= 1898 1899
spec 1211 250 1212
spec 1900 271 1901
subst 1829 1831 1767 1897 1902
refl 1825
law 1904
subst 1828 1824 1767 1903 1905
+ 285 1
+ 83 580
= 1907 1908
+ 1053 1
= 1910 1341
all 1911
spec 23 74 119
spec 1912 73 1913
spec 1909 272 1914
subst 1763 1825 1768 1906 1915
subst 1763 1768 1717 1823 1916
refl 1759
law 1918
subst 1762 1758 1717 1917 1919
+ 286 1
+ 226 1907
= 1921 1922
spec 1357 273 1358
spec 1923 272 1924
subst 1714 1759 1718 1920 1925
subst 1714 1718 1668 1757 1926
refl 1710
law 1928
subst 1713 1709 1668 1927 1929
+ 287 1
+ 225 1921
= 1931 1932
spec 1371 274 1372
spec 1933 272 1934
subst 1665 1710 1669 1930 1935
subst 1665 1669 1648 1708 1936
refl 1661
law 1938
subst 1664 1660 1648 1937 1939
+ 288 1
+ 97 1931
= 1941 1942
+ 1127 1
= 1944 1653
all 1945
spec 23 252 119
spec 1946 275 1947
spec 1943 272 1948
subst 1647 1661 1649 1940 1949
subst 1647 1649 1629 1659 1950
refl 1643
law 1952
subst 1646 1642 1629 1951 1953
+ 284 1941
= 707 1955
+ 1151 1
= 1957 1634
all 1958
spec 23 251 119
spec 1959 276 1960
spec 1956 272 1961
subst 1628 1643 1630 1954 1962
subst 1628 1630 264 1641 1963
+ 277 184
+ 289 234
= 1966 707
= 234 1
+ 272 0
add0 272
law 1970
+ 272 183
+ 283 233
= 1973 686
= 233 1
* 277 0
mul0 277
law 1977
= 233 713
refl 183
law 1980
subst 1979 103 277 1430 1981
subst 1975 1976 0 1978 1982
refl 1972
law 1984
subst 1974 183 0 1983 1985
+ 1 233
= 234 1987
= 224 1
* 272 45
* 283 45
= 1991 1
* 250 45
* 271 45
+ 1993 1994
* 253 45
* 282 45
+ 1996 1997
= 1998 1
+ 250 1994
+ 253 1997
= 2001 296
= 1997 1
* 270 45
+ 1996 2004
* 279 45
* 281 45
+ 2006 2007
= 2008 1
+ 253 2004
+ 279 2007
= 2011 321
= 2007 1
* 105 45
* 269 45
+ 2014 2015
* 104 45
* 280 45
+ 2017 2018
= 2019 1
+ 105 2015
+ 104 2018
= 2022 361
= 2018 1
* 268 45
+ 2017 2025
* 217 45
* 254 45
+ 2027 2028
= 2029 1
+ 104 2025
+ 217 2028
= 2032 365
= 2028 1
* 82 45
+ 1031 2035
+ 2035 1029
= 2037 1
+ 83 2035
+ 82 1029
= 2040 500
spec 47 82 119
refl 2039
law 2043
subst 2041 2035 82 2042 2044
+ 1 1029
= 2037 2046
spec 47 83 119
refl 2036
law 2049
subst 2047 1031 83 2048 2050
subst 2038 2039 268 2045 2051
* 254 1
* 73 1
+ 1055 2054
= 2053 2055
* 629 1
+ 2054 50
= 2057 2058
all 2059
spec 71 83 119
spec 2060 82 2061
spec 2056 45 2062
subst 2034 2036 268 2052 2063
refl 2031
law 2065
subst 2033 2025 268 2064 2066
+ 1 2028
= 2029 2068
spec 47 104 119
refl 2026
law 2071
subst 2069 2017 104 2070 2072
subst 2030 2031 269 2067 2073
* 280 1
* 217 1
+ 2076 2053
= 2075 2077
* 644 1
* 420 1
+ 2080 50
= 2079 2081
all 2082
spec 71 104 119
spec 2083 268 2084
spec 2078 45 2085
subst 2024 2026 269 2074 2086
refl 2021
law 2088
subst 2023 2015 269 2087 2089
+ 1 2018
= 2019 2091
spec 47 105 119
refl 2016
law 2094
subst 2092 2014 105 2093 2095
subst 2020 2021 270 2090 2096
* 281 1
* 104 1
+ 2099 2075
= 2098 2100
* 659 1
+ 2076 50
= 2102 2103
all 2104
spec 71 105 119
spec 2105 269 2106
spec 2101 45 2107
subst 2013 2016 270 2097 2108
refl 2010
law 2110
subst 2012 2004 270 2109 2111
+ 1 2007
= 2008 2113
spec 47 253 119
refl 2005
law 2116
subst 2114 1996 253 2115 2117
subst 2009 2010 271 2112 2118
* 282 1
* 279 1
+ 2121 2098
= 2120 2122
* 674 1
* 324 1
+ 2125 50
= 2124 2126
all 2127
spec 71 253 119
spec 2128 270 2129
spec 2123 45 2130
subst 2003 2005 271 2119 2131
refl 2000
law 2133
subst 2002 1994 271 2132 2134
+ 1 1997
= 1998 2136
spec 47 250 119
refl 1995
law 2139
subst 2137 1993 250 2138 2140
subst 1999 2000 272 2135 2141
* 283 1
* 253 1
+ 2144 2120
= 2143 2145
* 689 1
+ 2121 50
= 2147 2148
all 2149
spec 71 250 119
spec 2150 271 2151
spec 2146 45 2152
subst 1992 1995 272 2142 2153
= 224 46
refl 182
law 2156
subst 2155 109 272 971 2157
subst 1989 1990 272 2154 2158
refl 184
law 2160
subst 1988 182 272 2159 2161
subst 1968 1972 1969 1986 2162
subst 1968 1969 272 1971 2163
refl 1965
law 2165
subst 1967 184 272 2164 2166
+ 1 234
= 235 2168
= 192 1
= 192 580
= 191 1
+ 252 100
+ 251 2173
+ 74 2174
+ 97 227
+ 284 2176
+ 83 2177
= 2178 1
+ 74 2173
+ 251 2180
+ 83 2176
+ 284 2182
= 2183 317
= 2182 1
+ 252 101
+ 97 228
= 2187 319
refl 2186
law 2189
subst 2188 101 1164 1421 2190
+ 83 319
+ 97 498
= 2192 2193
spec 1344 252 1345
spec 2194 100 2195
subst 2185 2186 1165 2191 2196
refl 2181
law 2198
subst 2184 2180 1165 2197 2199
spec 1340 2173 1346
subst 2179 2181 1166 2200 2201
= 191 498
= 190 1
+ 252 99
+ 251 97
+ 2205 2206
+ 97 226
+ 284 225
+ 2208 2209
= 2210 1
+ 251 100
+ 252 2212
+ 97 317
+ 284 319
= 2214 2215
spec 1656 251 1657
spec 2216 100 2217
+ 99 2206
+ 252 2219
+ 226 2209
+ 97 2221
= 2222 319
= 2221 1
+ 99 97
+ 251 2225
+ 226 225
+ 284 2227
= 2228 317
+ 1 226
= 416 2230
spec 15 99 119
spec 2231 97 2232
refl 2226
law 2234
subst 2229 2225 100 2233 2235
spec 1316 97 1317
subst 2224 2226 2212 2236 2237
refl 2220
law 2239
subst 2223 2219 2212 2238 2240
+ 2208 1
= 2242 1301
spec 1946 99 1947
spec 2243 2206 2244
subst 2211 2220 2213 2241 2245
subst 2211 2213 2174 2218 2246
+ 2205 168
+ 2208 189
= 2249 2242
= 189 1
* 77 1518
* 120 1520
= 2253 1
+ 78 229
* 120 98
+ 125 2256
= 2257 1
+ 251 229
+ 284 2256
= 2260 317
spec 920 17 921
refl 2259
law 2263
subst 2261 229 97 2262 2264
+ 1 2256
= 2257 2266
refl 2255
law 2268
subst 2267 78 251 1389 2269
subst 2258 2259 2206 2265 2270
spec 1592 1 1593
spec 1546 17 2272
subst 2254 2255 2206 2271 2273
= 189 121
refl 168
law 2276
subst 2275 25 1518 1557 2277
subst 2251 2252 2206 2274 2278
refl 2248
law 2280
subst 2250 168 2206 2279 2281
+ 1 189
= 190 2283
= 153 1
* 75 1520
* 77 1568
= 2287 1
* 75 98
+ 76 2289
* 77 74
+ 229 2291
= 2292 1
+ 252 2289
+ 97 2291
= 2295 319
spec 911 98 912
refl 2294
law 2298
subst 2296 2289 99 2297 2299
+ 1 2291
= 2292 2301
refl 2290
law 2303
subst 2302 76 252 1395 2304
subst 2293 2294 2205 2300 2305
+ 229 78
= 168 2307
spec 1547 5 1548
spec 2308 98 2309
subst 2288 2290 2205 2306 2310
= 153 78
refl 167
law 2313
subst 2312 165 1520 1602 2314
subst 2285 2286 2205 2311 2315
refl 169
law 2317
subst 2284 167 2205 2316 2318
subst 2204 2248 2207 2282 2319
subst 2204 2207 2174 2247 2320
refl 170
law 2322
subst 2203 169 2174 2321 2323
subst 2172 2175 1166 2202 2324
refl 171
law 2326
subst 2171 170 1166 2325 2327
subst 2170 1167 277 1242 2328
refl 186
law 2330
subst 2169 171 277 2329 2331
subst 236 1965 1626 2167 2332
subst 236 1626 264 1964 2333
subst 236 264 237 1625 2334
subst 236 237 187 249 2335
mp 188 216 2336
intro 2337
+ 46 241
+ 224 713
= 2339 2340
= 1 232
subst 2342 103 109 119 1428
+ 182 180
refl 2344
law 2345
subst 2341 109 103 2343 2346
mp 185 2338 2347
mp 177 178 2348
intro 2349
mp 164 166 2350
intro 2351
mp 151 119 2352
intro 2353
gen 2354
mp 112 119 2355
intro 2356
dne 2357
mp 135 119 2358
intro 2359
gen 2360
mp 115 119 2361
intro 2362
dne 2363
intro 2364
mp 118 119 2365
+ 228 122
+ 75 2367
+ 219 126
+ 73 2369
= 2368 2370
imp 2371 90
all 2372
imp 2373 90
imp 2374 90
all 2375
imp 2376 90
+ 1102 1077
+ 82 2378
+ 2379 138
+ 77 2380
+ 420 217
+ 73 2382
+ 2383 142
+ 75 2384
= 2381 2385
imp 2386 90
all 2387
imp 2388 90
imp 2389 90
all 2390
imp 2391 90
+ 98 17
* 77 2393
+ 2394 121
+ 228 2395
+ 75 2396
* 120 2393
+ 2398 78
+ 219 2399
+ 73 2400
= 2397 2401
imp 2402 90
all 2403
imp 2404 90
spec 2390 18 119
* 75 18
* 77 1553
+ 2407 2408
+ 101 2409
+ 73 2410
* 77 18
* 75 1553
+ 2412 2413
+ 107 2414
+ 82 2415
= 2411 2416
spec 2403 1553 119
* 81 45
* 88 0
+ 2419 2420
* 88 45
* 81 0
+ 2422 2423
= 2421 2424
+ 2411 2424
+ 2416 2424
= 2426 2427
+ 74 5
* 120 2429
+ 2394 2430
+ 228 2431
+ 75 2432
+ 2433 1
* 77 2429
+ 2398 2435
+ 219 2436
+ 73 2437
+ 2438 1
= 2434 2439
= 2433 2438
imp 2440 2441
+ 74 98
* 120 2443
+ 83 17
* 136 2445
+ 2444 2446
+ 2379 2447
+ 77 2448
+ 2449 1
= 2450 8
= 2449 5
imp 2451 2452
all 2453
spec 40 2411 119
spec 2454 2416 2455
spec 2442 2424 2456
mp 2428 2457 119
intro 2458
+ 82 221
+ 73 2460
* 2461 45
+ 83 230
+ 75 2463
* 2464 0
+ 2462 2465
+ 2433 2466
= 2467 1
+ 2416 2421
+ 2438 2466
= 2439 2470
* 2464 45
* 2461 0
+ 2472 2473
= 1 2474
refl 2421
law 2476
subst 2475 2421 2424 119 2477
refl 2427
law 2479
subst 2471 2424 2421 2478 2480
+ 2438 2474
= 1 2482
= 2482 1
+ 99 269
+ 97 2485
+ 105 2486
+ 253 2487
+ 250 2488
+ 252 273
+ 251 2490
+ 2489 2491
+ 226 280
+ 225 2493
+ 104 2494
+ 279 2495
+ 253 2496
+ 97 285
+ 284 2498
+ 2497 2499
= 2500 1
+ 2488 2491
+ 250 2502
+ 2496 2499
+ 253 2504
= 2505 296
= 2504 1
+ 2487 2491
+ 253 2508
+ 2495 2499
+ 279 2510
= 2511 321
= 2510 1
+ 2486 2491
+ 105 2514
+ 2494 2499
+ 104 2516
= 2517 361
= 2516 1
+ 252 258
+ 251 2520
+ 97 2521
+ 97 306
+ 284 2523
+ 225 2524
= 2525 1
+ 97 2520
+ 251 2527
+ 225 2523
+ 284 2529
= 2530 317
spec 1264 258 1271
refl 2528
law 2533
subst 2531 2527 348 2532 2534
spec 1278 2520 1279
subst 2526 2528 349 2535 2536
+ 2485 2491
+ 97 2538
+ 2493 2499
+ 225 2540
= 2541 414
= 2540 1
+ 252 257
+ 251 2544
+ 99 2545
+ 97 305
+ 284 2547
+ 226 2548
= 2549 1
+ 99 2544
+ 251 2551
+ 226 2547
+ 284 2553
= 2554 317
spec 1302 257 1309
refl 2552
law 2557
subst 2555 2551 2520 2556 2558
spec 1316 2544 1317
subst 2550 2552 2521 2559 2560
+ 269 2491
+ 99 2562
+ 280 2499
+ 226 2564
= 2565 416
= 2564 1
+ 252 256
+ 251 2568
+ 104 2569
+ 97 304
+ 284 2571
+ 217 2572
= 2573 1
+ 104 2568
+ 251 2575
+ 217 2571
+ 284 2577
= 2578 317
spec 443 256 444
refl 2576
law 2581
subst 2579 2575 2544 2580 2582
spec 452 2568 453
subst 2574 2576 2545 2583 2584
+ 268 2491
+ 104 2586
+ 254 2499
+ 217 2588
= 2589 365
= 2588 1
+ 252 462
+ 251 2592
+ 83 2593
+ 97 468
+ 284 2595
+ 82 2596
= 2597 1
+ 83 2592
+ 251 2599
+ 82 2595
+ 284 2601
= 2602 317
= 2601 1
+ 252 493
+ 97 495
= 2606 319
refl 2605
law 2608
subst 2607 493 256 510 2609
spec 534 462 535
subst 2604 2605 2568 2610 2611
refl 2600
law 2613
subst 2603 2599 2568 2612 2614
spec 543 2592 544
subst 2598 2600 2569 2615 2616
+ 82 2491
+ 83 2618
+ 73 2499
+ 82 2620
= 2621 500
= 2620 1
+ 82 2490
+ 251 2624
+ 73 2498
+ 284 2626
= 2627 317
= 2626 1
+ 252 571
+ 97 573
= 2631 319
refl 2630
law 2633
subst 2632 571 462 586 2634
spec 610 273 611
subst 2629 2630 2592 2635 2636
refl 2625
law 2638
subst 2628 2624 2592 2637 2639
spec 619 2490 620
subst 2623 2625 2593 2640 2641
refl 2619
law 2643
subst 2622 2618 2593 2642 2644
spec 628 2491 634
subst 2591 2619 2594 2645 2646
subst 2591 2594 2569 2617 2647
refl 2587
law 2649
subst 2590 2586 2569 2648 2650
spec 643 2491 649
subst 2567 2587 2570 2651 2652
subst 2567 2570 2545 2585 2653
refl 2563
law 2655
subst 2566 2562 2545 2654 2656
+ 2493 1
+ 226 641
= 2658 2659
spec 1357 269 1358
spec 2660 2491 2661
subst 2543 2563 2546 2657 2662
subst 2543 2546 2521 2561 2663
refl 2539
law 2665
subst 2542 2538 2521 2664 2666
+ 2494 1
+ 225 2658
= 2668 2669
spec 1371 2485 1372
spec 2670 2491 2671
subst 2519 2539 2522 2667 2672
subst 2519 2522 349 2537 2673
refl 2515
law 2675
subst 2518 2514 349 2674 2676
+ 2495 1
+ 104 2668
= 2678 2679
spec 662 2486 663
spec 2680 2491 2681
subst 2513 2515 350 2677 2682
subst 2513 350 300 380 2683
refl 2509
law 2685
subst 2512 2508 300 2684 2686
+ 2496 1
+ 279 2678
= 2688 2689
spec 677 2487 678
spec 2690 2491 2691
subst 2507 2509 301 2687 2692
subst 2507 301 263 341 2693
refl 2503
law 2695
subst 2506 2502 263 2694 2696
+ 2497 1
+ 253 2688
= 2698 2699
spec 693 2488 694
spec 2700 2491 2701
subst 2501 2503 264 2697 2702
+ 2489 2421
+ 2497 2474
= 2705 2698
= 2474 1
+ 2491 0
add0 2491
law 2709
+ 2491 2420
+ 2499 2473
+ 2499 1
= 2712 2713
= 2473 1
+ 253 268
+ 250 2716
* 2717 0
mul0 2717
law 2719
= 2473 713
= 2461 1
+ 82 830
+ 73 833
= 2724 1
+ 82 829
+ 250 2726
+ 73 832
+ 253 2728
= 2729 296
= 2728 1
+ 253 745
+ 279 747
= 2733 321
refl 2732
law 2735
subst 2734 745 268 753 2736
spec 777 83 778
subst 2731 2732 2716 2737 2738
refl 2727
law 2740
subst 2730 2726 2716 2739 2741
spec 786 829 787
subst 2725 2727 2717 2742 2743
= 2461 504
= 2460 1
= 2460 500
refl 87
law 2748
subst 2747 86 792 927 2749
subst 2746 855 830 878 2750
refl 88
law 2752
subst 2745 87 830 2751 2753
subst 2722 2723 2717 2744 2754
refl 2420
law 2756
subst 2721 88 2717 2755 2757
subst 2715 2718 0 2720 2758
refl 2711
law 2760
subst 2714 2420 0 2759 2761
+ 1 2473
= 2474 2763
= 2472 1
* 2491 45
* 2499 45
= 2767 1
* 2490 45
+ 985 2769
* 2498 45
+ 988 2771
= 2772 1
+ 251 2769
+ 284 2771
= 2775 317
= 2771 1
+ 996 1018
+ 999 1021
= 2779 1
+ 252 1018
+ 97 1021
= 2782 319
refl 2781
law 2784
subst 2783 1018 273 1062 2785
= 2779 1066
refl 2778
law 2788
subst 2787 996 252 1118 2789
subst 2780 2781 2490 2786 2790
* 2498 1
+ 1124 1049
= 2792 2793
spec 1131 273 1132
spec 2794 45 2795
subst 2777 2778 2490 2791 2796
refl 2774
law 2798
subst 2776 2769 2490 2797 2799
+ 1 2771
= 2772 2801
refl 2770
law 2803
subst 2802 985 251 1141 2804
subst 2773 2774 2491 2800 2805
* 2499 1
+ 1147 2792
= 2807 2808
spec 1156 2490 1157
spec 2809 45 2810
subst 2768 2770 2491 2806 2811
= 2472 46
= 2464 1
+ 73 1289
+ 75 1292
= 2816 1
+ 73 1288
+ 251 2818
+ 75 1291
+ 284 2820
= 2821 317
= 2820 1
+ 252 1192
+ 97 1194
= 2825 319
refl 2824
law 2827
subst 2826 1192 273 1200 2828
spec 1230 74 1231
subst 2823 2824 2490 2829 2830
refl 2819
law 2832
subst 2822 2818 2490 2831 2833
spec 1239 1288 1240
subst 2817 2819 2491 2834 2835
= 2464 580
= 2463 1
= 2463 498
refl 80
law 2840
subst 2839 79 1245 1400 2841
subst 2838 1320 1289 1348 2842
refl 81
law 2844
subst 2837 80 1289 2843 2845
subst 2814 2815 2491 2836 2846
refl 2419
law 2848
subst 2813 81 2491 2847 2849
subst 2765 2766 2491 2812 2850
subst 2764 2419 2491 2851 2477
subst 2707 2711 2708 2762 2852
subst 2707 2708 2491 2710 2853
refl 2704
law 2855
subst 2706 2421 2491 2854 2856
+ 1 2474
= 2482 2858
= 2438 1
+ 99 716
+ 97 2861
+ 105 2862
+ 253 2863
+ 250 2864
+ 82 2865
+ 226 721
+ 225 2867
+ 104 2868
+ 279 2869
+ 253 2870
+ 73 2871
= 2872 1
+ 82 2864
+ 250 2874
+ 73 2870
+ 253 2876
= 2877 296
= 2876 1
+ 82 2863
+ 253 2880
+ 73 2869
+ 279 2882
= 2883 321
= 2882 1
+ 82 2862
+ 105 2886
+ 73 2868
+ 104 2888
= 2889 361
= 2888 1
+ 82 2861
+ 97 2892
+ 73 2867
+ 225 2894
= 2895 414
= 2894 1
+ 99 739
+ 226 741
= 2899 416
refl 2898
law 2901
subst 2900 739 269 762 2902
spec 592 716 593
subst 2897 2898 2485 2903 2904
refl 2893
law 2906
subst 2896 2892 2485 2905 2907
spec 601 2861 602
subst 2891 2893 2486 2908 2909
refl 2887
law 2911
subst 2890 2886 2486 2910 2912
spec 768 2862 769
subst 2885 2887 2487 2913 2914
refl 2881
law 2916
subst 2884 2880 2487 2915 2917
spec 777 2863 778
subst 2879 2881 2488 2918 2919
refl 2875
law 2921
subst 2878 2874 2488 2920 2922
spec 786 2864 787
subst 2873 2875 2489 2923 2924
= 2438 504
= 2437 1
+ 253 100
+ 250 2928
+ 717 2929
+ 279 227
+ 253 2931
+ 722 2932
= 2933 1
+ 253 2862
+ 250 2935
+ 105 2936
+ 279 2868
+ 253 2938
+ 104 2939
= 2940 1
+ 105 2935
+ 250 2942
+ 104 2938
+ 253 2944
= 2945 296
spec 811 2862 812
refl 2943
law 2948
subst 2946 2942 2864 2947 2949
spec 819 2935 820
subst 2941 2943 2865 2950 2951
+ 716 2929
+ 105 2953
+ 721 2932
+ 104 2955
= 2956 361
= 2955 1
+ 99 83
+ 97 2959
+ 253 2960
+ 250 2961
+ 104 2962
+ 226 82
+ 225 2964
+ 279 2965
+ 253 2966
+ 217 2967
= 2968 1
+ 104 2961
+ 250 2970
+ 217 2966
+ 253 2972
= 2973 296
= 2972 1
+ 104 2960
+ 253 2976
+ 217 2965
+ 279 2978
= 2979 321
= 2978 1
+ 104 2959
+ 97 2982
+ 217 2964
+ 225 2984
= 2985 414
spec 419 83 427
refl 2983
law 2988
subst 2986 2982 2861 2987 2989
spec 434 2959 435
subst 2981 2983 2862 2990 2991
refl 2977
law 2993
subst 2980 2976 2862 2992 2994
spec 843 2960 844
subst 2975 2977 2935 2995 2996
refl 2971
law 2998
subst 2974 2970 2935 2997 2999
spec 851 2961 852
subst 2969 2971 2936 3000 3001
+ 83 2929
+ 104 3003
+ 82 2932
+ 217 3005
= 3006 365
= 3005 1
+ 83 2928
+ 250 3009
+ 82 2931
+ 253 3011
= 3012 296
= 3011 1
+ 83 100
+ 253 3015
+ 82 227
+ 279 3017
= 3018 321
= 3017 1
+ 83 99
+ 97 3021
+ 82 226
+ 225 3023
= 3024 414
spec 867 99 868
refl 3022
law 3027
subst 3025 3021 2959 3026 3028
spec 525 99 526
subst 3020 3022 2960 3029 3030
refl 3016
law 3032
subst 3019 3015 2960 3031 3033
spec 1467 100 1468
subst 3014 3016 2961 3034 3035
refl 3010
law 3037
subst 3013 3009 2961 3036 3038
spec 875 2928 876
subst 3008 3010 2962 3039 3040
refl 3004
law 3042
subst 3007 3003 2962 3041 3043
spec 884 2929 885
subst 2958 3004 2963 3044 3045
subst 2958 2963 2936 3002 3046
refl 2954
law 3048
subst 2957 2953 2936 3047 3049
spec 894 2929 895
subst 2934 2954 2937 3050 3051
subst 2934 2937 2865 2952 3052
+ 717 2414
+ 722 2436
= 3055 892
= 2436 1
+ 253 97
+ 250 99
+ 3058 3059
+ 279 225
+ 253 226
+ 3061 3062
= 3063 1
+ 250 100
+ 253 3065
spec 1488 100 1489
+ 97 3059
+ 253 3068
+ 225 3062
+ 279 3070
= 3071 321
spec 1705 99 1706
refl 3069
law 3074
subst 3072 3068 3065 3073 3075
+ 3061 1
= 3077 1695
spec 677 97 678
spec 3078 3059 3079
subst 3064 3069 3066 3076 3080
subst 3064 3066 2929 3067 3081
+ 3058 2413
+ 3061 2435
= 3084 3077
= 2435 1
* 75 1554
+ 5 74
* 77 3088
= 3089 1
+ 85 2289
+ 84 2291
= 3092 1
+ 250 2289
+ 253 2291
= 3095 296
refl 3094
law 3097
subst 3096 2289 99 2297 3098
= 3092 2301
refl 3091
law 3101
subst 3100 85 250 913 3102
subst 3093 3094 3059 3099 3103
spec 1543 98 1549
subst 3090 3091 3059 3104 3105
= 2435 78
spec 1600 1 1601
refl 2413
law 3109
subst 3107 1553 1554 3108 3110
subst 3086 3087 3059 3106 3111
refl 3083
law 3113
subst 3085 2413 3059 3112 3114
+ 1 2435
= 2436 3116
= 2398 1
+ 5 17
* 77 3119
+ 17 98
* 120 3121
= 3122 1
+ 84 229
+ 220 2256
= 3125 1
+ 253 229
+ 279 2256
= 3128 321
refl 3127
law 3130
subst 3129 229 97 2262 3131
= 3125 2266
refl 3124
law 3134
subst 3133 84 253 922 3135
subst 3126 3127 3058 3132 3136
spec 1588 17 1594
subst 3123 3124 3058 3137 3138
= 2398 121
spec 1555 5 1556
refl 2412
law 3142
subst 3140 18 3119 3141 3143
subst 3118 3120 3058 3139 3144
refl 2414
law 3146
subst 3117 2412 3058 3145 3147
subst 3057 3083 3060 3115 3148
subst 3057 3060 2929 3082 3149
refl 3054
law 3151
subst 3056 2414 2929 3150 3152
+ 1 2436
= 2437 3154
refl 2415
law 3156
subst 3155 107 717 962 3157
subst 2927 3054 2930 3153 3158
subst 2927 2930 2865 3053 3159
refl 2416
law 3161
subst 2926 2415 2865 3160 3162
subst 2860 2866 2489 2925 3163
refl 2469
law 3165
subst 2859 2416 2489 3164 3166
subst 2484 2704 2492 2857 3167
subst 2484 2492 264 2703 3168
subst 2483 2469 264 3169 3166
+ 104 273
+ 99 3171
+ 97 3172
+ 105 3173
+ 252 3174
+ 251 3175
+ 3176 2717
+ 217 285
+ 226 3178
+ 225 3179
+ 104 3180
+ 97 3181
+ 284 3182
+ 279 254
+ 253 3184
+ 3183 3185
= 3186 1
+ 3175 2717
+ 251 3188
+ 3182 3185
+ 284 3190
= 3191 317
= 3190 1
+ 3174 2717
+ 252 3194
+ 3181 3185
+ 97 3196
= 3197 319
= 3196 1
+ 253 259
+ 250 3200
+ 105 3201
+ 279 307
+ 253 3203
+ 104 3204
= 3205 1
+ 105 3200
+ 250 3207
+ 104 3203
+ 253 3209
= 3210 296
spec 811 259 812
refl 3208
law 3213
subst 3211 3207 261 3212 3214
spec 819 3200 820
subst 3206 3208 1648 3215 3216
+ 3173 2717
+ 105 3218
+ 3180 3185
+ 104 3220
= 3221 361
= 3220 1
+ 253 258
+ 250 3224
+ 97 3225
+ 279 306
+ 253 3227
+ 225 3228
= 3229 1
+ 97 3224
+ 250 3231
+ 225 3227
+ 253 3233
= 3234 296
spec 1696 258 1697
refl 3232
law 3237
subst 3235 3231 3200 3236 3238
spec 1705 3224 1706
subst 3230 3232 3201 3239 3240
+ 3172 2717
+ 97 3242
+ 3179 3185
+ 225 3244
= 3245 414
= 3244 1
+ 253 257
+ 250 3248
+ 99 3249
+ 279 305
+ 253 3251
+ 226 3252
= 3253 1
+ 99 3248
+ 250 3255
+ 226 3251
+ 253 3257
= 3258 296
spec 1745 257 1746
refl 3256
law 3261
subst 3259 3255 3224 3260 3262
spec 1754 3248 1755
subst 3254 3256 3225 3263 3264
+ 3171 2717
+ 99 3266
+ 3178 3185
+ 226 3268
= 3269 416
= 3268 1
+ 253 256
+ 250 3272
+ 104 3273
+ 279 304
+ 253 3275
+ 217 3276
= 3277 1
+ 104 3272
+ 250 3279
+ 217 3275
+ 253 3281
= 3282 296
spec 843 256 844
refl 3280
law 3285
subst 3283 3279 3248 3284 3286
spec 851 3272 852
subst 3278 3280 3249 3287 3288
+ 273 2717
+ 104 3290
+ 285 3185
+ 217 3292
= 3293 365
= 3292 1
+ 253 255
+ 250 3296
+ 74 3297
+ 279 303
+ 253 3299
+ 83 3300
= 3301 1
+ 74 3296
+ 250 3303
+ 83 3299
+ 253 3305
= 3306 296
spec 1811 255 1812
refl 3304
law 3309
subst 3307 3303 3272 3308 3310
spec 1820 3296 1821
subst 3302 3304 3273 3311 3312
+ 73 2717
+ 74 3314
+ 75 3185
+ 83 3316
= 3317 498
= 3316 1
+ 73 2716
+ 250 3320
+ 75 3184
+ 253 3322
= 3323 296
= 3322 1
+ 253 1848
+ 279 1850
= 3327 321
refl 3326
law 3329
subst 3328 1848 255 1867 3330
spec 1891 268 1892
subst 3325 3326 3296 3331 3332
refl 3321
law 3334
subst 3324 3320 3296 3333 3335
spec 1900 2716 1901
subst 3319 3321 3297 3336 3337
refl 3315
law 3339
subst 3318 3314 3297 3338 3340
spec 1909 2717 1914
subst 3295 3315 3298 3341 3342
subst 3295 3298 3273 3313 3343
refl 3291
law 3345
subst 3294 3290 3273 3344 3346
+ 3178 1
+ 217 1907
= 3348 3349
spec 647 273 648
spec 3350 2717 3351
subst 3271 3291 3274 3347 3352
subst 3271 3274 3249 3289 3353
refl 3267
law 3355
subst 3270 3266 3249 3354 3356
+ 3179 1
+ 226 3348
= 3358 3359
spec 1357 3171 1358
spec 3360 2717 3361
subst 3247 3267 3250 3357 3362
subst 3247 3250 3225 3265 3363
refl 3243
law 3365
subst 3246 3242 3225 3364 3366
+ 3180 1
+ 225 3358
= 3368 3369
spec 1371 3172 1372
spec 3370 2717 3371
subst 3223 3243 3226 3367 3372
subst 3223 3226 3201 3241 3373
refl 3219
law 3375
subst 3222 3218 3201 3374 3376
+ 3181 1
+ 104 3368
= 3378 3379
spec 662 3173 663
spec 3380 2717 3381
subst 3199 3219 3202 3377 3382
subst 3199 3202 1648 3217 3383
refl 3195
law 3385
subst 3198 3194 1648 3384 3386
+ 3182 1
+ 97 3378
= 3388 3389
spec 1946 3174 1947
spec 3390 2717 3391
subst 3193 3195 1649 3387 3392
subst 3193 1649 1629 1659 3393
refl 3189
law 3395
subst 3192 3188 1629 3394 3396
+ 3183 1
+ 284 3388
= 3398 3399
spec 1959 3175 1960
spec 3400 2717 3401
subst 3187 3189 1630 3397 3402
subst 3187 1630 264 1641 3403
+ 3176 2424
+ 3183 2466
= 3406 3398
= 2466 1
+ 2717 0
add0 2717
law 3410
+ 2717 2423
+ 3185 2465
+ 3185 1
= 3413 3414
= 2465 1
* 2491 0
mul0 2491
law 3418
= 2465 713
refl 2423
law 3421
subst 3420 81 2491 2847 3422
subst 3416 3417 0 3419 3423
refl 3412
law 3425
subst 3415 2423 0 3424 3426
+ 1 2465
= 2466 3428
= 2462 1
* 2717 45
* 3185 45
= 3432 1
* 2716 45
+ 1993 3434
* 3184 45
+ 1996 3436
= 3437 1
+ 250 3434
+ 253 3436
= 3440 296
= 3436 1
+ 1996 2025
+ 2006 2028
= 3444 1
+ 253 2025
+ 279 2028
= 3447 321
refl 3446
law 3449
subst 3448 2025 268 2064 3450
= 3444 2068
refl 3443
law 3453
subst 3452 1996 253 2115 3454
subst 3445 3446 2716 3451 3455
* 3184 1
+ 2121 2053
= 3457 3458
spec 2128 268 2129
spec 3459 45 3460
subst 3442 3443 2716 3456 3461
refl 3439
law 3463
subst 3441 3434 2716 3462 3464
+ 1 3436
= 3437 3466
refl 3435
law 3468
subst 3467 1993 250 2138 3469
subst 3438 3439 2717 3465 3470
* 3185 1
+ 2144 3457
= 3472 3473
spec 2150 2716 2151
spec 3474 45 3475
subst 3433 3435 2717 3471 3476
= 2462 46
refl 2422
law 3479
subst 3478 88 2717 2755 3480
subst 3430 3431 2717 3477 3481
refl 2424
law 3483
subst 3429 2422 2717 3482 3484
subst 3408 3412 3409 3427 3485
subst 3408 3409 2717 3411 3486
refl 3405
law 3488
subst 3407 2424 2717 3487 3489
+ 1 2466
= 2467 3491
= 2433 1
+ 104 74
+ 99 3494
+ 97 3495
+ 105 3496
+ 252 3497
+ 251 3498
+ 73 3499
+ 217 83
+ 226 3501
+ 225 3502
+ 104 3503
+ 97 3504
+ 284 3505
+ 75 3506
= 3507 1
+ 73 3498
+ 251 3509
+ 75 3505
+ 284 3511
= 3512 317
= 3511 1
+ 73 3497
+ 252 3515
+ 75 3504
+ 97 3517
= 3518 319
= 3517 1
+ 73 3496
+ 105 3521
+ 75 3503
+ 104 3523
= 3524 361
= 3523 1
+ 73 3495
+ 97 3527
+ 75 3502
+ 225 3529
= 3530 414
= 3529 1
+ 73 3494
+ 99 3533
+ 75 3501
+ 226 3535
= 3536 416
= 3535 1
+ 104 1192
+ 217 1194
= 3540 365
refl 3539
law 3542
subst 3541 1192 273 1200 3543
spec 1873 74 1874
subst 3538 3539 3171 3544 3545
refl 3534
law 3547
subst 3537 3533 3171 3546 3548
spec 1206 3494 1213
subst 3532 3534 3172 3549 3550
refl 3528
law 3552
subst 3531 3527 3172 3551 3553
spec 1221 3495 1222
subst 3526 3528 3173 3554 3555
refl 3522
law 3557
subst 3525 3521 3173 3556 3558
spec 1882 3496 1883
subst 3520 3522 3174 3559 3560
refl 3516
law 3562
subst 3519 3515 3174 3561 3563
spec 1230 3497 1231
subst 3514 3516 3175 3564 3565
refl 3510
law 3567
subst 3513 3509 3175 3566 3568
spec 1239 3498 1240
subst 3508 3510 3176 3569 3570
= 2433 580
= 2432 1
+ 252 934
+ 251 3574
+ 1164 3575
+ 97 936
+ 284 3577
+ 1169 3578
= 3579 1
+ 105 3495
+ 252 3581
+ 251 3582
+ 97 3583
+ 104 3502
+ 97 3585
+ 284 3586
+ 225 3587
= 3588 1
+ 97 3582
+ 251 3590
+ 225 3586
+ 284 3592
= 3593 317
= 3592 1
+ 97 3581
+ 252 3596
+ 225 3585
+ 97 3598
= 3599 319
spec 1688 3495 1689
refl 3597
law 3602
subst 3600 3596 3497 3601 3603
spec 1264 3581 1271
subst 3595 3597 3498 3604 3605
refl 3591
law 3607
subst 3594 3590 3498 3606 3608
spec 1278 3582 1279
subst 3589 3591 3499 3609 3610
+ 1163 3575
+ 97 3612
+ 1168 3578
+ 225 3614
= 3615 414
= 3614 1
+ 105 3494
+ 252 3618
+ 251 3619
+ 99 3620
+ 104 3501
+ 97 3622
+ 284 3623
+ 226 3624
= 3625 1
+ 99 3619
+ 251 3627
+ 226 3623
+ 284 3629
= 3630 317
= 3629 1
+ 99 3618
+ 252 3633
+ 226 3622
+ 97 3635
= 3636 319
spec 1737 3494 1738
refl 3634
law 3639
subst 3637 3633 3581 3638 3640
spec 1302 3618 1309
subst 3632 3634 3582 3641 3642
refl 3628
law 3644
subst 3631 3627 3582 3643 3645
spec 1316 3619 1317
subst 3626 3628 3583 3646 3647
+ 74 3575
+ 99 3649
+ 83 3578
+ 226 3651
= 3652 416
= 3651 1
+ 74 3574
+ 251 3655
+ 83 3577
+ 284 3657
= 3658 317
= 3657 1
+ 74 934
+ 252 3661
+ 83 936
+ 97 3663
= 3664 319
= 3663 1
+ 74 104
+ 105 3667
+ 83 217
+ 104 3669
= 3670 361
spec 1332 104 1333
refl 3668
law 3673
subst 3671 3667 3494 3672 3674
spec 1802 104 1803
subst 3666 3668 3618 3675 3676
refl 3662
law 3678
subst 3665 3661 3618 3677 3679
spec 2194 934 2195
subst 3660 3662 3619 3680 3681
refl 3656
law 3683
subst 3659 3655 3619 3682 3684
spec 1340 3574 1346
subst 3654 3656 3620 3685 3686
refl 3650
law 3688
subst 3653 3649 3620 3687 3689
spec 1354 3575 1359
subst 3617 3650 3621 3690 3691
subst 3617 3621 3583 3648 3692
refl 3613
law 3694
subst 3616 3612 3583 3693 3695
spec 1368 3575 1373
subst 3580 3613 3584 3696 3697
subst 3580 3584 3499 3611 3698
+ 1164 2409
+ 1169 2431
= 3701 1366
= 2431 1
+ 252 105
+ 251 104
+ 3704 3705
+ 97 104
+ 284 217
+ 3707 3708
= 3709 1
+ 251 934
+ 252 3711
spec 2216 934 2217
+ 105 3705
+ 252 3714
+ 104 3708
+ 97 3716
= 3717 319
spec 377 104 378
refl 3715
law 3720
subst 3718 3714 3711 3719 3721
+ 3707 1
= 3723 362
spec 1946 105 1947
spec 3724 3705 3725
subst 3710 3715 3712 3722 3726
subst 3710 3712 3575 3713 3727
+ 3704 2408
+ 3707 2430
= 3730 3723
= 2430 1
* 77 1554
* 120 3088
= 3734 1
+ 78 1525
+ 125 1571
= 3737 1
+ 251 1525
+ 284 1571
= 3740 317
refl 3739
law 3742
subst 3741 1525 104 1576 3743
= 3737 1580
refl 3736
law 3746
subst 3745 78 251 1389 3747
subst 3738 3739 3705 3744 3748
spec 1546 98 2272
subst 3735 3736 3705 3749 3750
= 2430 121
refl 2408
law 3753
subst 3752 1553 1554 3108 3754
subst 3732 3733 3705 3751 3755
refl 3729
law 3757
subst 3731 2408 3705 3756 3758
+ 1 2430
= 2431 3760
= 2394 1
* 75 3119
* 77 3121
= 3764 1
+ 76 1523
+ 229 1525
= 3767 1
+ 252 1523
+ 97 1525
= 3770 319
refl 3769
law 3772
subst 3771 1523 105 1531 3773
= 3767 1535
refl 3766
law 3776
subst 3775 76 252 1395 3777
subst 3768 3769 3704 3774 3778
spec 2308 17 2309
subst 3765 3766 3704 3779 3780
= 2394 78
refl 2407
law 3783
subst 3782 18 3119 3141 3784
subst 3762 3763 3704 3781 3785
refl 2409
law 3787
subst 3761 2407 3704 3786 3788
subst 3703 3729 3706 3759 3789
subst 3703 3706 3575 3728 3790
refl 3700
law 3792
subst 3702 2409 3575 3791 3793
+ 1 2431
= 2432 3795
refl 2410
law 3797
subst 3796 101 1164 1421 3798
subst 3573 3700 3576 3794 3799
subst 3573 3576 3499 3699 3800
refl 2411
law 3802
subst 3572 2410 3499 3801 3803
subst 3493 3500 3176 3571 3804
refl 2426
law 3806
subst 3492 2411 3176 3805 3807
subst 2468 3405 3177 3490 3808
subst 2468 3177 264 3404 3809
subst 2468 264 2469 3170 3810
subst 2468 2469 2427 2481 3811
mp 2428 2459 3812
intro 3813
+ 46 2473
+ 2462 713
= 3815 3816
= 1 2464
subst 3818 81 88 119 2845
+ 2422 2420
refl 3820
law 3821
subst 3817 88 81 3819 3822
mp 2425 3814 3823
mp 2417 2418 3824
intro 3825
mp 2405 2406 3826
intro 3827
mp 2392 119 3828
intro 3829
gen 3830
mp 92 119 3831
intro 3832
dne 3833
mp 2377 119 3834
intro 3835
gen 3836
mp 95 119 3837
intro 3838
dne 3839
intro 3840
mp 117 2366 3841
intro 3842
gen 3843
gen 3844
gen 3845
gen 3846
gen 3847
gen 3848
gen 3849
gen 3850
intro 3851
* 2393 5
= 3853 1
* 1 18
* 5 2393
= 3856 1
* 1 17
+ 3858 55
* 5 98
* 5 17
+ 3860 3861
= 3862 1
+ 61 55
* 98 5
+ 3865 3861
+ 3865 1
= 3866 3867
spec 57 1 119
spec 56 5 3869
refl 3864
law 3871
subst 3868 55 50 3870 3872
+ 1 3861
= 3862 3874
spec 56 17 3869
refl 3859
law 3877
subst 3875 3858 61 3876 3878
subst 3863 3864 68 3873 3879
* 5 1553
+ 3860 50
= 3881 3882
spec 65 1 119
spec 64 17 3884
spec 3883 5 3885
subst 3857 3859 68 3880 3886
* 2393 1
* 1 2393
= 3888 3889
spec 57 18 119
spec 3890 1 3891
subst 3854 3855 68 3887 3892
gen 3893
gen 3894
gen 3895
mp 72 3852 3896
intro 3897
s 1
+ 5 3899
* 17 3900
* 17 3899
+ 60 3902
= 3901 3903
imp 63 3904
all 3905
+ 1 0
* 5 3907
* 5 0
+ 50 3909
= 3908 3910
ind 63
+ 5 0
* 17 3913
= 3914 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 3918 3919
* 17 0
= 1 3921
mul0 5
law 3923
refl 3909
law 3925
subst 3922 3909 0 3924 3926
refl 3917
law 3928
subst 3920 0 3909 3927 3929
= 1 3918
add0 50
law 3932
subst 3931 3917 50 3933 3929
subst 3916 3917 3910 3930 3934
= 3914 61
add0 1
law 3937
refl 3908
law 3939
subst 3936 3907 1 3938 3940
subst 3915 50 3910 3935 3941
mp 3911 3912 3942
+ 17 6
* 98 3944
= 3945 1
* 17 9
s 18
* 98 3948
= 3949 1
+ 59 17
* 98 18
+ 3952 98
= 3953 1
+ 62 17
* 98 17
+ 3956 3865
+ 3957 98
= 3958 1
+ 61 17
+ 60 3960
+ 3865 98
+ 3956 3962
+ 3956 1
= 3963 3964
* 98 6
= 1 3966
mulS 17 1
law 3968
refl 3902
law 3970
subst 3967 3902 3960 3969 3971
refl 3961
law 3973
subst 3965 3960 3902 3972 3974
+ 3957 1
+ 3956 3867
= 3976 3977
* 74 98
+ 3979 5
+ 3980 1
+ 3979 8
= 3981 3982
all 3983
spec 23 60 119
spec 3984 61 3985
spec 3978 17 3986
subst 3959 3961 3903 3975 3987
= 3953 1554
refl 3951
law 3990
subst 3989 59 62 119 3991
subst 3954 3955 3903 3988 3992
mulS 17 8
law 3994
subst 3950 3951 3903 3993 3995
* 98 1
= 3945 3997
addS 5 1
law 3999
refl 3901
law 4001
subst 3998 3900 9 4000 4002
subst 3946 3947 3903 3996 4003
intro 4004
gen 4005
mp 3906 3943 4006
gen 4007
gen 4008
mp 66 3898 4009
intro 4010
* 5 3899
* 3899 5
= 4012 4013
imp 56 4014
all 4015
= 713 42
ind 56
= 3909 1
* 0 5
= 1 4020
spec 43 1 119
refl 42
law 4023
subst 4021 42 0 4022 4024
mul0 1
law 4026
subst 4019 0 42 4025 4027
mp 4017 4018 4028
* 17 6
= 4030 1
+ 50 5
+ 60 17
= 4033 1
+ 55 5
* 6 17
= 1 4036
spec 53 1 119
spec 52 5 4038
refl 4013
law 4040
subst 4037 4013 4035 4039 4041
= 4033 1518
refl 4032
law 4044
subst 4043 50 55 119 4045
subst 4034 4035 4013 4042 4046
mulS 5 1
law 4048
subst 4031 4032 4013 4047 4049
intro 4050
gen 4051
mp 4016 4029 4052
gen 4053
mp 58 4011 4054
intro 4055
* 6 3899
+ 4012 3899
= 4057 4058
imp 52 4059
all 4060
* 3899 0
+ 713 0
= 4062 4063
ind 52
* 6 0
= 4066 1
= 0 1
+ 3909 0
= 1 4069
add0 713
law 4071
refl 4063
law 4073
subst 4070 4063 713 4072 4074
= 1 3909
refl 713
law 4077
subst 4076 713 0 4027 4078
subst 4068 713 4063 4075 4079
mul0 3899
law 4081
subst 4067 0 4063 4080 4082
mp 4064 4065 4083
s 17
* 4085 6
= 4086 1
+ 49 6
* 4085 5
+ 4089 4085
= 4090 1
+ 51 6
+ 60 5
+ 4093 4085
= 4094 1
+ 51 5
s 4096
+ 4093 17
s 4098
= 4099 1
+ 4032 1
s 4101
+ 4033 5
s 4103
= 4104 1
+ 4032 3899
+ 4033 6
+ 1 6
= 4107 4108
= 1 4030
refl 4012
law 4111
subst 4110 4012 4032 4049 4112
refl 4106
law 4114
subst 4109 4032 4012 4113 4115
= 1 4107
addS 4032 1
law 4118
subst 4117 4106 4102 4119 4115
subst 4105 4106 4058 4116 4120
= 4099 3899
+ 4093 1
+ 3919 5
= 4123 4124
+ 3956 5
+ 4126 1
+ 3964 5
= 4127 4128
all 4129
spec 29 50 119
spec 4130 1 4131
spec 4125 5 4132
refl 4097
law 4134
subst 4122 4096 4101 4133 4135
subst 4100 4102 4058 4121 4136
addS 51 5
law 4138
subst 4095 4097 4058 4137 4139
+ 1 4085
= 4090 4141
refl 4088
law 4143
subst 4142 49 51 119 4144
subst 4091 4092 4058 4140 4145
mulS 6 1
law 4147
subst 4087 4088 4058 4146 4148
intro 4149
gen 4150
mp 4061 4084 4151
gen 4152
mp 54 4056 4153
intro 4154
* 5 45
= 4156 1
+ 713 1
+ 3909 5
= 4159 1
spec 3 1 119
= 4159 13
refl 4158
law 4163
subst 4162 713 0 4027 4164
subst 4160 2 1 4161 4165
mulS 1 0
law 4167
subst 4157 4158 1 4166 4168
gen 4169
mp 48 4155 4170
intro 4171
* 0 3899
= 4173 0
imp 43 4174
all 4175
* 0 0
= 4177 0
ind 43
mul0 0
law 4180
mp 4178 4179 4181
* 0 6
= 4183 1
+ 42 0
+ 4020 0
= 4186 1
add0 42
law 4188
subst 4187 42 0 119 4189
mulS 0 1
law 4191
subst 4184 4185 0 4190 4192
intro 4193
gen 4194
mp 4176 4182 4195
mp 44 4172 4196
intro 4197
+ 17 3899
= 4199 3900
imp 4200 37
imp 38 4201
all 4202
= 3913 3907
= 5 1
imp 4204 4205
ind 38
= 17 1
+ 17 0
= 4209 1
subst 4210 3907 1 3938 119
= 1 4209
add0 5
law 4213
refl 3913
law 4215
subst 4212 3913 5 4214 4216
subst 4208 3913 1 4211 4217
intro 4218
mp 4206 4207 4219
s 25
= 4221 9
inj 25 8
law 4223
s 165
= 4225 1
+ 98 6
= 4227 1
subst 4228 3900 9 4000 119
= 1 4227
addS 17 1
law 4231
refl 4199
law 4233
subst 4230 4199 4221 4232 4234
subst 4226 4199 9 4229 4235
mp 4222 4224 4236
mp 36 119 4237
intro 4238
intro 4239
gen 4240
mp 4203 4220 4241
gen 4242
gen 4243
mp 41 4198 4244
intro 4245
+ 98 18
= 4247 1
+ 2393 5
= 4249 1
+ 3119 1
+ 3121 1
+ 17 1553
= 4252 4253
+ 165 1
+ 98 8
= 4255 4256
all 4257
spec 23 5 119
spec 4258 17 4259
spec 4254 1 4260
= 4249 13
refl 19
law 4263
subst 4262 18 3119 3141 4264
subst 4250 4251 31 4261 4265
= 1 4249
+ 2393 1
+ 98 25
= 4268 4269
+ 2429 1
+ 74 8
= 4271 4272
all 4273
spec 23 17 119
spec 4274 5 4275
spec 4270 1 4276
subst 4267 19 20 4277 4264
subst 4248 19 31 4266 4278
gen 4279
gen 4280
gen 4281
mp 35 4246 4282
intro 4283
+ 17 13
+ 165 17
= 1 4286
spec 4274 1 4275
spec 4257 5 4288
refl 26
law 4290
subst 4287 26 4285 4289 4291
= 4247 1553
= 25 1518
spec 15 5 119
spec 4294 1 4295
refl 20
law 4297
subst 4293 8 13 4296 4298
subst 4248 4285 26 4292 4299
subst 4250 20 26 4300 4277
gen 4301
gen 4302
gen 4303
mp 30 4284 4304
intro 4305
+ 18 3899
+ 17 3900
= 4307 4308
imp 21 4309
all 4310
+ 8 0
+ 5 3907
= 4312 4313
ind 21
+ 18 0
= 4316 1
= 18 25
= 1 3913
refl 3907
law 4320
subst 4319 3907 1 3938 4321
refl 8
law 4323
subst 4318 1 3907 4322 4324
add0 8
law 4326
subst 4317 8 4313 4325 4327
mp 4314 4315 4328
+ 2393 6
= 4330 1
s 19
s 4249
= 4333 1
s 20
s 4247
= 4336 1
+ 17 9
+ 98 3948
= 4339 1553
= 1 3944
refl 3900
law 4342
subst 4341 3900 9 4000 4343
refl 4338
law 4345
subst 4340 9 3900 4344 4346
= 1 4339
addS 17 8
law 4349
subst 4348 4338 4335 4350 4346
subst 4337 4338 4308 4347 4351
= 4333 3899
refl 4332
law 4354
subst 4353 19 20 119 4355
subst 4334 4335 4308 4352 4356
addS 18 1
law 4358
subst 4331 4332 4308 4357 4359
intro 4360
gen 4361
mp 4311 4329 4362
gen 4363
gen 4364
mp 24 4306 4365
intro 4366
+ 3899 5
= 3900 4368
imp 14 4369
all 4370
= 3907 2
ind 14
= 3913 1
+ 0 5
= 1 4375
refl 2
law 4377
subst 4376 2 1 4161 4378
subst 4374 1 2 4379 3938
mp 4372 4373 4380
= 3944 1
= 3948 1
s 13
+ 6 17
= 1 4385
spec 11 1 119
spec 10 5 4387
refl 4368
law 4389
subst 4386 4368 4384 4388 4390
= 3948 3899
refl 9
law 4393
subst 4392 8 13 119 4394
subst 4383 4384 4368 4391 4395
subst 4382 9 4368 4396 4000
intro 4397
gen 4398
mp 4371 4381 4399
gen 4400
mp 16 4367 4401
intro 4402
+ 6 3899
s 3900
= 4404 4405
imp 10 4406
all 4407
+ 3899 0
s 3907
= 4409 4410
ind 10
+ 6 0
= 4413 1
= 6 3899
refl 3899
law 4416
subst 4415 1 3907 4322 4417
add0 3899
law 4419
subst 4414 3899 4410 4418 4420
mp 4411 4412 4421
+ 4085 6
= 4423 1
s 7
+ 4085 5
s 4426
= 4427 1
s 9
s 3948
= 4430 3899
refl 4429
law 4432
subst 4431 9 3900 4344 4433
= 4427 3899
refl 4425
law 4436
subst 4435 7 9 119 4437
subst 4428 4429 4405 4434 4438
addS 6 1
law 4440
subst 4424 4425 4405 4439 4441
intro 4442
gen 4443
mp 4408 4422 4444
gen 4445
mp 12 4403 4446
intro 4447
+ 0 3899
= 4449 3899
imp 3 4450
all 4451
+ 0 0
= 4453 0
ind 3
add0 0
law 4456
mp 4454 4455 4457
+ 0 6
= 4459 1
s 2
s 4375
= 4462 3899
refl 4461
law 4464
subst 4463 2 1 119 4465
addS 0 1
law 4467
subst 4460 4461 3899 4466 4468
intro 4469
gen 4470
mp 4452 4458 4471
mp 4 4448 4472"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + ((n5 + ((n7 * n0) + (n6 * n1))) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((n4 + ((n6 * n0) + (n7 * n1))) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + ((n5 + ((n7 * n0) + (n6 * n1))) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((n4 + ((n6 * n0) + (n7 * n1))) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + ((n5 + ((n7 * n0) + (n6 * n1))) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((n4 + ((n6 * n0) + (n7 * n1))) + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + ((n5 + ((n7 * n0) + (n6 * n1))) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((n4 + ((n6 * n0) + (n7 * n1))) + ((n0 * n8) + (n1 * n9))))))))))))))))) :=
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
