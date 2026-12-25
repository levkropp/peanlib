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
+ 26 11
v n2
+ 28 12
+ 29 8
+ 27 30
+ 28 0
+ 26 1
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
+ 74 73
v n3
+ 98 82
v n10
* 100 1
+ 84 101
+ 99 102
+ 97 103
+ 98 75
+ 74 83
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
+ 83 75
v n11
* 119 1
+ 107 120
+ 97 121
+ 118 122
+ 74 77
+ 83 82
* 119 5
+ 126 101
+ 125 127
+ 124 128
= 123 129
imp 130 90
all 131
imp 132 90
imp 133 90
all 134
imp 135 90
spec 134 1 96
+ 17 83
+ 85 84
+ 138 139
+ 99 140
+ 17 73
+ 98 74
+ 78 76
+ 143 144
+ 142 145
= 141 146
spec 112 5 96
* 81 0
* 88 45
+ 149 150
* 88 0
* 81 45
+ 152 153
= 151 154
+ 141 154
+ 146 154
= 156 157
* 100 17
+ 84 159
+ 99 160
+ 97 161
+ 162 1
* 77 17
+ 107 164
+ 106 165
+ 105 166
+ 167 1
= 163 168
= 162 167
imp 169 170
* 119 98
+ 159 172
+ 97 173
+ 118 174
+ 175 1
= 176 8
= 175 5
imp 177 178
all 179
spec 40 141 96
spec 180 146 181
spec 171 154 182
mp 158 183 96
intro 184
+ 159 84
+ 82 186
+ 73 187
* 188 0
+ 164 107
+ 83 190
+ 75 191
* 192 45
+ 189 193
+ 162 194
= 195 1
+ 146 151
+ 167 194
= 168 198
* 192 0
* 188 45
+ 200 201
= 1 202
refl 151
law 204
subst 203 151 154 96 205
refl 157
law 207
subst 199 154 151 206 208
* 1 75
* 1 77
* 5 75
* 5 77
+ 82 73
+ 83 214
+ 74 215
+ 98 216
+ 17 217
+ 213 218
+ 212 219
+ 211 220
+ 210 221
+ 167 202
= 1 223
= 223 1
+ 98 97
+ 17 226
+ 212 227
+ 211 228
+ 213 125
+ 210 230
+ 229 231
* 5 100
* 17 77
+ 74 118
+ 98 235
+ 234 236
+ 233 237
* 17 100
+ 239 214
+ 213 240
+ 238 241
= 242 1
+ 210 220
+ 211 244
+ 213 1
+ 233 246
+ 233 1
+ 213 248
= 247 249
* 17 119
+ 251 8
+ 251 1
+ 5 253
= 252 254
all 255
spec 34 211 96
spec 256 210 257
spec 250 220 258
+ 228 231
+ 211 260
+ 237 241
+ 233 262
= 263 248
= 262 1
+ 210 219
+ 212 266
+ 234 246
+ 234 1
+ 213 269
= 268 270
* 98 100
+ 272 8
+ 272 1
+ 5 274
= 273 275
all 276
spec 34 212 96
spec 277 210 278
spec 271 219 279
+ 227 231
+ 212 281
+ 236 241
+ 234 283
= 284 269
= 283 1
+ 213 217
+ 210 287
+ 17 288
+ 73 75
+ 82 290
+ 83 291
+ 74 292
+ 239 293
+ 213 294
+ 98 295
= 296 1
+ 17 287
+ 210 298
+ 98 294
+ 213 300
= 301 246
+ 239 1
+ 98 303
+ 98 1
+ 239 305
= 304 306
+ 74 8
+ 74 1
+ 5 309
= 308 310
all 311
spec 34 17 96
spec 312 213 313
spec 307 217 314
refl 299
law 316
subst 302 298 219 315 317
+ 98 246
+ 213 305
= 319 320
spec 312 210 313
spec 321 287 322
subst 297 299 266 318 323
+ 226 231
+ 17 325
+ 235 241
+ 98 327
= 328 305
= 327 1
+ 213 216
+ 210 331
+ 98 332
+ 239 292
+ 213 334
+ 74 335
= 336 1
+ 98 331
+ 210 338
+ 74 334
+ 213 340
= 341 246
+ 74 303
+ 239 309
= 343 344
+ 83 8
+ 83 1
+ 5 347
= 346 348
all 349
spec 34 98 96
spec 350 213 351
spec 345 216 352
refl 339
law 354
subst 342 338 287 353 355
+ 74 246
+ 213 309
= 357 358
spec 350 210 351
spec 359 331 360
subst 337 339 288 356 361
+ 97 231
+ 98 363
+ 118 241
+ 74 365
= 366 309
= 365 1
+ 213 215
+ 210 369
+ 74 370
+ 239 291
+ 213 372
+ 83 373
= 374 1
+ 74 369
+ 210 376
+ 83 372
+ 213 378
= 379 246
+ 83 303
+ 239 347
= 381 382
+ 82 8
+ 82 1
+ 5 385
= 384 386
all 387
spec 34 74 96
spec 388 213 389
spec 383 215 390
refl 377
law 392
subst 380 376 331 391 393
+ 83 246
+ 213 347
= 395 396
spec 388 210 389
spec 397 369 398
subst 375 377 332 394 399
+ 73 231
+ 74 401
+ 75 241
+ 83 403
= 404 347
= 403 1
+ 73 230
+ 210 407
+ 75 240
+ 213 409
= 410 246
= 409 1
+ 73 125
+ 213 413
+ 75 214
+ 239 415
= 416 303
= 415 1
+ 73 82
+ 83 419
+ 75 73
+ 82 421
= 422 385
+ 75 1
+ 1 75
= 424 425
spec 15 73 96
spec 426 82 427
refl 420
law 429
subst 423 419 214 428 430
+ 75 385
+ 82 424
= 432 433
+ 77 8
+ 77 1
+ 5 436
= 435 437
all 438
spec 34 73 96
spec 439 83 440
spec 434 82 441
subst 418 420 215 431 442
refl 414
law 444
subst 417 413 215 443 445
+ 75 303
+ 239 424
= 447 448
spec 439 213 440
spec 449 125 450
subst 412 414 369 446 451
refl 408
law 453
subst 411 407 369 452 454
+ 75 246
+ 213 424
= 456 457
spec 439 210 440
spec 458 230 459
subst 406 408 370 455 460
refl 402
law 462
subst 405 401 370 461 463
+ 118 1
+ 83 424
= 465 466
+ 82 5
+ 468 1
= 469 384
all 470
spec 23 74 96
spec 471 73 472
spec 467 231 473
subst 368 402 371 464 474
subst 368 371 332 400 475
refl 364
law 477
subst 367 363 332 476 478
+ 235 1
+ 74 465
= 480 481
+ 83 5
+ 483 1
= 484 346
all 485
spec 23 98 96
spec 486 97 487
spec 482 231 488
subst 330 364 333 479 489
subst 330 333 288 362 490
refl 326
law 492
subst 329 325 288 491 493
+ 236 1
+ 98 480
= 495 496
+ 74 5
+ 498 1
= 499 308
all 500
spec 23 17 96
spec 501 226 502
spec 497 231 503
subst 286 326 289 494 504
subst 286 289 266 324 505
refl 282
law 507
subst 285 281 266 506 508
+ 237 1
+ 234 495
= 510 511
+ 272 5
+ 513 1
= 514 273
all 515
spec 23 212 96
spec 516 227 517
spec 512 231 518
subst 265 282 267 509 519
subst 265 267 244 280 520
refl 261
law 522
subst 264 260 244 521 523
+ 238 1
+ 233 510
= 525 526
+ 251 5
+ 528 1
= 529 252
all 530
spec 23 211 96
spec 531 228 532
spec 527 231 533
subst 243 261 245 524 534
subst 243 245 222 259 535
+ 229 151
+ 238 202
= 538 525
= 202 1
+ 0 231
spec 3 231 96
+ 0 150
+ 0 201
= 544 2
= 201 1
* 231 45
* 241 45
= 548 1
* 210 45
* 230 45
+ 550 551
* 213 45
* 240 45
+ 553 554
= 555 1
+ 210 551
+ 213 554
= 558 246
= 554 1
* 125 45
+ 553 561
* 239 45
* 214 45
+ 563 564
= 565 1
+ 213 561
+ 239 564
= 568 303
= 564 1
* 83 45
* 82 45
+ 571 572
* 73 45
+ 572 574
= 575 1
+ 83 572
+ 82 574
= 578 385
spec 47 82 96
refl 577
law 581
subst 579 572 82 580 582
+ 1 574
= 575 584
spec 47 83 96
refl 573
law 587
subst 585 571 83 586 588
subst 576 577 125 583 589
* 214 1
* 82 1
* 73 1
+ 592 593
= 591 594
+ 73 5
* 596 1
+ 593 50
= 597 598
all 599
spec 71 83 96
spec 600 82 601
spec 595 45 602
subst 570 573 125 590 603
refl 567
law 605
subst 569 561 125 604 606
+ 1 564
= 565 608
spec 47 213 96
refl 562
law 611
subst 609 553 213 610 612
subst 566 567 230 607 613
* 240 1
* 239 1
+ 616 591
= 615 617
* 98 119
+ 619 5
* 620 1
* 619 1
+ 622 50
= 621 623
all 624
spec 71 213 96
spec 625 125 626
spec 618 45 627
subst 560 562 230 614 628
refl 557
law 630
subst 559 551 230 629 631
+ 1 554
= 555 633
spec 47 210 96
refl 552
law 636
subst 634 550 210 635 637
subst 556 557 231 632 638
* 241 1
* 213 1
+ 641 615
= 640 642
+ 239 5
* 644 1
+ 616 50
= 645 646
all 647
spec 71 210 96
spec 648 230 649
spec 643 45 650
subst 549 552 231 639 651
= 201 46
= 188 1
+ 213 83
+ 210 655
+ 82 656
+ 239 82
+ 213 658
+ 73 659
= 660 1
+ 82 655
+ 210 662
+ 73 658
+ 213 664
= 665 246
= 664 1
+ 82 83
+ 213 668
+ 239 419
= 670 303
+ 73 1
+ 1 73
= 672 673
spec 15 82 96
spec 674 83 675
refl 669
law 677
subst 671 668 125 676 678
+ 73 303
+ 239 672
= 680 681
+ 75 8
+ 5 424
= 683 684
all 685
spec 34 82 96
spec 686 213 687
spec 682 83 688
subst 667 669 230 679 689
refl 663
law 691
subst 666 662 230 690 692
+ 73 246
+ 213 672
= 694 695
spec 686 210 687
spec 696 655 697
subst 661 663 231 693 698
= 188 672
= 187 1
+ 210 213
+ 83 702
+ 213 239
+ 82 704
= 705 1
+ 83 213
+ 210 707
+ 82 239
+ 213 709
= 710 246
+ 1 82
= 385 712
spec 15 83 96
spec 713 213 714
refl 708
law 716
subst 711 707 655 715 717
+ 82 246
+ 213 385
= 719 720
+ 73 8
+ 5 672
= 722 723
all 724
spec 34 83 96
spec 725 210 726
spec 721 213 727
subst 706 708 656 718 728
= 187 385
= 186 1
+ 213 210
+ 1 239
= 303 733
spec 15 213 96
spec 734 210 735
+ 213 85
+ 239 84
= 738 303
= 78 211
spec 57 75 96
spec 740 1 741
refl 737
law 743
subst 739 85 210 742 744
+ 1 84
= 186 746
* 1 100
= 101 748
spec 57 77 96
spec 749 5 750
refl 86
law 752
subst 747 84 213 751 753
subst 731 737 732 745 754
subst 731 732 702 736 755
refl 87
law 757
subst 730 86 702 756 758
subst 701 703 656 729 759
refl 88
law 761
subst 700 87 656 760 762
subst 654 657 231 699 763
refl 150
law 765
subst 653 88 231 764 766
subst 546 547 231 652 767
refl 543
law 769
subst 545 150 231 768 770
+ 1 201
= 202 772
= 200 1
+ 212 97
+ 211 775
* 776 0
mul0 776
law 778
* 1 0
= 200 780
= 192 1
+ 212 74
+ 211 783
+ 73 784
+ 234 83
+ 233 786
+ 75 787
= 788 1
+ 73 783
+ 211 790
+ 75 786
+ 233 792
= 793 248
= 792 1
+ 73 74
+ 212 796
+ 75 83
+ 234 798
= 799 269
spec 426 74 427
refl 797
law 802
subst 800 796 97 801 803
+ 75 269
+ 234 424
= 805 806
spec 439 212 440
spec 807 74 808
subst 795 797 775 804 809
refl 791
law 811
subst 794 790 775 810 812
+ 75 248
+ 233 424
= 814 815
spec 439 211 440
spec 816 783 817
subst 789 791 776 813 818
= 192 424
= 191 1
+ 211 212
+ 74 822
+ 233 234
+ 83 824
= 825 1
+ 74 212
+ 211 827
+ 83 234
+ 233 829
= 830 248
+ 1 83
= 347 832
spec 15 74 96
spec 833 212 834
refl 828
law 836
subst 831 827 783 835 837
+ 83 248
+ 233 347
= 839 840
spec 388 211 389
spec 841 212 842
subst 826 828 784 838 843
= 191 347
= 190 1
+ 212 211
+ 1 234
= 269 848
spec 15 212 96
spec 849 211 850
+ 212 78
+ 234 107
= 853 269
spec 749 1 750
refl 852
law 856
subst 854 78 211 855 857
+ 1 107
= 190 859
spec 740 5 741
refl 79
law 862
subst 860 76 212 861 863
subst 846 852 847 858 864
subst 846 847 822 851 865
refl 80
law 867
subst 845 79 822 866 868
subst 821 823 784 844 869
refl 81
law 871
subst 820 80 784 870 872
subst 782 785 776 819 873
refl 149
law 875
subst 781 81 776 874 876
subst 774 777 0 779 877
subst 773 149 0 878 205
subst 540 543 541 771 879
subst 540 541 231 542 880
refl 537
law 882
subst 539 151 231 881 883
+ 1 202
= 223 885
= 167 1
+ 212 143
+ 211 888
+ 142 889
+ 234 106
+ 233 891
+ 105 892
= 893 1
+ 212 226
+ 211 895
+ 17 896
+ 234 235
+ 233 898
+ 98 899
= 900 1
+ 17 895
+ 211 902
+ 98 898
+ 233 904
= 905 248
+ 98 269
+ 234 305
= 907 908
spec 312 212 313
spec 909 226 910
refl 903
law 912
subst 906 902 228 911 913
+ 98 248
+ 233 305
= 915 916
spec 312 211 313
spec 917 895 918
subst 901 903 229 914 919
+ 73 889
+ 17 921
+ 75 892
+ 98 923
= 924 305
= 923 1
+ 73 888
+ 211 927
+ 75 891
+ 233 929
= 930 248
= 929 1
+ 73 143
+ 212 933
+ 75 106
+ 234 935
= 936 269
= 935 1
+ 98 796
+ 74 798
= 940 309
refl 939
law 942
subst 941 796 97 801 943
+ 75 309
+ 74 424
= 945 946
spec 439 98 440
spec 947 74 948
subst 938 939 226 944 949
refl 934
law 951
subst 937 933 226 950 952
spec 807 143 808
subst 932 934 895 953 954
refl 928
law 956
subst 931 927 895 955 957
spec 816 888 817
subst 926 928 896 958 959
refl 922
law 961
subst 925 921 896 960 962
+ 105 1
+ 98 424
= 964 965
spec 501 73 502
spec 966 889 967
subst 894 922 897 963 968
subst 894 897 229 920 969
= 167 964
= 166 1
+ 143 822
+ 106 824
= 974 1
+ 98 784
+ 74 787
= 977 1
+ 98 783
+ 211 979
+ 74 786
+ 233 981
= 982 248
+ 74 269
+ 234 309
= 984 985
spec 350 212 351
spec 986 74 987
refl 980
law 989
subst 983 979 888 988 990
+ 74 248
+ 233 309
= 992 993
spec 350 211 351
spec 994 783 995
subst 978 980 889 991 996
+ 98 823
+ 74 825
= 999 309
refl 998
law 1001
subst 1000 823 784 844 1002
+ 106 1
+ 74 347
= 1004 1005
spec 486 74 487
spec 1006 822 1007
subst 975 998 976 1003 1008
subst 975 976 889 997 1009
= 166 1004
= 165 1
+ 211 76
+ 233 164
= 1014 248
refl 1013
law 1016
subst 1015 76 212 861 1017
+ 1 164
= 165 1019
refl 144
law 1021
subst 1020 78 211 855 1022
subst 1012 1013 822 1018 1023
refl 145
law 1025
subst 1011 144 822 1024 1026
subst 972 973 889 1010 1027
refl 146
law 1029
subst 971 145 889 1028 1030
subst 887 890 229 970 1031
refl 197
law 1033
subst 886 146 229 1032 1034
subst 225 537 232 884 1035
subst 225 232 222 536 1036
subst 224 197 222 1037 1034
+ 98 125
+ 17 1039
+ 213 1040
+ 210 1041
+ 1042 776
+ 74 214
+ 98 1044
+ 239 1045
+ 213 1046
+ 234 118
+ 233 1048
+ 1047 1049
= 1050 1
+ 1041 776
+ 210 1052
+ 1046 1049
+ 213 1054
= 1055 246
= 1054 1
+ 212 218
+ 211 1058
+ 213 1059
+ 98 293
+ 234 1061
+ 233 1062
+ 239 1063
= 1064 1
+ 213 1058
+ 211 1066
+ 239 1062
+ 233 1068
= 1069 248
+ 239 269
+ 234 303
= 1071 1072
+ 619 8
+ 619 1
+ 5 1075
= 1074 1076
all 1077
spec 34 213 96
spec 1078 212 1079
spec 1073 218 1080
refl 1067
law 1082
subst 1070 1066 220 1081 1083
+ 239 248
+ 233 303
= 1085 1086
spec 1078 211 1079
spec 1087 1058 1088
subst 1065 1067 221 1084 1089
+ 1040 776
+ 213 1091
+ 1045 1049
+ 239 1093
= 1094 303
= 1093 1
+ 212 217
+ 211 1097
+ 17 1098
+ 234 293
+ 233 1100
+ 98 1101
= 1102 1
+ 17 1097
+ 211 1104
+ 98 1100
+ 233 1106
= 1107 248
spec 909 217 910
refl 1105
law 1110
subst 1108 1104 1058 1109 1111
spec 917 1097 918
subst 1103 1105 1059 1112 1113
+ 1039 776
+ 17 1115
+ 1044 1049
+ 98 1117
= 1118 305
= 1117 1
+ 212 216
+ 211 1121
+ 98 1122
+ 234 292
+ 233 1124
+ 74 1125
= 1126 1
+ 98 1121
+ 211 1128
+ 74 1124
+ 233 1130
= 1131 248
spec 986 216 987
refl 1129
law 1134
subst 1132 1128 1097 1133 1135
spec 994 1121 995
subst 1127 1129 1098 1136 1137
+ 125 776
+ 98 1139
+ 214 1049
+ 74 1141
= 1142 309
= 1141 1
+ 212 1044
+ 211 1145
+ 83 1146
+ 83 290
+ 234 1148
+ 233 1149
+ 82 1150
= 1151 1
+ 83 1145
+ 211 1153
+ 82 1149
+ 233 1155
= 1156 248
= 1155 1
+ 83 1044
+ 212 1159
+ 82 1148
+ 234 1161
= 1162 269
+ 82 347
+ 83 385
= 1164 1165
spec 725 74 726
spec 1166 214 1167
refl 1160
law 1169
subst 1163 1159 216 1168 1170
+ 82 269
+ 234 385
= 1172 1173
spec 725 212 726
spec 1174 1044 1175
subst 1158 1160 1121 1171 1176
refl 1154
law 1178
subst 1157 1153 1121 1177 1179
+ 82 248
+ 233 385
= 1181 1182
spec 725 211 726
spec 1183 1145 1184
subst 1152 1154 1122 1180 1185
+ 82 776
+ 83 1187
+ 73 1049
+ 82 1189
= 1190 385
= 1189 1
+ 82 775
+ 211 1193
+ 73 1048
+ 233 1195
= 1196 248
= 1195 1
+ 82 97
+ 212 1199
+ 73 118
+ 234 1201
= 1202 269
+ 73 347
+ 83 672
= 1204 1205
spec 686 74 687
spec 1206 73 1207
refl 1200
law 1209
subst 1203 1199 1044 1208 1210
+ 73 269
+ 234 672
= 1212 1213
spec 686 212 687
spec 1214 97 1215
subst 1198 1200 1145 1211 1216
refl 1194
law 1218
subst 1197 1193 1145 1217 1219
+ 73 248
+ 233 672
= 1221 1222
spec 686 211 687
spec 1223 775 1224
subst 1192 1194 1146 1220 1225
refl 1188
law 1227
subst 1191 1187 1146 1226 1228
+ 214 1
+ 82 672
= 1230 1231
+ 596 1
= 1233 722
all 1234
spec 23 83 96
spec 1235 82 1236
spec 1232 776 1237
subst 1144 1188 1147 1229 1238
subst 1144 1147 1122 1186 1239
refl 1140
law 1241
subst 1143 1139 1122 1240 1242
+ 1044 1
+ 74 1230
= 1244 1245
spec 486 125 487
spec 1246 776 1247
subst 1120 1140 1123 1243 1248
subst 1120 1123 1098 1138 1249
refl 1116
law 1251
subst 1119 1115 1098 1250 1252
+ 1045 1
+ 98 1244
= 1254 1255
spec 501 1039 502
spec 1256 776 1257
subst 1096 1116 1099 1253 1258
subst 1096 1099 1059 1114 1259
refl 1092
law 1261
subst 1095 1091 1059 1260 1262
+ 1046 1
+ 239 1254
= 1264 1265
+ 620 1
= 1267 1074
all 1268
spec 23 213 96
spec 1269 1040 1270
spec 1266 776 1271
subst 1057 1092 1060 1263 1272
subst 1057 1060 221 1090 1273
refl 1053
law 1275
subst 1056 1052 221 1274 1276
+ 1047 1
+ 213 1264
= 1278 1279
+ 644 1
+ 239 8
= 1281 1282
all 1283
spec 23 210 96
spec 1284 1041 1285
spec 1280 776 1286
subst 1051 1053 222 1277 1287
+ 1042 154
+ 1047 194
= 1290 1278
= 194 1
+ 0 776
spec 3 776 96
+ 0 153
+ 0 193
= 1296 2
= 193 1
* 776 45
* 1049 45
= 1300 1
* 211 45
* 775 45
+ 1302 1303
* 233 45
* 1048 45
+ 1305 1306
= 1307 1
+ 211 1303
+ 233 1306
= 1310 248
= 1306 1
* 212 45
* 97 45
+ 1313 1314
* 234 45
* 118 45
+ 1316 1317
= 1318 1
+ 212 1314
+ 234 1317
= 1321 269
= 1317 1
* 74 45
+ 1324 574
* 75 45
+ 571 1326
= 1327 1
+ 74 574
+ 83 1326
= 1330 347
spec 47 73 96
refl 1329
law 1333
subst 1331 574 73 1332 1334
+ 1 1326
= 1327 1336
spec 47 74 96
refl 1325
law 1339
subst 1337 1324 74 1338 1340
subst 1328 1329 97 1335 1341
* 118 1
* 83 1
+ 1344 85
= 1343 1345
* 468 1
+ 592 50
= 1347 1348
all 1349
spec 71 74 96
spec 1350 73 1351
spec 1346 45 1352
subst 1323 1325 97 1342 1353
refl 1320
law 1355
subst 1322 1314 97 1354 1356
+ 1 1317
= 1318 1358
spec 47 212 96
refl 1315
law 1361
subst 1359 1313 212 1360 1362
subst 1319 1320 775 1357 1363
* 1048 1
* 234 1
+ 1366 1343
= 1365 1367
* 513 1
* 272 1
+ 1370 50
= 1369 1371
all 1372
spec 71 212 96
spec 1373 97 1374
spec 1368 45 1375
subst 1312 1315 775 1364 1376
refl 1309
law 1378
subst 1311 1303 775 1377 1379
+ 1 1306
= 1307 1381
spec 47 211 96
refl 1304
law 1384
subst 1382 1302 211 1383 1385
subst 1308 1309 776 1380 1386
* 1049 1
* 233 1
+ 1389 1365
= 1388 1390
* 528 1
* 251 1
+ 1393 50
= 1392 1394
all 1395
spec 71 211 96
spec 1396 775 1397
spec 1391 45 1398
subst 1301 1304 776 1387 1399
= 193 46
refl 153
law 1402
subst 1401 81 776 874 1403
subst 1298 1299 776 1400 1404
refl 1295
law 1406
subst 1297 153 776 1405 1407
+ 1 193
= 194 1409
= 189 1
* 231 0
mul0 231
law 1413
= 189 780
refl 152
law 1416
subst 1415 88 231 764 1417
subst 1411 1412 0 1414 1418
refl 154
law 1420
subst 1410 152 0 1419 1421
subst 1292 1295 1293 1408 1422
subst 1292 1293 776 1294 1423
refl 1289
law 1425
subst 1291 154 776 1424 1426
+ 1 194
= 195 1428
= 162 1
+ 213 138
+ 210 1431
+ 99 1432
+ 239 99
+ 213 1434
+ 97 1435
= 1436 1
+ 17 125
+ 213 1438
+ 210 1439
+ 98 1440
+ 98 214
+ 239 1442
+ 213 1443
+ 74 1444
= 1445 1
+ 98 1439
+ 210 1447
+ 74 1443
+ 213 1449
= 1450 246
= 1449 1
+ 98 1438
+ 213 1453
+ 74 1442
+ 239 1455
= 1456 303
+ 74 305
+ 98 309
= 1458 1459
spec 350 17 351
spec 1460 125 1461
refl 1454
law 1463
subst 1457 1453 1040 1462 1464
spec 345 1438 352
subst 1452 1454 1041 1465 1466
refl 1448
law 1468
subst 1451 1447 1041 1467 1469
spec 359 1439 360
subst 1446 1448 1042 1470 1471
+ 82 1432
+ 98 1473
+ 73 1435
+ 74 1475
= 1476 309
= 1475 1
+ 82 1431
+ 210 1479
+ 73 1434
+ 213 1481
= 1482 246
= 1481 1
+ 82 138
+ 213 1485
+ 73 99
+ 239 1487
= 1488 303
= 1487 1
+ 17 668
+ 98 419
= 1492 305
refl 1491
law 1494
subst 1493 668 125 676 1495
+ 73 305
+ 98 672
= 1497 1498
spec 686 17 687
spec 1499 83 1500
subst 1490 1491 1438 1496 1501
refl 1486
law 1503
subst 1489 1485 1438 1502 1504
spec 682 138 688
subst 1484 1486 1439 1505 1506
refl 1480
law 1508
subst 1483 1479 1439 1507 1509
spec 696 1431 697
subst 1478 1480 1440 1510 1511
refl 1474
law 1513
subst 1477 1473 1440 1512 1514
+ 97 1
+ 74 672
= 1516 1517
spec 486 82 487
spec 1518 1432 1519
subst 1437 1474 1441 1515 1520
subst 1437 1441 1042 1472 1521
= 162 1516
= 161 1
+ 138 702
+ 99 704
= 1526 1
+ 17 656
+ 98 659
= 1529 1
+ 17 655
+ 210 1531
+ 98 658
+ 213 1533
= 1534 246
spec 307 83 314
refl 1532
law 1537
subst 1535 1531 1431 1536 1538
spec 321 655 322
subst 1530 1532 1432 1539 1540
+ 17 703
+ 98 705
= 1543 305
refl 1542
law 1545
subst 1544 703 656 729 1546
+ 99 1
+ 98 385
= 1548 1549
spec 501 83 502
spec 1550 702 1551
subst 1527 1542 1528 1547 1552
subst 1527 1528 1432 1541 1553
= 161 1548
= 160 1
+ 210 84
+ 213 159
= 1558 246
refl 1557
law 1560
subst 1559 84 213 751 1561
+ 1 159
= 160 1563
refl 139
law 1565
subst 1564 85 210 742 1566
subst 1556 1557 702 1562 1567
refl 140
law 1569
subst 1555 139 702 1568 1570
subst 1524 1525 1432 1554 1571
refl 141
law 1573
subst 1523 140 1432 1572 1574
subst 1430 1433 1042 1522 1575
refl 156
law 1577
subst 1429 141 1042 1576 1578
subst 196 1289 1043 1427 1579
subst 196 1043 222 1288 1580
subst 196 222 197 1038 1581
subst 196 197 157 209 1582
mp 158 185 1583
intro 1584
+ 780 201
+ 189 46
= 1586 1587
= 1 192
subst 1589 81 88 96 872
+ 152 150
refl 1591
law 1592
subst 1588 88 81 1590 1593
mp 155 1585 1594
mp 147 148 1595
intro 1596
mp 114 137 1597
intro 1598
mp 136 96 1599
intro 1600
gen 1601
mp 92 96 1602
intro 1603
dne 1604
mp 117 96 1605
intro 1606
gen 1607
mp 95 96 1608
intro 1609
dne 1610
intro 1611
gen 1612
gen 1613
gen 1614
gen 1615
gen 1616
gen 1617
gen 1618
gen 1619
intro 1620
+ 98 17
* 1622 5
= 1623 1
* 1 18
* 5 1622
= 1626 1
* 1 17
+ 1628 55
* 5 98
* 5 17
+ 1630 1631
= 1632 1
+ 61 55
* 98 5
+ 1635 1631
+ 1635 1
= 1636 1637
spec 57 1 96
spec 56 5 1639
refl 1634
law 1641
subst 1638 55 50 1640 1642
+ 1 1631
= 1632 1644
spec 56 17 1639
refl 1629
law 1647
subst 1645 1628 61 1646 1648
subst 1633 1634 68 1643 1649
* 5 305
+ 1630 50
= 1651 1652
spec 65 1 96
spec 64 17 1654
spec 1653 5 1655
subst 1627 1629 68 1650 1656
* 1622 1
* 1 1622
= 1658 1659
spec 57 18 96
spec 1660 1 1661
subst 1624 1625 68 1657 1662
gen 1663
gen 1664
gen 1665
mp 72 1621 1666
intro 1667
s 1
+ 5 1669
* 17 1670
* 17 1669
+ 60 1672
= 1671 1673
imp 63 1674
all 1675
+ 1 0
* 5 1677
* 5 0
+ 50 1679
= 1678 1680
ind 63
+ 5 0
* 17 1683
= 1684 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 1688 1689
* 17 0
= 1 1691
mul0 5
law 1693
refl 1679
law 1695
subst 1692 1679 0 1694 1696
refl 1687
law 1698
subst 1690 0 1679 1697 1699
= 1 1688
add0 50
law 1702
subst 1701 1687 50 1703 1699
subst 1686 1687 1680 1700 1704
= 1684 61
add0 1
law 1707
refl 1678
law 1709
subst 1706 1677 1 1708 1710
subst 1685 50 1680 1705 1711
mp 1681 1682 1712
+ 17 6
* 98 1714
= 1715 1
* 17 9
s 18
* 98 1718
= 1719 1
+ 59 17
* 98 18
+ 1722 98
= 1723 1
+ 62 17
* 98 17
+ 1726 1635
+ 1727 98
= 1728 1
+ 61 17
+ 60 1730
+ 1635 98
+ 1726 1732
+ 1726 1
= 1733 1734
* 98 6
= 1 1736
mulS 17 1
law 1738
refl 1672
law 1740
subst 1737 1672 1730 1739 1741
refl 1731
law 1743
subst 1735 1730 1672 1742 1744
+ 1727 1
+ 1726 1637
= 1746 1747
* 74 98
+ 1749 5
+ 1750 1
+ 1749 8
= 1751 1752
all 1753
spec 23 60 96
spec 1754 61 1755
spec 1748 17 1756
subst 1729 1731 1673 1745 1757
+ 1 98
= 1723 1759
refl 1721
law 1761
subst 1760 59 62 96 1762
subst 1724 1725 1673 1758 1763
mulS 17 8
law 1765
subst 1720 1721 1673 1764 1766
* 98 1
= 1715 1768
addS 5 1
law 1770
refl 1671
law 1772
subst 1769 1670 9 1771 1773
subst 1716 1717 1673 1767 1774
intro 1775
gen 1776
mp 1676 1713 1777
gen 1778
gen 1779
mp 66 1668 1780
intro 1781
* 5 1669
* 1669 5
= 1783 1784
imp 56 1785
all 1786
= 780 42
ind 56
= 1679 1
* 0 5
= 1 1791
spec 43 1 96
refl 42
law 1794
subst 1792 42 0 1793 1795
mul0 1
law 1797
subst 1790 0 42 1796 1798
mp 1788 1789 1799
* 17 6
= 1801 1
+ 50 5
+ 60 17
= 1804 1
+ 55 5
* 6 17
= 1 1807
spec 53 1 96
spec 52 5 1809
refl 1784
law 1811
subst 1808 1784 1806 1810 1812
+ 1 17
= 1804 1814
refl 1803
law 1816
subst 1815 50 55 96 1817
subst 1805 1806 1784 1813 1818
mulS 5 1
law 1820
subst 1802 1803 1784 1819 1821
intro 1822
gen 1823
mp 1787 1800 1824
gen 1825
mp 58 1782 1826
intro 1827
* 6 1669
+ 1783 1669
= 1829 1830
imp 52 1831
all 1832
* 1669 0
+ 780 0
= 1834 1835
ind 52
* 6 0
= 1838 1
= 0 1
+ 1679 0
= 1 1841
add0 780
law 1843
refl 1835
law 1845
subst 1842 1835 780 1844 1846
= 1 1679
refl 780
law 1849
subst 1848 780 0 1798 1850
subst 1840 780 1835 1847 1851
mul0 1669
law 1853
subst 1839 0 1835 1852 1854
mp 1836 1837 1855
s 17
* 1857 6
= 1858 1
+ 49 6
* 1857 5
+ 1861 1857
= 1862 1
+ 51 6
+ 60 5
+ 1865 1857
= 1866 1
+ 51 5
s 1868
+ 1865 17
s 1870
= 1871 1
+ 1803 1
s 1873
+ 1804 5
s 1875
= 1876 1
+ 1803 1669
+ 1804 6
+ 1 6
= 1879 1880
= 1 1801
refl 1783
law 1883
subst 1882 1783 1803 1821 1884
refl 1878
law 1886
subst 1881 1803 1783 1885 1887
= 1 1879
addS 1803 1
law 1890
subst 1889 1878 1874 1891 1887
subst 1877 1878 1830 1888 1892
= 1871 1669
+ 1865 1
+ 1689 5
= 1895 1896
+ 1726 5
+ 1898 1
+ 1734 5
= 1899 1900
all 1901
spec 29 50 96
spec 1902 1 1903
spec 1897 5 1904
refl 1869
law 1906
subst 1894 1868 1873 1905 1907
subst 1872 1874 1830 1893 1908
addS 51 5
law 1910
subst 1867 1869 1830 1909 1911
+ 1 1857
= 1862 1913
refl 1860
law 1915
subst 1914 49 51 96 1916
subst 1863 1864 1830 1912 1917
mulS 6 1
law 1919
subst 1859 1860 1830 1918 1920
intro 1921
gen 1922
mp 1833 1856 1923
gen 1924
mp 54 1828 1925
intro 1926
* 5 45
= 1928 1
+ 780 1
+ 1679 5
= 1931 1
spec 3 1 96
= 1931 13
refl 1930
law 1935
subst 1934 780 0 1798 1936
subst 1932 2 1 1933 1937
mulS 1 0
law 1939
subst 1929 1930 1 1938 1940
gen 1941
mp 48 1927 1942
intro 1943
* 0 1669
= 1945 0
imp 43 1946
all 1947
* 0 0
= 1949 0
ind 43
mul0 0
law 1952
mp 1950 1951 1953
* 0 6
= 1955 1
+ 42 0
+ 1791 0
= 1958 1
add0 42
law 1960
subst 1959 42 0 96 1961
mulS 0 1
law 1963
subst 1956 1957 0 1962 1964
intro 1965
gen 1966
mp 1948 1954 1967
mp 44 1944 1968
intro 1969
+ 17 1669
= 1971 1670
imp 1972 37
imp 38 1973
all 1974
= 1683 1677
= 5 1
imp 1976 1977
ind 38
= 17 1
+ 17 0
= 1981 1
subst 1982 1677 1 1708 96
= 1 1981
add0 5
law 1985
refl 1683
law 1987
subst 1984 1683 5 1986 1988
subst 1980 1683 1 1983 1989
intro 1990
mp 1978 1979 1991
s 25
= 1993 9
inj 25 8
law 1995
+ 98 5
s 1997
= 1998 1
+ 98 6
= 2000 1
subst 2001 1670 9 1771 96
= 1 2000
addS 17 1
law 2004
refl 1971
law 2006
subst 2003 1971 1993 2005 2007
subst 1999 1971 9 2002 2008
mp 1994 1996 2009
mp 36 96 2010
intro 2011
intro 2012
gen 2013
mp 1975 1992 2014
gen 2015
gen 2016
mp 41 1970 2017
intro 2018
+ 98 18
= 2020 1
+ 1622 5
= 2022 1
+ 5 17
+ 2024 1
+ 17 98
+ 2026 1
+ 17 305
= 2027 2028
+ 1997 1
+ 98 8
= 2030 2031
all 2032
spec 23 5 96
spec 2033 17 2034
spec 2029 1 2035
= 2022 13
= 305 1759
spec 15 17 96
spec 2038 5 2039
refl 19
law 2041
subst 2037 18 2024 2040 2042
subst 2023 2025 31 2036 2043
= 1 2022
+ 1622 1
+ 98 25
= 2046 2047
spec 501 5 502
spec 2048 1 2049
subst 2045 19 20 2050 2042
subst 2021 19 31 2044 2051
gen 2052
gen 2053
gen 2054
mp 35 2019 2055
intro 2056
+ 17 13
+ 1997 17
= 1 2059
spec 501 1 502
spec 2032 5 2061
refl 26
law 2063
subst 2060 26 2058 2062 2064
= 2020 305
= 25 1814
spec 15 5 96
spec 2067 1 2068
refl 20
law 2070
subst 2066 8 13 2069 2071
subst 2021 2058 26 2065 2072
subst 2023 20 26 2073 2050
gen 2074
gen 2075
gen 2076
mp 30 2057 2077
intro 2078
+ 18 1669
+ 17 1670
= 2080 2081
imp 21 2082
all 2083
+ 8 0
+ 5 1677
= 2085 2086
ind 21
+ 18 0
= 2089 1
= 18 25
= 1 1683
refl 1677
law 2093
subst 2092 1677 1 1708 2094
refl 8
law 2096
subst 2091 1 1677 2095 2097
add0 8
law 2099
subst 2090 8 2086 2098 2100
mp 2087 2088 2101
+ 1622 6
= 2103 1
s 19
s 2022
= 2106 1
s 20
s 2020
= 2109 1
+ 17 9
+ 98 1718
= 2112 305
= 1 1714
refl 1670
law 2115
subst 2114 1670 9 1771 2116
refl 2111
law 2118
subst 2113 9 1670 2117 2119
= 1 2112
addS 17 8
law 2122
subst 2121 2111 2108 2123 2119
subst 2110 2111 2081 2120 2124
= 2106 1669
refl 2105
law 2127
subst 2126 19 20 96 2128
subst 2107 2108 2081 2125 2129
addS 18 1
law 2131
subst 2104 2105 2081 2130 2132
intro 2133
gen 2134
mp 2084 2102 2135
gen 2136
gen 2137
mp 24 2079 2138
intro 2139
+ 1669 5
= 1670 2141
imp 14 2142
all 2143
= 1677 2
ind 14
= 1683 1
+ 0 5
= 1 2148
refl 2
law 2150
subst 2149 2 1 1933 2151
subst 2147 1 2 2152 1708
mp 2145 2146 2153
= 1714 1
= 1718 1
s 13
+ 6 17
= 1 2158
spec 11 1 96
spec 10 5 2160
refl 2141
law 2162
subst 2159 2141 2157 2161 2163
= 1718 1669
refl 9
law 2166
subst 2165 8 13 96 2167
subst 2156 2157 2141 2164 2168
subst 2155 9 2141 2169 1771
intro 2170
gen 2171
mp 2144 2154 2172
gen 2173
mp 16 2140 2174
intro 2175
+ 6 1669
s 1670
= 2177 2178
imp 10 2179
all 2180
+ 1669 0
s 1677
= 2182 2183
ind 10
+ 6 0
= 2186 1
= 6 1669
refl 1669
law 2189
subst 2188 1 1677 2095 2190
add0 1669
law 2192
subst 2187 1669 2183 2191 2193
mp 2184 2185 2194
+ 1857 6
= 2196 1
s 7
+ 1857 5
s 2199
= 2200 1
s 9
s 1718
= 2203 1669
refl 2202
law 2205
subst 2204 9 1670 2117 2206
= 2200 1669
refl 2198
law 2209
subst 2208 7 9 96 2210
subst 2201 2202 2178 2207 2211
addS 6 1
law 2213
subst 2197 2198 2178 2212 2214
intro 2215
gen 2216
mp 2181 2195 2217
gen 2218
mp 12 2176 2219
intro 2220
+ 0 1669
= 2222 1669
imp 3 2223
all 2224
+ 0 0
= 2226 0
ind 3
add0 0
law 2229
mp 2227 2228 2230
+ 0 6
= 2232 1
s 2
s 2148
= 2235 1669
refl 2234
law 2237
subst 2236 2 1 96 2238
addS 0 1
law 2240
subst 2233 2234 1669 2239 2241
intro 2242
gen 2243
mp 2225 2231 2244
mp 4 2221 2245"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((n6 + n3) + ((n7 + n4) + ((n1 * n8) + (n0 * n9)))) = ((n7 + n2) + ((n6 + n5) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (((n6 + n3) + ((n7 + n4) + ((n1 * n8) + (n0 * n9)))) = ((n7 + n2) + ((n6 + n5) + ((n0 * n8) + (n1 * n9)))))))))))))))) :=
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
