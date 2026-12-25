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
+ 0 26
+ 1 27
+ 42 8
+ 41 43
+ 11 30
+ 12 31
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
+ 75 74
+ 83 97
+ 117 100
+ 116 118
+ 73 103
+ 82 104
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
+ 77 83
+ 121 134
+ 148 149
+ 120 138
+ 116 151
= 150 152
imp 153 90
all 154
imp 155 90
imp 156 90
all 157
imp 158 90
imp 147 159
+ 98 82
v n14
* 162 1
+ 137 163
+ 120 164
+ 161 165
* 162 5
+ 167 133
+ 116 168
+ 148 169
= 166 170
imp 171 90
all 172
imp 173 90
imp 174 90
all 175
imp 176 90
+ 132 73
v n15
* 179 1
+ 167 180
+ 116 181
+ 178 182
* 179 5
+ 184 163
+ 148 185
+ 161 186
= 183 187
imp 188 90
all 189
imp 190 90
imp 191 90
all 192
imp 193 90
+ 104 17
* 132 195
+ 196 163
+ 120 197
+ 161 198
* 162 195
+ 200 133
+ 116 201
+ 148 202
= 199 203
imp 204 90
all 205
imp 206 90
+ 97 5
spec 192 208 96
* 98 208
* 132 25
+ 210 211
+ 121 212
+ 148 213
* 132 208
* 98 25
+ 215 216
+ 120 217
+ 116 218
= 214 219
spec 205 25 96
* 98 97
* 132 17
+ 222 223
+ 82 224
+ 77 225
* 226 45
* 132 97
* 98 17
+ 228 229
+ 73 230
+ 75 231
* 232 0
+ 227 233
* 136 45
* 140 0
+ 235 236
+ 234 237
* 232 45
* 226 0
+ 239 240
* 140 45
* 136 0
+ 242 243
+ 241 244
= 238 245
+ 214 245
+ 219 245
= 247 248
* 162 208
+ 196 250
+ 120 251
+ 161 252
+ 253 1
+ 200 215
+ 116 255
+ 148 256
+ 257 1
= 254 258
= 253 257
imp 259 260
+ 103 97
* 162 262
* 179 195
+ 263 264
+ 116 265
+ 178 266
+ 267 1
= 268 8
= 267 5
imp 269 270
all 271
spec 40 214 96
spec 272 219 273
spec 261 245 274
mp 249 275 96
intro 276
* 162 104
+ 278 228
+ 75 279
+ 77 280
* 281 45
* 132 104
* 162 97
+ 283 284
+ 73 285
+ 98 286
* 287 0
+ 282 288
* 162 17
+ 290 137
+ 74 291
+ 83 292
* 293 45
+ 223 167
+ 103 295
+ 82 296
* 297 0
+ 294 298
+ 289 299
+ 253 300
= 301 1
+ 219 238
+ 257 300
= 258 304
* 287 45
* 281 0
+ 306 307
* 297 45
* 293 0
+ 309 310
+ 308 311
= 1 312
refl 238
law 314
subst 313 238 245 96 315
refl 248
law 317
subst 305 245 238 316 318
* 1 98
* 1 132
* 5 98
* 5 132
* 17 98
* 17 132
* 97 98
* 97 132
+ 75 77
+ 73 328
+ 82 329
+ 83 330
+ 74 331
+ 103 332
+ 104 333
+ 327 334
+ 326 335
+ 325 336
+ 324 337
+ 323 338
+ 322 339
+ 321 340
+ 320 341
+ 257 312
= 1 343
= 343 1
+ 73 75
+ 74 346
+ 103 347
+ 327 348
+ 324 349
+ 323 350
+ 320 351
+ 82 77
+ 83 353
+ 104 354
+ 326 355
+ 325 356
+ 322 357
+ 321 358
+ 352 359
* 17 162
* 104 162
+ 83 328
+ 74 363
+ 362 364
+ 327 365
+ 361 366
+ 323 367
* 5 162
* 97 162
* 104 132
+ 73 98
+ 82 372
+ 103 373
+ 371 374
+ 370 375
+ 325 376
+ 369 377
+ 368 378
= 379 1
+ 351 359
+ 320 381
+ 367 378
+ 323 383
+ 323 1
= 384 385
= 383 1
+ 322 338
+ 321 388
+ 323 389
+ 77 98
+ 75 391
+ 73 392
+ 82 393
+ 83 394
+ 74 395
+ 103 396
+ 362 397
+ 371 398
+ 370 399
+ 327 400
+ 325 401
+ 369 402
+ 361 403
= 404 1
+ 323 388
+ 321 406
+ 361 402
+ 369 408
+ 369 1
= 409 410
+ 325 1
+ 361 412
+ 361 1
+ 325 414
= 413 415
* 97 179
+ 417 8
+ 417 1
+ 5 419
= 418 420
all 421
spec 34 323 96
spec 422 322 423
spec 416 338 424
refl 407
law 426
subst 411 406 340 425 427
+ 361 410
+ 369 414
= 429 430
spec 422 321 423
spec 431 388 432
subst 405 407 341 428 433
+ 350 359
+ 323 435
+ 366 378
+ 361 437
= 438 414
= 437 1
+ 322 337
+ 321 441
+ 324 442
+ 325 400
+ 369 444
+ 327 445
= 446 1
+ 324 441
+ 321 448
+ 327 444
+ 369 450
= 451 410
+ 327 412
+ 327 1
+ 325 454
= 453 455
+ 362 8
+ 362 1
+ 5 458
= 457 459
all 460
spec 34 324 96
spec 461 322 462
spec 456 337 463
refl 449
law 465
subst 452 448 388 464 466
+ 327 410
+ 369 454
= 468 469
spec 461 321 462
spec 470 441 471
subst 447 449 389 467 472
+ 349 359
+ 324 474
+ 365 378
+ 327 476
= 477 454
= 476 1
+ 326 334
+ 325 480
+ 322 481
+ 321 482
+ 327 483
+ 371 397
+ 370 485
+ 325 486
+ 369 487
+ 362 488
= 489 1
+ 327 482
+ 321 491
+ 362 487
+ 369 493
= 494 410
= 493 1
+ 327 481
+ 322 497
+ 362 486
+ 325 499
= 500 412
= 499 1
+ 327 480
+ 325 503
+ 362 485
+ 370 505
+ 370 1
= 506 507
+ 371 1
+ 362 509
+ 371 458
= 510 511
* 103 179
+ 513 8
+ 513 1
+ 5 515
= 514 516
all 517
spec 34 327 96
spec 518 326 519
spec 512 334 520
refl 504
law 522
subst 508 503 336 521 523
+ 362 507
+ 370 458
= 525 526
spec 518 325 519
spec 527 480 528
subst 502 504 337 524 529
refl 498
law 531
subst 501 497 337 530 532
+ 362 412
+ 325 458
= 534 535
spec 518 322 519
spec 536 481 537
subst 496 498 441 533 538
refl 492
law 540
subst 495 491 441 539 541
+ 362 410
+ 369 458
= 543 544
spec 518 321 519
spec 545 482 546
subst 490 492 442 542 547
+ 348 359
+ 327 549
+ 364 378
+ 362 551
= 552 458
= 551 1
+ 104 332
+ 326 555
+ 325 556
+ 322 557
+ 321 558
+ 103 559
+ 103 395
+ 371 561
+ 370 562
+ 325 563
+ 369 564
+ 74 565
= 566 1
+ 103 558
+ 321 568
+ 74 564
+ 369 570
= 571 410
= 570 1
+ 103 557
+ 322 574
+ 74 563
+ 325 576
= 577 412
= 576 1
+ 103 556
+ 325 580
+ 74 562
+ 370 582
= 583 507
= 582 1
+ 103 555
+ 326 586
+ 74 561
+ 371 588
= 589 509
+ 103 1
+ 74 591
+ 74 1
+ 103 593
= 592 594
+ 83 8
+ 83 1
+ 5 597
= 596 598
all 599
spec 34 103 96
spec 600 104 601
spec 595 332 602
refl 587
law 604
subst 590 586 334 603 605
+ 74 509
+ 371 593
= 607 608
spec 600 326 601
spec 609 555 610
subst 585 587 480 606 611
refl 581
law 613
subst 584 580 480 612 614
+ 74 507
+ 370 593
= 616 617
spec 600 325 601
spec 618 556 619
subst 579 581 481 615 620
refl 575
law 622
subst 578 574 481 621 623
+ 74 412
+ 325 593
= 625 626
spec 600 322 601
spec 627 557 628
subst 573 575 482 624 629
refl 569
law 631
subst 572 568 482 630 632
+ 74 410
+ 369 593
= 634 635
spec 600 321 601
spec 636 558 637
subst 567 569 483 633 638
+ 347 359
+ 103 640
+ 363 378
+ 74 642
= 643 593
= 642 1
+ 104 331
+ 326 646
+ 325 647
+ 322 648
+ 321 649
+ 74 650
+ 103 394
+ 371 652
+ 370 653
+ 325 654
+ 369 655
+ 83 656
= 657 1
+ 74 649
+ 321 659
+ 83 655
+ 369 661
= 662 410
= 661 1
+ 74 648
+ 322 665
+ 83 654
+ 325 667
= 668 412
= 667 1
+ 74 647
+ 325 671
+ 83 653
+ 370 673
= 674 507
= 673 1
+ 74 646
+ 326 677
+ 83 652
+ 371 679
= 680 509
+ 83 591
+ 103 597
= 682 683
+ 82 8
+ 82 1
+ 5 686
= 685 687
all 688
spec 34 74 96
spec 689 104 690
spec 684 331 691
refl 678
law 693
subst 681 677 555 692 694
+ 83 509
+ 371 597
= 696 697
spec 689 326 690
spec 698 646 699
subst 676 678 556 695 700
refl 672
law 702
subst 675 671 556 701 703
+ 83 507
+ 370 597
= 705 706
spec 689 325 690
spec 707 647 708
subst 670 672 557 704 709
refl 666
law 711
subst 669 665 557 710 712
+ 83 412
+ 325 597
= 714 715
spec 689 322 690
spec 716 648 717
subst 664 666 558 713 718
refl 660
law 720
subst 663 659 558 719 721
+ 83 410
+ 369 597
= 723 724
spec 689 321 690
spec 725 649 726
subst 658 660 559 722 727
+ 346 359
+ 74 729
+ 328 378
+ 83 731
= 732 597
= 731 1
+ 82 328
+ 83 735
+ 104 736
+ 326 737
+ 325 738
+ 322 739
+ 321 740
+ 73 741
+ 73 391
+ 82 743
+ 103 744
+ 371 745
+ 370 746
+ 325 747
+ 369 748
+ 75 749
= 750 1
+ 73 740
+ 321 752
+ 75 748
+ 369 754
= 755 410
= 754 1
+ 73 739
+ 322 758
+ 75 747
+ 325 760
= 761 412
= 760 1
+ 73 738
+ 325 764
+ 75 746
+ 370 766
= 767 507
= 766 1
+ 73 737
+ 326 770
+ 75 745
+ 371 772
= 773 509
= 772 1
+ 73 736
+ 104 776
+ 75 744
+ 103 778
= 779 591
= 778 1
+ 73 735
+ 83 782
+ 75 743
+ 82 784
= 785 686
+ 73 1
+ 75 787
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
spec 791 328 798
refl 783
law 800
subst 786 782 330 799 801
+ 75 686
+ 82 789
= 803 804
spec 796 83 797
spec 805 735 806
subst 781 783 331 802 807
refl 777
law 809
subst 780 776 331 808 810
+ 75 591
+ 103 789
= 812 813
spec 796 104 797
spec 814 736 815
subst 775 777 646 811 816
refl 771
law 818
subst 774 770 646 817 819
+ 75 509
+ 371 789
= 821 822
spec 796 326 797
spec 823 737 824
subst 769 771 647 820 825
refl 765
law 827
subst 768 764 647 826 828
+ 75 507
+ 370 789
= 830 831
spec 796 325 797
spec 832 738 833
subst 763 765 648 829 834
refl 759
law 836
subst 762 758 648 835 837
+ 75 412
+ 325 789
= 839 840
spec 796 322 797
spec 841 739 842
subst 757 759 649 838 843
refl 753
law 845
subst 756 752 649 844 846
+ 75 410
+ 369 789
= 848 849
spec 796 321 797
spec 850 740 851
subst 751 753 650 847 852
+ 75 359
+ 73 854
+ 77 378
+ 75 856
= 857 789
= 856 1
+ 75 358
+ 321 860
+ 77 377
+ 369 862
= 863 410
= 862 1
+ 75 357
+ 322 866
+ 77 376
+ 325 868
= 869 412
= 868 1
+ 75 356
+ 325 872
+ 77 375
+ 370 874
= 875 507
= 874 1
+ 75 355
+ 326 878
+ 77 374
+ 371 880
= 881 509
= 880 1
+ 75 354
+ 104 884
+ 77 373
+ 103 886
= 887 591
= 886 1
+ 75 353
+ 83 890
+ 77 372
+ 82 892
= 893 686
+ 77 787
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
subst 894 890 735 905 907
+ 77 686
+ 82 793
= 909 910
spec 902 83 903
spec 911 353 912
subst 889 891 736 908 913
refl 885
law 915
subst 888 884 736 914 916
+ 77 591
+ 103 793
= 918 919
spec 902 104 903
spec 920 354 921
subst 883 885 737 917 922
refl 879
law 924
subst 882 878 737 923 925
+ 77 509
+ 371 793
= 927 928
spec 902 326 903
spec 929 355 930
subst 877 879 738 926 931
refl 873
law 933
subst 876 872 738 932 934
+ 77 507
+ 370 793
= 936 937
spec 902 325 903
spec 938 356 939
subst 871 873 739 935 940
refl 867
law 942
subst 870 866 739 941 943
+ 77 412
+ 325 793
= 945 946
spec 902 322 903
spec 947 357 948
subst 865 867 740 944 949
refl 861
law 951
subst 864 860 740 950 952
+ 77 410
+ 369 793
= 954 955
spec 902 321 903
spec 956 358 957
subst 859 861 741 953 958
refl 855
law 960
subst 858 854 741 959 961
+ 328 1
+ 75 793
= 963 964
+ 77 5
+ 966 1
= 967 792
all 968
spec 23 73 96
spec 969 75 970
spec 965 359 971
subst 734 855 742 962 972
subst 734 742 650 853 973
refl 730
law 975
subst 733 729 650 974 976
+ 363 1
+ 83 963
= 978 979
+ 82 5
+ 981 1
= 982 685
all 983
spec 23 74 96
spec 984 346 985
spec 980 359 986
subst 645 730 651 977 987
subst 645 651 559 728 988
refl 641
law 990
subst 644 640 559 989 991
+ 364 1
+ 74 978
= 993 994
+ 83 5
+ 996 1
= 997 596
all 998
spec 23 103 96
spec 999 347 1000
spec 995 359 1001
subst 554 641 560 992 1002
subst 554 560 483 639 1003
refl 550
law 1005
subst 553 549 483 1004 1006
+ 365 1
+ 362 993
= 1008 1009
+ 513 5
+ 1011 1
= 1012 514
all 1013
spec 23 327 96
spec 1014 348 1015
spec 1010 359 1016
subst 479 550 484 1007 1017
subst 479 484 442 548 1018
refl 475
law 1020
subst 478 474 442 1019 1021
+ 366 1
+ 327 1008
= 1023 1024
+ 362 5
+ 1026 1
= 1027 457
all 1028
spec 23 324 96
spec 1029 349 1030
spec 1025 359 1031
subst 440 475 443 1022 1032
subst 440 443 389 473 1033
refl 436
law 1035
subst 439 435 389 1034 1036
+ 367 1
+ 361 1023
= 1038 1039
+ 417 5
+ 1041 1
= 1042 418
all 1043
spec 23 323 96
spec 1044 350 1045
spec 1040 359 1046
subst 387 436 390 1037 1047
subst 387 390 341 434 1048
refl 382
law 1050
subst 386 381 341 1049 1051
+ 368 1
+ 323 1038
= 1053 1054
+ 361 5
+ 1056 1
+ 361 8
= 1057 1058
all 1059
spec 23 320 96
spec 1060 351 1061
spec 1055 359 1062
subst 380 382 342 1052 1063
+ 352 238
+ 368 312
= 1066 1053
= 312 1
+ 326 353
+ 325 1069
+ 104 83
+ 322 1071
+ 321 1072
+ 1070 1073
+ 371 372
+ 370 1075
+ 103 82
+ 325 1077
+ 369 1078
+ 1076 1079
= 1080 1
+ 322 356
+ 321 1082
+ 325 1083
+ 325 375
+ 369 1085
+ 370 1086
= 1087 1
+ 325 1082
+ 321 1089
+ 370 1085
+ 369 1091
= 1092 410
+ 370 412
+ 325 507
= 1094 1095
* 104 179
+ 1097 8
+ 1097 1
+ 5 1099
= 1098 1100
all 1101
spec 34 325 96
spec 1102 322 1103
spec 1096 356 1104
refl 1090
law 1106
subst 1093 1089 358 1105 1107
+ 370 410
+ 369 507
= 1109 1110
spec 1102 321 1103
spec 1111 1082 1112
subst 1088 1090 359 1108 1113
+ 1069 1073
+ 325 1115
+ 1075 1079
+ 370 1117
= 1118 507
= 1117 1
+ 322 355
+ 321 1121
+ 326 1122
+ 325 374
+ 369 1124
+ 371 1125
= 1126 1
+ 326 1121
+ 321 1128
+ 371 1124
+ 369 1130
= 1131 410
+ 371 412
+ 325 509
= 1133 1134
* 103 162
+ 1136 8
+ 1136 1
+ 5 1138
= 1137 1139
all 1140
spec 34 326 96
spec 1141 322 1142
spec 1135 355 1143
refl 1129
law 1145
subst 1132 1128 1082 1144 1146
+ 371 410
+ 369 509
= 1148 1149
spec 1141 321 1142
spec 1150 1121 1151
subst 1127 1129 1083 1147 1152
+ 353 1073
+ 326 1154
+ 372 1079
+ 371 1156
= 1157 509
= 1156 1
+ 83 77
+ 104 1160
+ 322 1161
+ 321 1162
+ 82 1163
+ 82 98
+ 103 1165
+ 325 1166
+ 369 1167
+ 73 1168
= 1169 1
+ 82 1162
+ 321 1171
+ 73 1167
+ 369 1173
= 1174 410
= 1173 1
+ 82 1161
+ 322 1177
+ 73 1166
+ 325 1179
= 1180 412
= 1179 1
+ 82 1160
+ 104 1183
+ 73 1165
+ 103 1185
= 1186 591
+ 73 686
+ 82 787
= 1188 1189
+ 75 8
+ 5 789
= 1191 1192
all 1193
spec 34 82 96
spec 1194 83 1195
spec 1190 77 1196
refl 1184
law 1198
subst 1187 1183 354 1197 1199
+ 73 591
+ 103 787
= 1201 1202
spec 1194 104 1195
spec 1203 1160 1204
subst 1182 1184 355 1200 1205
refl 1178
law 1207
subst 1181 1177 355 1206 1208
+ 73 412
+ 325 787
= 1210 1211
spec 1194 322 1195
spec 1212 1161 1213
subst 1176 1178 1121 1209 1214
refl 1172
law 1216
subst 1175 1171 1121 1215 1217
+ 73 410
+ 369 787
= 1219 1220
spec 1194 321 1195
spec 1221 1162 1222
subst 1170 1172 1122 1218 1223
+ 77 1073
+ 82 1225
+ 98 1079
+ 73 1227
= 1228 787
= 1227 1
+ 77 1072
+ 321 1231
+ 98 1078
+ 369 1233
= 1234 410
= 1233 1
+ 77 1071
+ 322 1237
+ 98 1077
+ 325 1239
= 1240 412
= 1239 1
+ 104 148
+ 103 161
= 1244 591
+ 1 98
= 899 1246
spec 15 77 96
spec 1247 83 1248
refl 1243
law 1250
subst 1245 148 1160 1249 1251
+ 98 591
+ 103 899
= 1253 1254
+ 132 8
+ 132 1
+ 5 1257
= 1256 1258
all 1259
spec 34 77 96
spec 1260 104 1261
spec 1255 83 1262
subst 1242 1243 1161 1252 1263
refl 1238
law 1265
subst 1241 1237 1161 1264 1266
+ 98 412
+ 325 899
= 1268 1269
spec 1260 322 1261
spec 1270 1071 1271
subst 1236 1238 1162 1267 1272
refl 1232
law 1274
subst 1235 1231 1162 1273 1275
+ 98 410
+ 369 899
= 1277 1278
spec 1260 321 1261
spec 1279 1072 1280
subst 1230 1232 1163 1276 1281
refl 1226
law 1283
subst 1229 1225 1163 1282 1284
+ 372 1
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
+ 371 1286
= 1301 1302
+ 1136 5
+ 1304 1
= 1305 1137
all 1306
spec 23 326 96
spec 1307 353 1308
spec 1303 1073 1309
subst 1120 1155 1123 1300 1310
subst 1120 1123 1083 1153 1311
refl 1116
law 1313
subst 1119 1115 1083 1312 1314
+ 1076 1
+ 370 1301
= 1316 1317
+ 1097 5
+ 1319 1
= 1320 1098
all 1321
spec 23 325 96
spec 1322 1069 1323
spec 1318 1073 1324
subst 1081 1116 1084 1315 1325
subst 1081 1084 359 1114 1326
+ 1070 237
+ 1076 311
= 1329 1316
= 311 1
+ 1073 0
add0 1073
law 1333
+ 1073 236
+ 1079 310
+ 1079 1
= 1336 1337
= 310 1
+ 103 74
+ 323 1340
+ 320 1341
* 1342 0
mul0 1342
law 1344
* 1 0
= 310 1346
= 293 1
+ 323 103
+ 320 1349
+ 74 1350
+ 361 74
+ 323 1352
+ 83 1353
= 1354 1
+ 74 1349
+ 320 1356
+ 83 1352
+ 323 1358
= 1359 385
= 1358 1
+ 74 103
+ 323 1362
+ 83 74
+ 361 1364
= 1365 414
+ 1 83
= 597 1367
spec 15 74 96
spec 1368 103 1369
refl 1363
law 1371
subst 1366 1362 1340 1370 1372
+ 83 414
+ 361 597
= 1374 1375
spec 689 323 690
spec 1376 103 1377
subst 1361 1363 1341 1373 1378
refl 1357
law 1380
subst 1360 1356 1341 1379 1381
+ 83 385
+ 323 597
= 1383 1384
spec 689 320 690
spec 1385 1349 1386
subst 1355 1357 1342 1382 1387
= 293 597
= 292 1
+ 320 323
+ 103 1391
+ 323 361
+ 74 1393
= 1394 1
+ 103 323
+ 320 1396
+ 74 361
+ 323 1398
= 1399 385
+ 1 74
= 593 1401
spec 15 103 96
spec 1402 323 1403
refl 1397
law 1405
subst 1400 1396 1349 1404 1406
+ 74 385
+ 323 593
= 1408 1409
spec 600 320 601
spec 1410 323 1411
subst 1395 1397 1350 1407 1412
= 292 593
= 291 1
+ 323 320
+ 1 361
= 414 1417
spec 15 323 96
spec 1418 320 1419
+ 323 99
+ 361 137
= 1422 414
= 133 321
spec 57 98 96
spec 1424 1 1425
refl 1421
law 1427
subst 1423 99 320 1426 1428
+ 1 137
= 291 1430
* 1 162
= 163 1432
spec 57 132 96
spec 1433 5 1434
refl 138
law 1436
subst 1431 137 323 1435 1437
subst 1415 1421 1416 1429 1438
subst 1415 1416 1391 1420 1439
refl 139
law 1441
subst 1414 138 1391 1440 1442
subst 1390 1392 1350 1413 1443
refl 140
law 1445
subst 1389 139 1350 1444 1446
subst 1348 1351 1342 1388 1447
refl 236
law 1449
subst 1347 140 1342 1448 1450
subst 1339 1343 0 1345 1451
refl 1335
law 1453
subst 1338 236 0 1452 1454
+ 1 310
= 311 1456
= 309 1
* 1073 45
* 1079 45
= 1460 1
* 321 45
* 1072 45
+ 1462 1463
* 369 45
* 1078 45
+ 1465 1466
= 1467 1
+ 321 1463
+ 369 1466
= 1470 410
= 1466 1
* 322 45
* 1071 45
+ 1473 1474
* 325 45
* 1077 45
+ 1476 1477
= 1478 1
+ 322 1474
+ 325 1477
= 1481 412
= 1477 1
* 104 45
* 83 45
+ 1484 1485
* 103 45
* 82 45
+ 1487 1488
= 1489 1
+ 104 1485
+ 103 1488
= 1492 591
spec 47 83 96
refl 1491
law 1495
subst 1493 1485 83 1494 1496
+ 1 1488
= 1489 1498
spec 47 104 96
refl 1486
law 1501
subst 1499 1484 104 1500 1502
subst 1490 1491 1071 1497 1503
* 1077 1
* 103 1
* 82 1
+ 1506 1507
= 1505 1508
+ 74 5
* 1510 1
* 74 1
+ 1512 50
= 1511 1513
all 1514
spec 71 104 96
spec 1515 83 1516
spec 1509 45 1517
subst 1483 1486 1071 1504 1518
refl 1480
law 1520
subst 1482 1474 1071 1519 1521
+ 1 1477
= 1478 1523
spec 47 322 96
refl 1475
law 1526
subst 1524 1473 322 1525 1527
subst 1479 1480 1072 1522 1528
* 1078 1
* 325 1
+ 1531 1505
= 1530 1532
+ 370 5
* 1534 1
* 370 1
+ 1536 50
= 1535 1537
all 1538
spec 71 322 96
spec 1539 1071 1540
spec 1533 45 1541
subst 1472 1475 1072 1529 1542
refl 1469
law 1544
subst 1471 1463 1072 1543 1545
+ 1 1466
= 1467 1547
spec 47 321 96
refl 1464
law 1550
subst 1548 1462 321 1549 1551
subst 1468 1469 1073 1546 1552
* 1079 1
* 369 1
+ 1555 1530
= 1554 1556
* 17 179
+ 1558 5
* 1559 1
* 1558 1
+ 1561 50
= 1560 1562
all 1563
spec 71 321 96
spec 1564 1072 1565
spec 1557 45 1566
subst 1461 1464 1073 1553 1567
= 309 46
= 297 1
+ 322 104
+ 321 1571
+ 83 1572
+ 325 103
+ 369 1574
+ 82 1575
= 1576 1
+ 83 1571
+ 321 1578
+ 82 1574
+ 369 1580
= 1581 410
= 1580 1
+ 83 104
+ 322 1584
+ 82 103
+ 325 1586
= 1587 412
+ 1 82
= 686 1589
spec 15 83 96
spec 1590 104 1591
refl 1585
law 1593
subst 1588 1584 1071 1592 1594
+ 82 412
+ 325 686
= 1596 1597
+ 73 8
+ 5 787
= 1599 1600
all 1601
spec 34 83 96
spec 1602 322 1603
spec 1598 104 1604
subst 1583 1585 1072 1595 1605
refl 1579
law 1607
subst 1582 1578 1072 1606 1608
+ 82 410
+ 369 686
= 1610 1611
spec 1602 321 1603
spec 1612 1571 1613
subst 1577 1579 1073 1609 1614
= 297 686
= 296 1
+ 321 322
+ 104 1618
+ 369 325
+ 103 1620
= 1621 1
+ 104 322
+ 321 1623
+ 103 325
+ 369 1625
= 1626 410
+ 1 103
= 591 1628
spec 15 104 96
spec 1629 322 1630
refl 1624
law 1632
subst 1627 1623 1571 1631 1633
+ 103 410
+ 369 591
= 1635 1636
+ 74 8
+ 5 593
= 1638 1639
all 1640
spec 34 104 96
spec 1641 321 1642
spec 1637 322 1643
subst 1622 1624 1572 1634 1644
= 296 591
= 295 1
+ 322 321
+ 1 325
= 412 1649
spec 15 322 96
spec 1650 321 1651
+ 322 133
+ 325 167
= 1654 412
spec 1433 1 1434
refl 1653
law 1657
subst 1655 133 321 1656 1658
+ 1 167
= 295 1660
spec 1424 5 1425
refl 134
law 1663
subst 1661 105 322 1662 1664
subst 1647 1653 1648 1659 1665
subst 1647 1648 1618 1652 1666
refl 135
law 1668
subst 1646 134 1618 1667 1669
subst 1617 1619 1572 1645 1670
refl 136
law 1672
subst 1616 135 1572 1671 1673
subst 1570 1573 1073 1615 1674
refl 235
law 1676
subst 1569 136 1073 1675 1677
subst 1458 1459 1073 1568 1678
refl 237
law 1680
subst 1457 235 1073 1679 1681
subst 1331 1335 1332 1455 1682
subst 1331 1332 1073 1334 1683
refl 1328
law 1685
subst 1330 237 1073 1684 1686
+ 1 311
= 312 1688
= 308 1
+ 1070 0
add0 1070
law 1692
+ 1070 233
+ 1076 307
= 1695 1316
= 307 1
+ 327 346
+ 324 1698
* 1699 0
mul0 1699
law 1701
= 307 1346
= 281 1
+ 327 73
+ 324 1705
+ 75 1706
+ 362 75
+ 327 1708
+ 77 1709
= 1710 1
+ 75 1705
+ 324 1712
+ 77 1708
+ 327 1714
= 1715 454
= 1714 1
+ 75 73
+ 327 1718
+ 77 75
+ 362 1720
= 1721 458
+ 1 77
= 793 1723
spec 15 75 96
spec 1724 73 1725
refl 1719
law 1727
subst 1722 1718 346 1726 1728
+ 77 458
+ 362 793
= 1730 1731
spec 902 327 903
spec 1732 73 1733
subst 1717 1719 1698 1729 1734
refl 1713
law 1736
subst 1716 1712 1698 1735 1737
+ 77 454
+ 327 793
= 1739 1740
spec 902 324 903
spec 1741 1705 1742
subst 1711 1713 1699 1738 1743
= 281 793
= 280 1
+ 324 327
+ 73 1747
+ 327 362
+ 75 1749
= 1750 1
+ 73 327
+ 324 1752
+ 75 362
+ 327 1754
= 1755 454
+ 1 75
= 789 1757
spec 15 73 96
spec 1758 327 1759
refl 1753
law 1761
subst 1756 1752 1705 1760 1762
+ 75 454
+ 327 789
= 1764 1765
spec 796 324 797
spec 1766 327 1767
subst 1751 1753 1706 1763 1768
= 280 789
= 279 1
+ 327 324
+ 1 362
= 458 1773
spec 15 327 96
spec 1774 324 1775
+ 327 229
+ 362 228
= 1778 458
spec 1424 17 1425
refl 1777
law 1781
subst 1779 229 324 1780 1782
+ 1 228
= 279 1784
spec 1433 97 1434
refl 230
law 1787
subst 1785 228 327 1786 1788
subst 1771 1777 1772 1783 1789
subst 1771 1772 1747 1776 1790
refl 231
law 1792
subst 1770 230 1747 1791 1793
subst 1746 1748 1706 1769 1794
refl 232
law 1796
subst 1745 231 1706 1795 1797
subst 1704 1707 1699 1744 1798
refl 233
law 1800
subst 1703 232 1699 1799 1801
subst 1697 1700 0 1702 1802
refl 1694
law 1804
subst 1696 233 0 1803 1805
+ 1 307
= 308 1807
= 306 1
* 1070 45
* 1076 45
= 1811 1
* 1069 45
+ 1476 1813
* 370 45
* 1075 45
+ 1815 1816
= 1817 1
+ 325 1813
+ 370 1816
= 1820 507
= 1816 1
* 326 45
* 353 45
+ 1823 1824
* 371 45
* 372 45
+ 1826 1827
= 1828 1
+ 326 1824
+ 371 1827
= 1831 509
= 1827 1
* 77 45
+ 1488 1834
* 73 45
* 98 45
+ 1836 1837
= 1838 1
+ 82 1834
+ 73 1837
= 1841 787
spec 47 77 96
refl 1840
law 1844
subst 1842 1834 77 1843 1845
+ 1 1837
= 1838 1847
spec 47 82 96
refl 1835
law 1850
subst 1848 1488 82 1849 1851
subst 1839 1840 353 1846 1852
* 372 1
* 73 1
+ 1855 99
= 1854 1856
* 1289 1
+ 85 50
= 1858 1859
all 1860
spec 71 82 96
spec 1861 77 1862
spec 1857 45 1863
subst 1833 1835 353 1853 1864
refl 1830
law 1866
subst 1832 1824 353 1865 1867
+ 1 1827
= 1828 1869
spec 47 326 96
refl 1825
law 1872
subst 1870 1823 326 1871 1873
subst 1829 1830 1069 1868 1874
* 1075 1
* 371 1
+ 1877 1854
= 1876 1878
* 1304 1
* 1136 1
+ 1881 50
= 1880 1882
all 1883
spec 71 326 96
spec 1884 353 1885
spec 1879 45 1886
subst 1822 1825 1069 1875 1887
refl 1819
law 1889
subst 1821 1813 1069 1888 1890
+ 1 1816
= 1817 1892
spec 47 325 96
refl 1814
law 1895
subst 1893 1476 325 1894 1896
subst 1818 1819 1070 1891 1897
* 1076 1
+ 1536 1876
= 1899 1900
* 1319 1
* 1097 1
+ 1903 50
= 1902 1904
all 1905
spec 71 325 96
spec 1906 1069 1907
spec 1901 45 1908
subst 1812 1814 1070 1898 1909
= 306 46
= 287 1
+ 326 82
+ 325 1913
+ 77 1914
+ 371 73
+ 370 1916
+ 98 1917
= 1918 1
+ 77 1913
+ 325 1920
+ 98 1916
+ 370 1922
= 1923 507
= 1922 1
+ 77 82
+ 326 1926
+ 98 73
+ 371 1928
= 1929 509
spec 1247 82 1248
refl 1927
law 1932
subst 1930 1926 353 1931 1933
+ 98 509
+ 371 899
= 1935 1936
spec 1260 326 1261
spec 1937 82 1938
subst 1925 1927 1069 1934 1939
refl 1921
law 1941
subst 1924 1920 1069 1940 1942
+ 98 507
+ 370 899
= 1944 1945
spec 1260 325 1261
spec 1946 1913 1947
subst 1919 1921 1070 1943 1948
= 287 899
= 286 1
+ 325 326
+ 82 1952
+ 370 371
+ 73 1954
= 1955 1
+ 82 326
+ 325 1957
+ 73 371
+ 370 1959
= 1960 507
+ 1 73
= 787 1962
spec 15 82 96
spec 1963 326 1964
refl 1958
law 1966
subst 1961 1957 1913 1965 1967
+ 73 507
+ 370 787
= 1969 1970
spec 1194 325 1195
spec 1971 326 1972
subst 1956 1958 1914 1968 1973
= 286 787
= 285 1
+ 326 325
+ 1 371
= 509 1978
spec 15 326 96
spec 1979 325 1980
+ 326 223
+ 371 284
= 1983 509
spec 1433 17 1434
refl 1982
law 1986
subst 1984 223 325 1985 1987
+ 1 284
= 285 1989
spec 1424 97 1425
refl 224
law 1992
subst 1990 222 326 1991 1993
subst 1976 1982 1977 1988 1994
subst 1976 1977 1952 1981 1995
refl 225
law 1997
subst 1975 224 1952 1996 1998
subst 1951 1953 1914 1974 1999
refl 226
law 2001
subst 1950 225 1914 2000 2002
subst 1912 1915 1070 1949 2003
refl 227
law 2005
subst 1911 226 1070 2004 2006
subst 1809 1810 1070 1910 2007
refl 234
law 2009
subst 1808 227 1070 2008 2010
subst 1690 1694 1691 1806 2011
subst 1690 1691 1070 1693 2012
subst 1689 234 1070 2013 315
subst 1068 1328 1074 1687 2014
subst 1068 1074 359 1327 2015
refl 1065
law 2017
subst 1067 238 359 2016 2018
+ 1 312
= 343 2020
= 257 1
+ 74 75
+ 103 73
+ 327 2024
+ 324 2025
+ 323 2026
+ 320 2027
+ 2023 2028
+ 362 2023
+ 327 2030
+ 361 2031
+ 323 2032
+ 1160 2033
= 2034 1
+ 103 346
+ 327 2036
+ 324 2037
+ 323 2038
+ 320 2039
+ 74 2040
+ 74 328
+ 362 2042
+ 327 2043
+ 361 2044
+ 323 2045
+ 83 2046
= 2047 1
+ 74 2039
+ 320 2049
+ 83 2045
+ 323 2051
= 2052 385
= 2051 1
+ 74 2038
+ 323 2055
+ 83 2044
+ 361 2057
= 2058 414
= 2057 1
+ 74 2037
+ 324 2061
+ 83 2043
+ 327 2063
= 2064 454
= 2063 1
+ 74 2036
+ 327 2067
+ 83 2042
+ 362 2069
= 2070 458
+ 83 593
+ 74 597
= 2072 2073
spec 689 103 690
spec 2074 346 2075
refl 2068
law 2077
subst 2071 2067 348 2076 2078
+ 83 458
+ 362 597
= 2080 2081
spec 689 327 690
spec 2082 2036 2083
subst 2066 2068 349 2079 2084
refl 2062
law 2086
subst 2065 2061 349 2085 2087
+ 83 454
+ 327 597
= 2089 2090
spec 689 324 690
spec 2091 2037 2092
subst 2060 2062 350 2088 2093
refl 2056
law 2095
subst 2059 2055 350 2094 2096
spec 1376 2038 1377
subst 2054 2056 351 2097 2098
refl 2050
law 2100
subst 2053 2049 351 2099 2101
spec 1385 2039 1386
subst 2048 2050 352 2102 2103
+ 75 2028
+ 74 2105
+ 77 2033
+ 83 2107
= 2108 597
= 2107 1
+ 75 2027
+ 320 2111
+ 77 2032
+ 323 2113
= 2114 385
= 2113 1
+ 75 2026
+ 323 2117
+ 77 2031
+ 361 2119
= 2120 414
= 2119 1
+ 75 2025
+ 324 2123
+ 77 2030
+ 327 2125
= 2126 454
= 2125 1
+ 75 2024
+ 327 2129
+ 77 2023
+ 362 2131
= 2132 458
= 2131 1
+ 103 1718
+ 74 1720
= 2136 593
refl 2135
law 2138
subst 2137 1718 346 1726 2139
+ 77 593
+ 74 793
= 2141 2142
spec 902 103 903
spec 2143 73 2144
subst 2134 2135 2036 2140 2145
refl 2130
law 2147
subst 2133 2129 2036 2146 2148
spec 1732 2024 1733
subst 2128 2130 2037 2149 2150
refl 2124
law 2152
subst 2127 2123 2037 2151 2153
spec 1741 2025 1742
subst 2122 2124 2038 2154 2155
refl 2118
law 2157
subst 2121 2117 2038 2156 2158
+ 77 414
+ 361 793
= 2160 2161
spec 902 323 903
spec 2162 2026 2163
subst 2116 2118 2039 2159 2164
refl 2112
law 2166
subst 2115 2111 2039 2165 2167
+ 77 385
+ 323 793
= 2169 2170
spec 902 320 903
spec 2171 2027 2172
subst 2110 2112 2040 2168 2173
refl 2106
law 2175
subst 2109 2105 2040 2174 2176
+ 1160 1
+ 83 793
= 2178 2179
spec 984 75 985
spec 2180 2028 2181
subst 2035 2106 2041 2177 2182
subst 2035 2041 352 2104 2183
+ 2023 218
+ 1160 256
= 2186 2178
= 256 1
+ 323 1747
+ 320 2189
+ 2024 2190
+ 361 1749
+ 323 2192
+ 2023 2193
= 2194 1
+ 323 1706
+ 320 2196
+ 103 2197
+ 361 1709
+ 323 2199
+ 74 2200
= 2201 1
+ 103 2196
+ 320 2203
+ 74 2199
+ 323 2205
= 2206 385
= 2205 1
+ 103 1706
+ 323 2209
+ 74 1709
+ 361 2211
= 2212 414
= 2211 1
+ 103 1705
+ 324 2215
+ 74 1708
+ 327 2217
= 2218 454
+ 74 458
+ 362 593
= 2220 2221
spec 600 327 601
spec 2222 73 2223
refl 2216
law 2225
subst 2219 2215 2025 2224 2226
+ 74 454
+ 327 593
= 2228 2229
spec 600 324 601
spec 2230 1705 2231
subst 2214 2216 2026 2227 2232
refl 2210
law 2234
subst 2213 2209 2026 2233 2235
+ 74 414
+ 361 593
= 2237 2238
spec 600 323 601
spec 2239 1706 2240
subst 2208 2210 2027 2236 2241
refl 2204
law 2243
subst 2207 2203 2027 2242 2244
spec 1410 2196 1411
subst 2202 2204 2028 2245 2246
+ 73 2190
+ 103 2248
+ 75 2193
+ 74 2250
= 2251 593
= 2250 1
+ 73 2189
+ 320 2254
+ 75 2192
+ 323 2256
= 2257 385
= 2256 1
+ 323 1748
+ 361 1750
= 2261 414
refl 2260
law 2263
subst 2262 1748 1706 1769 2264
+ 75 414
+ 361 789
= 2266 2267
spec 796 323 797
spec 2268 1747 2269
subst 2259 2260 2196 2265 2270
refl 2255
law 2272
subst 2258 2254 2196 2271 2273
+ 75 385
+ 323 789
= 2275 2276
spec 796 320 797
spec 2277 2189 2278
subst 2253 2255 2197 2274 2279
refl 2249
law 2281
subst 2252 2248 2197 2280 2282
+ 2023 1
+ 74 789
= 2284 2285
spec 999 73 1000
spec 2286 2190 2287
subst 2195 2249 2198 2283 2288
subst 2195 2198 2028 2247 2289
+ 2024 217
+ 2023 255
= 2292 2284
= 255 1
+ 323 327
+ 320 324
+ 2295 2296
+ 361 362
+ 2298 2295
= 2299 1
+ 320 1747
+ 323 2301
+ 361 385
+ 323 414
= 2303 2304
spec 422 320 423
spec 2305 1747 2306
+ 327 2296
+ 323 2308
+ 362 2295
+ 361 2310
= 2311 414
= 2310 1
+ 320 1772
+ 362 327
+ 323 2315
= 2316 385
refl 2314
law 2318
subst 2317 1772 1747 1776 2319
+ 362 385
+ 323 458
= 2321 2322
spec 518 320 519
spec 2323 324 2324
subst 2313 2314 2301 2320 2325
refl 2309
law 2327
subst 2312 2308 2301 2326 2328
+ 2298 1
+ 361 458
= 2330 2331
spec 1044 327 1045
spec 2332 2296 2333
subst 2300 2309 2302 2329 2334
subst 2300 2302 2190 2307 2335
+ 2295 216
+ 2298 215
= 2338 2330
= 215 1
+ 1 17
* 98 2341
+ 5 97
* 132 2343
= 2344 1
+ 99 229
+ 137 228
= 2347 1
+ 320 229
+ 323 228
= 2350 385
refl 2349
law 2352
subst 2351 229 324 1780 2353
= 2347 1784
refl 2346
law 2356
subst 2355 99 320 1426 2357
subst 2348 2349 2296 2354 2358
* 132 8
+ 137 133
= 2360 2361
* 162 8
+ 167 163
= 2363 2364
all 2365
spec 65 98 96
spec 2366 1 2367
spec 2362 17 2368
subst 2345 2346 2296 2359 2369
= 215 133
+ 97 1
+ 1 97
= 2372 2373
spec 15 17 96
spec 2374 1 2375
refl 216
law 2377
subst 2371 25 2341 2376 2378
subst 2340 2342 2296 2370 2379
refl 2337
law 2381
subst 2339 216 2296 2380 2382
+ 1 215
= 255 2384
= 200 1
+ 17 104
* 162 2387
= 2388 1
+ 290 278
= 2390 1
+ 361 278
= 2392 414
refl 2350
law 2394
subst 2393 228 327 1786 2395
+ 1 278
= 2390 2397
refl 2347
law 2399
subst 2398 137 323 1435 2400
subst 2391 2350 2295 2396 2401
* 162 25
+ 290 163
= 2403 2404
* 179 8
+ 184 180
= 2406 2407
all 2408
spec 65 132 96
spec 2409 5 2410
spec 2405 97 2411
subst 2389 2347 2295 2402 2412
= 200 163
+ 104 1
+ 1 104
= 2415 2416
spec 15 97 96
spec 2417 5 2418
refl 215
law 2420
subst 2414 208 2343 2419 2421
subst 2386 2344 2295 2413 2422
refl 217
law 2424
subst 2385 215 2295 2423 2425
subst 2294 2337 2297 2383 2426
subst 2294 2297 2190 2336 2427
refl 2291
law 2429
subst 2293 217 2190 2428 2430
+ 1 255
= 256 2432
spec 1758 103 1759
refl 218
law 2435
subst 2433 120 2024 2434 2436
subst 2188 2291 2191 2431 2437
subst 2188 2191 2028 2290 2438
refl 2185
law 2440
subst 2187 218 2028 2439 2441
+ 1 256
= 257 2443
spec 1724 74 1725
refl 219
law 2446
subst 2444 116 2023 2445 2447
subst 2022 2185 2029 2442 2448
subst 2022 2029 352 2184 2449
refl 303
law 2451
subst 2021 219 352 2450 2452
subst 345 1065 360 2019 2453
subst 345 360 342 1064 2454
subst 344 303 342 2455 2452
+ 359 352
+ 378 368
= 2458 1
+ 320 340
+ 321 2460
+ 369 385
+ 323 410
= 2462 2463
+ 1558 8
+ 1558 1
+ 5 2466
= 2465 2467
all 2468
spec 34 321 96
spec 2469 320 2470
spec 2464 340 2471
+ 358 352
+ 321 2473
+ 377 368
+ 369 2475
= 2476 410
= 2475 1
+ 320 339
+ 322 2479
+ 325 385
+ 323 412
= 2481 2482
+ 370 8
+ 5 507
= 2484 2485
all 2486
spec 34 322 96
spec 2487 320 2488
spec 2483 339 2489
+ 357 352
+ 322 2491
+ 376 368
+ 325 2493
= 2494 412
= 2493 1
+ 324 336
+ 323 2497
+ 320 2498
+ 325 2499
+ 327 399
+ 361 2501
+ 323 2502
+ 370 2503
= 2504 1
+ 325 2498
+ 320 2506
+ 370 2502
+ 323 2508
= 2509 385
= 2508 1
+ 325 2497
+ 323 2512
+ 370 2501
+ 361 2514
= 2515 414
+ 370 454
+ 327 507
= 2517 2518
spec 1102 324 1103
spec 2519 336 2520
refl 2513
law 2522
subst 2516 2512 338 2521 2523
+ 370 414
+ 361 507
= 2525 2526
spec 1102 323 1103
spec 2527 2497 2528
subst 2511 2513 339 2524 2529
refl 2507
law 2531
subst 2510 2506 339 2530 2532
+ 370 385
+ 323 507
= 2534 2535
spec 1102 320 1103
spec 2536 2498 2537
subst 2505 2507 2479 2533 2538
+ 356 352
+ 325 2540
+ 375 368
+ 370 2542
= 2543 507
= 2542 1
+ 324 335
+ 323 2546
+ 320 2547
+ 326 2548
+ 327 398
+ 361 2550
+ 323 2551
+ 371 2552
= 2553 1
+ 326 2547
+ 320 2555
+ 371 2551
+ 323 2557
= 2558 385
= 2557 1
+ 326 2546
+ 323 2561
+ 371 2550
+ 361 2563
= 2564 414
+ 371 454
+ 327 509
= 2566 2567
spec 1141 324 1142
spec 2568 335 2569
refl 2562
law 2571
subst 2565 2561 2497 2570 2572
+ 371 414
+ 361 509
= 2574 2575
spec 1141 323 1142
spec 2576 2546 2577
subst 2560 2562 2498 2573 2578
refl 2556
law 2580
subst 2559 2555 2498 2579 2581
+ 371 385
+ 323 509
= 2583 2584
spec 1141 320 1142
spec 2585 2547 2586
subst 2554 2556 2499 2582 2587
+ 355 352
+ 326 2589
+ 374 368
+ 371 2591
= 2592 509
= 2591 1
+ 327 333
+ 324 2595
+ 323 2596
+ 320 2597
+ 104 2598
+ 362 396
+ 327 2600
+ 361 2601
+ 323 2602
+ 103 2603
= 2604 1
+ 104 2597
+ 320 2606
+ 103 2602
+ 323 2608
= 2609 385
= 2608 1
+ 104 2596
+ 323 2612
+ 103 2601
+ 361 2614
= 2615 414
= 2614 1
+ 104 2595
+ 324 2618
+ 103 2600
+ 327 2620
= 2621 454
+ 103 458
+ 362 591
= 2623 2624
spec 1641 327 1642
spec 2625 333 2626
refl 2619
law 2628
subst 2622 2618 335 2627 2629
+ 103 454
+ 327 591
= 2631 2632
spec 1641 324 1642
spec 2633 2595 2634
subst 2617 2619 2546 2630 2635
refl 2613
law 2637
subst 2616 2612 2546 2636 2638
+ 103 414
+ 361 591
= 2640 2641
spec 1641 323 1642
spec 2642 2596 2643
subst 2611 2613 2547 2639 2644
refl 2607
law 2646
subst 2610 2606 2547 2645 2647
+ 103 385
+ 323 591
= 2649 2650
spec 1641 320 1642
spec 2651 2597 2652
subst 2605 2607 2548 2648 2653
+ 354 352
+ 104 2655
+ 373 368
+ 103 2657
= 2658 591
= 2657 1
+ 74 330
+ 103 2661
+ 327 2662
+ 324 2663
+ 323 2664
+ 320 2665
+ 83 2666
+ 83 393
+ 74 2668
+ 362 2669
+ 327 2670
+ 361 2671
+ 323 2672
+ 82 2673
= 2674 1
+ 83 2665
+ 320 2676
+ 82 2672
+ 323 2678
= 2679 385
= 2678 1
+ 83 2664
+ 323 2682
+ 82 2671
+ 361 2684
= 2685 414
= 2684 1
+ 83 2663
+ 324 2688
+ 82 2670
+ 327 2690
= 2691 454
= 2690 1
+ 83 2662
+ 327 2694
+ 82 2669
+ 362 2696
= 2697 458
= 2696 1
+ 83 2661
+ 103 2700
+ 82 2668
+ 74 2702
= 2703 593
+ 82 597
+ 83 686
= 2705 2706
spec 1602 74 1603
spec 2707 330 2708
refl 2701
law 2710
subst 2704 2700 332 2709 2711
+ 82 593
+ 74 686
= 2713 2714
spec 1602 103 1603
spec 2715 2661 2716
subst 2699 2701 333 2712 2717
refl 2695
law 2719
subst 2698 2694 333 2718 2720
+ 82 458
+ 362 686
= 2722 2723
spec 1602 327 1603
spec 2724 2662 2725
subst 2693 2695 2595 2721 2726
refl 2689
law 2728
subst 2692 2688 2595 2727 2729
+ 82 454
+ 327 686
= 2731 2732
spec 1602 324 1603
spec 2733 2663 2734
subst 2687 2689 2596 2730 2735
refl 2683
law 2737
subst 2686 2682 2596 2736 2738
+ 82 414
+ 361 686
= 2740 2741
spec 1602 323 1603
spec 2742 2664 2743
subst 2681 2683 2597 2739 2744
refl 2677
law 2746
subst 2680 2676 2597 2745 2747
+ 82 385
+ 323 686
= 2749 2750
spec 1602 320 1603
spec 2751 2665 2752
subst 2675 2677 2598 2748 2753
+ 353 352
+ 83 2755
+ 372 368
+ 82 2757
= 2758 686
= 2757 1
+ 74 329
+ 103 2761
+ 327 2762
+ 324 2763
+ 323 2764
+ 320 2765
+ 82 2766
+ 83 392
+ 74 2768
+ 362 2769
+ 327 2770
+ 361 2771
+ 323 2772
+ 73 2773
= 2774 1
+ 82 2765
+ 320 2776
+ 73 2772
+ 323 2778
= 2779 385
= 2778 1
+ 82 2764
+ 323 2782
+ 73 2771
+ 361 2784
= 2785 414
= 2784 1
+ 82 2763
+ 324 2788
+ 73 2770
+ 327 2790
= 2791 454
= 2790 1
+ 82 2762
+ 327 2794
+ 73 2769
+ 362 2796
= 2797 458
= 2796 1
+ 82 2761
+ 103 2800
+ 73 2768
+ 74 2802
= 2803 593
+ 73 597
+ 83 787
= 2805 2806
spec 1194 74 1195
spec 2807 329 2808
refl 2801
law 2810
subst 2804 2800 2661 2809 2811
+ 73 593
+ 74 787
= 2813 2814
spec 1194 103 1195
spec 2815 2761 2816
subst 2799 2801 2662 2812 2817
refl 2795
law 2819
subst 2798 2794 2662 2818 2820
+ 73 458
+ 362 787
= 2822 2823
spec 1194 327 1195
spec 2824 2762 2825
subst 2793 2795 2663 2821 2826
refl 2789
law 2828
subst 2792 2788 2663 2827 2829
+ 73 454
+ 327 787
= 2831 2832
spec 1194 324 1195
spec 2833 2763 2834
subst 2787 2789 2664 2830 2835
refl 2783
law 2837
subst 2786 2782 2664 2836 2838
+ 73 414
+ 361 787
= 2840 2841
spec 1194 323 1195
spec 2842 2764 2843
subst 2781 2783 2665 2839 2844
refl 2777
law 2846
subst 2780 2776 2665 2845 2847
+ 73 385
+ 323 787
= 2849 2850
spec 1194 320 1195
spec 2851 2765 2852
subst 2775 2777 2666 2848 2853
+ 77 352
+ 82 2855
+ 98 368
+ 73 2857
= 2858 787
= 2857 1
+ 77 351
+ 320 2861
+ 98 367
+ 323 2863
= 2864 385
= 2863 1
+ 77 350
+ 323 2867
+ 98 366
+ 361 2869
= 2870 414
= 2869 1
+ 77 349
+ 324 2873
+ 98 365
+ 327 2875
= 2876 454
= 2875 1
+ 77 348
+ 327 2879
+ 98 364
+ 362 2881
= 2882 458
= 2881 1
+ 77 347
+ 103 2885
+ 98 363
+ 74 2887
= 2888 593
= 2887 1
+ 77 346
+ 74 2891
+ 98 328
+ 83 2893
= 2894 597
= 2893 1
+ 73 1720
+ 98 77
+ 75 2898
= 2899 789
spec 1247 75 1248
refl 2897
law 2902
subst 2900 1720 328 2901 2903
+ 98 789
+ 75 899
= 2905 2906
spec 1260 73 1261
spec 2907 75 2908
subst 2896 2897 329 2904 2909
refl 2892
law 2911
subst 2895 2891 329 2910 2912
+ 98 597
+ 83 899
= 2914 2915
spec 1260 74 1261
spec 2916 346 2917
subst 2890 2892 2761 2913 2918
refl 2886
law 2920
subst 2889 2885 2761 2919 2921
+ 98 593
+ 74 899
= 2923 2924
spec 1260 103 1261
spec 2925 347 2926
subst 2884 2886 2762 2922 2927
refl 2880
law 2929
subst 2883 2879 2762 2928 2930
+ 98 458
+ 362 899
= 2932 2933
spec 1260 327 1261
spec 2934 348 2935
subst 2878 2880 2763 2931 2936
refl 2874
law 2938
subst 2877 2873 2763 2937 2939
+ 98 454
+ 327 899
= 2941 2942
spec 1260 324 1261
spec 2943 349 2944
subst 2872 2874 2764 2940 2945
refl 2868
law 2947
subst 2871 2867 2764 2946 2948
+ 98 414
+ 361 899
= 2950 2951
spec 1260 323 1261
spec 2952 350 2953
subst 2866 2868 2765 2949 2954
refl 2862
law 2956
subst 2865 2861 2765 2955 2957
+ 98 385
+ 323 899
= 2959 2960
spec 1260 320 1261
spec 2961 351 2962
subst 2860 2862 2766 2958 2963
refl 2856
law 2965
subst 2859 2855 2766 2964 2966
spec 1288 352 1294
subst 2760 2856 2767 2967 2968
subst 2760 2767 2666 2854 2969
refl 2756
law 2971
subst 2759 2755 2666 2970 2972
+ 373 1
+ 82 1286
= 2974 2975
+ 73 5
+ 2977 1
= 2978 1599
all 2979
spec 23 83 96
spec 2980 353 2981
spec 2976 352 2982
subst 2660 2756 2667 2973 2983
subst 2660 2667 2598 2754 2984
refl 2656
law 2986
subst 2659 2655 2598 2985 2987
+ 374 1
+ 103 2974
= 2989 2990
+ 1510 1
= 2992 1638
all 2993
spec 23 104 96
spec 2994 354 2995
spec 2991 352 2996
subst 2594 2656 2599 2988 2997
subst 2594 2599 2548 2654 2998
refl 2590
law 3000
subst 2593 2589 2548 2999 3001
+ 375 1
+ 371 2989
= 3003 3004
spec 1307 355 1308
spec 3005 352 3006
subst 2545 2590 2549 3002 3007
subst 2545 2549 2499 2588 3008
refl 2541
law 3010
subst 2544 2540 2499 3009 3011
+ 376 1
+ 370 3003
= 3013 3014
spec 1322 356 1323
spec 3015 352 3016
subst 2496 2541 2500 3012 3017
subst 2496 2500 2479 2539 3018
refl 2492
law 3020
subst 2495 2491 2479 3019 3021
+ 377 1
+ 325 3013
= 3023 3024
+ 1534 1
= 3026 2484
all 3027
spec 23 322 96
spec 3028 357 3029
spec 3025 352 3030
subst 2478 2492 2480 3022 3031
subst 2478 2480 2460 2490 3032
refl 2474
law 3034
subst 2477 2473 2460 3033 3035
+ 378 1
+ 369 3023
= 3037 3038
+ 1559 1
= 3040 2465
all 3041
spec 23 321 96
spec 3042 358 3043
spec 3039 352 3044
subst 2459 2474 2461 3036 3045
subst 2459 2461 342 2472 3046
+ 359 245
+ 378 300
= 3049 3037
= 300 1
+ 1699 1342
+ 362 328
+ 327 3053
+ 74 83
+ 361 3055
+ 323 3056
+ 3054 3057
= 3058 1
+ 323 349
+ 320 3060
+ 324 3061
+ 361 365
+ 323 3063
+ 327 3064
= 3065 1
+ 324 3060
+ 320 3067
+ 327 3063
+ 323 3069
= 3070 385
+ 327 414
+ 361 454
= 3072 3073
spec 461 323 462
spec 3074 349 3075
refl 3068
law 3077
subst 3071 3067 351 3076 3078
+ 327 385
+ 323 454
= 3080 3081
spec 461 320 462
spec 3082 3060 3083
subst 3066 3068 352 3079 3084
+ 1698 1342
+ 324 3086
+ 3053 3057
+ 327 3088
= 3089 454
= 3088 1
+ 323 348
+ 320 3092
+ 327 3093
+ 361 364
+ 323 3095
+ 362 3096
= 3097 1
+ 327 3092
+ 320 3099
+ 362 3095
+ 323 3101
= 3102 385
+ 362 414
= 3104 2331
spec 518 323 519
spec 3105 348 3106
refl 3100
law 3108
subst 3103 3099 3060 3107 3109
spec 2323 3092 2324
subst 3098 3100 3061 3110 3111
+ 346 1342
+ 327 3113
+ 328 3057
+ 362 3115
= 3116 458
= 3115 1
+ 103 2023
+ 323 3119
+ 320 3120
+ 73 3121
+ 74 1160
+ 361 3123
+ 323 3124
+ 75 3125
= 3126 1
+ 73 3120
+ 320 3128
+ 75 3124
+ 323 3130
= 3131 385
= 3130 1
+ 73 3119
+ 323 3134
+ 75 3123
+ 361 3136
= 3137 414
= 3136 1
+ 73 2023
+ 103 3140
+ 75 1160
+ 74 3142
= 3143 593
+ 75 597
+ 83 789
= 3145 3146
spec 796 74 797
spec 3147 75 3148
refl 3141
law 3150
subst 3144 3140 347 3149 3151
+ 75 593
= 3153 2285
spec 796 103 797
spec 3154 2023 3155
subst 3139 3141 348 3152 3156
refl 3135
law 3158
subst 3138 3134 348 3157 3159
spec 2268 3119 2269
subst 3133 3135 3092 3160 3161
refl 3129
law 3163
subst 3132 3128 3092 3162 3164
spec 2277 3120 2278
subst 3127 3129 3093 3165 3166
+ 75 1342
+ 73 3168
+ 77 3057
+ 75 3170
= 3171 789
= 3170 1
+ 75 1341
+ 320 3174
+ 77 3056
+ 323 3176
= 3177 385
= 3176 1
+ 75 1340
+ 323 3180
+ 77 3055
+ 361 3182
= 3183 414
= 3182 1
+ 103 116
+ 74 148
= 3187 593
refl 3186
law 3189
subst 3188 116 2023 2445 3190
spec 2143 74 2144
subst 3185 3186 3119 3191 3192
refl 3181
law 3194
subst 3184 3180 3119 3193 3195
spec 2162 1340 2163
subst 3179 3181 3120 3196 3197
refl 3175
law 3199
subst 3178 3174 3120 3198 3200
spec 2171 1341 2172
subst 3173 3175 3121 3201 3202
refl 3169
law 3204
subst 3172 3168 3121 3203 3205
spec 965 1342 971
subst 3118 3169 3122 3206 3207
subst 3118 3122 3093 3167 3208
refl 3114
law 3210
subst 3117 3113 3093 3209 3211
+ 3053 1
+ 362 963
= 3213 3214
spec 1014 346 1015
spec 3215 1342 3216
subst 3091 3114 3094 3212 3217
subst 3091 3094 3061 3112 3218
refl 3087
law 3220
subst 3090 3086 3061 3219 3221
+ 3054 1
+ 327 3213
= 3223 3224
spec 1029 1698 1030
spec 3225 1342 3226
subst 3059 3087 3062 3222 3227
subst 3059 3062 352 3085 3228
+ 1699 244
+ 3054 299
= 3231 3223
= 299 1
+ 1342 0
add0 1342
law 3235
+ 1342 243
+ 3057 298
+ 3057 1
= 3238 3239
= 298 1
* 1073 0
mul0 1073
law 3243
= 298 1346
refl 243
law 3246
subst 3245 136 1073 1675 3247
subst 3241 3242 0 3244 3248
refl 3237
law 3250
subst 3240 243 0 3249 3251
+ 1 298
= 299 3253
= 294 1
* 1342 45
* 3057 45
= 3257 1
* 320 45
* 1341 45
+ 3259 3260
* 323 45
* 3056 45
+ 3262 3263
= 3264 1
+ 320 3260
+ 323 3263
= 3267 385
= 3263 1
* 1340 45
+ 3262 3270
* 361 45
* 3055 45
+ 3272 3273
= 3274 1
+ 323 3270
+ 361 3273
= 3277 414
= 3273 1
* 74 45
+ 1487 3280
+ 3280 1485
= 3282 1
+ 103 3280
+ 74 1485
= 3285 593
spec 47 74 96
refl 3284
law 3288
subst 3286 3280 74 3287 3289
+ 1 1485
= 3282 3291
spec 47 103 96
refl 3281
law 3294
subst 3292 1487 103 3293 3295
subst 3283 3284 1340 3290 3296
* 3055 1
* 83 1
+ 1512 3299
= 3298 3300
* 996 1
+ 3299 50
= 3302 3303
all 3304
spec 71 103 96
spec 3305 74 3306
spec 3301 45 3307
subst 3279 3281 1340 3297 3308
refl 3276
law 3310
subst 3278 3270 1340 3309 3311
+ 1 3273
= 3274 3313
spec 47 323 96
refl 3271
law 3316
subst 3314 3262 323 3315 3317
subst 3275 3276 1341 3312 3318
* 3056 1
* 361 1
+ 3321 3298
= 3320 3322
* 1041 1
* 417 1
+ 3325 50
= 3324 3326
all 3327
spec 71 323 96
spec 3328 1340 3329
spec 3323 45 3330
subst 3269 3271 1341 3319 3331
refl 3266
law 3333
subst 3268 3260 1341 3332 3334
+ 1 3263
= 3264 3336
spec 47 320 96
refl 3261
law 3339
subst 3337 3259 320 3338 3340
subst 3265 3266 1342 3335 3341
* 3057 1
* 323 1
+ 3344 3320
= 3343 3345
* 1056 1
+ 3321 50
= 3347 3348
all 3349
spec 71 320 96
spec 3350 1341 3351
spec 3346 45 3352
subst 3258 3261 1342 3342 3353
= 294 46
refl 242
law 3356
subst 3355 140 1342 1448 3357
subst 3255 3256 1342 3354 3358
refl 244
law 3360
subst 3254 242 1342 3359 3361
subst 3233 3237 3234 3252 3362
subst 3233 3234 1342 3236 3363
refl 3230
law 3365
subst 3232 244 1342 3364 3366
+ 1 299
= 300 3368
= 289 1
+ 1699 0
add0 1699
law 3372
+ 1699 240
+ 3054 288
= 3375 3223
= 288 1
* 1070 0
mul0 1070
law 3379
= 288 1346
refl 240
law 3382
subst 3381 226 1070 2004 3383
subst 3377 3378 0 3380 3384
refl 3374
law 3386
subst 3376 240 0 3385 3387
+ 1 288
= 289 3389
= 282 1
* 1699 45
* 3054 45
= 3393 1
* 324 45
* 1698 45
+ 3395 3396
* 327 45
* 3053 45
+ 3398 3399
= 3400 1
+ 324 3396
+ 327 3399
= 3403 454
= 3399 1
* 346 45
+ 3398 3406
* 362 45
* 328 45
+ 3408 3409
= 3410 1
+ 327 3406
+ 362 3409
= 3413 458
= 3409 1
* 75 45
+ 1836 3416
+ 3416 1834
= 3418 1
+ 73 3416
+ 75 1834
= 3421 789
spec 47 75 96
refl 3420
law 3424
subst 3422 3416 75 3423 3425
+ 1 1834
= 3418 3427
spec 47 73 96
refl 3417
law 3430
subst 3428 1836 73 3429 3431
subst 3419 3420 346 3426 3432
* 328 1
+ 85 78
= 3434 3435
* 966 1
+ 78 50
= 3437 3438
all 3439
spec 71 73 96
spec 3440 75 3441
spec 3436 45 3442
subst 3415 3417 346 3433 3443
refl 3412
law 3445
subst 3414 3406 346 3444 3446
+ 1 3409
= 3410 3448
spec 47 327 96
refl 3407
law 3451
subst 3449 3398 327 3450 3452
subst 3411 3412 1698 3447 3453
* 3053 1
* 362 1
+ 3456 3434
= 3455 3457
* 1011 1
* 513 1
+ 3460 50
= 3459 3461
all 3462
spec 71 327 96
spec 3463 346 3464
spec 3458 45 3465
subst 3405 3407 1698 3454 3466
refl 3402
law 3468
subst 3404 3396 1698 3467 3469
+ 1 3399
= 3400 3471
spec 47 324 96
refl 3397
law 3474
subst 3472 3395 324 3473 3475
subst 3401 3402 1699 3470 3476
* 3054 1
* 327 1
+ 3479 3455
= 3478 3480
* 1026 1
+ 3456 50
= 3482 3483
all 3484
spec 71 324 96
spec 3485 1698 3486
spec 3481 45 3487
subst 3394 3397 1699 3477 3488
= 282 46
refl 239
law 3491
subst 3490 232 1699 1799 3492
subst 3391 3392 1699 3489 3493
refl 241
law 3495
subst 3390 239 1699 3494 3496
subst 3370 3374 3371 3388 3497
subst 3370 3371 1699 3373 3498
refl 245
law 3500
subst 3369 241 1699 3499 3501
subst 3051 3230 3052 3367 3502
subst 3051 3052 352 3229 3503
refl 3048
law 3505
subst 3050 245 352 3504 3506
+ 1 300
= 301 3508
= 253 1
+ 104 82
+ 326 3511
+ 325 3512
+ 322 3513
+ 321 3514
+ 1160 3515
+ 371 2024
+ 370 3517
+ 325 3518
+ 369 3519
+ 1165 3520
= 3521 1
+ 104 353
+ 326 3523
+ 325 3524
+ 322 3525
+ 321 3526
+ 83 3527
+ 103 372
+ 371 3529
+ 370 3530
+ 325 3531
+ 369 3532
+ 82 3533
= 3534 1
+ 83 3526
+ 321 3536
+ 82 3532
+ 369 3538
= 3539 410
= 3538 1
+ 83 3525
+ 322 3542
+ 82 3531
+ 325 3544
= 3545 412
= 3544 1
+ 83 3524
+ 325 3548
+ 82 3530
+ 370 3550
= 3551 507
= 3550 1
+ 83 3523
+ 326 3554
+ 82 3529
+ 371 3556
= 3557 509
+ 82 591
+ 103 686
= 3559 3560
spec 1602 104 1603
spec 3561 353 3562
refl 3555
law 3564
subst 3558 3554 355 3563 3565
+ 82 509
+ 371 686
= 3567 3568
spec 1602 326 1603
spec 3569 3523 3570
subst 3553 3555 356 3566 3571
refl 3549
law 3573
subst 3552 3548 356 3572 3574
+ 82 507
+ 370 686
= 3576 3577
spec 1602 325 1603
spec 3578 3524 3579
subst 3547 3549 357 3575 3580
refl 3543
law 3582
subst 3546 3542 357 3581 3583
spec 1598 3525 1604
subst 3541 3543 358 3584 3585
refl 3537
law 3587
subst 3540 3536 358 3586 3588
spec 1612 3526 1613
subst 3535 3537 359 3589 3590
+ 77 3515
+ 83 3592
+ 98 3520
+ 82 3594
= 3595 686
= 3594 1
+ 77 3514
+ 321 3598
+ 98 3519
+ 369 3600
= 3601 410
= 3600 1
+ 77 3513
+ 322 3604
+ 98 3518
+ 325 3606
= 3607 412
= 3606 1
+ 77 3512
+ 325 3610
+ 98 3517
+ 370 3612
= 3613 507
= 3612 1
+ 77 3511
+ 326 3616
+ 98 2024
+ 371 3618
= 3619 509
= 3618 1
+ 104 1926
+ 103 1928
= 3623 591
refl 3622
law 3625
subst 3624 1926 353 1931 3626
spec 1255 82 1262
subst 3621 3622 3523 3627 3628
refl 3617
law 3630
subst 3620 3616 3523 3629 3631
spec 1937 3511 1938
subst 3615 3617 3524 3632 3633
refl 3611
law 3635
subst 3614 3610 3524 3634 3636
spec 1946 3512 1947
subst 3609 3611 3525 3637 3638
refl 3605
law 3640
subst 3608 3604 3525 3639 3641
spec 1270 3513 1271
subst 3603 3605 3526 3642 3643
refl 3599
law 3645
subst 3602 3598 3526 3644 3646
spec 1279 3514 1280
subst 3597 3599 3527 3647 3648
refl 3593
law 3650
subst 3596 3592 3527 3649 3651
+ 1165 1
+ 82 899
= 3653 3654
spec 2980 77 2981
spec 3655 3515 3656
subst 3522 3593 3528 3652 3657
subst 3522 3528 359 3591 3658
+ 1160 213
+ 1165 252
= 3661 3653
= 252 1
+ 322 1952
+ 321 3664
+ 3511 3665
+ 325 1954
+ 369 3667
+ 2024 3668
= 3669 1
+ 322 1914
+ 321 3671
+ 104 3672
+ 325 1917
+ 369 3674
+ 103 3675
= 3676 1
+ 104 3671
+ 321 3678
+ 103 3674
+ 369 3680
= 3681 410
= 3680 1
+ 104 1914
+ 322 3684
+ 103 1917
+ 325 3686
= 3687 412
= 3686 1
+ 104 1913
+ 325 3690
+ 103 1916
+ 370 3692
= 3693 507
+ 103 509
+ 371 591
= 3695 3696
spec 1641 326 1642
spec 3697 82 3698
refl 3691
law 3700
subst 3694 3690 3512 3699 3701
+ 103 507
+ 370 591
= 3703 3704
spec 1641 325 1642
spec 3705 1913 3706
subst 3689 3691 3513 3702 3707
refl 3685
law 3709
subst 3688 3684 3513 3708 3710
+ 103 412
+ 325 591
= 3712 3713
spec 1641 322 1642
spec 3714 1914 3715
subst 3683 3685 3514 3711 3716
refl 3679
law 3718
subst 3682 3678 3514 3717 3719
spec 1637 3671 1643
subst 3677 3679 3515 3720 3721
+ 82 3665
+ 104 3723
+ 73 3668
+ 103 3725
= 3726 591
= 3725 1
+ 82 3664
+ 321 3729
+ 73 3667
+ 369 3731
= 3732 410
= 3731 1
+ 322 1953
+ 325 1955
= 3736 412
refl 3735
law 3738
subst 3737 1953 1914 1974 3739
spec 1212 1952 1213
subst 3734 3735 3671 3740 3741
refl 3730
law 3743
subst 3733 3729 3671 3742 3744
spec 1221 3664 1222
subst 3728 3730 3672 3745 3746
refl 3724
law 3748
subst 3727 3723 3672 3747 3749
+ 2024 1
= 3751 1202
spec 2994 82 2995
spec 3752 3665 3753
subst 3670 3724 3673 3750 3754
subst 3670 3673 3515 3722 3755
+ 3511 212
+ 2024 251
= 3758 3751
= 251 1
+ 322 326
+ 321 325
+ 3761 3762
+ 325 371
+ 369 370
+ 3764 3765
= 3766 1
+ 321 1952
+ 322 3768
+ 325 410
+ 369 412
= 3770 3771
spec 2487 321 2488
spec 3772 1952 3773
+ 326 3762
+ 322 3775
+ 371 3765
+ 325 3777
= 3778 412
= 3777 1
+ 321 1977
+ 371 370
+ 369 3782
= 3783 410
refl 3781
law 3785
subst 3784 1977 1952 1981 3786
spec 1150 325 1151
subst 3780 3781 3768 3787 3788
refl 3776
law 3790
subst 3779 3775 3768 3789 3791
+ 3764 1
= 3793 1134
spec 3028 326 3029
spec 3794 3762 3795
subst 3767 3776 3769 3792 3796
subst 3767 3769 3665 3774 3797
+ 3761 211
+ 3764 250
= 3800 3793
= 250 1
* 132 2341
* 162 2343
= 3804 1
+ 133 223
+ 167 284
= 3807 1
+ 321 223
+ 369 284
= 3810 410
refl 3809
law 3812
subst 3811 223 325 1985 3813
= 3807 1989
refl 3806
law 3816
subst 3815 133 321 1656 3817
subst 3808 3809 3762 3814 3818
spec 2409 1 2410
spec 2365 17 3820
subst 3805 3806 3762 3819 3821
= 250 163
refl 211
law 3824
subst 3823 25 2341 2376 3825
subst 3802 3803 3762 3822 3826
refl 3799
law 3828
subst 3801 211 3762 3827 3829
+ 1 250
= 251 3831
= 196 1
* 98 2343
* 132 2387
= 3835 1
+ 105 222
+ 223 283
= 3838 1
+ 322 222
+ 325 283
= 3841 412
refl 3840
law 3843
subst 3842 222 326 1991 3844
+ 1 283
= 3838 3846
refl 3837
law 3848
subst 3847 105 322 1662 3849
subst 3839 3840 3761 3845 3850
+ 223 133
= 211 3852
spec 2366 5 2367
spec 3853 97 3854
subst 3836 3837 3761 3851 3855
= 196 133
refl 210
law 3858
subst 3857 208 2343 2419 3859
subst 3833 3834 3761 3856 3860
refl 212
law 3862
subst 3832 210 3761 3861 3863
subst 3760 3799 3763 3830 3864
subst 3760 3763 3665 3798 3865
refl 3757
law 3867
subst 3759 212 3665 3866 3868
+ 1 251
= 252 3870
spec 1963 104 1964
refl 213
law 3873
subst 3871 121 3511 3872 3874
subst 3663 3757 3666 3869 3875
subst 3663 3666 3515 3756 3876
refl 3660
law 3878
subst 3662 213 3515 3877 3879
+ 1 252
= 253 3881
refl 214
law 3883
subst 3882 148 1160 1249 3884
subst 3510 3660 3516 3880 3885
subst 3510 3516 359 3659 3886
refl 247
law 3888
subst 3509 214 359 3887 3889
subst 302 3048 2457 3507 3890
subst 302 2457 342 3047 3891
subst 302 342 303 2456 3892
subst 302 303 248 319 3893
mp 249 277 3894
intro 3895
+ 46 310
+ 308 3897
+ 294 1346
+ 289 3899
= 3898 3900
= 1 297
subst 3902 136 140 96 1673
+ 46 307
+ 294 310
+ 3904 3905
+ 282 1346
+ 3907 3905
= 3906 3908
= 1 287
subst 3910 226 232 96 2002
+ 239 233
+ 242 236
+ 3912 3913
refl 3914
law 3915
subst 3909 232 226 3911 3916
subst 3901 140 136 3903 3917
mp 246 3896 3918
mp 220 221 3919
intro 3920
mp 207 209 3921
intro 3922
mp 194 96 3923
intro 3924
gen 3925
mp 143 96 3926
intro 3927
dne 3928
mp 177 96 3929
intro 3930
gen 3931
mp 146 96 3932
intro 3933
dne 3934
intro 3935
mp 160 96 3936
intro 3937
gen 3938
mp 92 96 3939
intro 3940
dne 3941
mp 131 96 3942
intro 3943
gen 3944
mp 95 96 3945
intro 3946
dne 3947
intro 3948
gen 3949
gen 3950
gen 3951
gen 3952
gen 3953
gen 3954
gen 3955
gen 3956
gen 3957
gen 3958
intro 3959
+ 97 17
* 3961 5
= 3962 1
* 1 18
* 5 3961
= 3965 1
* 1 17
+ 3967 55
* 5 97
* 5 17
+ 3969 3970
= 3971 1
+ 61 55
* 97 5
+ 3974 3970
+ 3974 1
= 3975 3976
spec 57 1 96
spec 56 5 3978
refl 3973
law 3980
subst 3977 55 50 3979 3981
+ 1 3970
= 3971 3983
spec 56 17 3978
refl 3968
law 3986
subst 3984 3967 61 3985 3987
subst 3972 3973 68 3982 3988
* 5 2372
+ 3969 50
= 3990 3991
spec 65 1 96
spec 64 17 3993
spec 3992 5 3994
subst 3966 3968 68 3989 3995
* 3961 1
* 1 3961
= 3997 3998
spec 57 18 96
spec 3999 1 4000
subst 3963 3964 68 3996 4001
gen 4002
gen 4003
gen 4004
mp 72 3960 4005
intro 4006
s 1
+ 5 4008
* 17 4009
* 17 4008
+ 60 4011
= 4010 4012
imp 63 4013
all 4014
+ 1 0
* 5 4016
* 5 0
+ 50 4018
= 4017 4019
ind 63
+ 5 0
* 17 4022
= 4023 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 4027 4028
* 17 0
= 1 4030
mul0 5
law 4032
refl 4018
law 4034
subst 4031 4018 0 4033 4035
refl 4026
law 4037
subst 4029 0 4018 4036 4038
= 1 4027
add0 50
law 4041
subst 4040 4026 50 4042 4038
subst 4025 4026 4019 4039 4043
= 4023 61
add0 1
law 4046
refl 4017
law 4048
subst 4045 4016 1 4047 4049
subst 4024 50 4019 4044 4050
mp 4020 4021 4051
+ 17 6
* 97 4053
= 4054 1
* 17 9
s 18
* 97 4057
= 4058 1
+ 59 17
* 97 18
+ 4061 97
= 4062 1
+ 62 17
* 97 17
+ 4065 3974
+ 4066 97
= 4067 1
+ 61 17
+ 60 4069
+ 3974 97
+ 4065 4071
+ 4065 1
= 4072 4073
* 97 6
= 1 4075
mulS 17 1
law 4077
refl 4011
law 4079
subst 4076 4011 4069 4078 4080
refl 4070
law 4082
subst 4074 4069 4011 4081 4083
+ 4066 1
+ 4065 3976
= 4085 4086
* 104 97
+ 4088 5
+ 4089 1
+ 4088 8
= 4090 4091
all 4092
spec 23 60 96
spec 4093 61 4094
spec 4087 17 4095
subst 4068 4070 4012 4084 4096
= 4062 2373
refl 4060
law 4099
subst 4098 59 62 96 4100
subst 4063 4064 4012 4097 4101
mulS 17 8
law 4103
subst 4059 4060 4012 4102 4104
* 97 1
= 4054 4106
addS 5 1
law 4108
refl 4010
law 4110
subst 4107 4009 9 4109 4111
subst 4055 4056 4012 4105 4112
intro 4113
gen 4114
mp 4015 4052 4115
gen 4116
gen 4117
mp 66 4007 4118
intro 4119
* 5 4008
* 4008 5
= 4121 4122
imp 56 4123
all 4124
= 1346 42
ind 56
= 4018 1
* 0 5
= 1 4129
spec 43 1 96
refl 42
law 4132
subst 4130 42 0 4131 4133
mul0 1
law 4135
subst 4128 0 42 4134 4136
mp 4126 4127 4137
* 17 6
= 4139 1
+ 50 5
+ 60 17
= 4142 1
+ 55 5
* 6 17
= 1 4145
spec 53 1 96
spec 52 5 4147
refl 4122
law 4149
subst 4146 4122 4144 4148 4150
= 4142 2341
refl 4141
law 4153
subst 4152 50 55 96 4154
subst 4143 4144 4122 4151 4155
mulS 5 1
law 4157
subst 4140 4141 4122 4156 4158
intro 4159
gen 4160
mp 4125 4138 4161
gen 4162
mp 58 4120 4163
intro 4164
* 6 4008
+ 4121 4008
= 4166 4167
imp 52 4168
all 4169
* 4008 0
+ 1346 0
= 4171 4172
ind 52
* 6 0
= 4175 1
= 0 1
+ 4018 0
= 1 4178
add0 1346
law 4180
refl 4172
law 4182
subst 4179 4172 1346 4181 4183
= 1 4018
refl 1346
law 4186
subst 4185 1346 0 4136 4187
subst 4177 1346 4172 4184 4188
mul0 4008
law 4190
subst 4176 0 4172 4189 4191
mp 4173 4174 4192
s 17
* 4194 6
= 4195 1
+ 49 6
* 4194 5
+ 4198 4194
= 4199 1
+ 51 6
+ 60 5
+ 4202 4194
= 4203 1
+ 51 5
s 4205
+ 4202 17
s 4207
= 4208 1
+ 4141 1
s 4210
+ 4142 5
s 4212
= 4213 1
+ 4141 4008
+ 4142 6
+ 1 6
= 4216 4217
= 1 4139
refl 4121
law 4220
subst 4219 4121 4141 4158 4221
refl 4215
law 4223
subst 4218 4141 4121 4222 4224
= 1 4216
addS 4141 1
law 4227
subst 4226 4215 4211 4228 4224
subst 4214 4215 4167 4225 4229
= 4208 4008
+ 4202 1
+ 4028 5
= 4232 4233
+ 4065 5
+ 4235 1
+ 4073 5
= 4236 4237
all 4238
spec 29 50 96
spec 4239 1 4240
spec 4234 5 4241
refl 4206
law 4243
subst 4231 4205 4210 4242 4244
subst 4209 4211 4167 4230 4245
addS 51 5
law 4247
subst 4204 4206 4167 4246 4248
+ 1 4194
= 4199 4250
refl 4197
law 4252
subst 4251 49 51 96 4253
subst 4200 4201 4167 4249 4254
mulS 6 1
law 4256
subst 4196 4197 4167 4255 4257
intro 4258
gen 4259
mp 4170 4193 4260
gen 4261
mp 54 4165 4262
intro 4263
* 5 45
= 4265 1
+ 1346 1
+ 4018 5
= 4268 1
spec 3 1 96
= 4268 13
refl 4267
law 4272
subst 4271 1346 0 4136 4273
subst 4269 2 1 4270 4274
mulS 1 0
law 4276
subst 4266 4267 1 4275 4277
gen 4278
mp 48 4264 4279
intro 4280
* 0 4008
= 4282 0
imp 43 4283
all 4284
* 0 0
= 4286 0
ind 43
mul0 0
law 4289
mp 4287 4288 4290
* 0 6
= 4292 1
+ 42 0
+ 4129 0
= 4295 1
add0 42
law 4297
subst 4296 42 0 96 4298
mulS 0 1
law 4300
subst 4293 4294 0 4299 4301
intro 4302
gen 4303
mp 4285 4291 4304
mp 44 4281 4305
intro 4306
+ 17 4008
= 4308 4009
imp 4309 37
imp 38 4310
all 4311
= 4022 4016
= 5 1
imp 4313 4314
ind 38
= 17 1
+ 17 0
= 4318 1
subst 4319 4016 1 4047 96
= 1 4318
add0 5
law 4322
refl 4022
law 4324
subst 4321 4022 5 4323 4325
subst 4317 4022 1 4320 4326
intro 4327
mp 4315 4316 4328
s 25
= 4330 9
inj 25 8
law 4332
s 208
= 4334 1
+ 97 6
= 4336 1
subst 4337 4009 9 4109 96
= 1 4336
addS 17 1
law 4340
refl 4308
law 4342
subst 4339 4308 4330 4341 4343
subst 4335 4308 9 4338 4344
mp 4331 4333 4345
mp 36 96 4346
intro 4347
intro 4348
gen 4349
mp 4312 4329 4350
gen 4351
gen 4352
mp 41 4307 4353
intro 4354
+ 97 18
= 4356 1
+ 3961 5
= 4358 1
+ 5 17
+ 4360 1
+ 17 97
+ 4362 1
+ 17 2372
= 4363 4364
+ 208 1
+ 97 8
= 4366 4367
all 4368
spec 23 5 96
spec 4369 17 4370
spec 4365 1 4371
= 4358 13
spec 2374 5 2375
refl 19
law 4375
subst 4373 18 4360 4374 4376
subst 4359 4361 31 4372 4377
= 1 4358
+ 3961 1
+ 97 25
= 4380 4381
+ 104 5
+ 4383 1
+ 104 8
= 4384 4385
all 4386
spec 23 17 96
spec 4387 5 4388
spec 4382 1 4389
subst 4379 19 20 4390 4376
subst 4357 19 31 4378 4391
gen 4392
gen 4393
gen 4394
mp 35 4355 4395
intro 4396
+ 17 13
+ 208 17
= 1 4399
spec 4387 1 4388
spec 4368 5 4401
refl 26
law 4403
subst 4400 26 4398 4402 4404
= 4356 2372
= 25 2341
spec 15 5 96
spec 4407 1 4408
refl 20
law 4410
subst 4406 8 13 4409 4411
subst 4357 4398 26 4405 4412
subst 4359 20 26 4413 4390
gen 4414
gen 4415
gen 4416
mp 30 4397 4417
intro 4418
+ 18 4008
+ 17 4009
= 4420 4421
imp 21 4422
all 4423
+ 8 0
+ 5 4016
= 4425 4426
ind 21
+ 18 0
= 4429 1
= 18 25
= 1 4022
refl 4016
law 4433
subst 4432 4016 1 4047 4434
refl 8
law 4436
subst 4431 1 4016 4435 4437
add0 8
law 4439
subst 4430 8 4426 4438 4440
mp 4427 4428 4441
+ 3961 6
= 4443 1
s 19
s 4358
= 4446 1
s 20
s 4356
= 4449 1
+ 17 9
+ 97 4057
= 4452 2372
= 1 4053
refl 4009
law 4455
subst 4454 4009 9 4109 4456
refl 4451
law 4458
subst 4453 9 4009 4457 4459
= 1 4452
addS 17 8
law 4462
subst 4461 4451 4448 4463 4459
subst 4450 4451 4421 4460 4464
= 4446 4008
refl 4445
law 4467
subst 4466 19 20 96 4468
subst 4447 4448 4421 4465 4469
addS 18 1
law 4471
subst 4444 4445 4421 4470 4472
intro 4473
gen 4474
mp 4424 4442 4475
gen 4476
gen 4477
mp 24 4419 4478
intro 4479
+ 4008 5
= 4009 4481
imp 14 4482
all 4483
= 4016 2
ind 14
= 4022 1
+ 0 5
= 1 4488
refl 2
law 4490
subst 4489 2 1 4270 4491
subst 4487 1 2 4492 4047
mp 4485 4486 4493
= 4053 1
= 4057 1
s 13
+ 6 17
= 1 4498
spec 11 1 96
spec 10 5 4500
refl 4481
law 4502
subst 4499 4481 4497 4501 4503
= 4057 4008
refl 9
law 4506
subst 4505 8 13 96 4507
subst 4496 4497 4481 4504 4508
subst 4495 9 4481 4509 4109
intro 4510
gen 4511
mp 4484 4494 4512
gen 4513
mp 16 4480 4514
intro 4515
+ 6 4008
s 4009
= 4517 4518
imp 10 4519
all 4520
+ 4008 0
s 4016
= 4522 4523
ind 10
+ 6 0
= 4526 1
= 6 4008
refl 4008
law 4529
subst 4528 1 4016 4435 4530
add0 4008
law 4532
subst 4527 4008 4523 4531 4533
mp 4524 4525 4534
+ 4194 6
= 4536 1
s 7
+ 4194 5
s 4539
= 4540 1
s 9
s 4057
= 4543 4008
refl 4542
law 4545
subst 4544 9 4009 4457 4546
= 4540 4008
refl 4538
law 4549
subst 4548 7 9 96 4550
subst 4541 4542 4518 4547 4551
addS 6 1
law 4553
subst 4537 4538 4518 4552 4554
intro 4555
gen 4556
mp 4521 4535 4557
gen 4558
mp 12 4516 4559
intro 4560
+ 0 4008
= 4562 4008
imp 3 4563
all 4564
+ 0 0
= 4566 0
ind 3
add0 0
law 4569
mp 4567 4568 4570
+ 0 6
= 4572 1
s 2
s 4488
= 4575 4008
refl 4574
law 4577
subst 4576 2 1 96 4578
addS 0 1
law 4580
subst 4573 4574 4008 4579 4581
intro 4582
gen 4583
mp 4565 4571 4584
mp 4 4561 4585"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((n2 + (n5 + ((n1 * n10) + (n0 * n11)))) = (n3 + (n4 + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n6 + (n9 + ((n1 * n10) + (n0 * n11)))) = (n7 + (n8 + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((n2 + n6) + ((n5 + n9) + ((n1 * n10) + (n0 * n11)))) = ((n3 + n7) + ((n4 + n8) + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, ((n2 + (n5 + ((n1 * n10) + (n0 * n11)))) = (n3 + (n4 + ((n0 * n10) + (n1 * n11))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, ((n6 + (n9 + ((n1 * n10) + (n0 * n11)))) = (n7 + (n8 + ((n0 * n10) + (n1 * n11))))))) → (∃ n10 : Nat, (∃ n11 : Nat, (((n2 + n6) + ((n5 + n9) + ((n1 * n10) + (n0 * n11)))) = ((n3 + n7) + ((n4 + n8) + ((n0 * n10) + (n1 * n11))))))))))))))))))) :=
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
