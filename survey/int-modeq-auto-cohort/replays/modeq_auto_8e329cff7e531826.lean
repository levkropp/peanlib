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
v n4
v n2
+ 1 2
v n6
v n1
* 4 5
v n7
v n0
* 7 8
+ 6 9
+ 3 10
+ 0 11
v n3
+ 0 13
* 7 5
* 4 8
+ 15 16
+ 14 17
+ 1 18
= 12 19
bot
imp 20 21
all 22
imp 23 21
imp 24 21
all 25
imp 26 21
z
+ 28 10
+ 13 29
+ 28 17
+ 2 31
= 30 32
imp 33 21
all 34
imp 35 21
imp 36 21
all 37
imp 38 21
imp 27 39
imp 39 27
imp 41 21
imp 40 42
imp 43 21
all 44
all 45
all 46
all 47
all 48
all 49"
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
v n6
* 74 5
v n7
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
imp 92 87
v n5
v n4
+ 95 17
+ 96 78
+ 94 97
+ 94 73
+ 99 83
+ 95 100
= 98 101
imp 102 87
all 103
imp 104 87
imp 105 87
all 106
imp 107 87
imp 93 108
imp 108 93
hyp
v n8
* 112 1
+ 81 113
+ 0 114
+ 95 115
* 112 5
+ 117 77
+ 0 118
+ 73 119
= 116 120
imp 121 87
all 122
imp 123 87
imp 124 87
all 125
imp 126 87
v n9
* 128 1
+ 117 129
+ 0 130
+ 94 131
* 128 5
+ 133 113
+ 0 134
+ 95 135
= 132 136
imp 137 87
all 138
imp 139 87
imp 140 87
all 141
imp 142 87
spec 141 1 111
+ 82 81
+ 0 145
+ 73 146
+ 77 75
+ 0 148
+ 17 149
= 147 150
spec 122 5 111
* 98 0
* 101 45
+ 153 154
* 101 0
* 98 45
+ 156 157
= 155 158
+ 147 158
+ 150 158
= 160 161
* 112 17
+ 81 163
+ 0 164
+ 95 165
+ 166 1
* 76 17
+ 117 168
+ 0 169
+ 73 170
+ 171 1
= 167 172
= 166 171
imp 173 174
* 128 73
+ 163 176
+ 0 177
+ 94 178
+ 179 1
= 180 8
= 179 5
imp 181 182
all 183
spec 40 147 111
spec 184 150 185
spec 175 158 186
mp 162 187 111
intro 188
+ 74 95
+ 163 81
+ 190 191
+ 94 192
* 193 0
+ 168 117
+ 99 195
+ 74 196
* 197 45
+ 194 198
+ 166 199
= 200 1
+ 150 155
+ 171 199
= 172 203
* 197 0
* 193 45
+ 205 206
= 1 207
refl 155
law 209
subst 208 155 158 111 210
refl 161
law 212
subst 204 158 155 211 213
* 1 74
* 1 76
* 5 74
* 5 76
+ 95 94
+ 73 219
+ 17 220
+ 218 221
+ 217 222
+ 216 223
+ 215 224
+ 171 207
= 1 226
= 226 1
+ 217 17
+ 216 229
+ 218 220
+ 215 231
+ 230 232
* 5 112
* 17 76
+ 235 73
+ 234 236
* 17 112
+ 94 74
+ 95 239
+ 238 240
+ 218 241
+ 237 242
= 243 1
+ 215 223
+ 216 245
+ 218 1
+ 234 247
+ 234 1
+ 218 249
= 248 250
* 17 128
+ 252 8
+ 252 1
+ 5 254
= 253 255
all 256
spec 34 216 111
spec 257 215 258
spec 251 223 259
+ 229 232
+ 216 261
+ 236 242
+ 234 263
= 264 249
= 263 1
+ 215 222
+ 217 267
+ 235 247
+ 235 1
+ 218 270
= 269 271
* 73 112
+ 273 8
+ 273 1
+ 5 275
= 274 276
all 277
spec 34 217 111
spec 278 215 279
spec 272 222 280
+ 17 232
+ 217 282
+ 73 242
+ 235 284
= 285 270
= 284 1
+ 17 231
+ 215 288
+ 73 241
+ 218 290
= 291 247
+ 238 1
+ 73 293
+ 73 1
+ 238 295
= 294 296
+ 95 8
+ 95 1
+ 5 299
= 298 300
all 301
spec 34 17 111
spec 302 218 303
spec 297 220 304
refl 289
law 306
subst 292 288 222 305 307
+ 73 247
+ 218 295
= 309 310
spec 302 215 303
spec 311 231 312
subst 287 289 267 308 313
refl 283
law 315
subst 286 282 267 314 316
+ 236 1
+ 235 295
= 318 319
+ 273 5
+ 321 1
= 322 274
all 323
spec 23 217 111
spec 324 17 325
spec 320 232 326
subst 266 283 268 317 327
subst 266 268 245 281 328
refl 262
law 330
subst 265 261 245 329 331
+ 237 1
+ 234 318
= 333 334
+ 252 5
+ 336 1
= 337 253
all 338
spec 23 216 111
spec 339 229 340
spec 335 232 341
subst 244 262 246 332 342
subst 244 246 225 260 343
+ 230 155
+ 237 207
= 346 333
= 207 1
+ 0 232
spec 3 232 111
+ 0 154
+ 0 206
= 352 2
= 206 1
* 232 45
* 242 45
= 356 1
* 215 45
* 231 45
+ 358 359
* 218 45
* 241 45
+ 361 362
= 363 1
+ 215 359
+ 218 362
= 366 247
= 362 1
* 220 45
+ 361 369
* 238 45
* 240 45
+ 371 372
= 373 1
+ 218 369
+ 238 372
= 376 293
= 372 1
* 73 45
* 219 45
+ 379 380
* 95 45
* 239 45
+ 382 383
= 384 1
+ 73 380
+ 95 383
= 387 299
= 383 1
* 94 45
+ 382 390
* 74 45
+ 390 392
= 393 1
+ 95 390
+ 94 392
+ 94 1
= 396 397
spec 47 94 111
refl 395
law 400
subst 398 390 94 399 401
+ 1 392
= 393 403
spec 47 95 111
refl 391
law 406
subst 404 382 95 405 407
subst 394 395 219 402 408
* 239 1
* 94 1
+ 411 82
= 410 412
+ 74 5
* 414 1
+ 82 50
= 415 416
all 417
spec 71 95 111
spec 418 94 419
spec 413 45 420
subst 389 391 219 409 421
refl 386
law 423
subst 388 380 219 422 424
+ 1 383
= 384 426
spec 47 73 111
refl 381
law 429
subst 427 379 73 428 430
subst 385 386 220 425 431
* 240 1
* 95 1
+ 434 410
= 433 435
+ 94 5
* 437 1
+ 411 50
= 438 439
all 440
spec 71 73 111
spec 441 219 442
spec 436 45 443
subst 378 381 220 432 444
refl 375
law 446
subst 377 369 220 445 447
+ 1 372
= 373 449
spec 47 218 111
refl 370
law 452
subst 450 361 218 451 453
subst 374 375 231 448 454
* 241 1
* 238 1
+ 457 433
= 456 458
* 73 128
+ 460 5
* 461 1
* 460 1
+ 463 50
= 462 464
all 465
spec 71 218 111
spec 466 220 467
spec 459 45 468
subst 368 370 231 455 469
refl 365
law 471
subst 367 359 231 470 472
+ 1 362
= 363 474
spec 47 215 111
refl 360
law 477
subst 475 358 215 476 478
subst 364 365 232 473 479
* 242 1
* 218 1
+ 482 456
= 481 483
+ 238 5
* 485 1
+ 457 50
= 486 487
all 488
spec 71 215 111
spec 489 231 490
spec 484 45 491
subst 357 360 232 480 492
= 206 46
= 193 1
+ 73 94
+ 218 496
+ 215 497
+ 95 498
+ 95 74
+ 238 500
+ 218 501
+ 94 502
= 503 1
+ 95 497
+ 215 505
+ 94 501
+ 218 507
= 508 247
= 507 1
+ 95 496
+ 218 511
+ 94 500
+ 238 513
= 514 293
+ 94 299
+ 95 397
= 516 517
+ 74 8
+ 74 1
+ 5 520
= 519 521
all 522
spec 34 95 111
spec 523 73 524
spec 518 94 525
refl 512
law 527
subst 515 511 220 526 528
+ 94 293
+ 238 397
= 530 531
spec 523 218 524
spec 532 496 533
subst 510 512 231 529 534
refl 506
law 536
subst 509 505 231 535 537
+ 94 247
+ 218 397
= 539 540
spec 523 215 524
spec 541 497 542
subst 504 506 232 538 543
= 193 397
= 192 1
+ 215 218
+ 496 547
+ 218 238
+ 500 549
= 550 1
+ 218 94
+ 215 552
+ 73 553
+ 238 74
+ 218 555
+ 95 556
= 557 1
+ 73 552
+ 215 559
+ 95 555
+ 218 561
= 562 247
+ 95 293
+ 238 299
= 564 565
+ 94 8
+ 5 397
= 567 568
all 569
spec 34 73 111
spec 570 218 571
spec 566 94 572
refl 560
law 574
subst 563 559 497 573 575
+ 95 247
+ 218 299
= 577 578
spec 570 215 571
spec 579 552 580
subst 558 560 498 576 581
+ 94 547
+ 73 583
+ 74 549
+ 95 585
= 586 299
= 585 1
+ 94 218
+ 215 589
+ 74 238
+ 218 591
= 592 247
+ 1 74
= 520 594
spec 15 94 111
spec 595 218 596
refl 590
law 598
subst 593 589 552 597 599
+ 74 247
+ 218 520
= 601 602
+ 76 8
+ 76 1
+ 5 605
= 604 606
all 607
spec 34 94 111
spec 608 215 609
spec 603 218 610
subst 588 590 553 600 611
refl 584
law 613
subst 587 583 553 612 614
+ 500 1
+ 95 520
= 616 617
+ 437 1
= 619 567
all 620
spec 23 73 111
spec 621 94 622
spec 618 547 623
subst 551 584 554 615 624
subst 551 554 498 582 625
+ 496 83
+ 500 191
= 628 616
= 191 1
+ 218 215
+ 1 238
= 293 632
spec 15 218 111
spec 633 215 634
+ 218 82
+ 238 81
= 637 293
= 77 216
spec 57 74 111
spec 639 1 640
refl 636
law 642
subst 638 82 215 641 643
+ 1 81
= 191 645
* 1 112
= 113 647
spec 57 76 111
spec 648 5 649
refl 83
law 651
subst 646 81 218 650 652
subst 630 636 631 644 653
subst 630 631 547 635 654
refl 627
law 656
subst 629 83 547 655 657
+ 1 191
= 192 659
spec 595 73 596
refl 100
law 662
subst 660 99 496 661 663
subst 546 627 548 658 664
subst 546 548 498 626 665
refl 101
law 667
subst 545 100 498 666 668
subst 495 499 232 544 669
refl 154
law 671
subst 494 101 232 670 672
subst 354 355 232 493 673
refl 351
law 675
subst 353 154 232 674 676
+ 1 206
= 207 678
= 205 1
+ 17 219
+ 217 681
+ 216 682
* 683 0
mul0 683
law 685
* 1 0
= 205 687
= 197 1
+ 17 95
+ 217 690
+ 216 691
+ 94 692
+ 235 496
+ 234 694
+ 74 695
= 696 1
+ 94 691
+ 216 698
+ 74 694
+ 234 700
= 701 249
= 700 1
+ 94 690
+ 217 704
+ 74 496
+ 235 706
= 707 270
= 706 1
+ 94 95
+ 17 710
+ 74 94
+ 73 712
= 713 295
spec 595 95 596
refl 711
law 716
subst 714 710 219 715 717
+ 74 295
+ 73 520
= 719 720
spec 608 17 609
spec 721 95 722
subst 709 711 681 718 723
refl 705
law 725
subst 708 704 681 724 726
+ 74 270
+ 235 520
= 728 729
spec 608 217 609
spec 730 690 731
subst 703 705 682 727 732
refl 699
law 734
subst 702 698 682 733 735
+ 74 249
+ 234 520
= 737 738
spec 608 216 609
spec 739 691 740
subst 697 699 683 736 741
= 197 520
= 196 1
+ 216 217
+ 690 745
+ 234 235
+ 496 747
= 748 1
+ 217 95
+ 216 750
+ 17 751
+ 235 94
+ 234 753
+ 73 754
= 755 1
+ 17 750
+ 216 757
+ 73 753
+ 234 759
= 760 249
+ 73 270
= 762 319
spec 302 217 303
spec 763 95 764
refl 758
law 766
subst 761 757 691 765 767
+ 73 249
+ 234 295
= 769 770
spec 302 216 303
spec 771 750 772
subst 756 758 692 768 773
+ 95 745
+ 17 775
+ 94 747
+ 73 777
= 778 295
= 777 1
+ 95 217
+ 216 781
+ 94 235
+ 234 783
= 784 249
+ 1 94
= 397 786
spec 15 95 111
spec 787 217 788
refl 782
law 790
subst 785 781 750 789 791
+ 94 249
+ 234 397
= 793 794
spec 523 216 524
spec 795 217 796
subst 780 782 751 792 797
refl 776
law 799
subst 779 775 751 798 800
+ 496 1
+ 73 397
= 802 803
+ 95 5
+ 805 1
= 806 298
all 807
spec 23 17 111
spec 808 95 809
spec 804 745 810
subst 749 776 752 801 811
subst 749 752 692 774 812
+ 690 78
+ 496 195
= 815 802
= 195 1
+ 217 216
+ 1 235
= 270 819
spec 15 217 111
spec 820 216 821
+ 217 77
+ 235 117
= 824 270
spec 648 1 649
refl 823
law 827
subst 825 77 216 826 828
+ 1 117
= 195 830
spec 639 5 640
refl 78
law 833
subst 831 75 217 832 834
subst 817 823 818 829 835
subst 817 818 745 822 836
refl 814
law 838
subst 816 78 745 837 839
+ 1 195
= 196 841
spec 787 17 788
refl 97
law 844
subst 842 96 690 843 845
subst 744 814 746 840 846
subst 744 746 692 813 847
refl 98
law 849
subst 743 97 692 848 850
subst 689 693 683 742 851
refl 153
law 853
subst 688 98 683 852 854
subst 680 684 0 686 855
subst 679 153 0 856 210
subst 348 351 349 677 857
subst 348 349 232 350 858
refl 345
law 860
subst 347 155 232 859 861
+ 1 207
= 226 863
= 171 1
+ 17 745
+ 73 747
= 867 1
+ 17 217
+ 216 869
+ 73 235
+ 234 871
= 872 249
+ 1 73
= 295 874
spec 15 17 111
spec 875 217 876
refl 870
law 878
subst 873 869 229 877 879
spec 771 217 772
subst 868 870 230 880 881
= 171 295
= 170 1
+ 0 745
spec 3 745 111
= 170 2
= 169 1
+ 216 75
+ 234 168
= 890 249
refl 889
law 892
subst 891 75 217 832 893
+ 1 168
= 169 895
refl 148
law 897
subst 896 77 216 826 898
subst 888 889 745 894 899
refl 149
law 901
subst 887 148 745 900 902
subst 884 885 745 886 903
refl 150
law 905
subst 883 149 745 904 906
subst 865 866 230 882 907
refl 202
law 909
subst 864 150 230 908 910
subst 228 345 233 862 911
subst 228 233 225 344 912
subst 227 202 225 913 910
+ 218 73
+ 215 915
+ 916 683
+ 238 95
+ 218 918
+ 73 239
+ 235 920
+ 234 921
+ 919 922
= 923 1
+ 915 683
+ 215 925
+ 918 922
+ 218 927
= 928 247
= 927 1
+ 217 221
+ 216 931
+ 218 932
+ 73 240
+ 235 934
+ 234 935
+ 238 936
= 937 1
+ 218 931
+ 216 939
+ 238 935
+ 234 941
= 942 249
+ 238 270
+ 235 293
= 944 945
+ 460 8
+ 460 1
+ 5 948
= 947 949
all 950
spec 34 218 111
spec 951 217 952
spec 946 221 953
refl 940
law 955
subst 943 939 223 954 956
+ 238 249
+ 234 293
= 958 959
spec 951 216 952
spec 960 931 961
subst 938 940 224 957 962
+ 73 683
+ 218 964
+ 95 922
+ 238 966
= 967 293
= 966 1
+ 73 682
+ 216 970
+ 95 921
+ 234 972
= 973 249
= 972 1
+ 73 681
+ 217 976
+ 95 920
+ 235 978
= 979 270
+ 95 295
+ 73 299
= 981 982
spec 570 17 571
spec 983 219 984
refl 977
law 986
subst 980 976 221 985 987
+ 95 270
+ 235 299
= 989 990
spec 570 217 571
spec 991 681 992
subst 975 977 931 988 993
refl 971
law 995
subst 974 970 931 994 996
+ 95 249
+ 234 299
= 998 999
spec 570 216 571
spec 1000 682 1001
subst 969 971 932 997 1002
refl 965
law 1004
subst 968 964 932 1003 1005
+ 918 1
= 1007 565
+ 461 1
= 1009 947
all 1010
spec 23 218 111
spec 1011 73 1012
spec 1008 683 1013
subst 930 965 933 1006 1014
subst 930 933 224 963 1015
refl 926
law 1017
subst 929 925 224 1016 1018
+ 919 1
+ 218 1007
= 1020 1021
+ 485 1
+ 238 8
= 1023 1024
all 1025
spec 23 215 111
spec 1026 915 1027
spec 1022 683 1028
subst 924 926 225 1019 1029
+ 916 158
+ 919 199
= 1032 1020
= 199 1
+ 0 683
spec 3 683 111
+ 0 157
+ 0 198
= 1038 2
= 198 1
* 683 45
* 922 45
= 1042 1
* 216 45
* 682 45
+ 1044 1045
* 234 45
* 921 45
+ 1047 1048
= 1049 1
+ 216 1045
+ 234 1048
= 1052 249
= 1048 1
* 217 45
* 681 45
+ 1055 1056
* 235 45
* 920 45
+ 1058 1059
= 1060 1
+ 217 1056
+ 235 1059
= 1063 270
= 1059 1
* 17 45
+ 1066 380
+ 379 383
= 1068 1
+ 17 380
+ 73 383
= 1071 295
refl 1070
law 1073
subst 1072 380 219 422 1074
= 1068 426
spec 47 17 111
refl 1067
law 1078
subst 1076 1066 17 1077 1079
subst 1069 1070 681 1075 1080
* 920 1
* 73 1
+ 1083 410
= 1082 1084
* 805 1
+ 434 50
= 1086 1087
all 1088
spec 71 17 111
spec 1089 219 1090
spec 1085 45 1091
subst 1065 1067 681 1081 1092
refl 1062
law 1094
subst 1064 1056 681 1093 1095
+ 1 1059
= 1060 1097
spec 47 217 111
refl 1057
law 1100
subst 1098 1055 217 1099 1101
subst 1061 1062 682 1096 1102
* 921 1
* 235 1
+ 1105 1082
= 1104 1106
* 321 1
* 273 1
+ 1109 50
= 1108 1110
all 1111
spec 71 217 111
spec 1112 681 1113
spec 1107 45 1114
subst 1054 1057 682 1103 1115
refl 1051
law 1117
subst 1053 1045 682 1116 1118
+ 1 1048
= 1049 1120
spec 47 216 111
refl 1046
law 1123
subst 1121 1044 216 1122 1124
subst 1050 1051 683 1119 1125
* 922 1
* 234 1
+ 1128 1104
= 1127 1129
* 336 1
* 252 1
+ 1132 50
= 1131 1133
all 1134
spec 71 216 111
spec 1135 682 1136
spec 1130 45 1137
subst 1043 1046 683 1126 1138
= 198 46
refl 157
law 1141
subst 1140 98 683 852 1142
subst 1040 1041 683 1139 1143
refl 1037
law 1145
subst 1039 157 683 1144 1146
+ 1 198
= 199 1148
= 194 1
* 232 0
mul0 232
law 1152
= 194 687
refl 156
law 1155
subst 1154 101 232 670 1156
subst 1150 1151 0 1153 1157
refl 158
law 1159
subst 1149 156 0 1158 1160
subst 1034 1037 1035 1147 1161
subst 1034 1035 683 1036 1162
refl 1031
law 1164
subst 1033 158 683 1163 1165
+ 1 199
= 200 1167
= 166 1
+ 73 547
+ 95 549
= 1171 1
+ 73 218
+ 215 1173
+ 95 238
+ 218 1175
= 1176 247
+ 1 95
= 299 1178
spec 15 73 111
spec 1179 218 1180
refl 1174
law 1182
subst 1177 1173 915 1181 1183
spec 579 218 580
subst 1172 1174 916 1184 1185
= 166 299
= 165 1
+ 0 547
spec 3 547 111
= 165 2
= 164 1
+ 215 81
+ 218 163
= 1194 247
refl 1193
law 1196
subst 1195 81 218 650 1197
+ 1 163
= 164 1199
refl 145
law 1201
subst 1200 82 215 641 1202
subst 1192 1193 547 1198 1203
refl 146
law 1205
subst 1191 145 547 1204 1206
subst 1188 1189 547 1190 1207
refl 147
law 1209
subst 1187 146 547 1208 1210
subst 1169 1170 916 1186 1211
refl 160
law 1213
subst 1168 147 916 1212 1214
subst 201 1031 917 1166 1215
subst 201 917 225 1030 1216
subst 201 225 202 914 1217
subst 201 202 161 214 1218
mp 162 189 1219
intro 1220
+ 687 206
+ 194 46
= 1222 1223
= 1 197
subst 1225 98 101 111 850
+ 156 154
refl 1227
law 1228
subst 1224 101 98 1226 1229
mp 159 1221 1230
mp 151 152 1231
intro 1232
mp 124 144 1233
intro 1234
mp 143 111 1235
intro 1236
gen 1237
mp 104 111 1238
intro 1239
dne 1240
mp 127 111 1241
intro 1242
gen 1243
mp 107 111 1244
intro 1245
dne 1246
intro 1247
mp 110 111 1248
+ 99 114
+ 74 1250
+ 190 118
+ 94 1252
= 1251 1253
imp 1254 87
all 1255
imp 1256 87
imp 1257 87
all 1258
imp 1259 87
+ 190 130
+ 76 1261
+ 76 94
+ 1263 134
+ 74 1264
= 1262 1265
imp 1266 87
all 1267
imp 1268 87
imp 1269 87
all 1270
imp 1271 87
spec 1270 1 111
+ 96 145
+ 94 1274
+ 99 148
+ 95 1276
= 1275 1277
spec 1255 5 111
* 80 0
* 85 45
+ 1280 1281
* 85 0
* 80 45
+ 1283 1284
= 1282 1285
+ 1275 1285
+ 1277 1285
= 1287 1288
+ 99 164
+ 74 1290
+ 1291 1
+ 190 169
+ 94 1293
+ 1294 1
= 1292 1295
= 1291 1294
imp 1296 1297
+ 190 177
+ 76 1299
+ 1300 1
= 1301 8
= 1300 5
imp 1302 1303
all 1304
spec 40 1275 111
spec 1305 1277 1306
spec 1298 1285 1307
mp 1289 1308 111
intro 1309
+ 0 191
+ 73 1311
* 1312 0
+ 0 195
+ 95 1314
* 1315 45
+ 1313 1316
+ 1291 1317
= 1318 1
+ 1277 1282
+ 1294 1317
= 1295 1321
* 1315 0
* 1312 45
+ 1323 1324
= 1 1325
refl 1282
law 1327
subst 1326 1282 1285 111 1328
refl 1288
law 1330
subst 1322 1285 1282 1329 1331
+ 1294 1325
= 1 1333
= 1333 1
+ 217 220
+ 216 1336
+ 218 17
+ 215 1338
+ 1337 1339
+ 235 240
+ 234 1341
+ 238 73
+ 218 1343
+ 1342 1344
= 1345 1
+ 1336 1339
+ 216 1347
+ 1341 1344
+ 234 1349
= 1350 249
= 1349 1
+ 220 1339
+ 217 1353
+ 240 1344
+ 235 1355
= 1356 270
= 1355 1
+ 218 681
+ 215 1359
+ 73 1360
+ 238 920
+ 218 1362
+ 95 1363
= 1364 1
+ 73 1359
+ 215 1366
+ 95 1362
+ 218 1368
= 1369 247
= 1368 1
+ 218 976
+ 238 978
= 1373 293
refl 1372
law 1375
subst 1374 976 221 985 1376
spec 566 681 572
subst 1371 1372 222 1377 1378
refl 1367
law 1380
subst 1370 1366 222 1379 1381
spec 579 1359 580
subst 1365 1367 267 1382 1383
+ 219 1339
+ 73 1385
+ 239 1344
+ 95 1387
= 1388 299
= 1387 1
+ 17 94
+ 218 1391
+ 215 1392
+ 95 1393
+ 73 74
+ 238 1395
+ 218 1396
+ 94 1397
= 1398 1
+ 95 1392
+ 215 1400
+ 94 1396
+ 218 1402
= 1403 247
= 1402 1
+ 95 1391
+ 218 1406
+ 94 1395
+ 238 1408
= 1409 293
+ 94 295
= 1411 803
spec 523 17 524
spec 1412 94 1413
refl 1407
law 1415
subst 1410 1406 681 1414 1416
spec 532 1391 533
subst 1405 1407 1359 1417 1418
refl 1401
law 1420
subst 1404 1400 1359 1419 1421
spec 541 1392 542
subst 1399 1401 1360 1422 1423
+ 94 1339
+ 95 1425
+ 74 1344
+ 94 1427
= 1428 397
= 1427 1
+ 94 1338
+ 215 1431
+ 74 1343
+ 218 1433
= 1434 247
= 1433 1
+ 94 17
+ 218 1437
+ 74 73
+ 238 1439
= 1440 293
spec 595 17 596
refl 1438
law 1443
subst 1441 1437 1391 1442 1444
+ 74 293
+ 238 520
= 1446 1447
spec 608 218 609
spec 1448 17 1449
subst 1436 1438 1392 1445 1450
refl 1432
law 1452
subst 1435 1431 1392 1451 1453
spec 603 1338 610
subst 1430 1432 1393 1454 1455
refl 1426
law 1457
subst 1429 1425 1393 1456 1458
+ 239 1
+ 94 520
= 1460 1461
+ 414 1
= 1463 519
all 1464
spec 23 95 111
spec 1465 94 1466
spec 1462 1339 1467
subst 1390 1426 1394 1459 1468
subst 1390 1394 1360 1424 1469
refl 1386
law 1471
subst 1389 1385 1360 1470 1472
+ 240 1
+ 95 1460
= 1474 1475
spec 621 219 622
spec 1476 1339 1477
subst 1358 1386 1361 1473 1478
subst 1358 1361 267 1384 1479
refl 1354
law 1481
subst 1357 1353 267 1480 1482
+ 1341 1
+ 235 1474
= 1484 1485
spec 324 220 325
spec 1486 1339 1487
subst 1352 1354 268 1483 1488
subst 1352 268 245 281 1489
refl 1348
law 1491
subst 1351 1347 245 1490 1492
+ 1342 1
+ 234 1484
= 1494 1495
spec 339 1336 340
spec 1496 1339 1497
subst 1346 1348 246 1493 1498
subst 1346 246 225 260 1499
+ 1337 1282
+ 1342 1325
= 1502 1494
= 1325 1
+ 0 1339
spec 3 1339 111
+ 0 1281
+ 0 1324
= 1508 2
= 1324 1
* 1339 45
* 1344 45
= 1512 1
* 1338 45
+ 358 1514
* 1343 45
+ 361 1516
= 1517 1
+ 215 1514
+ 218 1516
= 1520 247
= 1516 1
+ 361 1066
+ 371 379
= 1524 1
+ 218 1066
+ 238 379
= 1527 293
refl 1526
law 1529
subst 1528 1066 17 1077 1530
+ 1 379
= 1524 1532
refl 1523
law 1534
subst 1533 361 218 451 1535
subst 1525 1526 1338 1531 1536
* 1343 1
+ 457 1083
= 1538 1539
spec 466 17 467
spec 1540 45 1541
subst 1522 1523 1338 1537 1542
refl 1519
law 1544
subst 1521 1514 1338 1543 1545
+ 1 1516
= 1517 1547
refl 1515
law 1549
subst 1548 358 215 476 1550
subst 1518 1519 1339 1546 1551
* 1344 1
+ 482 1538
= 1553 1554
spec 489 1338 490
spec 1555 45 1556
subst 1513 1515 1339 1552 1557
= 1324 46
= 1312 1
+ 17 547
+ 73 549
= 1562 1
+ 17 218
+ 215 1564
+ 73 238
+ 218 1566
= 1567 247
spec 875 218 876
refl 1565
law 1570
subst 1568 1564 1338 1569 1571
spec 311 218 312
subst 1563 1565 1339 1572 1573
= 1312 295
= 1311 1
= 1311 2
refl 84
law 1578
subst 1577 83 547 655 1579
subst 1576 1189 547 1190 1580
refl 85
law 1582
subst 1575 84 547 1581 1583
subst 1560 1561 1339 1574 1584
refl 1281
law 1586
subst 1559 85 1339 1585 1587
subst 1510 1511 1339 1558 1588
refl 1507
law 1590
subst 1509 1281 1339 1589 1591
+ 1 1324
= 1325 1593
= 1323 1
+ 217 73
+ 216 1596
* 1597 0
mul0 1597
law 1599
= 1323 687
= 1315 1
+ 73 745
+ 95 747
= 1604 1
+ 73 217
+ 216 1606
+ 95 235
+ 234 1608
= 1609 249
spec 1179 217 1180
refl 1607
law 1612
subst 1610 1606 1596 1611 1613
spec 1000 217 1001
subst 1605 1607 1597 1614 1615
= 1315 299
= 1314 1
= 1314 2
refl 79
law 1620
subst 1619 78 745 837 1621
subst 1618 885 745 886 1622
refl 80
law 1624
subst 1617 79 745 1623 1625
subst 1602 1603 1597 1616 1626
refl 1280
law 1628
subst 1601 80 1597 1627 1629
subst 1595 1598 0 1600 1630
subst 1594 1280 0 1631 1328
subst 1504 1507 1505 1592 1632
subst 1504 1505 1339 1506 1633
refl 1501
law 1635
subst 1503 1282 1339 1634 1636
+ 1 1325
= 1333 1638
= 1294 1
+ 217 496
+ 216 1641
+ 95 1642
+ 235 500
+ 234 1644
+ 94 1645
= 1646 1
+ 95 1641
+ 216 1648
+ 94 1644
+ 234 1650
= 1651 249
= 1650 1
+ 217 511
+ 235 513
= 1655 270
refl 1654
law 1657
subst 1656 511 220 526 1658
+ 94 270
+ 235 397
= 1660 1661
spec 523 217 524
spec 1662 496 1663
subst 1653 1654 1336 1659 1664
refl 1649
law 1666
subst 1652 1648 1336 1665 1667
spec 795 1641 796
subst 1647 1649 1337 1668 1669
= 1294 397
= 1293 1
+ 496 745
+ 500 747
= 1674 1
+ 217 94
+ 216 1676
+ 73 1677
+ 235 74
+ 234 1679
+ 95 1680
= 1681 1
+ 73 1676
+ 216 1683
+ 95 1679
+ 234 1685
= 1686 249
spec 991 94 992
refl 1684
law 1689
subst 1687 1683 1641 1688 1690
spec 1000 1676 1001
subst 1682 1684 1642 1691 1692
+ 94 745
+ 73 1694
+ 74 747
+ 95 1696
= 1697 299
= 1696 1
+ 94 217
+ 216 1700
+ 74 235
+ 234 1702
= 1703 249
spec 595 217 596
refl 1701
law 1706
subst 1704 1700 1676 1705 1707
spec 739 217 740
subst 1699 1701 1677 1708 1709
refl 1695
law 1711
subst 1698 1694 1677 1710 1712
spec 618 745 623
subst 1675 1695 1678 1713 1714
subst 1675 1678 1642 1693 1715
+ 496 148
+ 500 169
= 1718 616
refl 1717
law 1720
subst 1719 148 745 900 1721
+ 1 169
= 1293 1723
refl 1276
law 1725
subst 1724 99 496 661 1726
subst 1672 1717 1673 1722 1727
subst 1672 1673 1642 1716 1728
refl 1277
law 1730
subst 1671 1276 1642 1729 1731
subst 1640 1643 1337 1670 1732
refl 1320
law 1734
subst 1639 1277 1337 1733 1735
subst 1335 1501 1340 1637 1736
subst 1335 1340 225 1500 1737
subst 1334 1320 225 1738 1735
+ 1360 1597
+ 235 95
+ 234 1741
+ 1363 1742
= 1743 1
+ 1359 1597
+ 215 1745
+ 1362 1742
+ 218 1747
= 1748 247
= 1747 1
+ 681 1597
+ 218 1751
+ 920 1742
+ 238 1753
= 1754 293
= 1753 1
+ 17 1337
+ 73 1342
= 1758 1
+ 17 1336
+ 216 1760
+ 73 1341
+ 234 1762
= 1763 249
spec 763 220 764
refl 1761
law 1766
subst 1764 1760 931 1765 1767
spec 771 1336 772
subst 1759 1761 932 1768 1769
+ 219 1597
+ 17 1771
+ 239 1742
+ 73 1773
= 1774 295
= 1773 1
+ 94 1597
+ 95 1777
+ 74 1742
+ 94 1779
= 1780 397
= 1779 1
+ 94 1596
+ 216 1783
+ 74 1741
+ 234 1785
= 1786 249
= 1785 1
+ 217 99
+ 235 190
= 1790 270
refl 1789
law 1792
subst 1791 99 496 661 1793
spec 730 73 731
subst 1788 1789 1641 1794 1795
refl 1784
law 1797
subst 1787 1783 1641 1796 1798
spec 739 1596 740
subst 1782 1784 1642 1799 1800
refl 1778
law 1802
subst 1781 1777 1642 1801 1803
spec 1462 1597 1467
subst 1776 1778 1643 1804 1805
subst 1776 1643 1337 1670 1806
refl 1772
law 1808
subst 1775 1771 1337 1807 1809
+ 920 1
+ 73 1460
= 1811 1812
spec 808 219 809
spec 1813 1597 1814
subst 1756 1772 1757 1810 1815
subst 1756 1757 932 1770 1816
refl 1752
law 1818
subst 1755 1751 932 1817 1819
+ 1362 1
+ 238 1811
= 1821 1822
spec 1011 681 1012
spec 1823 1597 1824
subst 1750 1752 933 1820 1825
subst 1750 933 224 963 1826
refl 1746
law 1828
subst 1749 1745 224 1827 1829
+ 1363 1
+ 218 1821
= 1831 1832
spec 1026 1359 1027
spec 1833 1597 1834
subst 1744 1746 225 1830 1835
+ 1360 1285
+ 1363 1317
= 1838 1831
= 1317 1
+ 0 1597
spec 3 1597 111
+ 0 1284
+ 0 1316
= 1844 2
= 1316 1
* 1597 45
* 1742 45
= 1848 1
* 1596 45
+ 1044 1850
* 1741 45
+ 1047 1852
= 1853 1
+ 216 1850
+ 234 1852
= 1856 249
= 1852 1
+ 1055 379
+ 1058 382
= 1860 1
+ 217 379
+ 235 382
= 1863 270
refl 1862
law 1865
subst 1864 379 73 428 1866
+ 1 382
= 1860 1868
refl 1859
law 1870
subst 1869 1055 217 1099 1871
subst 1861 1862 1596 1867 1872
* 1741 1
+ 1105 434
= 1874 1875
spec 1112 73 1113
spec 1876 45 1877
subst 1858 1859 1596 1873 1878
refl 1855
law 1880
subst 1857 1850 1596 1879 1881
+ 1 1852
= 1853 1883
refl 1851
law 1885
subst 1884 1044 216 1122 1886
subst 1854 1855 1597 1882 1887
* 1742 1
+ 1128 1874
= 1889 1890
spec 1135 1596 1136
spec 1891 45 1892
subst 1849 1851 1597 1888 1893
= 1316 46
refl 1284
law 1896
subst 1895 80 1597 1627 1897
subst 1846 1847 1597 1894 1898
refl 1843
law 1900
subst 1845 1284 1597 1899 1901
+ 1 1316
= 1317 1903
= 1313 1
* 1339 0
mul0 1339
law 1907
= 1313 687
refl 1283
law 1910
subst 1909 85 1339 1585 1911
subst 1905 1906 0 1908 1912
refl 1285
law 1914
subst 1904 1283 0 1913 1915
subst 1840 1843 1841 1902 1916
subst 1840 1841 1597 1842 1917
refl 1837
law 1919
subst 1839 1285 1597 1918 1920
+ 1 1317
= 1318 1922
= 1291 1
+ 218 690
+ 215 1925
+ 94 1926
+ 238 496
+ 218 1928
+ 74 1929
= 1930 1
+ 94 1925
+ 215 1932
+ 74 1928
+ 218 1934
= 1935 247
= 1934 1
+ 218 704
+ 238 706
= 1939 293
refl 1938
law 1941
subst 1940 704 681 724 1942
spec 1448 690 1449
subst 1937 1938 1359 1943 1944
refl 1933
law 1946
subst 1936 1932 1359 1945 1947
spec 603 1925 610
subst 1931 1933 1360 1948 1949
= 1291 520
= 1290 1
+ 690 547
+ 496 549
= 1954 1
+ 218 95
+ 215 1956
+ 17 1957
+ 238 94
+ 218 1959
+ 73 1960
= 1961 1
+ 17 1956
+ 215 1963
+ 73 1959
+ 218 1965
= 1966 247
spec 297 95 304
refl 1964
law 1969
subst 1967 1963 1925 1968 1970
spec 311 1956 312
subst 1962 1964 1926 1971 1972
+ 95 547
+ 17 1974
+ 94 549
+ 73 1976
= 1977 295
= 1976 1
+ 95 218
+ 215 1980
+ 94 238
+ 218 1982
= 1983 247
spec 787 218 788
refl 1981
law 1986
subst 1984 1980 1956 1985 1987
spec 541 218 542
subst 1979 1981 1957 1988 1989
refl 1975
law 1991
subst 1978 1974 1957 1990 1992
spec 804 547 810
subst 1955 1975 1958 1993 1994
subst 1955 1958 1926 1973 1995
+ 690 145
+ 496 164
= 1998 802
refl 1997
law 2000
subst 1999 145 547 1204 2001
+ 1 164
= 1290 2003
refl 1274
law 2005
subst 2004 96 690 843 2006
subst 1952 1997 1953 2002 2007
subst 1952 1953 1926 1996 2008
refl 1275
law 2010
subst 1951 1274 1926 2009 2011
subst 1924 1927 1360 1950 2012
refl 1287
law 2014
subst 1923 1275 1360 2013 2015
subst 1319 1837 1740 1921 2016
subst 1319 1740 225 1836 2017
subst 1319 225 1320 1739 2018
subst 1319 1320 1288 1332 2019
mp 1289 1310 2020
intro 2021
+ 687 1324
+ 1313 46
= 2023 2024
= 1 1315
subst 2026 80 85 111 1625
+ 1283 1281
refl 2028
law 2029
subst 2025 85 80 2027 2030
mp 1286 2022 2031
mp 1278 1279 2032
intro 2033
mp 1257 1273 2034
intro 2035
mp 1272 111 2036
intro 2037
gen 2038
mp 89 111 2039
intro 2040
dne 2041
mp 1260 111 2042
intro 2043
gen 2044
mp 92 111 2045
intro 2046
dne 2047
intro 2048
mp 109 1249 2049
intro 2050
gen 2051
gen 2052
gen 2053
gen 2054
gen 2055
gen 2056
intro 2057
+ 73 17
* 2059 5
= 2060 1
* 1 18
* 5 2059
= 2063 1
* 1 17
+ 2065 55
* 5 73
* 5 17
+ 2067 2068
= 2069 1
+ 61 55
* 73 5
+ 2072 2068
+ 2072 1
= 2073 2074
spec 57 1 111
spec 56 5 2076
refl 2071
law 2078
subst 2075 55 50 2077 2079
+ 1 2068
= 2069 2081
spec 56 17 2076
refl 2066
law 2084
subst 2082 2065 61 2083 2085
subst 2070 2071 68 2080 2086
* 5 295
+ 2067 50
= 2088 2089
spec 65 1 111
spec 64 17 2091
spec 2090 5 2092
subst 2064 2066 68 2087 2093
* 2059 1
* 1 2059
= 2095 2096
spec 57 18 111
spec 2097 1 2098
subst 2061 2062 68 2094 2099
gen 2100
gen 2101
gen 2102
mp 72 2058 2103
intro 2104
s 1
+ 5 2106
* 17 2107
* 17 2106
+ 60 2109
= 2108 2110
imp 63 2111
all 2112
+ 1 0
* 5 2114
* 5 0
+ 50 2116
= 2115 2117
ind 63
+ 5 0
* 17 2120
= 2121 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 2125 2126
* 17 0
= 1 2128
mul0 5
law 2130
refl 2116
law 2132
subst 2129 2116 0 2131 2133
refl 2124
law 2135
subst 2127 0 2116 2134 2136
= 1 2125
add0 50
law 2139
subst 2138 2124 50 2140 2136
subst 2123 2124 2117 2137 2141
= 2121 61
add0 1
law 2144
refl 2115
law 2146
subst 2143 2114 1 2145 2147
subst 2122 50 2117 2142 2148
mp 2118 2119 2149
+ 17 6
* 73 2151
= 2152 1
* 17 9
s 18
* 73 2155
= 2156 1
+ 59 17
* 73 18
+ 2159 73
= 2160 1
+ 62 17
* 73 17
+ 2163 2072
+ 2164 73
= 2165 1
+ 61 17
+ 60 2167
+ 2072 73
+ 2163 2169
+ 2163 1
= 2170 2171
* 73 6
= 1 2173
mulS 17 1
law 2175
refl 2109
law 2177
subst 2174 2109 2167 2176 2178
refl 2168
law 2180
subst 2172 2167 2109 2179 2181
+ 2164 1
+ 2163 2074
= 2183 2184
* 95 73
+ 2186 5
+ 2187 1
+ 2186 8
= 2188 2189
all 2190
spec 23 60 111
spec 2191 61 2192
spec 2185 17 2193
subst 2166 2168 2110 2182 2194
= 2160 874
refl 2158
law 2197
subst 2196 59 62 111 2198
subst 2161 2162 2110 2195 2199
mulS 17 8
law 2201
subst 2157 2158 2110 2200 2202
= 2152 1083
addS 5 1
law 2205
refl 2108
law 2207
subst 2204 2107 9 2206 2208
subst 2153 2154 2110 2203 2209
intro 2210
gen 2211
mp 2113 2150 2212
gen 2213
gen 2214
mp 66 2105 2215
intro 2216
* 5 2106
* 2106 5
= 2218 2219
imp 56 2220
all 2221
= 687 42
ind 56
= 2116 1
* 0 5
= 1 2226
spec 43 1 111
refl 42
law 2229
subst 2227 42 0 2228 2230
mul0 1
law 2232
subst 2225 0 42 2231 2233
mp 2223 2224 2234
* 17 6
= 2236 1
+ 50 5
+ 60 17
= 2239 1
+ 55 5
* 6 17
= 1 2242
spec 53 1 111
spec 52 5 2244
refl 2219
law 2246
subst 2243 2219 2241 2245 2247
+ 1 17
= 2239 2249
refl 2238
law 2251
subst 2250 50 55 111 2252
subst 2240 2241 2219 2248 2253
mulS 5 1
law 2255
subst 2237 2238 2219 2254 2256
intro 2257
gen 2258
mp 2222 2235 2259
gen 2260
mp 58 2217 2261
intro 2262
* 6 2106
+ 2218 2106
= 2264 2265
imp 52 2266
all 2267
* 2106 0
+ 687 0
= 2269 2270
ind 52
* 6 0
= 2273 1
= 0 1
+ 2116 0
= 1 2276
add0 687
law 2278
refl 2270
law 2280
subst 2277 2270 687 2279 2281
= 1 2116
refl 687
law 2284
subst 2283 687 0 2233 2285
subst 2275 687 2270 2282 2286
mul0 2106
law 2288
subst 2274 0 2270 2287 2289
mp 2271 2272 2290
s 17
* 2292 6
= 2293 1
+ 49 6
* 2292 5
+ 2296 2292
= 2297 1
+ 51 6
+ 60 5
+ 2300 2292
= 2301 1
+ 51 5
s 2303
+ 2300 17
s 2305
= 2306 1
+ 2238 1
s 2308
+ 2239 5
s 2310
= 2311 1
+ 2238 2106
+ 2239 6
+ 1 6
= 2314 2315
= 1 2236
refl 2218
law 2318
subst 2317 2218 2238 2256 2319
refl 2313
law 2321
subst 2316 2238 2218 2320 2322
= 1 2314
addS 2238 1
law 2325
subst 2324 2313 2309 2326 2322
subst 2312 2313 2265 2323 2327
= 2306 2106
+ 2300 1
+ 2126 5
= 2330 2331
+ 2163 5
+ 2333 1
+ 2171 5
= 2334 2335
all 2336
spec 29 50 111
spec 2337 1 2338
spec 2332 5 2339
refl 2304
law 2341
subst 2329 2303 2308 2340 2342
subst 2307 2309 2265 2328 2343
addS 51 5
law 2345
subst 2302 2304 2265 2344 2346
+ 1 2292
= 2297 2348
refl 2295
law 2350
subst 2349 49 51 111 2351
subst 2298 2299 2265 2347 2352
mulS 6 1
law 2354
subst 2294 2295 2265 2353 2355
intro 2356
gen 2357
mp 2268 2291 2358
gen 2359
mp 54 2263 2360
intro 2361
* 5 45
= 2363 1
+ 687 1
+ 2116 5
= 2366 1
spec 3 1 111
= 2366 13
refl 2365
law 2370
subst 2369 687 0 2233 2371
subst 2367 2 1 2368 2372
mulS 1 0
law 2374
subst 2364 2365 1 2373 2375
gen 2376
mp 48 2362 2377
intro 2378
* 0 2106
= 2380 0
imp 43 2381
all 2382
* 0 0
= 2384 0
ind 43
mul0 0
law 2387
mp 2385 2386 2388
* 0 6
= 2390 1
+ 42 0
+ 2226 0
= 2393 1
add0 42
law 2395
subst 2394 42 0 111 2396
mulS 0 1
law 2398
subst 2391 2392 0 2397 2399
intro 2400
gen 2401
mp 2383 2389 2402
mp 44 2379 2403
intro 2404
+ 17 2106
= 2406 2107
imp 2407 37
imp 38 2408
all 2409
= 2120 2114
= 5 1
imp 2411 2412
ind 38
= 17 1
+ 17 0
= 2416 1
subst 2417 2114 1 2145 111
= 1 2416
add0 5
law 2420
refl 2120
law 2422
subst 2419 2120 5 2421 2423
subst 2415 2120 1 2418 2424
intro 2425
mp 2413 2414 2426
s 25
= 2428 9
inj 25 8
law 2430
+ 73 5
s 2432
= 2433 1
+ 73 6
= 2435 1
subst 2436 2107 9 2206 111
= 1 2435
addS 17 1
law 2439
refl 2406
law 2441
subst 2438 2406 2428 2440 2442
subst 2434 2406 9 2437 2443
mp 2429 2431 2444
mp 36 111 2445
intro 2446
intro 2447
gen 2448
mp 2410 2427 2449
gen 2450
gen 2451
mp 41 2405 2452
intro 2453
+ 73 18
= 2455 1
+ 2059 5
= 2457 1
+ 5 17
+ 2459 1
+ 17 73
+ 2461 1
+ 17 295
= 2462 2463
+ 2432 1
+ 73 8
= 2465 2466
all 2467
spec 23 5 111
spec 2468 17 2469
spec 2464 1 2470
= 2457 13
spec 875 5 876
refl 19
law 2474
subst 2472 18 2459 2473 2475
subst 2458 2460 31 2471 2476
= 1 2457
+ 2059 1
+ 73 25
= 2479 2480
spec 808 5 809
spec 2481 1 2482
subst 2478 19 20 2483 2475
subst 2456 19 31 2477 2484
gen 2485
gen 2486
gen 2487
mp 35 2454 2488
intro 2489
+ 17 13
+ 2432 17
= 1 2492
spec 808 1 809
spec 2467 5 2494
refl 26
law 2496
subst 2493 26 2491 2495 2497
= 2455 295
= 25 2249
spec 15 5 111
spec 2500 1 2501
refl 20
law 2503
subst 2499 8 13 2502 2504
subst 2456 2491 26 2498 2505
subst 2458 20 26 2506 2483
gen 2507
gen 2508
gen 2509
mp 30 2490 2510
intro 2511
+ 18 2106
+ 17 2107
= 2513 2514
imp 21 2515
all 2516
+ 8 0
+ 5 2114
= 2518 2519
ind 21
+ 18 0
= 2522 1
= 18 25
= 1 2120
refl 2114
law 2526
subst 2525 2114 1 2145 2527
refl 8
law 2529
subst 2524 1 2114 2528 2530
add0 8
law 2532
subst 2523 8 2519 2531 2533
mp 2520 2521 2534
+ 2059 6
= 2536 1
s 19
s 2457
= 2539 1
s 20
s 2455
= 2542 1
+ 17 9
+ 73 2155
= 2545 295
= 1 2151
refl 2107
law 2548
subst 2547 2107 9 2206 2549
refl 2544
law 2551
subst 2546 9 2107 2550 2552
= 1 2545
addS 17 8
law 2555
subst 2554 2544 2541 2556 2552
subst 2543 2544 2514 2553 2557
= 2539 2106
refl 2538
law 2560
subst 2559 19 20 111 2561
subst 2540 2541 2514 2558 2562
addS 18 1
law 2564
subst 2537 2538 2514 2563 2565
intro 2566
gen 2567
mp 2517 2535 2568
gen 2569
gen 2570
mp 24 2512 2571
intro 2572
+ 2106 5
= 2107 2574
imp 14 2575
all 2576
= 2114 2
ind 14
= 2120 1
+ 0 5
= 1 2581
refl 2
law 2583
subst 2582 2 1 2368 2584
subst 2580 1 2 2585 2145
mp 2578 2579 2586
= 2151 1
= 2155 1
s 13
+ 6 17
= 1 2591
spec 11 1 111
spec 10 5 2593
refl 2574
law 2595
subst 2592 2574 2590 2594 2596
= 2155 2106
refl 9
law 2599
subst 2598 8 13 111 2600
subst 2589 2590 2574 2597 2601
subst 2588 9 2574 2602 2206
intro 2603
gen 2604
mp 2577 2587 2605
gen 2606
mp 16 2573 2607
intro 2608
+ 6 2106
s 2107
= 2610 2611
imp 10 2612
all 2613
+ 2106 0
s 2114
= 2615 2616
ind 10
+ 6 0
= 2619 1
= 6 2106
refl 2106
law 2622
subst 2621 1 2114 2528 2623
add0 2106
law 2625
subst 2620 2106 2616 2624 2626
mp 2617 2618 2627
+ 2292 6
= 2629 1
s 7
+ 2292 5
s 2632
= 2633 1
s 9
s 2155
= 2636 2106
refl 2635
law 2638
subst 2637 9 2107 2550 2639
= 2633 2106
refl 2631
law 2642
subst 2641 7 9 111 2643
subst 2634 2635 2611 2640 2644
addS 6 1
law 2646
subst 2630 2631 2611 2645 2647
intro 2648
gen 2649
mp 2614 2628 2650
gen 2651
mp 12 2609 2652
intro 2653
+ 0 2106
= 2655 2106
imp 3 2656
all 2657
+ 0 0
= 2659 0
ind 3
add0 0
law 2662
mp 2660 2661 2663
+ 0 6
= 2665 1
s 2
s 2581
= 2668 2106
refl 2667
law 2670
subst 2669 2 1 111 2671
addS 0 1
law 2673
subst 2666 2667 2106 2672 2674
intro 2675
gen 2676
mp 2658 2664 2677
mp 4 2654 2678"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + ((n3 + n5) + ((n1 * n6) + (n0 * n7)))) = (n3 + ((n2 + n4) + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (0 + ((n1 * n6) + (n0 * n7)))) = (n5 + (0 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (0 + ((n1 * n6) + (n0 * n7)))) = (n5 + (0 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + ((n3 + n5) + ((n1 * n6) + (n0 * n7)))) = (n3 + ((n2 + n4) + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + ((n3 + n5) + ((n1 * n6) + (n0 * n7)))) = (n3 + ((n2 + n4) + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (0 + ((n1 * n6) + (n0 * n7)))) = (n5 + (0 + ((n0 * n6) + (n1 * n7)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (0 + ((n1 * n6) + (n0 * n7)))) = (n5 + (0 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + ((n3 + n5) + ((n1 * n6) + (n0 * n7)))) = (n3 + ((n2 + n4) + ((n0 * n6) + (n1 * n7))))))))))))))) :=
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
