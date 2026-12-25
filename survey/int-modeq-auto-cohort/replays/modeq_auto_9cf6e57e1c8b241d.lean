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
v n5
v n9
* 1 2
v n4
v n8
* 4 5
+ 3 6
+ 0 7
v n2
v n1
* 5 10
v n0
* 2 12
+ 11 13
+ 9 14
+ 8 15
v n6
* 4 2
* 1 5
+ 18 19
+ 17 20
v n3
* 2 10
* 5 12
+ 23 24
+ 22 25
+ 21 26
= 16 27
bot
imp 28 29
all 30
imp 31 29
imp 32 29
all 33
imp 34 29
+ 0 15
+ 17 26
= 36 37
imp 38 29
all 39
imp 40 29
imp 41 29
all 42
imp 43 29
imp 35 44
imp 44 35
imp 46 29
imp 45 47
imp 48 29
all 49
all 50
all 51
all 52
all 53
all 54
all 55
all 56"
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
v n8
* 74 5
v n9
* 76 1
+ 75 77
+ 17 78
+ 73 79
v n6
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
v n5
* 96 76
v n4
* 98 74
+ 97 99
+ 73 100
+ 101 79
* 98 76
* 96 74
+ 103 104
+ 81 105
+ 106 86
= 102 107
imp 108 89
all 109
imp 110 89
imp 111 89
all 112
imp 113 89
imp 95 114
imp 114 95
hyp
v n10
* 118 1
+ 83 119
+ 82 120
+ 74 121
* 118 5
+ 123 77
+ 98 124
+ 73 125
= 122 126
imp 127 89
all 128
imp 129 89
imp 130 89
all 131
imp 132 89
v n11
* 134 1
+ 123 135
+ 98 136
+ 76 137
* 134 5
+ 139 119
+ 96 140
+ 74 141
= 138 142
imp 143 89
all 144
imp 145 89
imp 146 89
all 147
imp 148 89
+ 96 17
* 76 150
+ 151 119
+ 82 152
+ 74 153
* 118 150
+ 155 77
+ 98 156
+ 73 157
= 154 158
imp 159 89
all 160
imp 161 89
+ 98 5
spec 147 163 117
* 74 163
+ 96 1
* 76 166
+ 165 167
+ 17 168
+ 73 169
* 76 163
* 74 166
+ 171 172
+ 82 173
+ 81 174
= 170 175
spec 160 166 117
* 102 45
* 107 0
+ 178 179
* 107 45
* 102 0
+ 181 182
= 180 183
+ 170 183
+ 175 183
= 185 186
+ 81 5
* 118 188
+ 151 189
+ 82 190
+ 74 191
+ 192 1
* 76 188
+ 155 194
+ 98 195
+ 73 196
+ 197 1
= 193 198
= 192 197
imp 199 200
+ 81 82
* 118 202
+ 73 17
* 134 204
+ 203 205
+ 98 206
+ 76 207
+ 208 1
= 209 8
= 208 5
imp 210 211
all 212
spec 40 170 117
spec 213 175 214
spec 201 183 215
mp 187 216 117
intro 217
* 96 118
* 81 76
+ 219 220
+ 73 221
* 118 17
+ 223 83
+ 98 224
+ 222 225
* 226 45
* 81 118
+ 228 97
+ 74 229
* 76 17
+ 231 123
+ 82 232
+ 230 233
* 234 0
+ 227 235
+ 192 236
= 237 1
+ 175 180
+ 197 236
= 198 240
* 234 45
* 226 0
+ 242 243
= 1 244
refl 180
law 246
subst 245 180 183 117 247
refl 186
law 249
subst 241 183 180 248 250
* 1 74
* 1 76
* 5 74
* 5 76
+ 81 73
+ 97 256
+ 104 257
+ 103 258
+ 99 259
+ 82 260
+ 17 261
+ 255 262
+ 254 263
+ 253 264
+ 252 265
+ 197 244
= 1 267
= 267 1
+ 104 81
+ 103 270
+ 82 271
+ 255 272
+ 252 273
+ 97 73
+ 99 275
+ 17 276
+ 254 277
+ 253 278
+ 274 279
* 17 118
+ 220 73
+ 219 282
+ 98 283
+ 281 284
+ 255 285
* 5 118
* 17 76
+ 228 74
+ 97 289
+ 82 290
+ 288 291
+ 287 292
+ 286 293
= 294 1
+ 273 279
+ 252 296
+ 285 293
+ 255 298
+ 255 1
= 299 300
= 298 1
+ 254 262
+ 253 303
+ 255 304
+ 73 74
+ 228 306
+ 220 307
+ 219 308
+ 97 309
+ 98 310
+ 82 311
+ 288 312
+ 287 313
+ 281 314
= 315 1
+ 255 303
+ 253 317
+ 281 313
+ 287 319
+ 287 1
= 320 321
+ 288 1
+ 281 323
+ 281 1
+ 288 325
= 324 326
* 82 134
+ 328 8
+ 328 1
+ 5 330
= 329 331
all 332
spec 34 255 117
spec 333 254 334
spec 327 262 335
refl 318
law 337
subst 322 317 264 336 338
+ 281 321
+ 287 325
= 340 341
spec 333 253 334
spec 342 303 343
subst 316 318 265 339 344
+ 272 279
+ 255 346
+ 284 293
+ 281 348
= 349 325
= 348 1
+ 17 260
+ 254 352
+ 253 353
+ 82 354
+ 82 310
+ 288 356
+ 287 357
+ 98 358
= 359 1
+ 82 353
+ 253 361
+ 98 357
+ 287 363
= 364 321
= 363 1
+ 82 352
+ 254 367
+ 98 356
+ 288 369
= 370 323
+ 82 1
+ 98 372
+ 98 1
+ 82 374
= 373 375
+ 96 8
+ 5 166
= 377 378
all 379
spec 34 82 117
spec 380 17 381
spec 376 260 382
refl 368
law 384
subst 371 367 262 383 385
+ 98 323
+ 288 374
= 387 388
spec 380 254 381
spec 389 352 390
subst 366 368 303 386 391
refl 362
law 393
subst 365 361 303 392 394
+ 98 321
+ 287 374
= 396 397
spec 380 253 381
spec 398 353 399
subst 360 362 304 395 400
+ 271 279
+ 82 402
+ 283 293
+ 98 404
= 405 374
= 404 1
+ 99 258
+ 17 408
+ 254 409
+ 253 410
+ 103 411
+ 97 308
+ 82 413
+ 288 414
+ 287 415
+ 219 416
= 417 1
+ 103 410
+ 253 419
+ 219 415
+ 287 421
= 422 321
= 421 1
+ 103 409
+ 254 425
+ 219 414
+ 288 427
= 428 323
= 427 1
+ 103 408
+ 17 431
+ 219 413
+ 82 433
= 434 372
+ 97 1
+ 219 436
+ 219 1
+ 97 438
= 437 439
* 81 134
+ 441 8
+ 441 1
+ 5 443
= 442 444
all 445
spec 34 103 117
spec 446 99 447
spec 440 258 448
refl 432
law 450
subst 435 431 260 449 451
+ 219 372
+ 82 438
= 453 454
spec 446 17 447
spec 455 408 456
subst 430 432 352 452 457
refl 426
law 459
subst 429 425 352 458 460
+ 219 323
+ 288 438
= 462 463
spec 446 254 447
spec 464 409 465
subst 424 426 353 461 466
refl 420
law 468
subst 423 419 353 467 469
+ 219 321
+ 287 438
= 471 472
spec 446 253 447
spec 473 410 474
subst 418 420 354 470 475
+ 270 279
+ 103 477
+ 282 293
+ 219 479
= 480 438
= 479 1
+ 99 257
+ 17 483
+ 254 484
+ 253 485
+ 104 486
+ 97 307
+ 82 488
+ 288 489
+ 287 490
+ 220 491
= 492 1
+ 104 485
+ 253 494
+ 220 490
+ 287 496
= 497 321
= 496 1
+ 104 484
+ 254 500
+ 220 489
+ 288 502
= 503 323
= 502 1
+ 104 483
+ 17 506
+ 220 488
+ 82 508
= 509 372
+ 220 436
+ 220 1
+ 97 512
= 511 513
* 73 118
+ 515 8
+ 515 1
+ 5 517
= 516 518
all 519
spec 34 104 117
spec 520 99 521
spec 514 257 522
refl 507
law 524
subst 510 506 408 523 525
+ 220 372
+ 82 512
= 527 528
spec 520 17 521
spec 529 483 530
subst 505 507 409 526 531
refl 501
law 533
subst 504 500 409 532 534
+ 220 323
+ 288 512
= 536 537
spec 520 254 521
spec 538 484 539
subst 499 501 410 535 540
refl 495
law 542
subst 498 494 410 541 543
+ 220 321
+ 287 512
= 545 546
spec 520 253 521
spec 547 485 548
subst 493 495 411 544 549
+ 81 279
+ 104 551
+ 73 293
+ 220 553
= 554 512
= 553 1
+ 81 278
+ 253 557
+ 73 292
+ 287 559
= 560 321
= 559 1
+ 81 277
+ 254 563
+ 73 291
+ 288 565
= 566 323
= 565 1
+ 81 276
+ 17 569
+ 73 290
+ 82 571
= 572 372
= 571 1
+ 81 275
+ 99 575
+ 73 289
+ 97 577
= 578 436
+ 228 1
+ 73 580
+ 73 1
+ 228 582
= 581 583
+ 74 8
+ 74 1
+ 5 586
= 585 587
all 588
spec 34 81 117
spec 589 97 590
spec 584 73 591
refl 576
law 593
subst 579 575 257 592 594
+ 73 436
+ 97 582
= 596 597
spec 589 99 590
spec 598 275 599
subst 574 576 483 595 600
refl 570
law 602
subst 573 569 483 601 603
+ 73 372
+ 82 582
= 605 606
spec 589 17 590
spec 607 276 608
subst 568 570 484 604 609
refl 564
law 611
subst 567 563 484 610 612
+ 73 323
+ 288 582
= 614 615
spec 589 254 590
spec 616 277 617
subst 562 564 485 613 618
refl 558
law 620
subst 561 557 485 619 621
+ 73 321
+ 287 582
= 623 624
spec 589 253 590
spec 625 278 626
subst 556 558 486 622 627
refl 552
law 629
subst 555 551 486 628 630
+ 282 1
+ 220 582
= 632 633
+ 515 5
+ 635 1
= 636 516
all 637
spec 23 104 117
spec 638 81 639
spec 634 279 640
subst 482 552 487 631 641
subst 482 487 411 550 642
refl 478
law 644
subst 481 477 411 643 645
+ 283 1
+ 219 632
= 647 648
+ 441 5
+ 650 1
= 651 442
all 652
spec 23 103 117
spec 653 270 654
spec 649 279 655
subst 407 478 412 646 656
subst 407 412 354 476 657
refl 403
law 659
subst 406 402 354 658 660
+ 284 1
+ 98 647
= 662 663
+ 96 5
+ 665 1
= 666 377
all 667
spec 23 82 117
spec 668 271 669
spec 664 279 670
subst 351 403 355 661 671
subst 351 355 304 401 672
refl 347
law 674
subst 350 346 304 673 675
+ 285 1
+ 281 662
= 677 678
+ 328 5
+ 680 1
= 681 329
all 682
spec 23 255 117
spec 683 272 684
spec 679 279 685
subst 302 347 305 676 686
subst 302 305 265 345 687
refl 297
law 689
subst 301 296 265 688 690
+ 286 1
+ 255 677
= 692 693
+ 281 5
+ 695 1
+ 281 8
= 696 697
all 698
spec 23 252 117
spec 699 273 700
spec 694 279 701
subst 295 297 266 691 702
+ 274 180
+ 286 244
= 705 692
= 244 1
+ 279 0
add0 279
law 709
+ 279 179
+ 293 243
+ 293 1
= 712 713
= 243 1
* 274 0
mul0 274
law 717
* 1 0
= 243 719
= 226 1
+ 255 82
+ 252 722
+ 271 723
+ 281 98
+ 255 725
+ 283 726
= 727 1
+ 82 270
+ 255 729
+ 252 730
+ 103 731
+ 98 282
+ 281 733
+ 255 734
+ 219 735
= 736 1
+ 103 730
+ 252 738
+ 219 734
+ 255 740
= 741 300
= 740 1
+ 103 729
+ 255 744
+ 219 733
+ 281 746
= 747 325
+ 219 374
+ 98 438
= 749 750
spec 446 82 447
spec 751 270 752
refl 745
law 754
subst 748 744 272 753 755
+ 219 325
+ 281 438
= 757 758
spec 446 255 447
spec 759 729 760
subst 743 745 273 756 761
refl 739
law 763
subst 742 738 273 762 764
+ 219 300
+ 255 438
= 766 767
spec 446 252 447
spec 768 730 769
subst 737 739 274 765 770
+ 270 723
+ 103 772
+ 282 726
+ 219 774
= 775 438
= 774 1
+ 82 81
+ 255 778
+ 252 779
+ 104 780
+ 98 73
+ 281 782
+ 255 783
+ 220 784
= 785 1
+ 104 779
+ 252 787
+ 220 783
+ 255 789
= 790 300
= 789 1
+ 104 778
+ 255 793
+ 220 782
+ 281 795
= 796 325
+ 220 374
+ 98 512
= 798 799
spec 520 82 521
spec 800 81 801
refl 794
law 803
subst 797 793 729 802 804
+ 220 325
+ 281 512
= 806 807
spec 520 255 521
spec 808 778 809
subst 792 794 730 805 810
refl 788
law 812
subst 791 787 730 811 813
+ 220 300
+ 255 512
= 815 816
spec 520 252 521
spec 817 779 818
subst 786 788 731 814 819
+ 81 723
+ 104 821
+ 73 726
+ 220 823
= 824 512
= 823 1
+ 81 722
+ 252 827
+ 73 725
+ 255 829
= 830 300
= 829 1
+ 255 202
+ 73 98
+ 281 834
= 835 325
+ 1 73
= 582 837
spec 15 81 117
spec 838 82 839
refl 833
law 841
subst 836 202 778 840 842
+ 73 325
+ 281 582
= 844 845
spec 589 255 590
spec 846 82 847
subst 832 833 779 843 848
refl 828
law 850
subst 831 827 779 849 851
+ 73 300
+ 255 582
= 853 854
spec 589 252 590
spec 855 722 856
subst 826 828 780 852 857
refl 822
law 859
subst 825 821 780 858 860
spec 634 723 640
subst 777 822 781 861 862
subst 777 781 731 820 863
refl 773
law 865
subst 776 772 731 864 866
spec 649 723 655
subst 728 773 732 867 868
subst 728 732 274 771 869
+ 271 86
+ 283 225
= 872 647
= 225 1
+ 252 255
+ 82 875
+ 255 281
+ 98 877
= 878 1
+ 82 255
+ 252 880
+ 98 281
+ 255 882
= 883 300
+ 1 98
= 374 885
spec 15 82 117
spec 886 255 887
refl 881
law 889
subst 884 880 722 888 890
+ 98 300
+ 255 374
= 892 893
spec 380 252 381
spec 894 255 895
subst 879 881 723 891 896
= 225 374
= 224 1
+ 255 252
+ 1 281
= 325 901
spec 15 255 117
spec 902 252 903
+ 255 84
+ 281 83
= 906 325
= 77 253
spec 57 74 117
spec 908 1 909
refl 905
law 911
subst 907 84 252 910 912
+ 1 83
= 224 914
* 1 118
= 119 916
spec 57 76 117
spec 917 5 918
refl 85
law 920
subst 915 83 255 919 921
subst 899 905 900 913 922
subst 899 900 875 904 923
refl 86
law 925
subst 898 85 875 924 926
subst 874 876 723 897 927
refl 871
law 929
subst 873 86 723 928 930
+ 1 225
= 226 932
= 222 1
+ 81 104
+ 103 935
+ 73 220
+ 219 937
= 938 438
spec 838 104 839
refl 936
law 941
subst 939 935 270 940 942
+ 73 438
+ 219 582
= 944 945
spec 589 103 590
spec 946 104 947
subst 934 936 271 943 948
refl 107
law 950
subst 933 106 271 949 951
subst 721 871 724 931 952
subst 721 724 274 870 953
refl 179
law 955
subst 720 107 274 954 956
subst 715 716 0 718 957
refl 711
law 959
subst 714 179 0 958 960
+ 1 243
= 244 962
= 242 1
* 279 45
* 293 45
= 966 1
* 253 45
* 278 45
+ 968 969
* 287 45
* 292 45
+ 971 972
= 973 1
+ 253 969
+ 287 972
= 976 321
= 972 1
* 254 45
* 277 45
+ 979 980
* 288 45
* 291 45
+ 982 983
= 984 1
+ 254 980
+ 288 983
= 987 323
= 983 1
* 17 45
* 276 45
+ 990 991
* 82 45
* 290 45
+ 993 994
= 995 1
+ 17 991
+ 82 994
= 998 372
= 994 1
* 99 45
* 275 45
+ 1001 1002
* 97 45
* 289 45
+ 1004 1005
= 1006 1
+ 99 1002
+ 97 1005
= 1009 436
= 1005 1
* 73 45
+ 1004 1012
* 228 45
* 74 45
+ 1014 1015
= 1016 1
+ 97 1012
+ 228 1015
= 1019 580
spec 47 73 117
refl 1018
law 1022
subst 1020 1012 73 1021 1023
+ 1 1015
= 1016 1025
spec 47 97 117
refl 1013
law 1028
subst 1026 1004 97 1027 1029
subst 1017 1018 275 1024 1030
* 289 1
* 228 1
+ 1033 84
= 1032 1034
* 73 134
+ 1036 5
* 1037 1
* 1036 1
+ 1039 50
= 1038 1040
all 1041
spec 71 97 117
spec 1042 73 1043
spec 1035 45 1044
subst 1011 1013 275 1031 1045
refl 1008
law 1047
subst 1010 1002 275 1046 1048
+ 1 1005
= 1006 1050
spec 47 99 117
refl 1003
law 1053
subst 1051 1001 99 1052 1054
subst 1007 1008 276 1049 1055
* 290 1
* 97 1
+ 1058 1032
= 1057 1059
+ 228 5
* 1061 1
+ 1033 50
= 1062 1063
all 1064
spec 71 99 117
spec 1065 275 1066
spec 1060 45 1067
subst 1000 1003 276 1056 1068
refl 997
law 1070
subst 999 991 276 1069 1071
+ 1 994
= 995 1073
spec 47 17 117
refl 992
law 1076
subst 1074 990 17 1075 1077
subst 996 997 277 1072 1078
* 291 1
* 82 1
+ 1081 1057
= 1080 1082
* 163 1
* 98 1
+ 1085 50
= 1084 1086
all 1087
spec 71 17 117
spec 1088 276 1089
spec 1083 45 1090
subst 989 992 277 1079 1091
refl 986
law 1093
subst 988 980 277 1092 1094
+ 1 983
= 984 1096
spec 47 254 117
refl 981
law 1099
subst 1097 979 254 1098 1100
subst 985 986 278 1095 1101
* 292 1
* 288 1
+ 1104 1080
= 1103 1105
* 82 118
+ 1107 5
* 1108 1
* 1107 1
+ 1110 50
= 1109 1111
all 1112
spec 71 254 117
spec 1113 277 1114
spec 1106 45 1115
subst 978 981 278 1102 1116
refl 975
law 1118
subst 977 969 278 1117 1119
+ 1 972
= 973 1121
spec 47 253 117
refl 970
law 1124
subst 1122 968 253 1123 1125
subst 974 975 279 1120 1126
* 293 1
* 287 1
+ 1129 1103
= 1128 1130
* 17 134
+ 1132 5
* 1133 1
* 1132 1
+ 1135 50
= 1134 1136
all 1137
spec 71 253 117
spec 1138 278 1139
spec 1131 45 1140
subst 967 970 279 1127 1141
= 242 46
= 234 1
+ 254 17
+ 253 1145
+ 276 1146
+ 288 82
+ 287 1148
+ 290 1149
= 1150 1
+ 17 275
+ 254 1152
+ 253 1153
+ 99 1154
+ 82 289
+ 288 1156
+ 287 1157
+ 97 1158
= 1159 1
+ 99 1153
+ 253 1161
+ 97 1157
+ 287 1163
= 1164 321
= 1163 1
+ 99 1152
+ 254 1167
+ 97 1156
+ 288 1169
= 1170 323
+ 97 372
+ 82 436
= 1172 1173
+ 228 8
+ 5 580
= 1175 1176
all 1177
spec 34 99 117
spec 1178 17 1179
spec 1174 275 1180
refl 1168
law 1182
subst 1171 1167 277 1181 1183
+ 97 323
+ 288 436
= 1185 1186
spec 1178 254 1179
spec 1187 1152 1188
subst 1166 1168 278 1184 1189
refl 1162
law 1191
subst 1165 1161 278 1190 1192
+ 97 321
+ 287 436
= 1194 1195
spec 1178 253 1179
spec 1196 1153 1197
subst 1160 1162 279 1193 1198
+ 275 1146
+ 99 1200
+ 289 1149
+ 97 1202
= 1203 436
= 1202 1
+ 17 73
+ 254 1206
+ 253 1207
+ 97 1208
+ 82 74
+ 288 1210
+ 287 1211
+ 228 1212
= 1213 1
+ 97 1207
+ 253 1215
+ 228 1211
+ 287 1217
= 1218 321
= 1217 1
+ 97 1206
+ 254 1221
+ 228 1210
+ 288 1223
= 1224 323
+ 228 372
+ 82 580
= 1226 1227
+ 1036 8
+ 1036 1
+ 5 1230
= 1229 1231
all 1232
spec 34 97 117
spec 1233 17 1234
spec 1228 73 1235
refl 1222
law 1237
subst 1225 1221 1152 1236 1238
+ 228 323
+ 288 580
= 1240 1241
spec 1233 254 1234
spec 1242 1206 1243
subst 1220 1222 1153 1239 1244
refl 1216
law 1246
subst 1219 1215 1153 1245 1247
+ 228 321
+ 287 580
= 1249 1250
spec 1233 253 1234
spec 1251 1207 1252
subst 1214 1216 1154 1248 1253
+ 73 1146
+ 97 1255
+ 74 1149
+ 228 1257
= 1258 580
= 1257 1
+ 73 1145
+ 253 1261
+ 74 1148
+ 287 1263
= 1264 321
= 1263 1
+ 254 204
+ 74 82
+ 288 1268
= 1269 323
+ 1 74
= 586 1271
spec 15 73 117
spec 1272 17 1273
refl 1267
law 1275
subst 1270 204 1206 1274 1276
+ 74 323
+ 288 586
= 1278 1279
+ 76 8
+ 76 1
+ 5 1282
= 1281 1283
all 1284
spec 34 73 117
spec 1285 254 1286
spec 1280 17 1287
subst 1266 1267 1207 1277 1288
refl 1262
law 1290
subst 1265 1261 1207 1289 1291
+ 74 321
+ 287 586
= 1293 1294
spec 1285 253 1286
spec 1295 1145 1296
subst 1260 1262 1208 1292 1297
refl 1256
law 1299
subst 1259 1255 1208 1298 1300
+ 289 1
+ 228 586
= 1302 1303
+ 1037 1
= 1305 1229
all 1306
spec 23 97 117
spec 1307 73 1308
spec 1304 1146 1309
subst 1205 1256 1209 1301 1310
subst 1205 1209 1154 1254 1311
refl 1201
law 1313
subst 1204 1200 1154 1312 1314
+ 290 1
+ 97 1302
= 1316 1317
+ 1061 1
= 1319 1175
all 1320
spec 23 99 117
spec 1321 275 1322
spec 1318 1146 1323
subst 1151 1201 1155 1315 1324
subst 1151 1155 279 1199 1325
+ 276 79
+ 290 233
= 1328 1316
= 233 1
+ 253 254
+ 17 1331
+ 287 288
+ 82 1333
= 1334 1
+ 17 254
+ 253 1336
+ 82 288
+ 287 1338
= 1339 321
+ 1 82
= 372 1341
spec 15 17 117
spec 1342 254 1343
refl 1337
law 1345
subst 1340 1336 1145 1344 1346
+ 82 321
+ 287 372
= 1348 1349
+ 98 8
+ 5 374
= 1351 1352
all 1353
spec 34 17 117
spec 1354 253 1355
spec 1350 254 1356
subst 1335 1337 1146 1347 1357
= 233 372
= 232 1
+ 254 253
+ 1 288
= 323 1362
spec 15 254 117
spec 1363 253 1364
+ 254 77
+ 288 123
= 1367 323
spec 917 1 918
refl 1366
law 1370
subst 1368 77 253 1369 1371
+ 1 123
= 232 1373
spec 908 5 909
refl 78
law 1376
subst 1374 75 254 1375 1377
subst 1360 1366 1361 1372 1378
subst 1360 1361 1331 1365 1379
refl 79
law 1381
subst 1359 78 1331 1380 1382
subst 1330 1332 1146 1358 1383
refl 1327
law 1385
subst 1329 79 1146 1384 1386
+ 1 233
= 234 1388
= 230 1
+ 99 97
+ 73 1391
+ 97 228
+ 74 1393
= 1394 1
+ 73 97
+ 99 1396
+ 74 228
+ 97 1398
= 1399 436
spec 1272 97 1273
refl 1397
law 1402
subst 1400 1396 275 1401 1403
+ 74 436
+ 97 586
= 1405 1406
spec 1285 99 1286
spec 1407 97 1408
subst 1395 1397 276 1404 1409
= 230 586
+ 1 228
= 580 1412
spec 15 97 117
spec 1413 99 1414
refl 101
law 1416
subst 1411 100 1391 1415 1417
subst 1390 1392 276 1410 1418
refl 102
law 1420
subst 1389 101 276 1419 1421
subst 1144 1327 1147 1387 1422
subst 1144 1147 279 1326 1423
refl 178
law 1425
subst 1143 102 279 1424 1426
subst 964 965 279 1142 1427
subst 963 178 279 1428 247
subst 707 711 708 961 1429
subst 707 708 279 710 1430
refl 704
law 1432
subst 706 180 279 1431 1433
+ 1 244
= 267 1435
= 197 1
+ 82 105
+ 255 1438
+ 252 1439
+ 81 1440
+ 98 221
+ 281 1442
+ 255 1443
+ 73 1444
= 1445 1
+ 81 1439
+ 252 1447
+ 73 1443
+ 255 1449
= 1450 300
= 1449 1
+ 81 1438
+ 255 1453
+ 73 1442
+ 281 1455
= 1456 325
= 1455 1
+ 82 106
+ 98 222
= 1460 374
refl 1459
law 1462
subst 1461 106 271 949 1463
+ 73 374
+ 98 582
= 1465 1466
spec 589 82 590
spec 1467 105 1468
subst 1458 1459 272 1464 1469
refl 1454
law 1471
subst 1457 1453 272 1470 1472
spec 846 1438 847
subst 1452 1454 273 1473 1474
refl 1448
law 1476
subst 1451 1447 273 1475 1477
spec 855 1439 856
subst 1446 1448 274 1478 1479
= 197 582
= 196 1
+ 255 105
+ 252 1483
+ 82 1484
+ 281 221
+ 255 1486
+ 98 1487
= 1488 1
+ 82 1483
+ 252 1490
+ 98 1486
+ 255 1492
= 1493 300
+ 98 325
+ 281 374
= 1495 1496
spec 380 255 381
spec 1497 105 1498
refl 1491
law 1500
subst 1494 1490 1439 1499 1501
spec 894 1483 895
subst 1489 1491 1440 1502 1503
= 196 374
= 195 1
+ 255 103
+ 252 104
+ 1507 1508
+ 281 219
+ 255 220
+ 1510 1511
= 1512 1
+ 252 105
+ 255 1514
+ 281 300
+ 255 325
= 1516 1517
spec 333 252 334
spec 1518 105 1519
+ 103 1508
+ 255 1521
+ 219 1511
+ 281 1523
= 1524 325
spec 768 104 769
refl 1522
law 1527
subst 1525 1521 1514 1526 1528
+ 1510 1
= 1530 758
spec 683 103 684
spec 1531 1508 1532
subst 1513 1522 1515 1529 1533
subst 1513 1515 1484 1520 1534
+ 1507 172
+ 1510 194
= 1537 1530
= 194 1
+ 1 96
* 74 1540
+ 5 81
* 76 1542
= 1543 1
* 74 96
+ 84 1545
* 76 81
+ 83 1547
= 1548 1
+ 252 1545
+ 255 1547
= 1551 300
spec 908 96 909
refl 1550
law 1554
subst 1552 1545 104 1553 1555
+ 1 1547
= 1548 1557
refl 1546
law 1559
subst 1558 84 252 910 1560
subst 1549 1550 1508 1556 1561
* 76 8
+ 83 77
= 1563 1564
* 118 8
+ 123 119
= 1566 1567
all 1568
spec 65 74 117
spec 1569 1 1570
spec 1565 96 1571
subst 1544 1546 1508 1562 1572
= 194 77
+ 81 1
+ 1 81
= 1575 1576
spec 15 96 117
spec 1577 1 1578
refl 172
law 1580
subst 1574 166 1540 1579 1581
subst 1539 1541 1508 1573 1582
refl 1536
law 1584
subst 1538 172 1508 1583 1585
+ 1 194
= 195 1587
= 155 1
+ 5 98
* 76 1590
+ 17 96
* 118 1592
= 1593 1
* 76 98
+ 83 1595
* 118 96
+ 223 1597
= 1598 1
+ 255 1595
+ 281 1597
= 1601 325
spec 917 98 918
refl 1600
law 1604
subst 1602 1595 103 1603 1605
+ 1 1597
= 1598 1607
refl 1596
law 1609
subst 1608 83 255 919 1610
subst 1599 1600 1507 1606 1611
* 118 25
+ 223 119
= 1613 1614
* 134 8
+ 139 135
= 1616 1617
all 1618
spec 65 76 117
spec 1619 5 1620
spec 1615 98 1621
subst 1594 1596 1507 1612 1622
= 155 119
= 166 1540
spec 15 98 117
spec 1625 5 1626
refl 171
law 1628
subst 1624 163 1590 1627 1629
subst 1589 1591 1507 1623 1630
refl 173
law 1632
subst 1588 171 1507 1631 1633
subst 1506 1536 1509 1586 1634
subst 1506 1509 1484 1535 1635
refl 174
law 1637
subst 1505 173 1484 1636 1638
subst 1482 1485 1440 1504 1639
refl 175
law 1641
subst 1481 174 1440 1640 1642
subst 1437 1441 274 1480 1643
refl 239
law 1645
subst 1436 175 274 1644 1646
subst 269 704 280 1434 1647
subst 269 280 266 703 1648
subst 268 239 266 1649 1646
+ 279 274
+ 293 286
= 1652 1
+ 252 264
+ 253 1654
+ 287 300
+ 255 321
= 1656 1657
+ 1132 8
+ 1132 1
+ 5 1660
= 1659 1661
all 1662
spec 34 253 117
spec 1663 252 1664
spec 1658 264 1665
+ 278 274
+ 253 1667
+ 292 286
+ 287 1669
= 1670 321
= 1669 1
+ 252 263
+ 254 1673
+ 288 300
+ 255 323
= 1675 1676
+ 1107 8
+ 1107 1
+ 5 1679
= 1678 1680
all 1681
spec 34 254 117
spec 1682 252 1683
spec 1677 263 1684
+ 277 274
+ 254 1686
+ 291 286
+ 288 1688
= 1689 323
= 1688 1
+ 255 261
+ 252 1692
+ 17 1693
+ 281 311
+ 255 1695
+ 82 1696
= 1697 1
+ 17 1692
+ 252 1699
+ 82 1695
+ 255 1701
= 1702 300
+ 82 325
+ 281 372
= 1704 1705
spec 1354 255 1355
spec 1706 261 1707
refl 1700
law 1709
subst 1703 1699 263 1708 1710
+ 82 300
+ 255 372
= 1712 1713
spec 1354 252 1355
spec 1714 1692 1715
subst 1698 1700 1673 1711 1716
+ 276 274
+ 17 1718
+ 290 286
+ 82 1720
= 1721 372
= 1720 1
+ 82 259
+ 255 1724
+ 252 1725
+ 99 1726
+ 98 309
+ 281 1728
+ 255 1729
+ 97 1730
= 1731 1
+ 99 1725
+ 252 1733
+ 97 1729
+ 255 1735
= 1736 300
= 1735 1
+ 99 1724
+ 255 1739
+ 97 1728
+ 281 1741
= 1742 325
+ 97 374
+ 98 436
= 1744 1745
spec 1178 82 1179
spec 1746 259 1747
refl 1740
law 1749
subst 1743 1739 261 1748 1750
+ 97 325
+ 281 436
= 1752 1753
spec 1178 255 1179
spec 1754 1724 1755
subst 1738 1740 1692 1751 1756
refl 1734
law 1758
subst 1737 1733 1692 1757 1759
+ 97 300
+ 255 436
= 1761 1762
spec 1178 252 1179
spec 1763 1725 1764
subst 1732 1734 1693 1760 1765
+ 275 274
+ 99 1767
+ 289 286
+ 97 1769
= 1770 436
= 1769 1
+ 104 256
+ 103 1773
+ 82 1774
+ 255 1775
+ 252 1776
+ 97 1777
+ 220 306
+ 219 1779
+ 98 1780
+ 281 1781
+ 255 1782
+ 228 1783
= 1784 1
+ 97 1776
+ 252 1786
+ 228 1782
+ 255 1788
= 1789 300
= 1788 1
+ 97 1775
+ 255 1792
+ 228 1781
+ 281 1794
= 1795 325
= 1794 1
+ 97 1774
+ 82 1798
+ 228 1780
+ 98 1800
= 1801 374
= 1800 1
+ 97 1773
+ 103 1804
+ 228 1779
+ 219 1806
= 1807 438
+ 228 512
+ 220 580
= 1809 1810
spec 1233 104 1234
spec 1811 256 1812
refl 1805
law 1814
subst 1808 1804 258 1813 1815
+ 228 438
+ 219 580
= 1817 1818
spec 1233 103 1234
spec 1819 1773 1820
subst 1803 1805 259 1816 1821
refl 1799
law 1823
subst 1802 1798 259 1822 1824
+ 228 374
+ 98 580
= 1826 1827
spec 1233 82 1234
spec 1828 1774 1829
subst 1797 1799 1724 1825 1830
refl 1793
law 1832
subst 1796 1792 1724 1831 1833
+ 228 325
+ 281 580
= 1835 1836
spec 1233 255 1234
spec 1837 1775 1838
subst 1791 1793 1725 1834 1839
refl 1787
law 1841
subst 1790 1786 1725 1840 1842
+ 228 300
+ 255 580
= 1844 1845
spec 1233 252 1234
spec 1846 1776 1847
subst 1785 1787 1726 1843 1848
+ 73 274
+ 97 1850
+ 74 286
+ 228 1852
= 1853 580
= 1852 1
+ 73 273
+ 252 1856
+ 74 285
+ 255 1858
= 1859 300
= 1858 1
+ 73 272
+ 255 1862
+ 74 284
+ 281 1864
= 1865 325
= 1864 1
+ 73 271
+ 82 1868
+ 74 283
+ 98 1870
= 1871 374
= 1870 1
+ 73 270
+ 103 1874
+ 74 282
+ 219 1876
= 1877 438
= 1876 1
+ 73 81
+ 104 1880
+ 74 73
+ 220 1882
= 1883 512
spec 1272 81 1273
refl 1881
law 1886
subst 1884 1880 256 1885 1887
+ 74 512
+ 220 586
= 1889 1890
spec 1285 104 1286
spec 1891 81 1892
subst 1879 1881 1773 1888 1893
refl 1875
law 1895
subst 1878 1874 1773 1894 1896
+ 74 438
+ 219 586
= 1898 1899
spec 1285 103 1286
spec 1900 270 1901
subst 1873 1875 1774 1897 1902
refl 1869
law 1904
subst 1872 1868 1774 1903 1905
+ 74 374
+ 98 586
= 1907 1908
spec 1285 82 1286
spec 1909 271 1910
subst 1867 1869 1775 1906 1911
refl 1863
law 1913
subst 1866 1862 1775 1912 1914
+ 74 325
+ 281 586
= 1916 1917
spec 1285 255 1286
spec 1918 272 1919
subst 1861 1863 1776 1915 1920
refl 1857
law 1922
subst 1860 1856 1776 1921 1923
+ 74 300
+ 255 586
= 1925 1926
spec 1285 252 1286
spec 1927 273 1928
subst 1855 1857 1777 1924 1929
refl 1851
law 1931
subst 1854 1850 1777 1930 1932
spec 1304 274 1309
subst 1772 1851 1778 1933 1934
subst 1772 1778 1726 1849 1935
refl 1768
law 1937
subst 1771 1767 1726 1936 1938
spec 1318 274 1323
subst 1723 1768 1727 1939 1940
subst 1723 1727 1693 1766 1941
refl 1719
law 1943
subst 1722 1718 1693 1942 1944
+ 291 1
+ 82 1316
= 1946 1947
+ 163 1
= 1949 1351
all 1950
spec 23 17 117
spec 1951 276 1952
spec 1948 274 1953
subst 1691 1719 1694 1945 1954
subst 1691 1694 1673 1717 1955
refl 1687
law 1957
subst 1690 1686 1673 1956 1958
+ 292 1
+ 288 1946
= 1960 1961
+ 1108 1
= 1963 1678
all 1964
spec 23 254 117
spec 1965 277 1966
spec 1962 274 1967
subst 1672 1687 1674 1959 1968
subst 1672 1674 1654 1685 1969
refl 1668
law 1971
subst 1671 1667 1654 1970 1972
+ 287 1960
= 713 1974
+ 1133 1
= 1976 1659
all 1977
spec 23 253 117
spec 1978 278 1979
spec 1975 274 1980
subst 1653 1668 1655 1973 1981
subst 1653 1655 266 1666 1982
+ 279 183
+ 293 236
= 1985 713
= 236 1
+ 274 0
add0 274
law 1989
+ 274 182
+ 286 235
= 1992 692
= 235 1
* 279 0
mul0 279
law 1996
= 235 719
refl 182
law 1999
subst 1998 102 279 1424 2000
subst 1994 1995 0 1997 2001
refl 1991
law 2003
subst 1993 182 0 2002 2004
+ 1 235
= 236 2006
= 227 1
* 274 45
* 286 45
= 2010 1
* 252 45
* 273 45
+ 2012 2013
* 255 45
* 285 45
+ 2015 2016
= 2017 1
+ 252 2013
+ 255 2016
= 2020 300
= 2016 1
* 272 45
+ 2015 2023
* 281 45
* 284 45
+ 2025 2026
= 2027 1
+ 255 2023
+ 281 2026
= 2030 325
= 2026 1
* 271 45
+ 993 2033
* 98 45
* 283 45
+ 2035 2036
= 2037 1
+ 82 2033
+ 98 2036
= 2040 374
= 2036 1
* 103 45
* 270 45
+ 2043 2044
* 219 45
* 282 45
+ 2046 2047
= 2048 1
+ 103 2044
+ 219 2047
= 2051 438
= 2047 1
* 104 45
* 81 45
+ 2054 2055
* 220 45
+ 2057 1012
= 2058 1
+ 104 2055
+ 220 1012
= 2061 512
spec 47 81 117
refl 2060
law 2064
subst 2062 2055 81 2063 2065
+ 1 1012
= 2058 2067
spec 47 104 117
refl 2056
law 2070
subst 2068 2054 104 2069 2071
subst 2059 2060 270 2066 2072
* 282 1
* 220 1
* 73 1
+ 2075 2076
= 2074 2077
* 635 1
* 515 1
+ 2080 50
= 2079 2081
all 2082
spec 71 104 117
spec 2083 81 2084
spec 2078 45 2085
subst 2053 2056 270 2073 2086
refl 2050
law 2088
subst 2052 2044 270 2087 2089
+ 1 2047
= 2048 2091
spec 47 103 117
refl 2045
law 2094
subst 2092 2043 103 2093 2095
subst 2049 2050 271 2090 2096
* 283 1
* 219 1
+ 2099 2074
= 2098 2100
* 650 1
* 441 1
+ 2103 50
= 2102 2104
all 2105
spec 71 103 117
spec 2106 270 2107
spec 2101 45 2108
subst 2042 2045 271 2097 2109
refl 2039
law 2111
subst 2041 2033 271 2110 2112
+ 1 2036
= 2037 2114
spec 47 82 117
refl 2034
law 2117
subst 2115 993 82 2116 2118
subst 2038 2039 272 2113 2119
* 284 1
+ 1085 2098
= 2121 2122
* 665 1
* 96 1
+ 2125 50
= 2124 2126
all 2127
spec 71 82 117
spec 2128 271 2129
spec 2123 45 2130
subst 2032 2034 272 2120 2131
refl 2029
law 2133
subst 2031 2023 272 2132 2134
+ 1 2026
= 2027 2136
spec 47 255 117
refl 2024
law 2139
subst 2137 2015 255 2138 2140
subst 2028 2029 273 2135 2141
* 285 1
* 281 1
+ 2144 2121
= 2143 2145
* 680 1
* 328 1
+ 2148 50
= 2147 2149
all 2150
spec 71 255 117
spec 2151 272 2152
spec 2146 45 2153
subst 2022 2024 273 2142 2154
refl 2019
law 2156
subst 2021 2013 273 2155 2157
+ 1 2016
= 2017 2159
spec 47 252 117
refl 2014
law 2162
subst 2160 2012 252 2161 2163
subst 2018 2019 274 2158 2164
* 286 1
* 255 1
+ 2167 2143
= 2166 2168
* 695 1
+ 2144 50
= 2170 2171
all 2172
spec 71 252 117
spec 2173 273 2174
spec 2169 45 2175
subst 2011 2014 274 2165 2176
= 227 46
refl 181
law 2179
subst 2178 107 274 954 2180
subst 2008 2009 274 2177 2181
refl 183
law 2183
subst 2007 181 274 2182 2184
subst 1987 1991 1988 2005 2185
subst 1987 1988 274 1990 2186
refl 1984
law 2188
subst 1986 183 274 2187 2189
+ 1 236
= 237 2191
= 192 1
+ 17 1391
+ 254 2194
+ 253 2195
+ 73 2196
+ 82 1393
+ 288 2198
+ 287 2199
+ 74 2200
= 2201 1
+ 73 2195
+ 253 2203
+ 74 2199
+ 287 2205
= 2206 321
= 2205 1
+ 73 2194
+ 254 2209
+ 74 2198
+ 288 2211
= 2212 323
= 2211 1
+ 17 1392
+ 82 1394
= 2216 372
refl 2215
law 2218
subst 2217 1392 276 1410 2219
+ 74 372
+ 82 586
= 2221 2222
spec 1285 17 1286
spec 2223 1391 2224
subst 2214 2215 277 2220 2225
refl 2210
law 2227
subst 2213 2209 277 2226 2228
spec 1280 2194 1287
subst 2208 2210 278 2229 2230
refl 2204
law 2232
subst 2207 2203 278 2231 2233
spec 1295 2195 1296
subst 2202 2204 279 2234 2235
= 192 586
= 191 1
+ 254 1391
+ 253 2239
+ 17 2240
+ 288 1393
+ 287 2242
+ 82 2243
= 2244 1
+ 17 2239
+ 253 2246
+ 82 2242
+ 287 2248
= 2249 321
+ 82 323
+ 288 372
= 2251 2252
spec 1354 254 1355
spec 2253 1391 2254
refl 2247
law 2256
subst 2250 2246 2195 2255 2257
spec 1350 2239 1356
subst 2245 2247 2196 2258 2259
= 191 372
= 190 1
+ 254 99
+ 253 97
+ 2263 2264
+ 288 97
+ 287 228
+ 2266 2267
= 2268 1
+ 253 1391
+ 254 2270
+ 288 321
+ 287 323
= 2272 2273
spec 1682 253 1683
spec 2274 1391 2275
+ 99 2264
+ 254 2277
+ 97 2267
+ 288 2279
= 2280 323
spec 1196 97 1197
refl 2278
law 2283
subst 2281 2277 2270 2282 2284
+ 2266 1
= 2286 1186
spec 1965 99 1966
spec 2287 2264 2288
subst 2269 2278 2271 2285 2289
subst 2269 2271 2240 2276 2290
+ 2263 167
+ 2266 189
= 2293 2286
= 189 1
* 76 1540
* 118 1542
= 2297 1
* 76 96
+ 77 2299
* 118 81
+ 123 2301
= 2302 1
+ 253 2299
+ 287 2301
= 2305 321
spec 917 96 918
refl 2304
law 2308
subst 2306 2299 97 2307 2309
+ 1 2301
= 2302 2311
refl 2300
law 2313
subst 2312 77 253 1369 2314
subst 2303 2304 2264 2310 2315
spec 1619 1 1620
spec 1568 96 2317
subst 2298 2300 2264 2316 2318
= 189 119
refl 167
law 2321
subst 2320 166 1540 1579 2322
subst 2295 2296 2264 2319 2323
refl 2292
law 2325
subst 2294 167 2264 2324 2326
+ 1 189
= 190 2328
= 151 1
* 74 1590
* 76 1592
= 2332 1
* 74 98
+ 75 2334
+ 231 2299
= 2336 1
+ 254 2334
+ 288 2299
= 2339 323
spec 908 98 909
refl 2338
law 2342
subst 2340 2334 99 2341 2343
+ 1 2299
= 2336 2345
refl 2335
law 2347
subst 2346 75 254 1375 2348
subst 2337 2338 2263 2344 2349
* 76 25
+ 231 77
= 2351 2352
spec 1569 5 1570
spec 2353 98 2354
subst 2333 2335 2263 2350 2355
= 151 77
refl 165
law 2358
subst 2357 163 1590 1627 2359
subst 2330 2331 2263 2356 2360
refl 168
law 2362
subst 2329 165 2263 2361 2363
subst 2262 2292 2265 2327 2364
subst 2262 2265 2240 2291 2365
refl 169
law 2367
subst 2261 168 2240 2366 2368
subst 2238 2241 2196 2260 2369
refl 170
law 2371
subst 2237 169 2196 2370 2372
subst 2193 2197 279 2236 2373
refl 185
law 2375
subst 2192 170 279 2374 2376
subst 238 1984 1651 2190 2377
subst 238 1651 266 1983 2378
subst 238 266 239 1650 2379
subst 238 239 186 251 2380
mp 187 218 2381
intro 2382
+ 46 243
+ 227 719
= 2384 2385
= 1 234
subst 2387 102 107 117 1421
+ 181 179
refl 2389
law 2390
subst 2386 107 102 2388 2391
mp 184 2383 2392
mp 176 177 2393
intro 2394
mp 162 164 2395
intro 2396
mp 149 117 2397
intro 2398
gen 2399
mp 110 117 2400
intro 2401
dne 2402
mp 133 117 2403
intro 2404
gen 2405
mp 113 117 2406
intro 2407
dne 2408
intro 2409
mp 116 117 2410
+ 230 121
+ 222 125
= 2412 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
+ 1036 228
+ 76 2421
+ 2422 137
+ 441 515
+ 74 2424
+ 2425 141
= 2423 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
+ 81 17
* 76 2434
+ 2435 119
+ 82 2436
+ 230 2437
* 118 2434
+ 2439 77
+ 98 2440
+ 222 2441
= 2438 2442
imp 2443 89
all 2444
imp 2445 89
spec 2431 665 117
* 74 665
* 76 374
+ 2448 2449
+ 17 2450
+ 101 2451
* 76 665
* 74 374
+ 2453 2454
+ 82 2455
+ 106 2456
= 2452 2457
spec 2444 374 117
* 80 45
* 87 0
+ 2460 2461
* 87 45
* 80 0
+ 2463 2464
= 2462 2465
+ 2452 2465
+ 2457 2465
= 2467 2468
* 118 665
+ 2435 2470
+ 82 2471
+ 230 2472
+ 2473 1
+ 2439 2453
+ 98 2475
+ 222 2476
+ 2477 1
= 2474 2478
= 2473 2477
imp 2479 2480
+ 73 82
* 118 2482
* 134 2434
+ 2483 2484
+ 98 2485
+ 2422 2486
+ 2487 1
= 2488 8
= 2487 5
imp 2489 2490
all 2491
spec 40 2452 117
spec 2492 2457 2493
spec 2481 2465 2494
mp 2469 2495 117
intro 2496
+ 73 225
* 2498 45
+ 74 233
* 2500 0
+ 2499 2501
+ 2473 2502
= 2503 1
+ 2457 2462
+ 2477 2502
= 2478 2506
* 2500 45
* 2498 0
+ 2508 2509
= 1 2510
refl 2462
law 2512
subst 2511 2462 2465 117 2513
refl 2468
law 2515
subst 2507 2465 2462 2514 2516
+ 2477 2510
= 1 2518
= 2518 1
+ 97 81
+ 104 2521
+ 103 2522
+ 99 2523
+ 82 2524
+ 255 2525
+ 252 2526
+ 2527 1208
+ 228 73
+ 220 2529
+ 219 2530
+ 97 2531
+ 98 2532
+ 281 2533
+ 255 2534
+ 2535 1212
= 2536 1
+ 2526 1208
+ 252 2538
+ 2534 1212
+ 255 2540
= 2541 300
= 2540 1
+ 2525 1208
+ 255 2544
+ 2533 1212
+ 281 2546
= 2547 325
= 2546 1
+ 2524 1208
+ 82 2550
+ 2532 1212
+ 98 2552
= 2553 374
= 2552 1
+ 17 259
+ 254 2556
+ 253 2557
+ 99 2558
+ 82 309
+ 288 2560
+ 287 2561
+ 97 2562
= 2563 1
+ 99 2557
+ 253 2565
+ 97 2561
+ 287 2567
= 2568 321
= 2567 1
+ 99 2556
+ 254 2571
+ 97 2560
+ 288 2573
= 2574 323
spec 1174 259 1180
refl 2572
law 2577
subst 2575 2571 352 2576 2578
spec 1187 2556 1188
subst 2570 2572 353 2579 2580
refl 2566
law 2582
subst 2569 2565 353 2581 2583
spec 1196 2557 1197
subst 2564 2566 354 2584 2585
+ 2523 1208
+ 99 2587
+ 2531 1212
+ 97 2589
= 2590 436
= 2589 1
+ 17 258
+ 254 2593
+ 253 2594
+ 103 2595
+ 82 308
+ 288 2597
+ 287 2598
+ 219 2599
= 2600 1
+ 103 2594
+ 253 2602
+ 219 2598
+ 287 2604
= 2605 321
= 2604 1
+ 103 2593
+ 254 2608
+ 219 2597
+ 288 2610
= 2611 323
spec 455 258 456
refl 2609
law 2614
subst 2612 2608 2556 2613 2615
spec 464 2593 465
subst 2607 2609 2557 2616 2617
refl 2603
law 2619
subst 2606 2602 2557 2618 2620
spec 473 2594 474
subst 2601 2603 2558 2621 2622
+ 2522 1208
+ 103 2624
+ 2530 1212
+ 219 2626
= 2627 438
= 2626 1
+ 17 257
+ 254 2630
+ 253 2631
+ 104 2632
+ 82 307
+ 288 2634
+ 287 2635
+ 220 2636
= 2637 1
+ 104 2631
+ 253 2639
+ 220 2635
+ 287 2641
= 2642 321
= 2641 1
+ 104 2630
+ 254 2645
+ 220 2634
+ 288 2647
= 2648 323
spec 529 257 530
refl 2646
law 2651
subst 2649 2645 2593 2650 2652
spec 538 2630 539
subst 2644 2646 2594 2653 2654
refl 2640
law 2656
subst 2643 2639 2594 2655 2657
spec 547 2631 548
subst 2638 2640 2595 2658 2659
+ 2521 1208
+ 104 2661
+ 2529 1212
+ 220 2663
= 2664 512
= 2663 1
+ 17 256
+ 254 2667
+ 253 2668
+ 97 2669
+ 82 306
+ 288 2671
+ 287 2672
+ 228 2673
= 2674 1
+ 97 2668
+ 253 2676
+ 228 2672
+ 287 2678
= 2679 321
= 2678 1
+ 97 2667
+ 254 2682
+ 228 2671
+ 288 2684
= 2685 323
spec 1228 256 1235
refl 2683
law 2688
subst 2686 2682 2630 2687 2689
spec 1242 2667 1243
subst 2681 2683 2631 2690 2691
refl 2677
law 2693
subst 2680 2676 2631 2692 2694
spec 1251 2668 1252
subst 2675 2677 2632 2695 2696
+ 81 1208
+ 97 2698
+ 73 1212
+ 228 2700
= 2701 580
= 2700 1
+ 81 1207
+ 253 2704
+ 73 1211
+ 287 2706
= 2707 321
= 2706 1
+ 81 1206
+ 254 2710
+ 73 1210
+ 288 2712
= 2713 323
spec 607 73 608
refl 2711
law 2716
subst 2714 2710 2667 2715 2717
spec 616 1206 617
subst 2709 2711 2668 2718 2719
refl 2705
law 2721
subst 2708 2704 2668 2720 2722
spec 625 1207 626
subst 2703 2705 2669 2723 2724
refl 2699
law 2726
subst 2702 2698 2669 2725 2727
+ 2529 1
= 2729 583
spec 1307 81 1308
spec 2730 1208 2731
subst 2666 2699 2670 2728 2732
subst 2666 2670 2632 2697 2733
refl 2662
law 2735
subst 2665 2661 2632 2734 2736
+ 2530 1
+ 220 2729
= 2738 2739
spec 638 2521 639
spec 2740 1208 2741
subst 2629 2662 2633 2737 2742
subst 2629 2633 2595 2660 2743
refl 2625
law 2745
subst 2628 2624 2595 2744 2746
+ 2531 1
+ 219 2738
= 2748 2749
spec 653 2522 654
spec 2750 1208 2751
subst 2592 2625 2596 2747 2752
subst 2592 2596 2558 2623 2753
refl 2588
law 2755
subst 2591 2587 2558 2754 2756
+ 2532 1
+ 97 2748
= 2758 2759
spec 1321 2523 1322
spec 2760 1208 2761
subst 2555 2588 2559 2757 2762
subst 2555 2559 354 2586 2763
refl 2551
law 2765
subst 2554 2550 354 2764 2766
+ 2533 1
+ 98 2758
= 2768 2769
spec 668 2524 669
spec 2770 1208 2771
subst 2549 2551 355 2767 2772
subst 2549 355 304 401 2773
refl 2545
law 2775
subst 2548 2544 304 2774 2776
+ 2534 1
+ 281 2768
= 2778 2779
spec 683 2525 684
spec 2780 1208 2781
subst 2543 2545 305 2777 2782
subst 2543 305 265 345 2783
refl 2539
law 2785
subst 2542 2538 265 2784 2786
+ 2535 1
+ 255 2778
= 2788 2789
spec 699 2526 700
spec 2790 1208 2791
subst 2537 2539 266 2787 2792
+ 2527 2462
+ 2535 2510
= 2795 2788
= 2510 1
+ 1208 0
add0 1208
law 2799
+ 1208 2461
+ 1212 2509
+ 1212 1
= 2802 2803
= 2509 1
* 780 0
mul0 780
law 2807
= 2509 719
= 2498 1
= 2498 582
refl 87
law 2812
subst 2811 86 723 928 2813
subst 2810 821 780 858 2814
refl 2461
law 2816
subst 2809 87 780 2815 2817
subst 2805 2806 0 2808 2818
refl 2801
law 2820
subst 2804 2461 0 2819 2821
+ 1 2509
= 2510 2823
= 2508 1
* 1208 45
* 1212 45
= 2827 1
* 1207 45
+ 968 2829
* 1211 45
+ 971 2831
= 2832 1
+ 253 2829
+ 287 2831
= 2835 321
= 2831 1
* 1206 45
+ 979 2838
* 1210 45
+ 982 2840
= 2841 1
+ 254 2838
+ 288 2840
= 2844 323
= 2840 1
+ 990 1012
+ 993 1015
= 2848 1
+ 17 1012
+ 82 1015
= 2851 372
refl 2850
law 2853
subst 2852 1012 73 1021 2854
= 2848 1025
refl 2847
law 2857
subst 2856 990 17 1075 2858
subst 2849 2850 1206 2855 2859
* 1210 1
+ 1081 84
= 2861 2862
spec 1088 73 1089
spec 2863 45 2864
subst 2846 2847 1206 2860 2865
refl 2843
law 2867
subst 2845 2838 1206 2866 2868
+ 1 2840
= 2841 2870
refl 2839
law 2872
subst 2871 979 254 1098 2873
subst 2842 2843 1207 2869 2874
* 1211 1
+ 1104 2861
= 2876 2877
spec 1113 1206 1114
spec 2878 45 2879
subst 2837 2839 1207 2875 2880
refl 2834
law 2882
subst 2836 2829 1207 2881 2883
+ 1 2831
= 2832 2885
refl 2830
law 2887
subst 2886 968 253 1123 2888
subst 2833 2834 1208 2884 2889
* 1212 1
+ 1129 2876
= 2891 2892
spec 1138 1207 1139
spec 2893 45 2894
subst 2828 2830 1208 2890 2895
= 2508 46
= 2500 1
= 2500 586
refl 80
law 2900
subst 2899 79 1146 1384 2901
subst 2898 1255 1208 1298 2902
refl 2460
law 2904
subst 2897 80 1208 2903 2905
subst 2825 2826 1208 2896 2906
subst 2824 2460 1208 2907 2513
subst 2797 2801 2798 2822 2908
subst 2797 2798 1208 2800 2909
refl 2794
law 2911
subst 2796 2462 1208 2910 2912
+ 1 2510
= 2518 2914
= 2477 1
+ 82 1391
+ 255 2917
+ 252 2918
+ 271 2919
+ 98 1393
+ 281 2921
+ 255 2922
+ 283 2923
= 2924 1
+ 99 2522
+ 82 2926
+ 255 2927
+ 252 2928
+ 103 2929
+ 97 2530
+ 98 2931
+ 281 2932
+ 255 2933
+ 219 2934
= 2935 1
+ 103 2928
+ 252 2937
+ 219 2933
+ 255 2939
= 2940 300
= 2939 1
+ 103 2927
+ 255 2943
+ 219 2932
+ 281 2945
= 2946 325
= 2945 1
+ 103 2926
+ 82 2949
+ 219 2931
+ 98 2951
= 2952 374
spec 440 2522 448
refl 2950
law 2955
subst 2953 2949 2524 2954 2956
spec 751 2926 752
subst 2948 2950 2525 2957 2958
refl 2944
law 2960
subst 2947 2943 2525 2959 2961
spec 759 2927 760
subst 2942 2944 2526 2962 2963
refl 2938
law 2965
subst 2941 2937 2526 2964 2966
spec 768 2928 769
subst 2936 2938 2527 2967 2968
+ 270 2919
+ 103 2970
+ 282 2923
+ 219 2972
= 2973 438
= 2972 1
+ 99 2521
+ 82 2976
+ 255 2977
+ 252 2978
+ 104 2979
+ 97 2529
+ 98 2981
+ 281 2982
+ 255 2983
+ 220 2984
= 2985 1
+ 104 2978
+ 252 2987
+ 220 2983
+ 255 2989
= 2990 300
= 2989 1
+ 104 2977
+ 255 2993
+ 220 2982
+ 281 2995
= 2996 325
= 2995 1
+ 104 2976
+ 82 2999
+ 220 2981
+ 98 3001
= 3002 374
spec 514 2521 522
refl 3000
law 3005
subst 3003 2999 2926 3004 3006
spec 800 2976 801
subst 2998 3000 2927 3007 3008
refl 2994
law 3010
subst 2997 2993 2927 3009 3011
spec 808 2977 809
subst 2992 2994 2928 3012 3013
refl 2988
law 3015
subst 2991 2987 2928 3014 3016
spec 817 2978 818
subst 2986 2988 2929 3017 3018
+ 81 2919
+ 104 3020
+ 73 2923
+ 220 3022
= 3023 512
= 3022 1
+ 81 2918
+ 252 3026
+ 73 2922
+ 255 3028
= 3029 300
= 3028 1
+ 81 2917
+ 255 3032
+ 73 2921
+ 281 3034
= 3035 325
= 3034 1
+ 81 1391
+ 82 3038
+ 73 1393
+ 98 3040
= 3041 374
= 3040 1
+ 81 97
+ 99 3044
+ 73 228
+ 97 3046
= 3047 436
spec 838 97 839
refl 3045
law 3050
subst 3048 3044 2521 3049 3051
spec 598 97 599
subst 3043 3045 2976 3052 3053
refl 3039
law 3055
subst 3042 3038 2976 3054 3056
spec 1467 1391 1468
subst 3037 3039 2977 3057 3058
refl 3033
law 3060
subst 3036 3032 2977 3059 3061
spec 846 2917 847
subst 3031 3033 2978 3062 3063
refl 3027
law 3065
subst 3030 3026 2978 3064 3066
spec 855 2918 856
subst 3025 3027 2979 3067 3068
refl 3021
law 3070
subst 3024 3020 2979 3069 3071
spec 634 2919 640
subst 2975 3021 2980 3072 3073
subst 2975 2980 2929 3019 3074
refl 2971
law 3076
subst 2974 2970 2929 3075 3077
spec 649 2919 655
subst 2925 2971 2930 3078 3079
subst 2925 2930 2527 2969 3080
+ 271 2456
+ 283 2476
= 3083 647
= 2476 1
+ 255 1391
+ 252 3086
+ 82 3087
+ 281 1393
+ 255 3089
+ 98 3090
= 3091 1
+ 82 3086
+ 252 3093
+ 98 3089
+ 255 3095
= 3096 300
spec 1497 1391 1498
refl 3094
law 3099
subst 3097 3093 2918 3098 3100
spec 894 3086 895
subst 3092 3094 2919 3101 3102
= 2476 374
= 2475 1
+ 255 97
+ 252 99
+ 3106 3107
+ 281 228
+ 3109 3106
= 3110 1
+ 252 1391
+ 255 3112
spec 1518 1391 1519
+ 97 3107
+ 255 3115
+ 228 3106
+ 281 3117
= 3118 325
= 3117 1
+ 252 100
+ 255 229
= 3122 300
refl 3121
law 3124
subst 3123 100 1391 1415 3125
spec 1846 99 1847
subst 3120 3121 3112 3126 3127
refl 3116
law 3129
subst 3119 3115 3112 3128 3130
+ 3109 1
= 3132 1836
spec 683 97 684
spec 3133 3107 3134
subst 3111 3116 3113 3131 3135
subst 3111 3113 3087 3114 3136
+ 3106 2454
+ 3109 2453
= 3139 3132
= 2453 1
* 74 885
+ 5 96
* 76 3143
= 3144 1
+ 84 2334
+ 83 2299
= 3147 1
+ 252 2334
+ 255 2299
= 3150 300
refl 3149
law 3152
subst 3151 2334 99 2341 3153
= 3147 2345
refl 3146
law 3156
subst 3155 84 252 910 3157
subst 3148 3149 3107 3154 3158
spec 1565 98 1571
subst 3145 3146 3107 3159 3160
= 2453 77
spec 1625 1 1626
refl 2454
law 3164
subst 3162 374 885 3163 3165
subst 3141 3142 3107 3161 3166
refl 3138
law 3168
subst 3140 2454 3107 3167 3169
+ 1 2453
= 2475 3171
= 2439 1
+ 17 81
* 118 3174
= 3175 1
+ 223 2301
= 3177 1
+ 281 2301
= 3179 325
refl 3150
law 3181
subst 3180 2299 97 2307 3182
= 3177 2311
refl 3147
law 3185
subst 3184 83 255 919 3186
subst 3178 3150 3106 3183 3187
spec 1615 96 1621
subst 3176 3147 3106 3188 3189
= 2439 119
spec 1577 5 1578
refl 2453
law 3193
subst 3191 665 3143 3192 3194
subst 3173 3144 3106 3190 3195
refl 2455
law 3197
subst 3172 2453 3106 3196 3198
subst 3105 3138 3108 3170 3199
subst 3105 3108 3087 3137 3200
refl 2456
law 3202
subst 3104 2455 3087 3201 3203
subst 3085 3088 2919 3103 3204
refl 3082
law 3206
subst 3084 2456 2919 3205 3207
+ 1 2476
= 2477 3209
refl 2457
law 3211
subst 3210 106 271 949 3212
subst 2916 3082 2920 3208 3213
subst 2916 2920 2527 3081 3214
refl 2505
law 3216
subst 2915 2457 2527 3215 3217
subst 2520 2794 2528 2913 3218
subst 2520 2528 266 2793 3219
subst 2519 2505 266 3220 3217
+ 104 275
+ 103 3222
+ 99 3223
+ 17 3224
+ 254 3225
+ 253 3226
+ 3227 780
+ 220 289
+ 219 3229
+ 97 3230
+ 82 3231
+ 288 3232
+ 287 3233
+ 3234 784
= 3235 1
+ 3226 780
+ 253 3237
+ 3233 784
+ 287 3239
= 3240 321
= 3239 1
+ 3225 780
+ 254 3243
+ 3232 784
+ 288 3245
= 3246 323
= 3245 1
+ 3224 780
+ 17 3249
+ 3231 784
+ 82 3251
= 3252 372
= 3251 1
+ 3223 780
+ 99 3255
+ 3230 784
+ 97 3257
= 3258 436
= 3257 1
+ 82 258
+ 255 3261
+ 252 3262
+ 103 3263
+ 98 308
+ 281 3265
+ 255 3266
+ 219 3267
= 3268 1
+ 103 3262
+ 252 3270
+ 219 3266
+ 255 3272
= 3273 300
= 3272 1
+ 103 3261
+ 255 3276
+ 219 3265
+ 281 3278
= 3279 325
spec 751 258 752
refl 3277
law 3282
subst 3280 3276 1724 3281 3283
spec 759 3261 760
subst 3275 3277 1725 3284 3285
refl 3271
law 3287
subst 3274 3270 1725 3286 3288
spec 768 3262 769
subst 3269 3271 1726 3289 3290
+ 3222 780
+ 103 3292
+ 3229 784
+ 219 3294
= 3295 438
= 3294 1
+ 82 257
+ 255 3298
+ 252 3299
+ 104 3300
+ 98 307
+ 281 3302
+ 255 3303
+ 220 3304
= 3305 1
+ 104 3299
+ 252 3307
+ 220 3303
+ 255 3309
= 3310 300
= 3309 1
+ 104 3298
+ 255 3313
+ 220 3302
+ 281 3315
= 3316 325
spec 800 257 801
refl 3314
law 3319
subst 3317 3313 3261 3318 3320
spec 808 3298 809
subst 3312 3314 3262 3321 3322
refl 3308
law 3324
subst 3311 3307 3262 3323 3325
spec 817 3299 818
subst 3306 3308 3263 3326 3327
+ 275 780
+ 104 3329
+ 289 784
+ 220 3331
= 3332 512
= 3331 1
+ 82 256
+ 255 3335
+ 252 3336
+ 97 3337
+ 98 306
+ 281 3339
+ 255 3340
+ 228 3341
= 3342 1
+ 97 3336
+ 252 3344
+ 228 3340
+ 255 3346
= 3347 300
= 3346 1
+ 97 3335
+ 255 3350
+ 228 3339
+ 281 3352
= 3353 325
spec 1828 256 1829
refl 3351
law 3356
subst 3354 3350 3298 3355 3357
spec 1837 3335 1838
subst 3349 3351 3299 3358 3359
refl 3345
law 3361
subst 3348 3344 3299 3360 3362
spec 1846 3336 1847
subst 3343 3345 3300 3363 3364
+ 73 780
+ 97 3366
+ 74 784
+ 228 3368
= 3369 580
= 3368 1
+ 73 779
+ 252 3372
+ 74 783
+ 255 3374
= 3375 300
= 3374 1
+ 73 778
+ 255 3378
+ 74 782
+ 281 3380
= 3381 325
= 3380 1
+ 82 1880
+ 98 1882
= 3385 374
refl 3384
law 3387
subst 3386 1880 256 1885 3388
spec 1909 81 1910
subst 3383 3384 3335 3389 3390
refl 3379
law 3392
subst 3382 3378 3335 3391 3393
spec 1918 778 1919
subst 3377 3379 3336 3394 3395
refl 3373
law 3397
subst 3376 3372 3336 3396 3398
spec 1927 779 1928
subst 3371 3373 3337 3399 3400
refl 3367
law 3402
subst 3370 3366 3337 3401 3403
spec 1304 780 1309
subst 3334 3367 3338 3404 3405
subst 3334 3338 3300 3365 3406
refl 3330
law 3408
subst 3333 3329 3300 3407 3409
+ 3229 1
+ 220 1302
= 3411 3412
spec 638 275 639
spec 3413 780 3414
subst 3297 3330 3301 3410 3415
subst 3297 3301 3263 3328 3416
refl 3293
law 3418
subst 3296 3292 3263 3417 3419
+ 3230 1
+ 219 3411
= 3421 3422
spec 653 3222 654
spec 3423 780 3424
subst 3260 3293 3264 3420 3425
subst 3260 3264 1726 3291 3426
refl 3256
law 3428
subst 3259 3255 1726 3427 3429
+ 3231 1
+ 97 3421
= 3431 3432
spec 1321 3223 1322
spec 3433 780 3434
subst 3254 3256 1727 3430 3435
subst 3254 1727 1693 1766 3436
refl 3250
law 3438
subst 3253 3249 1693 3437 3439
+ 3232 1
+ 82 3431
= 3441 3442
spec 1951 3224 1952
spec 3443 780 3444
subst 3248 3250 1694 3440 3445
subst 3248 1694 1673 1717 3446
refl 3244
law 3448
subst 3247 3243 1673 3447 3449
+ 3233 1
+ 288 3441
= 3451 3452
spec 1965 3225 1966
spec 3453 780 3454
subst 3242 3244 1674 3450 3455
subst 3242 1674 1654 1685 3456
refl 3238
law 3458
subst 3241 3237 1654 3457 3459
+ 3234 1
+ 287 3451
= 3461 3462
spec 1978 3226 1979
spec 3463 780 3464
subst 3236 3238 1655 3460 3465
subst 3236 1655 266 1666 3466
+ 3227 2465
+ 3234 2502
= 3469 3461
= 2502 1
+ 780 0
add0 780
law 3473
+ 780 2464
+ 784 2501
+ 784 1
= 3476 3477
= 2501 1
* 1208 0
mul0 1208
law 3481
= 2501 719
refl 2464
law 3484
subst 3483 80 1208 2903 3485
subst 3479 3480 0 3482 3486
refl 3475
law 3488
subst 3478 2464 0 3487 3489
+ 1 2501
= 2502 3491
= 2499 1
* 780 45
* 784 45
= 3495 1
* 779 45
+ 2012 3497
* 783 45
+ 2015 3499
= 3500 1
+ 252 3497
+ 255 3499
= 3503 300
= 3499 1
* 778 45
+ 2015 3506
* 782 45
+ 2025 3508
= 3509 1
+ 255 3506
+ 281 3508
= 3512 325
= 3508 1
+ 993 2055
+ 2035 1012
= 3516 1
+ 82 2055
+ 98 1012
= 3519 374
refl 3518
law 3521
subst 3520 2055 81 2063 3522
= 3516 2067
refl 3515
law 3525
subst 3524 993 82 2116 3526
subst 3517 3518 778 3523 3527
* 782 1
+ 1085 2076
= 3529 3530
spec 2128 81 2129
spec 3531 45 3532
subst 3514 3515 778 3528 3533
refl 3511
law 3535
subst 3513 3506 778 3534 3536
+ 1 3508
= 3509 3538
refl 3507
law 3540
subst 3539 2015 255 2138 3541
subst 3510 3511 779 3537 3542
* 783 1
+ 2144 3529
= 3544 3545
spec 2151 778 2152
spec 3546 45 3547
subst 3505 3507 779 3543 3548
refl 3502
law 3550
subst 3504 3497 779 3549 3551
+ 1 3499
= 3500 3553
refl 3498
law 3555
subst 3554 2012 252 2161 3556
subst 3501 3502 780 3552 3557
* 784 1
+ 2167 3544
= 3559 3560
spec 2173 779 2174
spec 3561 45 3562
subst 3496 3498 780 3558 3563
= 2499 46
refl 2463
law 3566
subst 3565 87 780 2815 3567
subst 3493 3494 780 3564 3568
refl 2465
law 3570
subst 3492 2463 780 3569 3571
subst 3471 3475 3472 3490 3572
subst 3471 3472 780 3474 3573
refl 3468
law 3575
subst 3470 2465 780 3574 3576
+ 1 2502
= 2503 3578
= 2473 1
+ 17 105
+ 254 3581
+ 253 3582
+ 276 3583
+ 82 221
+ 288 3585
+ 287 3586
+ 290 3587
= 3588 1
+ 17 3223
+ 254 3590
+ 253 3591
+ 99 3592
+ 82 3230
+ 288 3594
+ 287 3595
+ 97 3596
= 3597 1
+ 99 3591
+ 253 3599
+ 97 3595
+ 287 3601
= 3602 321
= 3601 1
+ 99 3590
+ 254 3605
+ 97 3594
+ 288 3607
= 3608 323
spec 1174 3223 1180
refl 3606
law 3611
subst 3609 3605 3225 3610 3612
spec 1187 3590 1188
subst 3604 3606 3226 3613 3614
refl 3600
law 3616
subst 3603 3599 3226 3615 3617
spec 1196 3591 1197
subst 3598 3600 3227 3618 3619
+ 275 3583
+ 99 3621
+ 289 3587
+ 97 3623
= 3624 436
= 3623 1
+ 104 73
+ 103 3627
+ 17 3628
+ 254 3629
+ 253 3630
+ 97 3631
+ 220 74
+ 219 3633
+ 82 3634
+ 288 3635
+ 287 3636
+ 228 3637
= 3638 1
+ 97 3630
+ 253 3640
+ 228 3636
+ 287 3642
= 3643 321
= 3642 1
+ 97 3629
+ 254 3646
+ 228 3635
+ 288 3648
= 3649 323
= 3648 1
+ 97 3628
+ 17 3652
+ 228 3634
+ 82 3654
= 3655 372
= 3654 1
+ 97 3627
+ 103 3658
+ 228 3633
+ 219 3660
= 3661 438
spec 1811 73 1812
refl 3659
law 3664
subst 3662 3658 3222 3663 3665
spec 1819 3627 1820
subst 3657 3659 3223 3666 3667
refl 3653
law 3669
subst 3656 3652 3223 3668 3670
spec 1228 3628 1235
subst 3651 3653 3590 3671 3672
refl 3647
law 3674
subst 3650 3646 3590 3673 3675
spec 1242 3629 1243
subst 3645 3647 3591 3676 3677
refl 3641
law 3679
subst 3644 3640 3591 3678 3680
spec 1251 3630 1252
subst 3639 3641 3592 3681 3682
+ 73 3583
+ 97 3684
+ 74 3587
+ 228 3686
= 3687 580
= 3686 1
+ 73 3582
+ 253 3690
+ 74 3586
+ 287 3692
= 3693 321
= 3692 1
+ 73 3581
+ 254 3696
+ 74 3585
+ 288 3698
= 3699 323
= 3698 1
+ 73 105
+ 17 3702
+ 74 221
+ 82 3704
= 3705 372
= 3704 1
+ 73 104
+ 103 3708
+ 74 220
+ 219 3710
= 3711 438
spec 1272 104 1273
refl 3709
law 3714
subst 3712 3708 3627 3713 3715
spec 1900 104 1901
subst 3707 3709 3628 3716 3717
refl 3703
law 3719
subst 3706 3702 3628 3718 3720
spec 2223 105 2224
subst 3701 3703 3629 3721 3722
refl 3697
law 3724
subst 3700 3696 3629 3723 3725
spec 1280 3581 1287
subst 3695 3697 3630 3726 3727
refl 3691
law 3729
subst 3694 3690 3630 3728 3730
spec 1295 3582 1296
subst 3689 3691 3631 3731 3732
refl 3685
law 3734
subst 3688 3684 3631 3733 3735
spec 1304 3583 1309
subst 3626 3685 3632 3736 3737
subst 3626 3632 3592 3683 3738
refl 3622
law 3740
subst 3625 3621 3592 3739 3741
spec 1318 3583 1323
subst 3589 3622 3593 3742 3743
subst 3589 3593 3227 3620 3744
+ 276 2451
+ 290 2472
= 3747 1316
= 2472 1
+ 254 105
+ 253 3750
+ 17 3751
+ 288 221
+ 287 3753
+ 82 3754
= 3755 1
+ 17 3750
+ 253 3757
+ 82 3753
+ 287 3759
= 3760 321
spec 2253 105 2254
refl 3758
law 3763
subst 3761 3757 3582 3762 3764
spec 1350 3750 1356
subst 3756 3758 3583 3765 3766
= 2472 372
= 2471 1
+ 254 104
+ 253 103
+ 3770 3771
+ 288 220
+ 287 219
+ 3773 3774
= 3775 1
+ 253 105
+ 254 3777
spec 2274 105 2275
+ 104 3771
+ 254 3780
+ 220 3774
+ 288 3782
= 3783 323
= 3782 1
+ 104 103
+ 253 3786
+ 220 219
+ 287 3788
= 3789 321
+ 1 220
= 512 3791
spec 15 104 117
spec 3792 103 3793
refl 3787
law 3795
subst 3790 3786 105 3794 3796
spec 547 103 548
subst 3785 3787 3777 3797 3798
refl 3781
law 3800
subst 3784 3780 3777 3799 3801
+ 3773 1
= 3803 537
spec 1965 104 1966
spec 3804 3771 3805
subst 3776 3781 3778 3802 3806
subst 3776 3778 3751 3779 3807
+ 3770 2449
+ 3773 2470
= 3810 3803
= 2470 1
* 76 885
* 118 3143
= 3814 1
+ 77 1595
+ 123 1597
= 3817 1
+ 253 1595
+ 287 1597
= 3820 321
refl 3819
law 3822
subst 3821 1595 103 1603 3823
= 3817 1607
refl 3816
law 3826
subst 3825 77 253 1369 3827
subst 3818 3819 3771 3824 3828
spec 1568 98 2317
subst 3815 3816 3771 3829 3830
= 2470 119
refl 2449
law 3833
subst 3832 374 885 3163 3834
subst 3812 3813 3771 3831 3835
refl 3809
law 3837
subst 3811 2449 3771 3836 3838
+ 1 2470
= 2471 3840
= 2435 1
* 74 3143
* 76 3174
= 3844 1
+ 75 1545
+ 231 1547
= 3847 1
+ 254 1545
+ 288 1547
= 3850 323
refl 3849
law 3852
subst 3851 1545 104 1553 3853
= 3847 1557
refl 3846
law 3856
subst 3855 75 254 1375 3857
subst 3848 3849 3770 3854 3858
spec 2353 96 2354
subst 3845 3846 3770 3859 3860
= 2435 77
refl 2448
law 3863
subst 3862 665 3143 3192 3864
subst 3842 3843 3770 3861 3865
refl 2450
law 3867
subst 3841 2448 3770 3866 3868
subst 3769 3809 3772 3839 3869
subst 3769 3772 3751 3808 3870
refl 2451
law 3872
subst 3768 2450 3751 3871 3873
subst 3749 3752 3583 3767 3874
refl 3746
law 3876
subst 3748 2451 3583 3875 3877
+ 1 2472
= 2473 3879
refl 2452
law 3881
subst 3880 101 276 1419 3882
subst 3580 3746 3584 3878 3883
subst 3580 3584 3227 3745 3884
refl 2467
law 3886
subst 3579 2452 3227 3885 3887
subst 2504 3468 3228 3577 3888
subst 2504 3228 266 3467 3889
subst 2504 266 2505 3221 3890
subst 2504 2505 2468 2517 3891
mp 2469 2497 3892
intro 3893
+ 46 2509
+ 2499 719
= 3895 3896
= 1 2500
subst 3898 80 87 117 2901
+ 2463 2461
refl 3900
law 3901
subst 3897 87 80 3899 3902
mp 2466 3894 3903
mp 2458 2459 3904
intro 3905
mp 2446 2447 3906
intro 3907
mp 2433 117 3908
intro 3909
gen 3910
mp 91 117 3911
intro 3912
dne 3913
mp 2420 117 3914
intro 3915
gen 3916
mp 94 117 3917
intro 3918
dne 3919
intro 3920
mp 115 2411 3921
intro 3922
gen 3923
gen 3924
gen 3925
gen 3926
gen 3927
gen 3928
gen 3929
gen 3930
intro 3931
+ 82 17
* 3933 5
= 3934 1
* 1 18
* 5 3933
= 3937 1
* 1 17
+ 3939 55
* 5 82
* 5 17
+ 3941 3942
= 3943 1
+ 61 55
* 82 5
+ 3946 3942
+ 3946 1
= 3947 3948
spec 57 1 117
spec 56 5 3950
refl 3945
law 3952
subst 3949 55 50 3951 3953
+ 1 3942
= 3943 3955
spec 56 17 3950
refl 3940
law 3958
subst 3956 3939 61 3957 3959
subst 3944 3945 68 3954 3960
* 5 372
+ 3941 50
= 3962 3963
spec 65 1 117
spec 64 17 3965
spec 3964 5 3966
subst 3938 3940 68 3961 3967
* 3933 1
* 1 3933
= 3969 3970
spec 57 18 117
spec 3971 1 3972
subst 3935 3936 68 3968 3973
gen 3974
gen 3975
gen 3976
mp 72 3932 3977
intro 3978
s 1
+ 5 3980
* 17 3981
* 17 3980
+ 60 3983
= 3982 3984
imp 63 3985
all 3986
+ 1 0
* 5 3988
* 5 0
+ 50 3990
= 3989 3991
ind 63
+ 5 0
* 17 3994
= 3995 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 3999 4000
* 17 0
= 1 4002
mul0 5
law 4004
refl 3990
law 4006
subst 4003 3990 0 4005 4007
refl 3998
law 4009
subst 4001 0 3990 4008 4010
= 1 3999
add0 50
law 4013
subst 4012 3998 50 4014 4010
subst 3997 3998 3991 4011 4015
= 3995 61
add0 1
law 4018
refl 3989
law 4020
subst 4017 3988 1 4019 4021
subst 3996 50 3991 4016 4022
mp 3992 3993 4023
+ 17 6
* 82 4025
= 4026 1
* 17 9
s 18
* 82 4029
= 4030 1
+ 59 17
* 82 18
+ 4033 82
= 4034 1
+ 62 17
* 82 17
+ 4037 3946
+ 4038 82
= 4039 1
+ 61 17
+ 60 4041
+ 3946 82
+ 4037 4043
+ 4037 1
= 4044 4045
* 82 6
= 1 4047
mulS 17 1
law 4049
refl 3983
law 4051
subst 4048 3983 4041 4050 4052
refl 4042
law 4054
subst 4046 4041 3983 4053 4055
+ 4038 1
+ 4037 3948
= 4057 4058
* 98 82
+ 4060 5
+ 4061 1
+ 4060 8
= 4062 4063
all 4064
spec 23 60 117
spec 4065 61 4066
spec 4059 17 4067
subst 4040 4042 3984 4056 4068
= 4034 1341
refl 4032
law 4071
subst 4070 59 62 117 4072
subst 4035 4036 3984 4069 4073
mulS 17 8
law 4075
subst 4031 4032 3984 4074 4076
= 4026 1081
addS 5 1
law 4079
refl 3982
law 4081
subst 4078 3981 9 4080 4082
subst 4027 4028 3984 4077 4083
intro 4084
gen 4085
mp 3987 4024 4086
gen 4087
gen 4088
mp 66 3979 4089
intro 4090
* 5 3980
* 3980 5
= 4092 4093
imp 56 4094
all 4095
= 719 42
ind 56
= 3990 1
* 0 5
= 1 4100
spec 43 1 117
refl 42
law 4103
subst 4101 42 0 4102 4104
mul0 1
law 4106
subst 4099 0 42 4105 4107
mp 4097 4098 4108
* 17 6
= 4110 1
+ 50 5
+ 60 17
= 4113 1
+ 55 5
* 6 17
= 1 4116
spec 53 1 117
spec 52 5 4118
refl 4093
law 4120
subst 4117 4093 4115 4119 4121
+ 1 17
= 4113 4123
refl 4112
law 4125
subst 4124 50 55 117 4126
subst 4114 4115 4093 4122 4127
mulS 5 1
law 4129
subst 4111 4112 4093 4128 4130
intro 4131
gen 4132
mp 4096 4109 4133
gen 4134
mp 58 4091 4135
intro 4136
* 6 3980
+ 4092 3980
= 4138 4139
imp 52 4140
all 4141
* 3980 0
+ 719 0
= 4143 4144
ind 52
* 6 0
= 4147 1
= 0 1
+ 3990 0
= 1 4150
add0 719
law 4152
refl 4144
law 4154
subst 4151 4144 719 4153 4155
= 1 3990
refl 719
law 4158
subst 4157 719 0 4107 4159
subst 4149 719 4144 4156 4160
mul0 3980
law 4162
subst 4148 0 4144 4161 4163
mp 4145 4146 4164
s 17
* 4166 6
= 4167 1
+ 49 6
* 4166 5
+ 4170 4166
= 4171 1
+ 51 6
+ 60 5
+ 4174 4166
= 4175 1
+ 51 5
s 4177
+ 4174 17
s 4179
= 4180 1
+ 4112 1
s 4182
+ 4113 5
s 4184
= 4185 1
+ 4112 3980
+ 4113 6
+ 1 6
= 4188 4189
= 1 4110
refl 4092
law 4192
subst 4191 4092 4112 4130 4193
refl 4187
law 4195
subst 4190 4112 4092 4194 4196
= 1 4188
addS 4112 1
law 4199
subst 4198 4187 4183 4200 4196
subst 4186 4187 4139 4197 4201
= 4180 3980
+ 4174 1
+ 4000 5
= 4204 4205
+ 4037 5
+ 4207 1
+ 4045 5
= 4208 4209
all 4210
spec 29 50 117
spec 4211 1 4212
spec 4206 5 4213
refl 4178
law 4215
subst 4203 4177 4182 4214 4216
subst 4181 4183 4139 4202 4217
addS 51 5
law 4219
subst 4176 4178 4139 4218 4220
+ 1 4166
= 4171 4222
refl 4169
law 4224
subst 4223 49 51 117 4225
subst 4172 4173 4139 4221 4226
mulS 6 1
law 4228
subst 4168 4169 4139 4227 4229
intro 4230
gen 4231
mp 4142 4165 4232
gen 4233
mp 54 4137 4234
intro 4235
* 5 45
= 4237 1
+ 719 1
+ 3990 5
= 4240 1
spec 3 1 117
= 4240 13
refl 4239
law 4244
subst 4243 719 0 4107 4245
subst 4241 2 1 4242 4246
mulS 1 0
law 4248
subst 4238 4239 1 4247 4249
gen 4250
mp 48 4236 4251
intro 4252
* 0 3980
= 4254 0
imp 43 4255
all 4256
* 0 0
= 4258 0
ind 43
mul0 0
law 4261
mp 4259 4260 4262
* 0 6
= 4264 1
+ 42 0
+ 4100 0
= 4267 1
add0 42
law 4269
subst 4268 42 0 117 4270
mulS 0 1
law 4272
subst 4265 4266 0 4271 4273
intro 4274
gen 4275
mp 4257 4263 4276
mp 44 4253 4277
intro 4278
+ 17 3980
= 4280 3981
imp 4281 37
imp 38 4282
all 4283
= 3994 3988
= 5 1
imp 4285 4286
ind 38
= 17 1
+ 17 0
= 4290 1
subst 4291 3988 1 4019 117
= 1 4290
add0 5
law 4294
refl 3994
law 4296
subst 4293 3994 5 4295 4297
subst 4289 3994 1 4292 4298
intro 4299
mp 4287 4288 4300
s 25
= 4302 9
inj 25 8
law 4304
+ 82 5
s 4306
= 4307 1
+ 82 6
= 4309 1
subst 4310 3981 9 4080 117
= 1 4309
addS 17 1
law 4313
refl 4280
law 4315
subst 4312 4280 4302 4314 4316
subst 4308 4280 9 4311 4317
mp 4303 4305 4318
mp 36 117 4319
intro 4320
intro 4321
gen 4322
mp 4284 4301 4323
gen 4324
gen 4325
mp 41 4279 4326
intro 4327
+ 82 18
= 4329 1
+ 3933 5
= 4331 1
+ 5 17
+ 4333 1
+ 17 82
+ 4335 1
+ 17 372
= 4336 4337
+ 4306 1
+ 82 8
= 4339 4340
all 4341
spec 23 5 117
spec 4342 17 4343
spec 4338 1 4344
= 4331 13
spec 1342 5 1343
refl 19
law 4348
subst 4346 18 4333 4347 4349
subst 4332 4334 31 4345 4350
= 1 4331
+ 3933 1
+ 82 25
= 4353 4354
spec 1951 5 1952
spec 4355 1 4356
subst 4352 19 20 4357 4349
subst 4330 19 31 4351 4358
gen 4359
gen 4360
gen 4361
mp 35 4328 4362
intro 4363
+ 17 13
+ 4306 17
= 1 4366
spec 1951 1 1952
spec 4341 5 4368
refl 26
law 4370
subst 4367 26 4365 4369 4371
= 4329 372
= 25 4123
spec 15 5 117
spec 4374 1 4375
refl 20
law 4377
subst 4373 8 13 4376 4378
subst 4330 4365 26 4372 4379
subst 4332 20 26 4380 4357
gen 4381
gen 4382
gen 4383
mp 30 4364 4384
intro 4385
+ 18 3980
+ 17 3981
= 4387 4388
imp 21 4389
all 4390
+ 8 0
+ 5 3988
= 4392 4393
ind 21
+ 18 0
= 4396 1
= 18 25
= 1 3994
refl 3988
law 4400
subst 4399 3988 1 4019 4401
refl 8
law 4403
subst 4398 1 3988 4402 4404
add0 8
law 4406
subst 4397 8 4393 4405 4407
mp 4394 4395 4408
+ 3933 6
= 4410 1
s 19
s 4331
= 4413 1
s 20
s 4329
= 4416 1
+ 17 9
+ 82 4029
= 4419 372
= 1 4025
refl 3981
law 4422
subst 4421 3981 9 4080 4423
refl 4418
law 4425
subst 4420 9 3981 4424 4426
= 1 4419
addS 17 8
law 4429
subst 4428 4418 4415 4430 4426
subst 4417 4418 4388 4427 4431
= 4413 3980
refl 4412
law 4434
subst 4433 19 20 117 4435
subst 4414 4415 4388 4432 4436
addS 18 1
law 4438
subst 4411 4412 4388 4437 4439
intro 4440
gen 4441
mp 4391 4409 4442
gen 4443
gen 4444
mp 24 4386 4445
intro 4446
+ 3980 5
= 3981 4448
imp 14 4449
all 4450
= 3988 2
ind 14
= 3994 1
+ 0 5
= 1 4455
refl 2
law 4457
subst 4456 2 1 4242 4458
subst 4454 1 2 4459 4019
mp 4452 4453 4460
= 4025 1
= 4029 1
s 13
+ 6 17
= 1 4465
spec 11 1 117
spec 10 5 4467
refl 4448
law 4469
subst 4466 4448 4464 4468 4470
= 4029 3980
refl 9
law 4473
subst 4472 8 13 117 4474
subst 4463 4464 4448 4471 4475
subst 4462 9 4448 4476 4080
intro 4477
gen 4478
mp 4451 4461 4479
gen 4480
mp 16 4447 4481
intro 4482
+ 6 3980
s 3981
= 4484 4485
imp 10 4486
all 4487
+ 3980 0
s 3988
= 4489 4490
ind 10
+ 6 0
= 4493 1
= 6 3980
refl 3980
law 4496
subst 4495 1 3988 4402 4497
add0 3980
law 4499
subst 4494 3980 4490 4498 4500
mp 4491 4492 4501
+ 4166 6
= 4503 1
s 7
+ 4166 5
s 4506
= 4507 1
s 9
s 4029
= 4510 3980
refl 4509
law 4512
subst 4511 9 3981 4424 4513
= 4507 3980
refl 4505
law 4516
subst 4515 7 9 117 4517
subst 4508 4509 4485 4514 4518
addS 6 1
law 4520
subst 4504 4505 4485 4519 4521
intro 4522
gen 4523
mp 4488 4502 4524
gen 4525
mp 12 4483 4526
intro 4527
+ 0 3980
= 4529 3980
imp 3 4530
all 4531
+ 0 0
= 4533 0
ind 3
add0 0
law 4536
mp 4534 4535 4537
+ 0 6
= 4539 1
s 2
s 4455
= 4542 3980
refl 4541
law 4544
subst 4543 2 1 117 4545
addS 0 1
law 4547
subst 4540 4541 3980 4546 4548
intro 4549
gen 4550
mp 4532 4538 4551
mp 4 4528 4552"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, ((((n2 + ((n4 * n0) + (n5 * n1))) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((n3 + ((n5 * n0) + (n4 * n1))) + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((n2 + ((n4 * n0) + (n5 * n1))) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((n3 + ((n5 * n0) + (n4 * n1))) + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (∃ n9 : Nat, (((n2 + ((n4 * n0) + (n5 * n1))) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((n3 + ((n5 * n0) + (n4 * n1))) + (n6 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (((n2 + ((n4 * n0) + (n5 * n1))) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((n3 + ((n5 * n0) + (n4 * n1))) + (n6 + ((n0 * n8) + (n1 * n9))))))))))))))))) :=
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
