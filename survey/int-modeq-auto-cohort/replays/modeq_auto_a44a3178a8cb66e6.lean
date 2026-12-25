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
* 0 26
v n2
* 11 28
+ 27 29
* 1 26
* 12 28
+ 31 32
* 2 26
* 5 28
+ 34 35
* 36 3
* 5 26
* 2 28
+ 38 39
* 40 6
+ 37 41
+ 33 42
+ 30 43
* 11 26
* 0 28
+ 45 46
* 12 26
* 1 28
+ 48 49
* 40 3
* 36 6
+ 51 52
+ 50 53
+ 47 54
= 44 55
imp 56 19
all 57
imp 58 19
imp 59 19
all 60
imp 61 19
imp 25 62
all 63
all 64
all 65
all 66
all 67
all 68
all 69
all 70"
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
* 6 1
* 5 1
+ 46 1
= 45 47
all 48
all 49
* 1 5
= 46 51
all 52
all 53
* 17 8
* 17 5
* 17 1
+ 56 57
= 55 58
all 59
all 60
all 61
* 18 1
+ 57 46
= 63 64
all 65
all 66
all 67
* 56 1
* 17 46
= 69 70
all 71
all 72
all 73
v n7
v n4
v n8
* 77 5
v n9
* 79 1
+ 78 80
+ 76 81
+ 75 82
v n6
v n5
* 79 5
* 77 1
+ 86 87
+ 85 88
+ 84 89
= 83 90
bot
imp 91 92
all 93
imp 94 92
imp 95 92
all 96
hyp
* 77 76
v n3
* 75 100
+ 99 101
* 85 76
* 84 100
+ 103 104
* 79 76
v n10
* 107 100
+ 106 108
* 109 5
* 107 76
* 79 100
+ 111 112
* 113 1
+ 110 114
+ 105 115
+ 102 116
* 75 76
* 77 100
+ 118 119
* 84 76
* 85 100
+ 121 122
* 113 5
* 109 1
+ 124 125
+ 123 126
+ 120 127
= 117 128
imp 129 92
all 130
imp 131 92
imp 132 92
all 133
imp 134 92
* 79 85
+ 136 99
* 84 85
+ 138 118
* 107 85
v n11
* 141 76
+ 140 142
* 143 5
* 141 85
+ 145 111
* 146 1
+ 144 147
+ 139 148
+ 137 149
* 77 85
+ 151 106
* 75 85
+ 153 121
* 146 5
* 143 1
+ 155 156
+ 154 157
+ 152 158
= 150 159
imp 160 92
all 161
imp 162 92
imp 163 92
all 164
imp 165 92
* 109 17
+ 167 114
+ 105 168
+ 102 169
* 113 17
+ 171 125
+ 123 172
+ 120 173
= 170 174
imp 175 92
all 176
imp 177 92
spec 164 5 98
* 84 17
+ 101 180
* 76 100
* 85 17
+ 182 183
* 79 17
+ 119 185
* 186 5
* 77 17
+ 112 188
* 189 1
+ 187 190
+ 184 191
+ 181 192
* 75 17
+ 104 194
* 76 17
+ 122 196
* 189 5
* 186 1
+ 198 199
+ 197 200
+ 195 201
= 193 202
spec 176 1 98
* 83 100
* 90 17
+ 205 206
* 90 100
* 83 17
+ 208 209
= 207 210
+ 193 210
+ 202 210
= 212 213
+ 167 124
+ 105 215
+ 102 216
+ 217 1
+ 171 110
+ 123 219
+ 120 220
+ 221 1
= 218 222
= 217 221
imp 223 224
* 143 100
* 146 17
+ 226 227
+ 139 228
+ 137 229
+ 230 1
= 231 8
= 230 5
imp 232 233
all 234
spec 40 193 98
spec 235 202 236
spec 225 210 237
mp 214 238 98
intro 239
* 107 17
+ 241 86
+ 84 242
+ 75 243
* 244 76
* 107 5
+ 185 246
+ 85 247
+ 77 248
* 249 100
+ 245 250
+ 217 251
= 252 1
+ 202 207
+ 221 251
= 222 255
* 249 76
* 244 100
+ 257 258
= 1 259
refl 207
law 261
subst 260 207 210 98 262
refl 213
law 264
subst 256 210 207 263 265
* 17 77
* 1 267
* 17 79
* 1 269
* 100 77
* 1 271
* 100 79
* 1 273
* 5 267
* 5 269
* 5 271
* 5 273
* 17 76
* 17 85
* 17 84
* 17 75
* 100 76
* 100 85
* 100 84
* 100 75
+ 285 286
+ 284 287
+ 283 288
+ 282 289
+ 281 290
+ 280 291
+ 279 292
+ 278 293
+ 277 294
+ 276 295
+ 275 296
+ 274 297
+ 272 298
+ 270 299
+ 268 300
+ 221 259
= 1 302
= 302 1
+ 284 285
+ 282 305
+ 279 306
+ 278 307
+ 275 308
+ 272 309
+ 270 310
+ 283 286
+ 281 312
+ 280 313
+ 277 314
+ 276 315
+ 274 316
+ 268 317
+ 311 318
* 100 107
* 5 320
* 76 79
* 5 322
* 17 273
* 76 107
* 17 325
* 76 84
* 76 75
+ 327 328
+ 271 329
+ 284 330
+ 326 331
+ 324 332
+ 323 333
+ 321 334
* 5 325
* 17 320
* 17 322
* 76 85
* 76 77
+ 339 340
+ 286 341
+ 285 342
+ 338 343
+ 337 344
+ 336 345
+ 278 346
+ 335 347
= 348 1
+ 268 299
+ 270 350
+ 278 1
+ 321 352
+ 321 1
+ 278 354
= 353 355
* 76 141
* 17 357
+ 358 8
+ 358 1
+ 5 360
= 359 361
all 362
spec 34 270 98
spec 363 268 364
spec 356 299 365
+ 310 318
+ 270 367
+ 334 347
+ 321 369
= 370 354
= 369 1
+ 268 298
+ 272 373
+ 323 352
+ 323 1
+ 278 376
= 375 377
* 85 107
* 17 379
+ 380 8
+ 380 1
+ 5 382
= 381 383
all 384
spec 34 272 98
spec 385 268 386
spec 378 298 387
+ 309 318
+ 272 389
+ 333 347
+ 323 391
= 392 376
= 391 1
+ 274 296
+ 268 395
+ 275 396
+ 328 340
+ 327 398
+ 339 399
+ 271 400
+ 286 401
+ 285 402
+ 284 403
+ 326 404
+ 338 405
+ 337 406
+ 336 407
+ 278 408
+ 324 409
= 410 1
+ 275 395
+ 268 412
+ 324 408
+ 278 414
= 415 352
+ 336 1
+ 324 417
+ 324 1
+ 336 419
= 418 420
* 100 325
+ 422 8
+ 422 1
+ 5 424
= 423 425
all 426
spec 34 275 98
spec 427 274 428
spec 421 296 429
refl 413
law 431
subst 416 412 298 430 432
+ 324 352
+ 278 419
= 434 435
spec 427 268 428
spec 436 395 437
subst 411 413 373 433 438
+ 308 318
+ 275 440
+ 332 347
+ 324 442
= 443 419
= 442 1
+ 277 293
+ 276 446
+ 274 447
+ 268 448
+ 278 449
+ 338 404
+ 337 451
+ 336 452
+ 278 453
+ 326 454
= 455 1
+ 278 448
+ 268 457
+ 326 453
+ 278 459
= 460 352
= 459 1
+ 278 447
+ 274 463
+ 326 452
+ 336 465
= 466 417
= 465 1
+ 278 446
+ 276 469
+ 326 451
+ 337 471
+ 337 1
= 472 473
+ 338 1
+ 326 475
+ 326 1
+ 338 477
= 476 478
* 85 141
* 100 480
+ 481 8
+ 481 1
+ 5 483
= 482 484
all 485
spec 34 278 98
spec 486 277 487
spec 479 293 488
refl 470
law 490
subst 474 469 295 489 491
+ 326 473
+ 337 477
= 493 494
spec 486 276 487
spec 495 446 496
subst 468 470 296 492 497
refl 464
law 499
subst 467 463 296 498 500
+ 326 417
+ 336 477
= 502 503
spec 486 274 487
spec 504 447 505
subst 462 464 395 501 506
refl 458
law 508
subst 461 457 395 507 509
+ 326 352
+ 278 477
= 511 512
spec 486 268 487
spec 513 448 514
subst 456 458 396 510 515
+ 307 318
+ 278 517
+ 331 347
+ 326 519
= 520 477
= 519 1
+ 277 292
+ 276 523
+ 274 524
+ 268 525
+ 279 526
+ 338 403
+ 337 528
+ 336 529
+ 278 530
+ 284 531
= 532 1
+ 279 525
+ 268 534
+ 284 530
+ 278 536
= 537 352
= 536 1
+ 279 524
+ 274 540
+ 284 529
+ 336 542
= 543 417
= 542 1
+ 279 523
+ 276 546
+ 284 528
+ 337 548
= 549 473
+ 284 475
+ 284 1
+ 338 552
= 551 553
+ 327 8
+ 327 1
+ 5 556
= 555 557
all 558
spec 34 279 98
spec 559 277 560
spec 554 292 561
refl 547
law 563
subst 550 546 446 562 564
+ 284 473
+ 337 552
= 566 567
spec 559 276 560
spec 568 523 569
subst 545 547 447 565 570
refl 541
law 572
subst 544 540 447 571 573
+ 284 417
+ 336 552
= 575 576
spec 559 274 560
spec 577 524 578
subst 539 541 448 574 579
refl 535
law 581
subst 538 534 448 580 582
+ 284 352
+ 278 552
= 584 585
spec 559 268 560
spec 586 525 587
subst 533 535 449 583 588
+ 306 318
+ 279 590
+ 330 347
+ 284 592
= 593 552
= 592 1
+ 281 289
+ 280 596
+ 277 597
+ 276 598
+ 274 599
+ 268 600
+ 282 601
+ 286 400
+ 285 603
+ 338 604
+ 337 605
+ 336 606
+ 278 607
+ 271 608
= 609 1
+ 282 600
+ 268 611
+ 271 607
+ 278 613
= 614 352
= 613 1
+ 282 599
+ 274 617
+ 271 606
+ 336 619
= 620 417
= 619 1
+ 282 598
+ 276 623
+ 271 605
+ 337 625
= 626 473
= 625 1
+ 282 597
+ 277 629
+ 271 604
+ 338 631
= 632 475
= 631 1
+ 282 596
+ 280 635
+ 271 603
+ 285 637
+ 285 1
= 638 639
+ 286 1
+ 271 641
+ 271 1
+ 286 643
= 642 644
+ 322 8
+ 322 1
+ 5 647
= 646 648
all 649
spec 34 282 98
spec 650 281 651
spec 645 289 652
refl 636
law 654
subst 640 635 291 653 655
+ 271 639
+ 285 643
= 657 658
spec 650 280 651
spec 659 596 660
subst 634 636 292 656 661
refl 630
law 663
subst 633 629 292 662 664
+ 271 475
+ 338 643
= 666 667
spec 650 277 651
spec 668 597 669
subst 628 630 523 665 670
refl 624
law 672
subst 627 623 523 671 673
+ 271 473
+ 337 643
= 675 676
spec 650 276 651
spec 677 598 678
subst 622 624 524 674 679
refl 618
law 681
subst 621 617 524 680 682
+ 271 417
+ 336 643
= 684 685
spec 650 274 651
spec 686 599 687
subst 616 618 525 683 688
refl 612
law 690
subst 615 611 525 689 691
+ 271 352
+ 278 643
= 693 694
spec 650 268 651
spec 695 600 696
subst 610 612 526 692 697
+ 305 318
+ 282 699
+ 329 347
+ 271 701
= 702 643
= 701 1
+ 283 287
+ 281 705
+ 280 706
+ 277 707
+ 276 708
+ 274 709
+ 268 710
+ 284 711
+ 339 398
+ 286 713
+ 285 714
+ 338 715
+ 337 716
+ 336 717
+ 278 718
+ 327 719
= 720 1
+ 284 710
+ 268 722
+ 327 718
+ 278 724
= 725 352
= 724 1
+ 284 709
+ 274 728
+ 327 717
+ 336 730
= 731 417
= 730 1
+ 284 708
+ 276 734
+ 327 716
+ 337 736
= 737 473
= 736 1
+ 284 707
+ 277 740
+ 327 715
+ 338 742
= 743 475
= 742 1
+ 284 706
+ 280 746
+ 327 714
+ 285 748
= 749 639
= 748 1
+ 284 705
+ 281 752
+ 327 713
+ 286 754
= 755 641
+ 339 1
+ 327 757
+ 339 556
= 758 759
* 85 75
+ 761 8
+ 761 1
+ 5 763
= 762 764
all 765
spec 34 284 98
spec 766 283 767
spec 760 287 768
refl 753
law 770
subst 756 752 289 769 771
+ 327 641
+ 286 556
= 773 774
spec 766 281 767
spec 775 705 776
subst 751 753 596 772 777
refl 747
law 779
subst 750 746 596 778 780
+ 327 639
+ 285 556
= 782 783
spec 766 280 767
spec 784 706 785
subst 745 747 597 781 786
refl 741
law 788
subst 744 740 597 787 789
+ 327 475
+ 338 556
= 791 792
spec 766 277 767
spec 793 707 794
subst 739 741 598 790 795
refl 735
law 797
subst 738 734 598 796 798
+ 327 473
+ 337 556
= 800 801
spec 766 276 767
spec 802 708 803
subst 733 735 599 799 804
refl 729
law 806
subst 732 728 599 805 807
+ 327 417
+ 336 556
= 809 810
spec 766 274 767
spec 811 709 812
subst 727 729 600 808 813
refl 723
law 815
subst 726 722 600 814 816
+ 327 352
+ 278 556
= 818 819
spec 766 268 767
spec 820 710 821
subst 721 723 601 817 822
+ 285 318
+ 284 824
+ 328 347
+ 327 826
= 827 556
= 826 1
+ 285 317
+ 268 830
+ 328 346
+ 278 832
= 833 352
= 832 1
+ 285 316
+ 274 836
+ 328 345
+ 336 838
= 839 417
= 838 1
+ 285 315
+ 276 842
+ 328 344
+ 337 844
= 845 473
= 844 1
+ 285 314
+ 277 848
+ 328 343
+ 338 850
= 851 475
= 850 1
+ 285 313
+ 280 854
+ 328 342
+ 285 856
= 857 639
= 856 1
+ 285 312
+ 281 860
+ 328 341
+ 286 862
= 863 641
+ 328 757
+ 328 1
+ 339 866
= 865 867
* 85 77
+ 869 8
+ 869 1
+ 5 871
= 870 872
all 873
spec 34 285 98
spec 874 283 875
spec 868 286 876
refl 861
law 878
subst 864 860 705 877 879
+ 328 641
+ 286 866
= 881 882
spec 874 281 875
spec 883 312 884
subst 859 861 706 880 885
refl 855
law 887
subst 858 854 706 886 888
+ 328 639
+ 285 866
= 890 891
spec 874 280 875
spec 892 313 893
subst 853 855 707 889 894
refl 849
law 896
subst 852 848 707 895 897
+ 328 475
+ 338 866
= 899 900
spec 874 277 875
spec 901 314 902
subst 847 849 708 898 903
refl 843
law 905
subst 846 842 708 904 906
+ 328 473
+ 337 866
= 908 909
spec 874 276 875
spec 910 315 911
subst 841 843 709 907 912
refl 837
law 914
subst 840 836 709 913 915
+ 328 417
+ 336 866
= 917 918
spec 874 274 875
spec 919 316 920
subst 835 837 710 916 921
refl 831
law 923
subst 834 830 710 922 924
+ 328 352
+ 278 866
= 926 927
spec 874 268 875
spec 928 317 929
subst 829 831 711 925 930
refl 825
law 932
subst 828 824 711 931 933
+ 329 1
+ 327 866
= 935 936
+ 761 5
+ 938 1
= 939 762
all 940
spec 23 284 98
spec 941 285 942
spec 937 318 943
subst 704 825 712 934 944
subst 704 712 601 823 945
refl 700
law 947
subst 703 699 601 946 948
+ 330 1
+ 271 935
= 950 951
+ 322 5
+ 953 1
= 954 646
all 955
spec 23 282 98
spec 956 305 957
spec 952 318 958
subst 595 700 602 949 959
subst 595 602 526 698 960
refl 591
law 962
subst 594 590 526 961 963
+ 331 1
+ 284 950
= 965 966
+ 327 5
+ 968 1
= 969 555
all 970
spec 23 279 98
spec 971 306 972
spec 967 318 973
subst 522 591 527 964 974
subst 522 527 449 589 975
refl 518
law 977
subst 521 517 449 976 978
+ 332 1
+ 326 965
= 980 981
+ 481 5
+ 983 1
= 984 482
all 985
spec 23 278 98
spec 986 307 987
spec 982 318 988
subst 445 518 450 979 989
subst 445 450 396 516 990
refl 441
law 992
subst 444 440 396 991 993
+ 333 1
+ 324 980
= 995 996
+ 422 5
+ 998 1
= 999 423
all 1000
spec 23 275 98
spec 1001 308 1002
spec 997 318 1003
subst 394 441 397 994 1004
subst 394 397 373 439 1005
refl 390
law 1007
subst 393 389 373 1006 1008
+ 334 1
+ 323 995
= 1010 1011
+ 380 5
+ 1013 1
= 1014 381
all 1015
spec 23 272 98
spec 1016 309 1017
spec 1012 318 1018
subst 372 390 374 1009 1019
subst 372 374 350 388 1020
refl 368
law 1022
subst 371 367 350 1021 1023
+ 335 1
+ 321 1010
= 1025 1026
+ 358 5
+ 1028 1
= 1029 359
all 1030
spec 23 270 98
spec 1031 310 1032
spec 1027 318 1033
subst 349 368 351 1024 1034
subst 349 351 301 366 1035
+ 311 207
+ 335 259
= 1038 1025
= 259 1
+ 277 312
+ 274 1041
+ 280 281
+ 276 1043
+ 268 1044
+ 1042 1045
+ 338 341
+ 336 1047
+ 337 287
+ 278 1049
+ 1048 1050
= 1051 1
+ 268 316
+ 274 1053
+ 336 352
+ 278 417
= 1055 1056
* 17 480
+ 1058 8
+ 1058 1
+ 5 1060
= 1059 1061
all 1062
spec 34 274 98
spec 1063 268 1064
spec 1057 316 1065
+ 1041 1045
+ 274 1067
+ 1047 1050
+ 336 1069
= 1070 417
= 1069 1
+ 276 314
+ 268 1073
+ 277 1074
+ 337 343
+ 278 1076
+ 338 1077
= 1078 1
+ 277 1073
+ 268 1080
+ 338 1076
+ 278 1082
= 1083 352
+ 338 473
+ 337 475
= 1085 1086
* 100 379
+ 1088 8
+ 1088 1
+ 5 1090
= 1089 1091
all 1092
spec 34 277 98
spec 1093 276 1094
spec 1087 314 1095
refl 1081
law 1097
subst 1084 1080 316 1096 1098
+ 338 352
+ 278 475
= 1100 1101
spec 1093 268 1094
spec 1102 1073 1103
subst 1079 1081 1053 1099 1104
+ 312 1045
+ 277 1106
+ 341 1050
+ 338 1108
= 1109 475
= 1108 1
+ 281 286
+ 280 1112
+ 276 1113
+ 268 1114
+ 283 1115
+ 286 340
+ 285 1117
+ 337 1118
+ 278 1119
+ 339 1120
= 1121 1
+ 283 1114
+ 268 1123
+ 339 1119
+ 278 1125
= 1126 352
= 1125 1
+ 283 1113
+ 276 1129
+ 339 1118
+ 337 1131
= 1132 473
= 1131 1
+ 283 1112
+ 280 1135
+ 339 1117
+ 285 1137
= 1138 639
+ 339 641
+ 286 757
= 1140 1141
* 85 84
+ 1143 8
+ 1143 1
+ 5 1145
= 1144 1146
all 1147
spec 34 283 98
spec 1148 281 1149
spec 1142 286 1150
refl 1136
law 1152
subst 1139 1135 313 1151 1153
+ 339 639
+ 285 757
= 1155 1156
spec 1148 280 1149
spec 1157 1112 1158
subst 1134 1136 314 1154 1159
refl 1130
law 1161
subst 1133 1129 314 1160 1162
+ 339 473
+ 337 757
= 1164 1165
spec 1148 276 1149
spec 1166 1113 1167
subst 1128 1130 1073 1163 1168
refl 1124
law 1170
subst 1127 1123 1073 1169 1171
+ 339 352
+ 278 757
= 1173 1174
spec 1148 268 1149
spec 1175 1114 1176
subst 1122 1124 1074 1172 1177
+ 286 1045
+ 283 1179
+ 340 1050
+ 339 1181
= 1182 757
= 1181 1
+ 286 1044
+ 268 1185
+ 340 1049
+ 278 1187
= 1188 352
= 1187 1
+ 286 1043
+ 276 1191
+ 340 287
+ 337 1193
= 1194 473
= 1193 1
+ 286 281
+ 280 1197
+ 340 286
+ 285 1199
= 1200 639
+ 340 1
+ 1 340
= 1202 1203
spec 15 286 98
spec 1204 281 1205
refl 1198
law 1207
subst 1201 1197 1112 1206 1208
+ 340 639
+ 285 1202
= 1210 1211
* 85 79
+ 1213 8
+ 1213 1
+ 5 1215
= 1214 1216
all 1217
spec 34 286 98
spec 1218 280 1219
spec 1212 281 1220
subst 1196 1198 1113 1209 1221
refl 1192
law 1223
subst 1195 1191 1113 1222 1224
+ 340 473
+ 337 1202
= 1226 1227
spec 1218 276 1219
spec 1228 1043 1229
subst 1190 1192 1114 1225 1230
refl 1186
law 1232
subst 1189 1185 1114 1231 1233
+ 340 352
+ 278 1202
= 1235 1236
spec 1218 268 1219
spec 1237 1044 1238
subst 1184 1186 1115 1234 1239
refl 1180
law 1241
subst 1183 1179 1115 1240 1242
+ 341 1
+ 339 1202
= 1244 1245
+ 1143 5
+ 1247 1
= 1248 1144
all 1249
spec 23 283 98
spec 1250 286 1251
spec 1246 1045 1252
subst 1111 1180 1116 1243 1253
subst 1111 1116 1074 1178 1254
refl 1107
law 1256
subst 1110 1106 1074 1255 1257
+ 1047 1
+ 338 1244
= 1259 1260
+ 1088 5
+ 1262 1
= 1263 1089
all 1264
spec 23 277 98
spec 1265 312 1266
spec 1261 1045 1267
subst 1072 1107 1075 1258 1268
subst 1072 1075 1053 1105 1269
refl 1068
law 1271
subst 1071 1067 1053 1270 1272
+ 1048 1
+ 336 1259
= 1274 1275
+ 1058 5
+ 1277 1
= 1278 1059
all 1279
spec 23 274 98
spec 1280 1041 1281
spec 1276 1045 1282
subst 1052 1068 1054 1273 1283
subst 1052 1054 318 1066 1284
+ 1042 206
+ 1048 258
= 1287 1274
= 258 1
* 1 77
* 5 79
+ 85 84
+ 1291 1292
+ 1290 1293
* 1294 17
* 17 107
+ 84 75
+ 1296 1297
+ 1291 1298
* 1299 100
= 1300 1
* 1290 17
* 1293 17
+ 1302 1303
* 1291 100
* 1298 100
+ 1305 1306
= 1307 1
+ 268 1303
+ 278 1306
= 1310 352
= 1306 1
* 1291 17
* 1292 17
+ 1313 1314
* 1296 100
* 1297 100
+ 1316 1317
= 1318 1
+ 276 1314
+ 337 1317
= 1321 473
= 1317 1
+ 183 180
+ 104 101
= 1325 1
+ 280 180
+ 285 101
= 1328 639
* 75 1
* 1 75
= 1330 1331
spec 53 84 98
spec 1332 17 1333
refl 1327
law 1335
subst 1329 180 281 1334 1336
+ 1 101
= 1325 1338
* 84 1
* 1 84
= 1340 1341
spec 53 85 98
spec 1342 17 1343
refl 1324
law 1345
subst 1339 183 280 1344 1346
subst 1326 1327 1043 1337 1347
* 1297 1
+ 1340 1330
= 1349 1350
+ 75 5
* 1352 1
+ 1330 46
= 1353 1354
all 1355
spec 67 85 98
spec 1356 84 1357
spec 1351 17 1358
subst 1323 1324 1043 1348 1359
refl 1320
law 1361
subst 1322 1314 1043 1360 1362
+ 1 1317
= 1318 1364
= 1316 1
* 5 185
* 17 108
= 1368 57
* 107 1
* 1 107
= 1370 1371
spec 53 79 98
spec 1372 17 1373
refl 1367
law 1375
subst 1369 185 269 1374 1376
* 1296 1
* 17 1370
= 1378 1379
* 100 5
* 1381 1
* 100 46
= 1382 1383
all 1384
spec 73 5 98
spec 1385 79 1386
spec 1380 17 1387
subst 1366 1367 276 1377 1388
refl 1315
law 1390
subst 1365 1313 276 1389 1391
subst 1319 1320 1044 1363 1392
* 1298 1
+ 1378 1349
= 1394 1395
* 100 141
+ 1397 5
* 1398 1
* 1397 1
+ 1400 46
= 1399 1401
all 1402
spec 67 1291 98
spec 1403 1292 1404
spec 1396 17 1405
subst 1312 1315 1044 1393 1406
refl 1309
law 1408
subst 1311 1303 1044 1407 1409
+ 1 1306
= 1307 1411
= 1305 1
* 1 188
* 5 112
= 1415 46
* 1 79
= 80 1417
spec 53 77 98
spec 1418 17 1419
refl 1414
law 1421
subst 1416 188 267 1420 1422
* 1291 1
* 5 80
= 1424 1425
spec 73 1 98
spec 72 77 1427
spec 1426 17 1428
subst 1413 1414 268 1423 1429
refl 1304
law 1431
subst 1412 1302 268 1430 1432
subst 1308 1309 1045 1410 1433
* 1299 1
+ 1424 1394
= 1435 1436
+ 1296 5
* 1438 1
+ 1378 46
= 1439 1440
all 1441
spec 67 1290 98
spec 1442 1293 1443
spec 1437 17 1444
subst 1301 1304 1045 1434 1445
* 1 100
= 258 1447
= 244 1
+ 1291 85
+ 1290 1450
+ 84 1451
+ 1296 84
+ 1291 1453
+ 75 1454
= 1455 1
+ 84 1450
+ 1290 1457
+ 75 1453
+ 1291 1459
+ 1291 1
= 1460 1461
= 1459 1
+ 84 85
+ 1291 1464
+ 75 84
+ 1296 1466
+ 1296 1
= 1467 1468
+ 75 1
+ 1 75
= 1470 1471
spec 15 84 98
spec 1472 85 1473
refl 1465
law 1475
subst 1469 1464 1292 1474 1476
+ 75 1468
+ 1296 1470
= 1478 1479
+ 77 8
+ 77 1
+ 5 1482
= 1481 1483
all 1484
spec 34 84 98
spec 1485 1291 1486
spec 1480 85 1487
subst 1463 1465 1293 1477 1488
refl 1458
law 1490
subst 1462 1457 1293 1489 1491
+ 75 1461
+ 1291 1470
= 1493 1494
spec 1485 1290 1486
spec 1495 1450 1496
subst 1456 1458 1294 1492 1497
= 244 1470
= 243 1
+ 1290 1291
+ 85 1501
+ 1291 1296
+ 84 1503
= 1504 1
+ 85 1291
+ 1290 1506
+ 84 1296
+ 1291 1508
= 1509 1461
+ 84 1
+ 1 84
= 1511 1512
spec 15 85 98
spec 1513 1291 1514
refl 1507
law 1516
subst 1510 1506 1450 1515 1517
+ 84 1461
+ 1291 1511
= 1519 1520
+ 75 8
+ 5 1470
= 1522 1523
all 1524
spec 34 85 98
spec 1525 1290 1526
spec 1521 1291 1527
subst 1505 1507 1451 1518 1528
= 243 1511
= 242 1
+ 1291 1290
+ 1 1296
= 1468 1533
spec 15 1291 98
spec 1534 1290 1535
+ 1291 87
+ 1296 86
= 1538 1468
spec 1418 1 1419
refl 1537
law 1541
subst 1539 87 1290 1540 1542
+ 1 86
= 242 1544
spec 1372 5 1373
refl 88
law 1547
subst 1545 86 1291 1546 1548
subst 1531 1537 1532 1543 1549
subst 1531 1532 1501 1536 1550
refl 89
law 1552
subst 1530 88 1501 1551 1553
subst 1500 1502 1451 1529 1554
refl 90
law 1556
subst 1499 89 1451 1555 1557
subst 1449 1452 1294 1498 1558
refl 206
law 1560
subst 1448 90 1294 1559 1561
subst 1289 1295 1045 1446 1562
refl 1286
law 1564
subst 1288 206 1045 1563 1565
+ 1 258
= 259 1567
= 257 1
* 5 77
+ 76 75
+ 1570 1571
+ 1417 1572
* 1573 100
* 5 107
+ 85 77
+ 269 1576
+ 1575 1577
* 1578 76
= 1579 1
* 1417 100
* 1572 100
+ 1581 1582
* 1575 76
* 1577 76
+ 1584 1585
= 1586 1
+ 274 1582
+ 336 1585
= 1589 417
= 1585 1
* 1570 100
* 1571 100
+ 1592 1593
* 269 76
* 1576 76
+ 1595 1596
= 1597 1
+ 277 1593
+ 338 1596
= 1600 475
= 1596 1
+ 182 101
+ 103 99
= 1604 1
+ 283 101
+ 339 99
= 1607 757
= 87 1290
spec 53 75 98
spec 1609 100 1610
refl 1606
law 1612
subst 1608 101 286 1611 1613
+ 1 99
= 1604 1615
* 85 1
* 1 85
= 1617 1618
spec 53 76 98
spec 1619 100 1620
refl 1603
law 1622
subst 1616 182 283 1621 1623
subst 1605 1606 312 1614 1624
* 1576 1
+ 1617 87
= 1626 1627
+ 84 5
* 1629 1
+ 1340 46
= 1630 1631
all 1632
spec 67 76 98
spec 1633 75 1634
spec 1628 100 1635
subst 1602 1603 312 1625 1636
refl 1599
law 1638
subst 1601 1593 312 1637 1639
+ 1 1596
= 1597 1641
= 1595 1
* 5 119
* 17 106
= 1645 57
spec 1418 100 1419
refl 1644
law 1648
subst 1646 119 271 1647 1649
* 269 1
* 17 80
= 1651 1652
spec 1385 77 1386
spec 1653 100 1654
subst 1643 1644 277 1650 1655
refl 1594
law 1657
subst 1642 1592 277 1656 1658
subst 1598 1599 1041 1640 1659
* 1577 1
+ 1651 1626
= 1661 1662
+ 320 5
* 1664 1
* 320 1
+ 1666 46
= 1665 1667
all 1668
spec 67 1570 98
spec 1669 1571 1670
spec 1663 100 1671
subst 1591 1594 1041 1660 1672
refl 1588
law 1674
subst 1590 1582 1041 1673 1675
+ 1 1585
= 1586 1677
= 1584 1
* 1 112
* 5 111
= 1681 46
spec 1372 100 1373
refl 1680
law 1684
subst 1682 112 273 1683 1685
* 1575 1
* 5 1370
= 1687 1688
spec 72 79 1427
spec 1689 100 1690
subst 1679 1680 274 1686 1691
refl 1583
law 1693
subst 1678 1581 274 1692 1694
subst 1587 1588 1042 1676 1695
* 1578 1
+ 1687 1661
= 1697 1698
* 17 141
+ 1700 5
* 1701 1
* 1700 1
+ 1703 46
= 1702 1704
all 1705
spec 67 1417 98
spec 1706 1572 1707
spec 1699 100 1708
subst 1580 1583 1042 1696 1709
* 1 76
= 257 1711
= 249 1
+ 1570 76
+ 1417 1714
+ 75 1715
+ 269 85
+ 1575 1717
+ 77 1718
= 1719 1
+ 75 1714
+ 1417 1721
+ 77 1717
+ 1575 1723
+ 1575 1
= 1724 1725
= 1723 1
+ 75 76
+ 1570 1728
+ 77 85
+ 269 1730
+ 269 1
= 1731 1732
+ 1 77
= 1482 1734
spec 15 75 98
spec 1735 76 1736
refl 1729
law 1738
subst 1733 1728 1571 1737 1739
+ 77 1732
+ 269 1482
= 1741 1742
+ 79 8
+ 79 1
+ 5 1745
= 1744 1746
all 1747
spec 34 75 98
spec 1748 1570 1749
spec 1743 76 1750
subst 1727 1729 1572 1740 1751
refl 1722
law 1753
subst 1726 1721 1572 1752 1754
+ 77 1725
+ 1575 1482
= 1756 1757
spec 1748 1417 1749
spec 1758 1714 1759
subst 1720 1722 1573 1755 1760
= 249 1482
= 248 1
+ 1417 1570
+ 76 1764
+ 1575 269
+ 85 1766
= 1767 1
+ 76 1570
+ 1417 1769
+ 85 269
+ 1575 1771
= 1772 1725
+ 85 1
+ 1 85
= 1774 1775
spec 15 76 98
spec 1776 1570 1777
refl 1770
law 1779
subst 1773 1769 1714 1778 1780
+ 85 1725
+ 1575 1774
= 1782 1783
+ 84 8
+ 5 1511
= 1785 1786
all 1787
spec 34 76 98
spec 1788 1417 1789
spec 1784 1570 1790
subst 1768 1770 1715 1781 1791
= 248 1774
= 247 1
+ 1570 1417
+ 1 269
= 1732 1796
spec 15 1570 98
spec 1797 1417 1798
+ 1570 80
+ 269 246
= 1801 1732
spec 1372 1 1373
refl 1800
law 1804
subst 1802 80 1417 1803 1805
+ 1 246
= 247 1807
spec 1418 5 1419
refl 81
law 1810
subst 1808 78 1570 1809 1811
subst 1794 1800 1795 1806 1812
subst 1794 1795 1764 1799 1813
refl 82
law 1815
subst 1793 81 1764 1814 1816
subst 1763 1765 1715 1792 1817
refl 83
law 1819
subst 1762 82 1715 1818 1820
subst 1713 1716 1573 1761 1821
refl 205
law 1823
subst 1712 83 1573 1822 1824
subst 1569 1574 1042 1710 1825
subst 1568 205 1042 1826 262
subst 1040 1286 1046 1566 1827
subst 1040 1046 318 1285 1828
refl 1037
law 1830
subst 1039 207 318 1829 1831
+ 1 259
= 302 1833
= 221 1
+ 282 285
+ 279 284
+ 278 1837
+ 275 1838
+ 272 1839
+ 270 1840
+ 1836 1841
+ 271 328
+ 284 327
+ 326 1844
+ 324 1845
+ 323 1846
+ 321 1847
+ 1843 1848
= 1849 1
+ 279 305
+ 278 1851
+ 275 1852
+ 272 1853
+ 270 1854
+ 282 1855
+ 284 329
+ 326 1857
+ 324 1858
+ 323 1859
+ 321 1860
+ 271 1861
= 1862 1
+ 282 1854
+ 270 1864
+ 271 1860
+ 321 1866
= 1867 354
= 1866 1
+ 282 1853
+ 272 1870
+ 271 1859
+ 323 1872
= 1873 376
= 1872 1
+ 282 1852
+ 275 1876
+ 271 1858
+ 324 1878
= 1879 419
= 1878 1
+ 282 1851
+ 278 1882
+ 271 1857
+ 326 1884
= 1885 477
+ 271 552
+ 284 643
= 1887 1888
spec 650 279 651
spec 1889 305 1890
refl 1883
law 1892
subst 1886 1882 307 1891 1893
+ 271 477
+ 326 643
= 1895 1896
spec 650 278 651
spec 1897 1851 1898
subst 1881 1883 308 1894 1899
refl 1877
law 1901
subst 1880 1876 308 1900 1902
+ 271 419
+ 324 643
= 1904 1905
spec 650 275 651
spec 1906 1852 1907
subst 1875 1877 309 1903 1908
refl 1871
law 1910
subst 1874 1870 309 1909 1911
+ 271 376
+ 323 643
= 1913 1914
spec 650 272 651
spec 1915 1853 1916
subst 1869 1871 310 1912 1917
refl 1865
law 1919
subst 1868 1864 310 1918 1920
+ 271 354
+ 321 643
= 1922 1923
spec 650 270 651
spec 1924 1854 1925
subst 1863 1865 311 1921 1926
+ 285 1841
+ 282 1928
+ 328 1848
+ 271 1930
= 1931 643
= 1930 1
+ 285 1840
+ 270 1934
+ 328 1847
+ 321 1936
= 1937 354
= 1936 1
+ 285 1839
+ 272 1940
+ 328 1846
+ 323 1942
= 1943 376
= 1942 1
+ 285 1838
+ 275 1946
+ 328 1845
+ 324 1948
= 1949 419
= 1948 1
+ 285 1837
+ 278 1952
+ 328 1844
+ 326 1954
= 1955 477
= 1954 1
+ 285 284
+ 279 1958
+ 328 327
+ 284 1960
= 1961 552
+ 1 328
= 866 1963
spec 15 285 98
spec 1964 284 1965
refl 1959
law 1967
subst 1962 1958 305 1966 1968
+ 328 552
+ 284 866
= 1970 1971
spec 874 279 875
spec 1972 284 1973
subst 1957 1959 1851 1969 1974
refl 1953
law 1976
subst 1956 1952 1851 1975 1977
+ 328 477
+ 326 866
= 1979 1980
spec 874 278 875
spec 1981 1837 1982
subst 1951 1953 1852 1978 1983
refl 1947
law 1985
subst 1950 1946 1852 1984 1986
+ 328 419
+ 324 866
= 1988 1989
spec 874 275 875
spec 1990 1838 1991
subst 1945 1947 1853 1987 1992
refl 1941
law 1994
subst 1944 1940 1853 1993 1995
+ 328 376
+ 323 866
= 1997 1998
spec 874 272 875
spec 1999 1839 2000
subst 1939 1941 1854 1996 2001
refl 1935
law 2003
subst 1938 1934 1854 2002 2004
+ 328 354
+ 321 866
= 2006 2007
spec 874 270 875
spec 2008 1840 2009
subst 1933 1935 1855 2005 2010
refl 1929
law 2012
subst 1932 1928 1855 2011 2013
+ 1843 1
+ 271 866
= 2015 2016
spec 956 285 957
spec 2017 1841 2018
subst 1850 1929 1856 2014 2019
subst 1850 1856 311 1927 2020
+ 1836 201
+ 1843 220
= 2023 2015
= 220 1
+ 275 278
+ 272 2026
+ 270 2027
+ 1837 2028
+ 324 326
+ 323 2030
+ 321 2031
+ 1844 2032
= 2033 1
+ 278 284
+ 275 2035
+ 272 2036
+ 270 2037
+ 279 2038
+ 326 327
+ 324 2040
+ 323 2041
+ 321 2042
+ 284 2043
= 2044 1
+ 279 2037
+ 270 2046
+ 284 2042
+ 321 2048
= 2049 354
= 2048 1
+ 279 2036
+ 272 2052
+ 284 2041
+ 323 2054
= 2055 376
= 2054 1
+ 279 2035
+ 275 2058
+ 284 2040
+ 324 2060
= 2061 419
+ 284 477
+ 326 552
= 2063 2064
spec 559 278 560
spec 2065 284 2066
refl 2059
law 2068
subst 2062 2058 1838 2067 2069
+ 284 419
+ 324 552
= 2071 2072
spec 559 275 560
spec 2073 2035 2074
subst 2057 2059 1839 2070 2075
refl 2053
law 2077
subst 2056 2052 1839 2076 2078
+ 284 376
+ 323 552
= 2080 2081
spec 559 272 560
spec 2082 2036 2083
subst 2051 2053 1840 2079 2084
refl 2047
law 2086
subst 2050 2046 1840 2085 2087
+ 284 354
+ 321 552
= 2089 2090
spec 559 270 560
spec 2091 2037 2092
subst 2045 2047 1841 2088 2093
+ 284 2028
+ 279 2095
+ 327 2032
+ 284 2097
= 2098 552
= 2097 1
+ 284 2027
+ 270 2101
+ 327 2031
+ 321 2103
= 2104 354
= 2103 1
+ 284 2026
+ 272 2107
+ 327 2030
+ 323 2109
= 2110 376
= 2109 1
+ 284 278
+ 275 2113
+ 327 326
+ 324 2115
= 2116 419
+ 1 327
= 556 2118
spec 15 284 98
spec 2119 278 2120
refl 2114
law 2122
subst 2117 2113 2035 2121 2123
+ 327 419
+ 324 556
= 2125 2126
spec 766 275 767
spec 2127 278 2128
subst 2112 2114 2036 2124 2129
refl 2108
law 2131
subst 2111 2107 2036 2130 2132
+ 327 376
+ 323 556
= 2134 2135
spec 766 272 767
spec 2136 2026 2137
subst 2106 2108 2037 2133 2138
refl 2102
law 2140
subst 2105 2101 2037 2139 2141
+ 327 354
+ 321 556
= 2143 2144
spec 766 270 767
spec 2145 2027 2146
subst 2100 2102 2038 2142 2147
refl 2096
law 2149
subst 2099 2095 2038 2148 2150
+ 1844 1
+ 284 556
= 2152 2153
spec 971 284 972
spec 2154 2028 2155
subst 2034 2096 2039 2151 2156
subst 2034 2039 1841 2094 2157
+ 1837 200
+ 1844 219
= 2160 2152
= 219 1
+ 270 272
+ 2026 2163
+ 321 323
+ 2030 2165
= 2166 1
+ 272 278
+ 270 2168
+ 275 2169
+ 323 326
+ 321 2171
+ 324 2172
= 2173 1
+ 275 2168
+ 270 2175
+ 324 2171
+ 321 2177
= 2178 354
+ 324 376
+ 323 419
= 2180 2181
spec 427 272 428
spec 2182 278 2183
refl 2176
law 2185
subst 2179 2175 2027 2184 2186
+ 324 354
+ 321 419
= 2188 2189
spec 427 270 428
spec 2190 2168 2191
subst 2174 2176 2028 2187 2192
+ 278 2163
+ 275 2194
+ 326 2165
+ 324 2196
= 2197 419
= 2196 1
+ 278 272
+ 270 2200
+ 326 323
+ 321 2202
= 2203 354
+ 1 326
= 477 2205
spec 15 278 98
spec 2206 272 2207
refl 2201
law 2209
subst 2204 2200 2168 2208 2210
+ 326 354
+ 321 477
= 2212 2213
spec 486 270 487
spec 2214 272 2215
subst 2199 2201 2169 2211 2216
refl 2195
law 2218
subst 2198 2194 2169 2217 2219
+ 2030 1
+ 324 477
= 2221 2222
spec 1001 278 1002
spec 2223 2163 2224
subst 2167 2195 2170 2220 2225
subst 2167 2170 2028 2193 2226
+ 2026 199
+ 2030 110
= 2229 2221
= 110 1
+ 269 271
* 2232 1
+ 320 322
* 2234 5
= 2235 1
* 271 1
+ 1651 2237
* 320 5
* 322 5
+ 2239 2240
= 2241 1
+ 270 2237
+ 321 2240
= 2244 354
= 2240 1
* 100 1290
* 76 1291
= 2248 1
* 1447 77
* 5 76
* 2251 1
* 76 1
* 5 2253
= 2252 2254
spec 72 100 1427
spec 2255 77 2256
* 100 1
* 2258 77
* 76 5
* 2260 79
= 2261 1417
= 2253 1711
spec 53 100 98
spec 2263 1 2264
refl 2259
law 2266
subst 2262 2258 1447 2265 2267
= 1 2261
* 2260 1
* 76 46
= 2270 2271
* 85 5
* 2273 1
* 85 46
= 2274 2275
all 2276
spec 73 100 98
spec 2277 1 2278
spec 2272 77 2279
subst 2269 2259 2247 2280 2267
subst 2249 2259 2250 2268 2281
subst 2249 2250 272 2257 2282
* 100 87
* 76 86
= 2285 2253
refl 2284
law 2287
subst 2286 87 1290 1540 2288
* 322 1
* 76 80
= 2290 2291
spec 2277 77 2278
spec 2292 1 2293
subst 2246 2284 2247 2289 2294
subst 2246 2247 272 2283 2295
refl 2243
law 2297
subst 2245 2237 272 2296 2298
+ 1 2240
= 2241 2300
= 2239 1
* 17 1417
* 100 1575
= 2304 1
* 1 17
* 2306 79
* 5 100
* 2308 1
* 5 2258
= 2309 2310
spec 72 17 1427
spec 2311 79 2312
* 57 79
* 1381 107
= 2315 1371
= 2258 1447
spec 53 17 98
spec 2317 1 2318
refl 2314
law 2320
subst 2316 57 2306 2319 2321
= 1 2315
all 2272
spec 73 17 98
spec 2324 1 2325
spec 1384 79 2326
subst 2323 2314 2303 2327 2321
subst 2305 2314 2307 2322 2328
subst 2305 2307 270 2313 2329
* 100 246
= 2331 2258
refl 1652
law 2333
subst 2332 80 1417 1803 2334
* 100 1370
= 1666 2336
spec 2324 79 2325
spec 2337 1 2338
subst 2302 1652 2303 2335 2339
subst 2302 2303 270 2330 2340
refl 2238
law 2342
subst 2301 1651 270 2341 2343
subst 2242 2243 2163 2299 2344
* 2234 1
+ 1666 2290
= 2346 2347
+ 357 5
* 2349 1
* 357 1
+ 2351 46
= 2350 2352
all 2353
spec 67 269 98
spec 2354 271 2355
spec 2348 1 2356
subst 2236 2238 2163 2345 2357
= 110 51
= 109 1
+ 271 269
+ 1 322
= 647 2362
spec 15 271 98
spec 2363 269 2364
+ 271 185
+ 322 108
= 2367 647
refl 2366
law 2369
subst 2368 185 269 1374 2370
+ 1 108
= 109 2372
refl 186
law 2374
subst 2373 119 271 1647 2375
subst 2360 2366 2361 2371 2376
subst 2360 2361 2232 2365 2377
refl 199
law 2379
subst 2359 186 2232 2378 2380
subst 2231 2233 2163 2358 2381
refl 2228
law 2383
subst 2230 199 2163 2382 2384
+ 1 110
= 219 2386
= 171 1
+ 267 273
* 2389 5
+ 273 325
* 2391 17
= 2392 1
* 267 5
* 273 5
+ 2394 2395
* 273 17
* 325 17
+ 2397 2398
= 2399 1
+ 275 2395
+ 324 2398
= 2402 419
= 2398 1
* 100 1291
* 76 1296
= 2406 1
* 2308 79
* 279 1
* 17 2253
= 2409 2410
spec 1385 100 1386
spec 2411 79 2412
* 1381 79
* 196 107
= 2415 1371
spec 2263 5 2264
refl 2414
law 2418
subst 2416 1381 2308 2417 2419
= 1 2415
* 196 1
* 76 57
= 2422 2423
spec 2277 5 2278
spec 2424 79 2425
subst 2421 2414 2405 2426 2419
subst 2407 2414 2408 2420 2427
subst 2407 2408 278 2413 2428
* 100 86
* 76 241
= 2431 2253
refl 2430
law 2433
subst 2432 86 1291 1546 2434
* 325 1
* 76 1370
= 2436 2437
spec 2277 79 2278
spec 2438 5 2439
subst 2404 2430 2405 2435 2440
subst 2404 2405 278 2429 2441
refl 2401
law 2443
subst 2403 2395 278 2442 2444
+ 1 2398
= 2399 2446
= 2397 1
* 17 1570
* 100 269
= 2450 1
* 5 17
* 2452 77
* 17 100
* 2454 1
* 17 2258
= 2455 2456
spec 1385 17 1386
spec 2457 77 2458
* 56 77
* 100 17
* 2461 79
= 2462 1417
spec 2317 5 2318
refl 2460
law 2465
subst 2463 56 2452 2464 2466
= 1 2462
* 2461 1
* 100 57
= 2469 2470
spec 2324 5 2325
spec 2471 77 2472
subst 2468 2460 2449 2473 2466
subst 2451 2460 2453 2467 2474
subst 2451 2453 275 2459 2475
* 17 78
* 100 185
= 2478 2258
refl 2477
law 2480
subst 2479 78 1570 1809 2481
* 273 1
* 100 80
= 2483 2484
spec 2324 77 2325
spec 2485 5 2486
subst 2448 2477 2449 2482 2487
subst 2448 2449 275 2476 2488
refl 2396
law 2490
subst 2447 2394 275 2489 2491
subst 2400 2401 2026 2445 2492
* 2391 1
+ 2483 2436
= 2494 2495
+ 325 5
* 2497 1
+ 2436 46
= 2498 2499
all 2500
spec 67 267 98
spec 2501 273 2502
spec 2496 5 2503
subst 2393 2396 2026 2493 2504
= 171 2306
= 113 1
+ 273 267
+ 325 1
+ 1 325
= 2509 2510
spec 15 273 98
spec 2511 267 2512
+ 273 188
+ 325 112
= 2515 2509
refl 2514
law 2517
subst 2516 188 267 1420 2518
+ 1 112
= 113 2520
refl 189
law 2522
subst 2521 112 273 1683 2523
subst 2507 2514 2508 2519 2524
subst 2507 2508 2389 2513 2525
refl 198
law 2527
subst 2506 189 2389 2526 2528
subst 2388 2390 2026 2505 2529
refl 200
law 2531
subst 2387 198 2026 2530 2532
subst 2162 2228 2164 2385 2533
subst 2162 2164 2028 2227 2534
refl 2159
law 2536
subst 2161 200 2028 2535 2537
+ 1 219
= 220 2539
= 123 1
+ 284 279
spec 2119 279 2120
+ 284 196
+ 327 122
= 2545 556
spec 1619 17 1620
refl 2544
law 2548
subst 2546 196 279 2547 2549
+ 1 122
= 123 2551
spec 1342 100 1343
refl 197
law 2554
subst 2552 122 284 2553 2555
subst 2541 2544 2542 2550 2556
subst 2541 2542 1837 2543 2557
refl 201
law 2559
subst 2540 197 1837 2558 2560
subst 2025 2159 2029 2538 2561
subst 2025 2029 1841 2158 2562
refl 2022
law 2564
subst 2024 201 1841 2563 2565
+ 1 220
= 221 2567
= 120 1
+ 285 282
spec 1964 282 1965
+ 285 194
+ 328 119
= 2573 866
spec 1609 17 1610
refl 2572
law 2576
subst 2574 194 282 2575 2577
+ 1 119
= 120 2579
spec 1332 100 1333
refl 195
law 2582
subst 2580 104 285 2581 2583
subst 2569 2572 2570 2578 2584
subst 2569 2570 1836 2571 2585
refl 202
law 2587
subst 2568 195 1836 2586 2588
subst 1835 2022 1842 2566 2589
subst 1835 1842 311 2021 2590
refl 254
law 2592
subst 1834 202 311 2591 2593
subst 304 1037 319 1832 2594
subst 304 319 301 1036 2595
subst 303 254 301 2596 2593
+ 318 311
+ 347 335
= 2599 1
+ 317 311
+ 268 2601
+ 346 335
+ 278 2603
= 2604 352
= 2603 1
+ 272 297
+ 270 2607
+ 274 2608
+ 324 407
+ 323 2610
+ 321 2611
+ 336 2612
= 2613 1
+ 274 2607
+ 270 2615
+ 336 2611
+ 321 2617
= 2618 354
+ 336 376
+ 323 417
= 2620 2621
spec 1063 272 1064
spec 2622 297 2623
refl 2616
law 2625
subst 2619 2615 299 2624 2626
+ 336 354
+ 321 417
= 2628 2629
spec 1063 270 1064
spec 2630 2607 2631
subst 2614 2616 300 2627 2632
+ 316 311
+ 274 2634
+ 345 335
+ 336 2636
= 2637 417
= 2636 1
+ 275 295
+ 272 2640
+ 270 2641
+ 276 2642
+ 324 406
+ 323 2644
+ 321 2645
+ 337 2646
= 2647 1
+ 276 2641
+ 270 2649
+ 337 2645
+ 321 2651
= 2652 354
= 2651 1
+ 276 2640
+ 272 2655
+ 337 2644
+ 323 2657
= 2658 376
+ 337 419
+ 324 473
= 2660 2661
* 100 357
+ 2663 8
+ 2663 1
+ 5 2665
= 2664 2666
all 2667
spec 34 276 98
spec 2668 275 2669
spec 2662 295 2670
refl 2656
law 2672
subst 2659 2655 297 2671 2673
+ 337 376
+ 323 473
= 2675 2676
spec 2668 272 2669
spec 2677 2640 2678
subst 2654 2656 2607 2674 2679
refl 2650
law 2681
subst 2653 2649 2607 2680 2682
+ 337 354
+ 321 473
= 2684 2685
spec 2668 270 2669
spec 2686 2641 2687
subst 2648 2650 2608 2683 2688
+ 315 311
+ 276 2690
+ 344 335
+ 337 2692
= 2693 473
= 2692 1
+ 275 294
+ 272 2696
+ 270 2697
+ 277 2698
+ 324 405
+ 323 2700
+ 321 2701
+ 338 2702
= 2703 1
+ 277 2697
+ 270 2705
+ 338 2701
+ 321 2707
= 2708 354
= 2707 1
+ 277 2696
+ 272 2711
+ 338 2700
+ 323 2713
= 2714 376
+ 338 419
+ 324 475
= 2716 2717
spec 1093 275 1094
spec 2718 294 2719
refl 2712
law 2721
subst 2715 2711 2640 2720 2722
+ 338 376
+ 323 475
= 2724 2725
spec 1093 272 1094
spec 2726 2696 2727
subst 2710 2712 2641 2723 2728
refl 2706
law 2730
subst 2709 2705 2641 2729 2731
+ 338 354
+ 321 475
= 2733 2734
spec 1093 270 1094
spec 2735 2697 2736
subst 2704 2706 2642 2732 2737
+ 314 311
+ 277 2739
+ 343 335
+ 338 2741
= 2742 475
= 2741 1
+ 279 291
+ 278 2745
+ 275 2746
+ 272 2747
+ 270 2748
+ 280 2749
+ 284 402
+ 326 2751
+ 324 2752
+ 323 2753
+ 321 2754
+ 285 2755
= 2756 1
+ 280 2748
+ 270 2758
+ 285 2754
+ 321 2760
= 2761 354
= 2760 1
+ 280 2747
+ 272 2764
+ 285 2753
+ 323 2766
= 2767 376
= 2766 1
+ 280 2746
+ 275 2770
+ 285 2752
+ 324 2772
= 2773 419
= 2772 1
+ 280 2745
+ 278 2776
+ 285 2751
+ 326 2778
= 2779 477
+ 285 552
+ 284 639
= 2781 2782
+ 328 8
+ 5 866
= 2784 2785
all 2786
spec 34 280 98
spec 2787 279 2788
spec 2783 291 2789
refl 2777
law 2791
subst 2780 2776 293 2790 2792
+ 285 477
+ 326 639
= 2794 2795
spec 2787 278 2788
spec 2796 2745 2797
subst 2775 2777 294 2793 2798
refl 2771
law 2800
subst 2774 2770 294 2799 2801
+ 285 419
+ 324 639
= 2803 2804
spec 2787 275 2788
spec 2805 2746 2806
subst 2769 2771 2696 2802 2807
refl 2765
law 2809
subst 2768 2764 2696 2808 2810
+ 285 376
+ 323 639
= 2812 2813
spec 2787 272 2788
spec 2814 2747 2815
subst 2763 2765 2697 2811 2816
refl 2759
law 2818
subst 2762 2758 2697 2817 2819
+ 285 354
+ 321 639
= 2821 2822
spec 2787 270 2788
spec 2823 2748 2824
subst 2757 2759 2698 2820 2825
+ 313 311
+ 280 2827
+ 342 335
+ 285 2829
= 2830 639
= 2829 1
+ 279 290
+ 278 2833
+ 275 2834
+ 272 2835
+ 270 2836
+ 281 2837
+ 284 401
+ 326 2839
+ 324 2840
+ 323 2841
+ 321 2842
+ 286 2843
= 2844 1
+ 281 2836
+ 270 2846
+ 286 2842
+ 321 2848
= 2849 354
= 2848 1
+ 281 2835
+ 272 2852
+ 286 2841
+ 323 2854
= 2855 376
= 2854 1
+ 281 2834
+ 275 2858
+ 286 2840
+ 324 2860
= 2861 419
= 2860 1
+ 281 2833
+ 278 2864
+ 286 2839
+ 326 2866
= 2867 477
+ 286 552
+ 284 641
= 2869 2870
+ 340 8
+ 5 1202
= 2872 2873
all 2874
spec 34 281 98
spec 2875 279 2876
spec 2871 290 2877
refl 2865
law 2879
subst 2868 2864 2745 2878 2880
+ 286 477
+ 326 641
= 2882 2883
spec 2875 278 2876
spec 2884 2833 2885
subst 2863 2865 2746 2881 2886
refl 2859
law 2888
subst 2862 2858 2746 2887 2889
+ 286 419
+ 324 641
= 2891 2892
spec 2875 275 2876
spec 2893 2834 2894
subst 2857 2859 2747 2890 2895
refl 2853
law 2897
subst 2856 2852 2747 2896 2898
+ 286 376
+ 323 641
= 2900 2901
spec 2875 272 2876
spec 2902 2835 2903
subst 2851 2853 2748 2899 2904
refl 2847
law 2906
subst 2850 2846 2748 2905 2907
+ 286 354
+ 321 641
= 2909 2910
spec 2875 270 2876
spec 2911 2836 2912
subst 2845 2847 2749 2908 2913
+ 312 311
+ 281 2915
+ 341 335
+ 286 2917
= 2918 641
= 2917 1
+ 282 288
+ 279 2921
+ 278 2922
+ 275 2923
+ 272 2924
+ 270 2925
+ 283 2926
+ 271 399
+ 284 2928
+ 326 2929
+ 324 2930
+ 323 2931
+ 321 2932
+ 339 2933
= 2934 1
+ 283 2925
+ 270 2936
+ 339 2932
+ 321 2938
= 2939 354
= 2938 1
+ 283 2924
+ 272 2942
+ 339 2931
+ 323 2944
= 2945 376
= 2944 1
+ 283 2923
+ 275 2948
+ 339 2930
+ 324 2950
= 2951 419
= 2950 1
+ 283 2922
+ 278 2954
+ 339 2929
+ 326 2956
= 2957 477
= 2956 1
+ 283 2921
+ 279 2960
+ 339 2928
+ 284 2962
= 2963 552
+ 339 643
+ 271 757
= 2965 2966
spec 1148 282 1149
spec 2967 288 2968
refl 2961
law 2970
subst 2964 2960 290 2969 2971
+ 339 552
+ 284 757
= 2973 2974
spec 1148 279 1149
spec 2975 2921 2976
subst 2959 2961 2833 2972 2977
refl 2955
law 2979
subst 2958 2954 2833 2978 2980
+ 339 477
+ 326 757
= 2982 2983
spec 1148 278 1149
spec 2984 2922 2985
subst 2953 2955 2834 2981 2986
refl 2949
law 2988
subst 2952 2948 2834 2987 2989
+ 339 419
+ 324 757
= 2991 2992
spec 1148 275 1149
spec 2993 2923 2994
subst 2947 2949 2835 2990 2995
refl 2943
law 2997
subst 2946 2942 2835 2996 2998
+ 339 376
+ 323 757
= 3000 3001
spec 1148 272 1149
spec 3002 2924 3003
subst 2941 2943 2836 2999 3004
refl 2937
law 3006
subst 2940 2936 2836 3005 3007
+ 339 354
+ 321 757
= 3009 3010
spec 1148 270 1149
spec 3011 2925 3012
subst 2935 2937 2837 3008 3013
+ 286 311
+ 283 3015
+ 340 335
+ 339 3017
= 3018 757
= 3017 1
+ 286 310
+ 270 3021
+ 340 334
+ 321 3023
= 3024 354
= 3023 1
+ 286 309
+ 272 3027
+ 340 333
+ 323 3029
= 3030 376
= 3029 1
+ 286 308
+ 275 3033
+ 340 332
+ 324 3035
= 3036 419
= 3035 1
+ 286 307
+ 278 3039
+ 340 331
+ 326 3041
= 3042 477
= 3041 1
+ 286 306
+ 279 3045
+ 340 330
+ 284 3047
= 3048 552
= 3047 1
+ 286 305
+ 282 3051
+ 340 329
+ 271 3053
= 3054 643
= 3053 1
+ 286 285
+ 284 3057
+ 340 328
+ 327 3059
= 3060 556
spec 1204 285 1205
refl 3058
law 3063
subst 3061 3057 287 3062 3064
+ 340 556
+ 327 1202
= 3066 3067
spec 1218 284 1219
spec 3068 285 3069
subst 3056 3058 288 3065 3070
refl 3052
law 3072
subst 3055 3051 288 3071 3073
+ 340 643
+ 271 1202
= 3075 3076
spec 1218 282 1219
spec 3077 305 3078
subst 3050 3052 2921 3074 3079
refl 3046
law 3081
subst 3049 3045 2921 3080 3082
+ 340 552
+ 284 1202
= 3084 3085
spec 1218 279 1219
spec 3086 306 3087
subst 3044 3046 2922 3083 3088
refl 3040
law 3090
subst 3043 3039 2922 3089 3091
+ 340 477
+ 326 1202
= 3093 3094
spec 1218 278 1219
spec 3095 307 3096
subst 3038 3040 2923 3092 3097
refl 3034
law 3099
subst 3037 3033 2923 3098 3100
+ 340 419
+ 324 1202
= 3102 3103
spec 1218 275 1219
spec 3104 308 3105
subst 3032 3034 2924 3101 3106
refl 3028
law 3108
subst 3031 3027 2924 3107 3109
+ 340 376
+ 323 1202
= 3111 3112
spec 1218 272 1219
spec 3113 309 3114
subst 3026 3028 2925 3110 3115
refl 3022
law 3117
subst 3025 3021 2925 3116 3118
+ 340 354
+ 321 1202
= 3120 3121
spec 1218 270 1219
spec 3122 310 3123
subst 3020 3022 2926 3119 3124
refl 3016
law 3126
subst 3019 3015 2926 3125 3127
spec 1246 311 1252
subst 2920 3016 2927 3128 3129
subst 2920 2927 2837 3014 3130
refl 2916
law 3132
subst 2919 2915 2837 3131 3133
+ 342 1
+ 286 1244
= 3135 3136
+ 340 5
+ 3138 1
= 3139 2872
all 3140
spec 23 281 98
spec 3141 312 3142
spec 3137 311 3143
subst 2832 2916 2838 3134 3144
subst 2832 2838 2749 2914 3145
refl 2828
law 3147
subst 2831 2827 2749 3146 3148
+ 343 1
+ 285 3135
= 3150 3151
+ 328 5
+ 3153 1
= 3154 2784
all 3155
spec 23 280 98
spec 3156 313 3157
spec 3152 311 3158
subst 2744 2828 2750 3149 3159
subst 2744 2750 2698 2826 3160
refl 2740
law 3162
subst 2743 2739 2698 3161 3163
+ 344 1
+ 338 3150
= 3165 3166
spec 1265 314 1266
spec 3167 311 3168
subst 2695 2740 2699 3164 3169
subst 2695 2699 2642 2738 3170
refl 2691
law 3172
subst 2694 2690 2642 3171 3173
+ 345 1
+ 337 3165
= 3175 3176
+ 2663 5
+ 3178 1
= 3179 2664
all 3180
spec 23 276 98
spec 3181 315 3182
spec 3177 311 3183
subst 2639 2691 2643 3174 3184
subst 2639 2643 2608 2689 3185
refl 2635
law 3187
subst 2638 2634 2608 3186 3188
+ 346 1
+ 336 3175
= 3190 3191
spec 1280 316 1281
spec 3192 311 3193
subst 2606 2635 2609 3189 3194
subst 2606 2609 300 2633 3195
refl 2602
law 3197
subst 2605 2601 300 3196 3198
+ 347 1
+ 278 3190
= 3200 3201
+ 326 5
+ 3203 1
+ 326 8
= 3204 3205
all 3206
spec 23 268 98
spec 3207 317 3208
spec 3202 311 3209
subst 2600 2602 301 3199 3210
+ 318 210
+ 347 251
= 3213 3200
= 251 1
+ 278 305
+ 272 3216
+ 279 282
+ 275 3218
+ 270 3219
+ 3217 3220
+ 326 329
+ 323 3222
+ 284 271
+ 324 3224
+ 321 3225
+ 3223 3226
= 3227 1
+ 270 309
+ 272 3229
+ 323 354
+ 321 376
= 3231 3232
spec 385 270 386
spec 3233 309 3234
+ 3216 3220
+ 272 3236
+ 3222 3226
+ 323 3238
= 3239 376
= 3238 1
+ 275 307
+ 270 3242
+ 278 3243
+ 324 331
+ 321 3245
+ 326 3246
= 3247 1
+ 278 3242
+ 270 3249
+ 326 3245
+ 321 3251
= 3252 354
+ 326 419
= 3254 2222
spec 486 275 487
spec 3255 307 3256
refl 3250
law 3258
subst 3253 3249 309 3257 3259
spec 2214 3242 2215
subst 3248 3250 3229 3260 3261
+ 305 3220
+ 278 3263
+ 329 3226
+ 326 3265
= 3266 477
= 3265 1
+ 279 1836
+ 275 3269
+ 270 3270
+ 284 3271
+ 284 1843
+ 324 3273
+ 321 3274
+ 327 3275
= 3276 1
+ 284 3270
+ 270 3278
+ 327 3274
+ 321 3280
= 3281 354
= 3280 1
+ 284 3269
+ 275 3284
+ 327 3273
+ 324 3286
= 3287 419
= 3286 1
+ 284 1836
+ 279 3290
+ 327 1843
+ 284 3292
= 3293 552
+ 327 643
+ 271 556
= 3295 3296
spec 766 282 767
spec 3297 285 3298
refl 3291
law 3300
subst 3294 3290 306 3299 3301
+ 327 552
= 3303 2153
spec 766 279 767
spec 3304 1836 3305
subst 3289 3291 307 3302 3306
refl 3285
law 3308
subst 3288 3284 307 3307 3309
spec 2127 3269 2128
subst 3283 3285 3242 3310 3311
refl 3279
law 3313
subst 3282 3278 3242 3312 3314
spec 2145 3270 2146
subst 3277 3279 3243 3315 3316
+ 285 3220
+ 284 3318
+ 328 3226
+ 327 3320
= 3321 556
= 3320 1
+ 285 3219
+ 270 3324
+ 328 3225
+ 321 3326
= 3327 354
= 3326 1
+ 285 3218
+ 275 3330
+ 328 3224
+ 324 3332
= 3333 419
= 3332 1
+ 279 2570
+ 328 271
+ 284 3337
= 3338 552
refl 3336
law 3340
subst 3339 2570 1836 2571 3341
spec 1972 282 1973
subst 3335 3336 3269 3342 3343
refl 3331
law 3345
subst 3334 3330 3269 3344 3346
spec 1990 3218 1991
subst 3329 3331 3270 3347 3348
refl 3325
law 3350
subst 3328 3324 3270 3349 3351
spec 2008 3219 2009
subst 3323 3325 3271 3352 3353
refl 3319
law 3355
subst 3322 3318 3271 3354 3356
spec 937 3220 943
subst 3268 3319 3272 3357 3358
subst 3268 3272 3243 3317 3359
refl 3264
law 3361
subst 3267 3263 3243 3360 3362
+ 3222 1
+ 326 935
= 3364 3365
spec 986 305 987
spec 3366 3220 3367
subst 3241 3264 3244 3363 3368
subst 3241 3244 3229 3262 3369
refl 3237
law 3371
subst 3240 3236 3229 3370 3372
+ 3223 1
+ 323 3364
= 3374 3375
spec 1016 3216 1017
spec 3376 3220 3377
subst 3228 3237 3230 3373 3378
subst 3228 3230 311 3235 3379
+ 3217 209
+ 3223 250
= 3382 3374
= 250 1
* 1573 17
* 1578 100
= 3386 1
* 1417 17
* 1572 17
+ 3388 3389
* 1575 100
* 1577 100
+ 3391 3392
= 3393 1
+ 270 3389
+ 321 3392
= 3396 354
= 3392 1
* 1570 17
* 1571 17
+ 3399 3400
* 269 100
* 1576 100
+ 3402 3403
= 3404 1
+ 275 3400
+ 324 3403
= 3407 419
= 3403 1
+ 196 194
+ 122 119
= 3411 1
+ 279 194
+ 284 119
= 3414 552
refl 3413
law 3416
subst 3415 194 282 2575 3417
= 3411 2579
refl 3410
law 3420
subst 3419 196 279 2547 3421
subst 3412 3413 3218 3418 3422
spec 1628 17 1635
subst 3409 3410 3218 3423 3424
refl 3406
law 3426
subst 3408 3400 3218 3425 3427
+ 1 3403
= 3404 3429
= 3402 1
* 5 188
* 17 112
= 3433 57
refl 3432
law 3435
subst 3434 188 267 1420 3436
spec 1653 17 1654
subst 3431 3432 275 3437 3438
refl 3401
law 3440
subst 3430 3399 275 3439 3441
subst 3405 3406 3219 3428 3442
spec 1663 17 1671
subst 3398 3401 3219 3443 3444
refl 3395
law 3446
subst 3397 3389 3219 3445 3447
+ 1 3392
= 3393 3449
= 3391 1
* 1 185
* 5 108
= 3453 46
refl 3452
law 3455
subst 3454 185 269 1374 3456
spec 1689 17 1690
subst 3451 3452 270 3457 3458
refl 3390
law 3460
subst 3450 3388 270 3459 3461
subst 3394 3395 3220 3448 3462
spec 1699 17 1708
subst 3387 3390 3220 3463 3464
= 250 1447
refl 209
law 3467
subst 3466 83 1573 1822 3468
subst 3384 3385 3220 3465 3469
refl 3381
law 3471
subst 3383 209 3220 3470 3472
+ 1 250
= 251 3474
= 245 1
* 1294 100
* 1299 76
= 3478 1
* 1290 100
* 1293 100
+ 3480 3481
* 1291 76
* 1298 76
+ 3483 3484
= 3485 1
+ 272 3481
+ 323 3484
= 3488 376
= 3484 1
* 1292 100
+ 1305 3491
* 1296 76
* 1297 76
+ 3493 3494
= 3495 1
+ 278 3491
+ 326 3494
= 3498 477
= 3494 1
+ 122 104
+ 121 118
= 3502 1
+ 284 104
+ 327 118
= 3505 556
refl 3504
law 3507
subst 3506 104 285 2581 3508
+ 1 118
= 3502 3510
refl 3501
law 3512
subst 3511 122 284 2553 3513
subst 3503 3504 305 3509 3514
spec 1351 100 1358
subst 3500 3501 305 3515 3516
refl 3497
law 3518
subst 3499 3491 305 3517 3519
+ 1 3494
= 3495 3521
= 3493 1
* 17 111
= 3524 57
refl 1415
law 3526
subst 3525 112 273 1683 3527
spec 1380 100 1387
subst 3523 1415 278 3528 3529
refl 3492
law 3531
subst 3522 1305 278 3530 3532
subst 3496 3497 3216 3520 3533
spec 1396 100 1405
subst 3490 3492 3216 3534 3535
refl 3487
law 3537
subst 3489 3481 3216 3536 3538
+ 1 3484
= 3485 3540
= 3483 1
* 1 119
* 5 106
= 3544 46
refl 3543
law 3546
subst 3545 119 271 1647 3547
spec 1426 100 1428
subst 3542 3543 272 3548 3549
refl 3482
law 3551
subst 3541 3480 272 3550 3552
subst 3486 3487 3217 3539 3553
spec 1437 100 1444
subst 3479 3482 3217 3554 3555
= 245 1711
refl 208
law 3558
subst 3557 90 1294 1559 3559
subst 3476 3477 3217 3556 3560
refl 210
law 3562
subst 3475 208 3217 3561 3563
subst 3215 3381 3221 3473 3564
subst 3215 3221 311 3380 3565
refl 3212
law 3567
subst 3214 210 311 3566 3568
+ 1 251
= 252 3570
= 217 1
+ 280 283
+ 277 3573
+ 276 3574
+ 274 3575
+ 268 3576
+ 1112 3577
+ 285 339
+ 338 3579
+ 337 3580
+ 336 3581
+ 278 3582
+ 1117 3583
= 3584 1
+ 280 312
+ 277 3586
+ 276 3587
+ 274 3588
+ 268 3589
+ 281 3590
+ 285 341
+ 338 3592
+ 337 3593
+ 336 3594
+ 278 3595
+ 286 3596
= 3597 1
+ 281 3589
+ 268 3599
+ 286 3595
+ 278 3601
= 3602 352
= 3601 1
+ 281 3588
+ 274 3605
+ 286 3594
+ 336 3607
= 3608 417
= 3607 1
+ 281 3587
+ 276 3611
+ 286 3593
+ 337 3613
= 3614 473
= 3613 1
+ 281 3586
+ 277 3617
+ 286 3592
+ 338 3619
= 3620 475
+ 286 639
+ 285 641
= 3622 3623
spec 2875 280 2876
spec 3624 312 3625
refl 3618
law 3627
subst 3621 3617 314 3626 3628
+ 286 475
+ 338 641
= 3630 3631
spec 2875 277 2876
spec 3632 3586 3633
subst 3616 3618 315 3629 3634
refl 3612
law 3636
subst 3615 3611 315 3635 3637
+ 286 473
+ 337 641
= 3639 3640
spec 2875 276 2876
spec 3641 3587 3642
subst 3610 3612 316 3638 3643
refl 3606
law 3645
subst 3609 3605 316 3644 3646
+ 286 417
+ 336 641
= 3648 3649
spec 2875 274 2876
spec 3650 3588 3651
subst 3604 3606 317 3647 3652
refl 3600
law 3654
subst 3603 3599 317 3653 3655
+ 286 352
+ 278 641
= 3657 3658
spec 2875 268 2876
spec 3659 3589 3660
subst 3598 3600 318 3656 3661
+ 286 3577
+ 281 3663
+ 340 3583
+ 286 3665
= 3666 641
= 3665 1
+ 286 3576
+ 268 3669
+ 340 3582
+ 278 3671
= 3672 352
= 3671 1
+ 286 3575
+ 274 3675
+ 340 3581
+ 336 3677
= 3678 417
= 3677 1
+ 286 3574
+ 276 3681
+ 340 3580
+ 337 3683
= 3684 473
= 3683 1
+ 286 3573
+ 277 3687
+ 340 3579
+ 338 3689
= 3690 475
= 3689 1
+ 286 283
+ 280 3693
+ 340 339
+ 285 3695
= 3696 639
spec 1204 283 1205
refl 3694
law 3699
subst 3697 3693 312 3698 3700
spec 1212 283 1220
subst 3692 3694 3586 3701 3702
refl 3688
law 3704
subst 3691 3687 3586 3703 3705
+ 340 475
+ 338 1202
= 3707 3708
spec 1218 277 1219
spec 3709 3573 3710
subst 3686 3688 3587 3706 3711
refl 3682
law 3713
subst 3685 3681 3587 3712 3714
spec 1228 3574 1229
subst 3680 3682 3588 3715 3716
refl 3676
law 3718
subst 3679 3675 3588 3717 3719
+ 340 417
+ 336 1202
= 3721 3722
spec 1218 274 1219
spec 3723 3575 3724
subst 3674 3676 3589 3720 3725
refl 3670
law 3727
subst 3673 3669 3589 3726 3728
spec 1237 3576 1238
subst 3668 3670 3590 3729 3730
refl 3664
law 3732
subst 3667 3663 3590 3731 3733
+ 1117 1
+ 286 1202
= 3735 3736
spec 3141 286 3142
spec 3737 3577 3738
subst 3585 3664 3591 3734 3739
subst 3585 3591 318 3662 3740
+ 1112 192
+ 1117 216
= 3743 3735
= 216 1
+ 276 277
+ 274 3746
+ 268 3747
+ 3573 3748
+ 337 338
+ 336 3750
+ 278 3751
+ 3579 3752
= 3753 1
+ 277 283
+ 276 3755
+ 274 3756
+ 268 3757
+ 280 3758
+ 338 339
+ 337 3760
+ 336 3761
+ 278 3762
+ 285 3763
= 3764 1
+ 280 3757
+ 268 3766
+ 285 3762
+ 278 3768
= 3769 352
= 3768 1
+ 280 3756
+ 274 3772
+ 285 3761
+ 336 3774
= 3775 417
= 3774 1
+ 280 3755
+ 276 3778
+ 285 3760
+ 337 3780
= 3781 473
+ 285 475
+ 338 639
= 3783 3784
spec 2787 277 2788
spec 3785 283 3786
refl 3779
law 3788
subst 3782 3778 3574 3787 3789
+ 285 473
+ 337 639
= 3791 3792
spec 2787 276 2788
spec 3793 3755 3794
subst 3777 3779 3575 3790 3795
refl 3773
law 3797
subst 3776 3772 3575 3796 3798
+ 285 417
+ 336 639
= 3800 3801
spec 2787 274 2788
spec 3802 3756 3803
subst 3771 3773 3576 3799 3804
refl 3767
law 3806
subst 3770 3766 3576 3805 3807
+ 285 352
+ 278 639
= 3809 3810
spec 2787 268 2788
spec 3811 3757 3812
subst 3765 3767 3577 3808 3813
+ 283 3748
+ 280 3815
+ 339 3752
+ 285 3817
= 3818 639
= 3817 1
+ 283 3747
+ 268 3821
+ 339 3751
+ 278 3823
= 3824 352
= 3823 1
+ 283 3746
+ 274 3827
+ 339 3750
+ 336 3829
= 3830 417
= 3829 1
+ 283 277
+ 276 3833
+ 339 338
+ 337 3835
= 3836 473
+ 1 339
= 757 3838
spec 15 283 98
spec 3839 277 3840
refl 3834
law 3842
subst 3837 3833 3755 3841 3843
spec 1166 277 1167
subst 3832 3834 3756 3844 3845
refl 3828
law 3847
subst 3831 3827 3756 3846 3848
+ 339 417
+ 336 757
= 3850 3851
spec 1148 274 1149
spec 3852 3746 3853
subst 3826 3828 3757 3849 3854
refl 3822
law 3856
subst 3825 3821 3757 3855 3857
spec 1175 3747 1176
subst 3820 3822 3758 3858 3859
refl 3816
law 3861
subst 3819 3815 3758 3860 3862
+ 3579 1
= 3864 1156
spec 3156 283 3157
spec 3865 3748 3866
subst 3754 3816 3759 3863 3867
subst 3754 3759 3577 3814 3868
+ 3573 191
+ 3579 215
= 3871 3864
= 215 1
+ 268 274
+ 3746 3874
+ 278 336
+ 3750 3876
= 3877 1
+ 274 277
+ 268 3879
+ 276 3880
+ 336 338
+ 278 3882
+ 337 3883
= 3884 1
+ 276 3879
+ 268 3886
+ 337 3882
+ 278 3888
= 3889 352
+ 337 417
+ 336 473
= 3891 3892
spec 2668 274 2669
spec 3893 277 3894
refl 3887
law 3896
subst 3890 3886 3747 3895 3897
+ 337 352
+ 278 473
= 3899 3900
spec 2668 268 2669
spec 3901 3879 3902
subst 3885 3887 3748 3898 3903
+ 277 3874
+ 276 3905
+ 338 3876
+ 337 3907
= 3908 473
= 3907 1
+ 277 274
+ 268 3911
+ 338 336
+ 278 3913
= 3914 352
+ 1 338
= 475 3916
spec 15 277 98
spec 3917 274 3918
refl 3912
law 3920
subst 3915 3911 3879 3919 3921
spec 1102 274 1103
subst 3910 3912 3880 3922 3923
refl 3906
law 3925
subst 3909 3905 3880 3924 3926
+ 3750 1
= 3928 1086
spec 3181 277 3182
spec 3929 3874 3930
subst 3878 3906 3881 3927 3931
subst 3878 3881 3748 3904 3932
+ 3746 190
+ 3750 124
= 3935 3928
= 124 1
* 2389 1
* 2391 5
= 3939 1
* 267 1
+ 3941 2483
* 325 5
+ 2395 3943
= 3944 1
+ 268 2483
+ 278 3943
= 3947 352
= 3943 1
* 100 1417
* 76 1575
= 3951 1
* 1447 79
spec 2255 79 2256
* 2258 79
* 2260 107
= 3956 1371
refl 3955
law 3958
subst 3957 2258 1447 2265 3959
= 1 3956
spec 2272 79 2279
subst 3961 3955 3950 3962 3959
subst 3952 3955 3953 3960 3963
subst 3952 3953 274 3954 3964
* 76 246
= 3966 2253
refl 2484
law 3968
subst 3967 80 1417 1803 3969
spec 2438 1 2439
subst 3949 2484 3950 3970 3971
subst 3949 3950 274 3965 3972
refl 3946
law 3974
subst 3948 2483 274 3973 3975
+ 1 3943
= 3944 3977
= 2395 1
* 17 1290
= 2405 1
* 2306 77
spec 2311 77 2312
* 57 77
= 2414 1417
refl 3984
law 3986
subst 3985 57 2306 2319 3987
= 1 2414
spec 1384 77 2326
subst 3989 3984 3980 3990 3987
subst 3981 3984 3982 3988 3991
subst 3981 3982 268 3983 3992
* 17 87
= 2430 2258
refl 3994
law 3996
subst 3995 87 1290 1540 3997
spec 2485 1 2486
subst 3979 3994 3980 3998 3999
subst 3979 3980 268 3993 4000
refl 3942
law 4002
subst 3978 3941 268 4001 4003
subst 3945 3946 3874 3976 4004
spec 2496 1 2503
subst 3940 3942 3874 4005 4006
= 124 51
refl 190
law 4009
subst 4008 189 2389 2526 4010
subst 3937 3938 3874 4007 4011
refl 3934
law 4013
subst 3936 190 3874 4012 4014
+ 1 124
= 215 4016
= 167 1
* 2232 5
* 2234 17
= 4020 1
* 269 5
* 271 5
+ 4022 4023
* 320 17
* 322 17
+ 4025 4026
= 4027 1
+ 276 4023
+ 337 4026
= 4030 473
= 4026 1
* 100 1570
* 76 269
= 4034 1
* 2308 77
spec 2411 77 2412
* 1381 77
* 196 79
= 4039 1417
refl 4038
law 4041
subst 4040 1381 2308 2417 4042
= 1 4039
spec 2424 77 2425
subst 4044 4038 4033 4045 4042
subst 4035 4038 4036 4043 4046
subst 4035 4036 277 4037 4047
* 100 78
* 76 185
= 4050 2253
refl 4049
law 4052
subst 4051 78 1570 1809 4053
spec 2292 5 2293
subst 4032 4049 4033 4054 4055
subst 4032 4033 277 4048 4056
refl 4029
law 4058
subst 4031 4023 277 4057 4059
+ 1 4026
= 4027 4061
= 4025 1
* 17 1291
* 100 1296
= 4065 1
* 2452 79
spec 2457 79 2458
* 56 79
* 2461 107
= 4070 1371
refl 4069
law 4072
subst 4071 56 2452 2464 4073
= 1 4070
spec 2471 79 2472
subst 4075 4069 4064 4076 4073
subst 4066 4069 4067 4074 4077
subst 4066 4067 276 4068 4078
* 17 86
* 100 241
= 4081 2258
refl 4080
law 4083
subst 4082 86 1291 1546 4084
spec 2337 5 2338
subst 4063 4080 4064 4085 4086
subst 4063 4064 276 4079 4087
refl 4024
law 4089
subst 4062 4022 276 4088 4090
subst 4028 4029 3746 4060 4091
spec 2348 5 2356
subst 4021 4024 3746 4092 4093
= 167 2306
refl 187
law 4096
subst 4095 186 2232 2378 4097
subst 4018 4019 3746 4094 4098
refl 191
law 4100
subst 4017 187 3746 4099 4101
subst 3873 3934 3875 4015 4102
subst 3873 3875 3748 3933 4103
refl 3870
law 4105
subst 3872 191 3748 4104 4106
+ 1 215
= 216 4108
= 105 1
+ 283 280
spec 3839 280 3840
+ 283 183
+ 339 104
= 4114 757
refl 4113
law 4116
subst 4115 183 280 1344 4117
+ 1 104
= 105 4119
refl 184
law 4121
subst 4120 182 283 1621 4122
subst 4110 4113 4111 4118 4123
subst 4110 4111 3573 4112 4124
refl 192
law 4126
subst 4109 184 3573 4125 4127
subst 3745 3870 3749 4107 4128
subst 3745 3749 3577 3869 4129
refl 3742
law 4131
subst 3744 192 3577 4130 4132
+ 1 216
= 217 4134
= 102 1
+ 286 180
+ 340 101
= 4138 1202
refl 4137
law 4140
subst 4139 180 281 1334 4141
= 102 1338
refl 181
law 4144
subst 4143 101 286 1611 4145
subst 4136 4137 1197 4142 4146
subst 4136 1197 1112 1206 4147
refl 193
law 4149
subst 4135 181 1112 4148 4150
subst 3572 3742 3578 4133 4151
subst 3572 3578 318 3741 4152
refl 212
law 4154
subst 3571 193 318 4153 4155
subst 253 3212 2598 3569 4156
subst 253 2598 301 3211 4157
subst 253 301 254 2597 4158
subst 253 254 213 266 4159
mp 214 240 4160
intro 4161
+ 1711 258
+ 245 1447
= 4163 4164
= 1 249
subst 4166 83 90 98 1820
+ 208 206
refl 4168
law 4169
subst 4165 90 83 4167 4170
mp 211 4162 4171
mp 203 204 4172
intro 4173
mp 178 179 4174
intro 4175
mp 166 98 4176
intro 4177
gen 4178
mp 94 98 4179
intro 4180
dne 4181
mp 135 98 4182
intro 4183
gen 4184
mp 97 98 4185
intro 4186
dne 4187
intro 4188
gen 4189
gen 4190
gen 4191
gen 4192
gen 4193
gen 4194
gen 4195
gen 4196
intro 4197
s 1
* 56 4199
* 5 4199
* 17 4201
= 4200 4202
imp 71 4203
all 4204
* 46 0
* 1 0
* 5 4207
= 4206 4208
ind 71
* 56 0
= 4211 1
= 0 1
* 5 0
* 17 0
= 4215 57
= 1 4214
mul0 1
law 4218
refl 4207
law 4220
subst 4217 4207 0 4219 4221
refl 4214
law 4223
subst 4216 0 4207 4222 4224
= 1 4215
mul0 5
law 4227
subst 4226 4214 0 4228 4224
subst 4213 4214 4208 4225 4229
mul0 46
law 4231
subst 4212 0 4208 4230 4232
mp 4209 4210 4233
* 2461 6
= 4235 1
+ 69 56
* 2461 5
+ 4238 2461
= 4239 1
+ 70 56
* 100 56
+ 4242 2461
= 4243 1
+ 46 5
* 17 4245
+ 56 17
* 100 4247
= 4248 2258
* 17 6
= 1 4250
mulS 5 1
law 4252
refl 4201
law 4254
subst 4251 4201 4245 4253 4255
refl 4246
law 4257
subst 4249 4245 4201 4256 4258
= 1 4248
+ 56 1
* 100 4261
+ 4242 2258
= 4262 4263
* 76 8
+ 2260 2253
= 4265 4266
all 4267
spec 61 17 98
spec 4268 46 4269
spec 4264 5 4270
subst 4260 4246 4241 4271 4258
subst 4244 4246 4202 4259 4272
+ 1 2461
= 4239 4274
refl 4237
law 4276
subst 4275 69 70 98 4277
subst 4240 4241 4202 4273 4278
mulS 56 1
law 4280
subst 4236 4237 4202 4279 4281
intro 4282
gen 4283
mp 4205 4234 4284
gen 4285
gen 4286
mp 74 4198 4287
intro 4288
+ 100 17
* 4290 5
= 4291 1
* 1 18
* 5 4290
= 4294 1
+ 2306 51
+ 2308 2452
= 4297 1
+ 57 51
+ 1381 2452
+ 1381 1
= 4300 4301
spec 53 1 98
spec 52 5 4303
refl 4299
law 4305
subst 4302 51 46 4304 4306
+ 1 2452
= 4297 4308
spec 52 17 4303
refl 4296
law 4311
subst 4309 2306 57 4310 4312
subst 4298 4299 64 4307 4313
+ 100 1
* 5 4315
+ 2308 46
= 4316 4317
spec 61 1 98
spec 60 17 4319
spec 4318 5 4320
subst 4295 4296 64 4314 4321
* 4290 1
* 1 4290
= 4323 4324
spec 53 18 98
spec 4325 1 4326
subst 4292 4293 64 4322 4327
gen 4328
gen 4329
gen 4330
mp 68 4289 4331
intro 4332
+ 5 4199
* 17 4334
* 17 4199
+ 56 4336
= 4335 4337
imp 59 4338
all 4339
+ 1 0
* 5 4341
+ 46 4214
= 4342 4343
ind 59
+ 5 0
* 17 4346
= 4347 1
= 56 1
+ 46 0
+ 56 0
= 4351 4261
refl 4350
law 4353
subst 4352 0 4214 4229 4354
= 1 4351
add0 46
law 4357
subst 4356 4350 46 4358 4354
subst 4349 4350 4343 4355 4359
= 4347 57
add0 1
law 4362
refl 4342
law 4364
subst 4361 4341 1 4363 4365
subst 4348 46 4343 4360 4366
mp 4344 4345 4367
+ 17 6
* 100 4369
= 4370 1
* 17 9
s 18
* 100 4373
= 4374 1
+ 55 17
* 100 18
+ 4377 100
= 4378 1
+ 58 17
+ 2461 1381
+ 4381 100
= 4382 1
+ 57 17
+ 56 4384
+ 1381 100
+ 2461 4386
+ 2461 1
= 4387 4388
* 100 6
= 1 4390
mulS 17 1
law 4392
refl 4336
law 4394
subst 4391 4336 4384 4393 4395
refl 4385
law 4397
subst 4389 4384 4336 4396 4398
+ 4381 1
+ 2461 4301
= 4400 4401
+ 182 5
+ 4403 1
+ 182 8
= 4404 4405
all 4406
spec 23 56 98
spec 4407 57 4408
spec 4402 17 4409
subst 4383 4385 4337 4399 4410
+ 1 100
= 4378 4412
refl 4376
law 4414
subst 4413 55 58 98 4415
subst 4379 4380 4337 4411 4416
mulS 17 8
law 4418
subst 4375 4376 4337 4417 4419
= 4370 2258
addS 5 1
law 4422
refl 4335
law 4424
subst 4421 4334 9 4423 4425
subst 4371 4372 4337 4420 4426
intro 4427
gen 4428
mp 4340 4368 4429
gen 4430
gen 4431
mp 62 4333 4432
intro 4433
* 4199 5
= 4201 4435
imp 52 4436
all 4437
= 4207 42
ind 52
= 4214 1
* 0 5
= 1 4442
spec 43 1 98
refl 42
law 4445
subst 4443 42 0 4444 4446
subst 4441 0 42 4447 4219
mp 4439 4440 4448
= 4250 1
= 4247 1
+ 51 5
* 6 17
= 1 4453
spec 49 1 98
spec 48 5 4455
refl 4435
law 4457
subst 4454 4435 4452 4456 4458
+ 1 17
= 4247 4460
refl 4245
law 4462
subst 4461 46 51 98 4463
subst 4451 4452 4435 4459 4464
subst 4450 4245 4435 4465 4253
intro 4466
gen 4467
mp 4438 4449 4468
gen 4469
mp 54 4434 4470
intro 4471
* 6 4199
+ 4201 4199
= 4473 4474
imp 48 4475
all 4476
* 4199 0
+ 4207 0
= 4478 4479
ind 48
* 6 0
= 4482 1
+ 4214 0
= 1 4484
add0 4207
law 4486
refl 4479
law 4488
subst 4485 4479 4207 4487 4489
subst 4213 4207 4479 4490 4222
mul0 4199
law 4492
subst 4483 0 4479 4491 4493
mp 4480 4481 4494
s 17
* 4496 6
= 4497 1
+ 45 6
* 4496 5
+ 4500 4496
= 4501 1
+ 47 6
+ 56 5
+ 4504 4496
= 4505 1
+ 47 5
s 4507
+ 4504 17
s 4509
= 4510 1
+ 4245 1
s 4512
+ 4247 5
s 4514
= 4515 1
+ 4245 4199
+ 4247 6
+ 1 6
= 4518 4519
refl 4517
law 4521
subst 4520 4245 4201 4256 4522
= 1 4518
addS 4245 1
law 4525
subst 4524 4517 4513 4526 4522
subst 4516 4517 4474 4523 4527
= 4510 4199
+ 4504 1
+ 4261 5
= 4530 4531
+ 2461 5
+ 4533 1
+ 4388 5
= 4534 4535
all 4536
spec 29 46 98
spec 4537 1 4538
spec 4532 5 4539
refl 4508
law 4541
subst 4529 4507 4512 4540 4542
subst 4511 4513 4474 4528 4543
addS 47 5
law 4545
subst 4506 4508 4474 4544 4546
+ 1 4496
= 4501 4548
refl 4499
law 4550
subst 4549 45 47 98 4551
subst 4502 4503 4474 4547 4552
mulS 6 1
law 4554
subst 4498 4499 4474 4553 4555
intro 4556
gen 4557
mp 4477 4495 4558
gen 4559
mp 50 4472 4560
intro 4561
* 0 4199
= 4563 0
imp 43 4564
all 4565
* 0 0
= 4567 0
ind 43
mul0 0
law 4570
mp 4568 4569 4571
* 0 6
= 4573 1
+ 42 0
+ 4442 0
= 4576 1
add0 42
law 4578
subst 4577 42 0 98 4579
mulS 0 1
law 4581
subst 4574 4575 0 4580 4582
intro 4583
gen 4584
mp 4566 4572 4585
mp 44 4562 4586
intro 4587
+ 17 4199
= 4589 4334
imp 4590 37
imp 38 4591
all 4592
= 4346 4341
= 5 1
imp 4594 4595
ind 38
= 17 1
+ 17 0
= 4599 1
subst 4600 4341 1 4363 98
= 1 4599
add0 5
law 4603
refl 4346
law 4605
subst 4602 4346 5 4604 4606
subst 4598 4346 1 4601 4607
intro 4608
mp 4596 4597 4609
s 25
= 4611 9
inj 25 8
law 4613
+ 100 5
s 4615
= 4616 1
+ 100 6
= 4618 1
subst 4619 4334 9 4423 98
= 1 4618
addS 17 1
law 4622
refl 4589
law 4624
subst 4621 4589 4611 4623 4625
subst 4617 4589 9 4620 4626
mp 4612 4614 4627
mp 36 98 4628
intro 4629
intro 4630
gen 4631
mp 4593 4610 4632
gen 4633
gen 4634
mp 41 4588 4635
intro 4636
+ 100 18
= 4638 1
+ 4290 5
= 4640 1
+ 5 17
+ 4642 1
+ 17 100
+ 4644 1
+ 17 4315
= 4645 4646
+ 4615 1
+ 100 8
= 4648 4649
all 4650
spec 23 5 98
spec 4651 17 4652
spec 4647 1 4653
= 4640 13
= 4315 4412
spec 15 17 98
spec 4656 5 4657
refl 19
law 4659
subst 4655 18 4642 4658 4660
subst 4641 4643 31 4654 4661
= 1 4640
+ 4290 1
+ 100 25
= 4664 4665
+ 76 5
+ 4667 1
+ 76 8
= 4668 4669
all 4670
spec 23 17 98
spec 4671 5 4672
spec 4666 1 4673
subst 4663 19 20 4674 4660
subst 4639 19 31 4662 4675
gen 4676
gen 4677
gen 4678
mp 35 4637 4679
intro 4680
+ 17 13
+ 4615 17
= 1 4683
spec 4671 1 4672
spec 4650 5 4685
refl 26
law 4687
subst 4684 26 4682 4686 4688
= 4638 4315
= 25 4460
spec 15 5 98
spec 4691 1 4692
refl 20
law 4694
subst 4690 8 13 4693 4695
subst 4639 4682 26 4689 4696
subst 4641 20 26 4697 4674
gen 4698
gen 4699
gen 4700
mp 30 4681 4701
intro 4702
+ 18 4199
+ 17 4334
= 4704 4705
imp 21 4706
all 4707
+ 8 0
+ 5 4341
= 4709 4710
ind 21
+ 18 0
= 4713 1
= 18 25
= 1 4346
refl 4341
law 4717
subst 4716 4341 1 4363 4718
refl 8
law 4720
subst 4715 1 4341 4719 4721
add0 8
law 4723
subst 4714 8 4710 4722 4724
mp 4711 4712 4725
+ 4290 6
= 4727 1
s 19
s 4640
= 4730 1
s 20
s 4638
= 4733 1
+ 17 9
+ 100 4373
= 4736 4315
= 1 4369
refl 4334
law 4739
subst 4738 4334 9 4423 4740
refl 4735
law 4742
subst 4737 9 4334 4741 4743
= 1 4736
addS 17 8
law 4746
subst 4745 4735 4732 4747 4743
subst 4734 4735 4705 4744 4748
= 4730 4199
refl 4729
law 4751
subst 4750 19 20 98 4752
subst 4731 4732 4705 4749 4753
addS 18 1
law 4755
subst 4728 4729 4705 4754 4756
intro 4757
gen 4758
mp 4708 4726 4759
gen 4760
gen 4761
mp 24 4703 4762
intro 4763
+ 4199 5
= 4334 4765
imp 14 4766
all 4767
= 4341 2
ind 14
= 4346 1
+ 0 5
= 1 4772
spec 3 1 98
refl 2
law 4775
subst 4773 2 1 4774 4776
subst 4771 1 2 4777 4363
mp 4769 4770 4778
= 4369 1
= 4373 1
s 13
+ 6 17
= 1 4783
spec 11 1 98
spec 10 5 4785
refl 4765
law 4787
subst 4784 4765 4782 4786 4788
= 4373 4199
refl 9
law 4791
subst 4790 8 13 98 4792
subst 4781 4782 4765 4789 4793
subst 4780 9 4765 4794 4423
intro 4795
gen 4796
mp 4768 4779 4797
gen 4798
mp 16 4764 4799
intro 4800
+ 6 4199
s 4334
= 4802 4803
imp 10 4804
all 4805
+ 4199 0
s 4341
= 4807 4808
ind 10
+ 6 0
= 4811 1
= 6 4199
refl 4199
law 4814
subst 4813 1 4341 4719 4815
add0 4199
law 4817
subst 4812 4199 4808 4816 4818
mp 4809 4810 4819
+ 4496 6
= 4821 1
s 7
+ 4496 5
s 4824
= 4825 1
s 9
s 4373
= 4828 4199
refl 4827
law 4830
subst 4829 9 4334 4741 4831
= 4825 4199
refl 4823
law 4834
subst 4833 7 9 98 4835
subst 4826 4827 4803 4832 4836
addS 6 1
law 4838
subst 4822 4823 4803 4837 4839
intro 4840
gen 4841
mp 4806 4820 4842
gen 4843
mp 12 4801 4844
intro 4845
+ 0 4199
= 4847 4199
imp 3 4848
all 4849
+ 0 0
= 4851 0
ind 3
add0 0
law 4854
mp 4852 4853 4855
+ 0 6
= 4857 1
s 2
s 4772
= 4860 4199
refl 4859
law 4862
subst 4861 2 1 98 4863
addS 0 1
law 4865
subst 4858 4859 4199 4864 4866
intro 4867
gen 4868
mp 4850 4856 4869
mp 4 4846 4870"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((n2 * n6) + (n3 * n7)) + (((n5 * n6) + (n4 * n7)) + ((((n1 * n6) + (n0 * n7)) * n8) + (((n0 * n6) + (n1 * n7)) * n9)))) = (((n3 * n6) + (n2 * n7)) + (((n4 * n6) + (n5 * n7)) + ((((n0 * n6) + (n1 * n7)) * n8) + (((n1 * n6) + (n0 * n7)) * n9))))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((((n2 * n6) + (n3 * n7)) + (((n5 * n6) + (n4 * n7)) + ((((n1 * n6) + (n0 * n7)) * n8) + (((n0 * n6) + (n1 * n7)) * n9)))) = (((n3 * n6) + (n2 * n7)) + (((n4 * n6) + (n5 * n7)) + ((((n0 * n6) + (n1 * n7)) * n8) + (((n1 * n6) + (n0 * n7)) * n9)))))))))))))))) :=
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
