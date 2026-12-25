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
v n8
v n5
* 1 2
v n9
v n4
* 4 5
+ 3 6
+ 0 7
v n2
v n1
* 1 10
v n0
* 4 12
+ 11 13
+ 9 14
+ 8 15
v n6
* 4 2
* 1 5
+ 18 19
+ 17 20
v n3
* 4 10
* 1 12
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
* 74 96
v n4
* 76 98
+ 97 99
+ 73 100
+ 101 79
* 76 96
* 74 98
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
+ 81 17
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
+ 96 5
spec 147 163 117
* 74 163
+ 98 1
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
* 118 163
+ 151 188
+ 82 189
+ 74 190
+ 191 1
+ 155 171
+ 98 193
+ 73 194
+ 195 1
= 192 196
= 191 195
imp 197 198
+ 73 82
* 118 200
* 134 150
+ 201 202
+ 98 203
+ 76 204
+ 205 1
= 206 8
= 205 5
imp 207 208
all 209
spec 40 170 117
spec 210 175 211
spec 199 183 212
mp 187 213 117
intro 214
* 118 81
+ 216 103
+ 73 217
* 118 17
+ 219 83
+ 98 220
+ 218 221
* 222 45
* 76 81
* 118 96
+ 224 225
+ 74 226
* 76 17
+ 228 123
+ 82 229
+ 227 230
* 231 0
+ 223 232
+ 191 233
= 234 1
+ 175 180
+ 195 233
= 196 237
* 231 45
* 222 0
+ 239 240
= 1 241
refl 180
law 243
subst 242 180 183 117 244
refl 186
law 246
subst 238 183 180 245 247
* 1 74
* 1 76
* 5 74
* 5 76
* 98 74
* 98 76
* 96 74
* 96 76
+ 81 73
+ 256 257
+ 255 258
+ 254 259
+ 253 260
+ 82 261
+ 17 262
+ 252 263
+ 251 264
+ 250 265
+ 249 266
+ 195 241
= 1 268
= 268 1
+ 256 81
+ 253 271
+ 82 272
+ 252 273
+ 249 274
+ 255 73
+ 254 276
+ 17 277
+ 251 278
+ 250 279
+ 275 280
* 17 118
* 81 118
+ 283 73
+ 256 284
+ 98 285
+ 282 286
+ 252 287
* 5 118
* 17 76
* 96 118
* 81 76
+ 292 74
+ 291 293
+ 82 294
+ 290 295
+ 289 296
+ 288 297
= 298 1
+ 274 280
+ 249 300
+ 287 297
+ 252 302
+ 252 1
= 303 304
= 302 1
+ 251 263
+ 250 307
+ 252 308
+ 73 74
+ 283 310
+ 292 311
+ 291 312
+ 256 313
+ 98 314
+ 82 315
+ 290 316
+ 289 317
+ 282 318
= 319 1
+ 252 307
+ 250 321
+ 282 317
+ 289 323
+ 289 1
= 324 325
+ 290 1
+ 282 327
+ 282 1
+ 290 329
= 328 330
* 82 134
+ 332 8
+ 332 1
+ 5 334
= 333 335
all 336
spec 34 252 117
spec 337 251 338
spec 331 263 339
refl 322
law 341
subst 326 321 265 340 342
+ 282 325
+ 289 329
= 344 345
spec 337 250 338
spec 346 307 347
subst 320 322 266 343 348
+ 273 280
+ 252 350
+ 286 297
+ 282 352
= 353 329
= 352 1
+ 17 261
+ 251 356
+ 250 357
+ 82 358
+ 82 314
+ 290 360
+ 289 361
+ 98 362
= 363 1
+ 82 357
+ 250 365
+ 98 361
+ 289 367
= 368 325
= 367 1
+ 82 356
+ 251 371
+ 98 360
+ 290 373
= 374 327
+ 82 1
+ 98 376
+ 82 166
= 377 378
+ 96 8
+ 96 1
+ 5 381
= 380 382
all 383
spec 34 82 117
spec 384 17 385
spec 379 261 386
refl 372
law 388
subst 375 371 263 387 389
+ 98 327
+ 290 166
= 391 392
spec 384 251 385
spec 393 356 394
subst 370 372 307 390 395
refl 366
law 397
subst 369 365 307 396 398
+ 98 325
+ 289 166
= 400 401
spec 384 250 385
spec 402 357 403
subst 364 366 308 399 404
+ 272 280
+ 82 406
+ 285 297
+ 98 408
= 409 166
= 408 1
+ 17 260
+ 251 412
+ 250 413
+ 253 414
+ 82 313
+ 290 416
+ 289 417
+ 256 418
= 419 1
+ 253 413
+ 250 421
+ 256 417
+ 289 423
= 424 325
= 423 1
+ 253 412
+ 251 427
+ 256 416
+ 290 429
= 430 327
+ 256 376
+ 256 1
+ 82 433
= 432 434
+ 283 8
+ 283 1
+ 5 437
= 436 438
all 439
spec 34 253 117
spec 440 17 441
spec 435 260 442
refl 428
law 444
subst 431 427 356 443 445
+ 256 327
+ 290 433
= 447 448
spec 440 251 441
spec 449 412 450
subst 426 428 357 446 451
refl 422
law 453
subst 425 421 357 452 454
+ 256 325
+ 289 433
= 456 457
spec 440 250 441
spec 458 413 459
subst 420 422 358 455 460
+ 271 280
+ 253 462
+ 284 297
+ 256 464
= 465 433
= 464 1
+ 255 257
+ 254 468
+ 17 469
+ 251 470
+ 250 471
+ 256 472
+ 292 310
+ 291 474
+ 82 475
+ 290 476
+ 289 477
+ 283 478
= 479 1
+ 256 471
+ 250 481
+ 283 477
+ 289 483
= 484 325
= 483 1
+ 256 470
+ 251 487
+ 283 476
+ 290 489
= 490 327
= 489 1
+ 256 469
+ 17 493
+ 283 475
+ 82 495
= 496 376
= 495 1
+ 256 468
+ 254 499
+ 283 474
+ 291 501
+ 291 1
= 502 503
+ 292 1
+ 283 505
+ 292 437
= 506 507
* 73 134
+ 509 8
+ 509 1
+ 5 511
= 510 512
all 513
spec 34 256 117
spec 514 255 515
spec 508 257 516
refl 500
law 518
subst 504 499 259 517 519
+ 283 503
+ 291 437
= 521 522
spec 514 254 515
spec 523 468 524
subst 498 500 260 520 525
refl 494
law 527
subst 497 493 260 526 528
+ 283 376
+ 82 437
= 530 531
spec 514 17 515
spec 532 469 533
subst 492 494 412 529 534
refl 488
law 536
subst 491 487 412 535 537
+ 283 327
+ 290 437
= 539 540
spec 514 251 515
spec 541 470 542
subst 486 488 413 538 543
refl 482
law 545
subst 485 481 413 544 546
+ 283 325
+ 289 437
= 548 549
spec 514 250 515
spec 550 471 551
subst 480 482 414 547 552
+ 81 280
+ 256 554
+ 73 297
+ 283 556
= 557 437
= 556 1
+ 81 279
+ 250 560
+ 73 296
+ 289 562
= 563 325
= 562 1
+ 81 278
+ 251 566
+ 73 295
+ 290 568
= 569 327
= 568 1
+ 81 277
+ 17 572
+ 73 294
+ 82 574
= 575 376
= 574 1
+ 81 276
+ 254 578
+ 73 293
+ 291 580
= 581 503
+ 73 505
+ 73 1
+ 292 584
= 583 585
+ 74 8
+ 74 1
+ 5 588
= 587 589
all 590
spec 34 81 117
spec 591 255 592
spec 586 73 593
refl 579
law 595
subst 582 578 468 594 596
+ 73 503
+ 291 584
= 598 599
spec 591 254 592
spec 600 276 601
subst 577 579 469 597 602
refl 573
law 604
subst 576 572 469 603 605
+ 73 376
+ 82 584
= 607 608
spec 591 17 592
spec 609 277 610
subst 571 573 470 606 611
refl 567
law 613
subst 570 566 470 612 614
+ 73 327
+ 290 584
= 616 617
spec 591 251 592
spec 618 278 619
subst 565 567 471 615 620
refl 561
law 622
subst 564 560 471 621 623
+ 73 325
+ 289 584
= 625 626
spec 591 250 592
spec 627 279 628
subst 559 561 472 624 629
refl 555
law 631
subst 558 554 472 630 632
+ 284 1
+ 283 584
= 634 635
+ 509 5
+ 637 1
= 638 510
all 639
spec 23 256 117
spec 640 81 641
spec 636 280 642
subst 467 555 473 633 643
subst 467 473 414 553 644
refl 463
law 646
subst 466 462 414 645 647
+ 285 1
+ 256 634
= 649 650
+ 283 5
+ 652 1
= 653 436
all 654
spec 23 253 117
spec 655 271 656
spec 651 280 657
subst 411 463 415 648 658
subst 411 415 358 461 659
refl 407
law 661
subst 410 406 358 660 662
+ 286 1
+ 98 649
= 664 665
+ 163 1
= 667 380
all 668
spec 23 82 117
spec 669 272 670
spec 666 280 671
subst 355 407 359 663 672
subst 355 359 308 405 673
refl 351
law 675
subst 354 350 308 674 676
+ 287 1
+ 282 664
= 678 679
+ 332 5
+ 681 1
= 682 333
all 683
spec 23 252 117
spec 684 273 685
spec 680 280 686
subst 306 351 309 677 687
subst 306 309 266 349 688
refl 301
law 690
subst 305 300 266 689 691
+ 288 1
+ 252 678
= 693 694
+ 282 5
+ 696 1
+ 282 8
= 697 698
all 699
spec 23 249 117
spec 700 274 701
spec 695 280 702
subst 299 301 267 692 703
+ 275 180
+ 288 241
= 706 693
= 241 1
+ 280 0
add0 280
law 710
+ 280 179
+ 297 240
+ 297 1
= 713 714
= 240 1
* 275 0
mul0 275
law 718
* 1 0
= 240 720
= 222 1
+ 252 82
+ 249 723
+ 272 724
+ 282 98
+ 252 726
+ 285 727
= 728 1
+ 82 271
+ 252 730
+ 249 731
+ 253 732
+ 98 284
+ 282 734
+ 252 735
+ 256 736
= 737 1
+ 253 731
+ 249 739
+ 256 735
+ 252 741
= 742 304
= 741 1
+ 253 730
+ 252 745
+ 256 734
+ 282 747
= 748 329
+ 256 166
+ 98 433
= 750 751
spec 440 82 441
spec 752 271 753
refl 746
law 755
subst 749 745 273 754 756
+ 256 329
+ 282 433
= 758 759
spec 440 252 441
spec 760 730 761
subst 744 746 274 757 762
refl 740
law 764
subst 743 739 274 763 765
+ 256 304
+ 252 433
= 767 768
spec 440 249 441
spec 769 731 770
subst 738 740 275 766 771
+ 271 724
+ 253 773
+ 284 727
+ 256 775
= 776 433
= 775 1
+ 82 81
+ 252 779
+ 249 780
+ 256 781
+ 98 73
+ 282 783
+ 252 784
+ 283 785
= 786 1
+ 256 780
+ 249 788
+ 283 784
+ 252 790
= 791 304
= 790 1
+ 256 779
+ 252 794
+ 283 783
+ 282 796
= 797 329
+ 283 166
+ 98 437
= 799 800
spec 514 82 515
spec 801 81 802
refl 795
law 804
subst 798 794 730 803 805
+ 283 329
+ 282 437
= 807 808
spec 514 252 515
spec 809 779 810
subst 793 795 731 806 811
refl 789
law 813
subst 792 788 731 812 814
+ 283 304
+ 252 437
= 816 817
spec 514 249 515
spec 818 780 819
subst 787 789 732 815 820
+ 81 724
+ 256 822
+ 73 727
+ 283 824
= 825 437
= 824 1
+ 81 723
+ 249 828
+ 73 726
+ 252 830
= 831 304
= 830 1
+ 81 82
+ 252 834
+ 73 98
+ 282 836
= 837 329
+ 1 73
= 584 839
spec 15 81 117
spec 840 82 841
refl 835
law 843
subst 838 834 779 842 844
+ 73 329
+ 282 584
= 846 847
spec 591 252 592
spec 848 82 849
subst 833 835 780 845 850
refl 829
law 852
subst 832 828 780 851 853
+ 73 304
+ 252 584
= 855 856
spec 591 249 592
spec 857 723 858
subst 827 829 781 854 859
refl 823
law 861
subst 826 822 781 860 862
spec 636 724 642
subst 778 823 782 863 864
subst 778 782 732 821 865
refl 774
law 867
subst 777 773 732 866 868
spec 651 724 657
subst 729 774 733 869 870
subst 729 733 275 772 871
+ 272 86
+ 285 221
= 874 649
= 221 1
+ 249 252
+ 82 877
+ 252 282
+ 98 879
= 880 1
+ 82 252
+ 249 882
+ 98 282
+ 252 884
= 885 304
+ 1 98
= 166 887
spec 15 82 117
spec 888 252 889
refl 883
law 891
subst 886 882 723 890 892
+ 98 304
+ 252 166
= 894 895
spec 384 249 385
spec 896 252 897
subst 881 883 724 893 898
= 221 166
= 220 1
+ 252 249
+ 1 282
= 329 903
spec 15 252 117
spec 904 249 905
+ 252 84
+ 282 83
= 908 329
= 77 250
spec 57 74 117
spec 910 1 911
refl 907
law 913
subst 909 84 249 912 914
+ 1 83
= 220 916
* 1 118
= 119 918
spec 57 76 117
spec 919 5 920
refl 85
law 922
subst 917 83 252 921 923
subst 901 907 902 915 924
subst 901 902 877 906 925
refl 86
law 927
subst 900 85 877 926 928
subst 876 878 724 899 929
refl 873
law 931
subst 875 86 724 930 932
+ 1 221
= 222 934
= 218 1
+ 253 256
+ 81 937
+ 256 283
+ 73 939
= 940 1
+ 81 256
+ 253 942
+ 73 283
+ 256 944
= 945 433
spec 840 256 841
refl 943
law 948
subst 946 942 271 947 949
+ 73 433
+ 256 584
= 951 952
spec 591 253 592
spec 953 256 954
subst 941 943 272 950 955
= 218 584
= 217 1
+ 256 253
+ 1 283
= 437 960
spec 15 256 117
spec 961 253 962
+ 256 104
+ 283 103
= 965 437
spec 910 98 911
refl 964
law 968
subst 966 104 253 967 969
+ 1 103
= 217 971
spec 919 96 920
refl 105
law 974
subst 972 103 256 973 975
subst 958 964 959 970 976
subst 958 959 937 963 977
refl 106
law 979
subst 957 105 937 978 980
subst 936 938 272 956 981
refl 107
law 983
subst 935 106 272 982 984
subst 722 873 725 933 985
subst 722 725 275 872 986
refl 179
law 988
subst 721 107 275 987 989
subst 716 717 0 719 990
refl 712
law 992
subst 715 179 0 991 993
+ 1 240
= 241 995
= 239 1
* 280 45
* 297 45
= 999 1
* 250 45
* 279 45
+ 1001 1002
* 289 45
* 296 45
+ 1004 1005
= 1006 1
+ 250 1002
+ 289 1005
= 1009 325
= 1005 1
* 251 45
* 278 45
+ 1012 1013
* 290 45
* 295 45
+ 1015 1016
= 1017 1
+ 251 1013
+ 290 1016
= 1020 327
= 1016 1
* 17 45
* 277 45
+ 1023 1024
* 82 45
* 294 45
+ 1026 1027
= 1028 1
+ 17 1024
+ 82 1027
= 1031 376
= 1027 1
* 254 45
* 276 45
+ 1034 1035
* 291 45
* 293 45
+ 1037 1038
= 1039 1
+ 254 1035
+ 291 1038
= 1042 503
= 1038 1
* 255 45
* 73 45
+ 1045 1046
* 292 45
* 74 45
+ 1048 1049
= 1050 1
+ 255 1046
+ 292 1049
= 1053 505
spec 47 73 117
refl 1052
law 1056
subst 1054 1046 73 1055 1057
+ 1 1049
= 1050 1059
spec 47 255 117
refl 1047
law 1062
subst 1060 1045 255 1061 1063
subst 1051 1052 276 1058 1064
* 293 1
* 292 1
+ 1067 84
= 1066 1068
* 73 118
+ 1070 5
* 1071 1
* 1070 1
+ 1073 50
= 1072 1074
all 1075
spec 71 255 117
spec 1076 73 1077
spec 1069 45 1078
subst 1044 1047 276 1065 1079
refl 1041
law 1081
subst 1043 1035 276 1080 1082
+ 1 1038
= 1039 1084
spec 47 254 117
refl 1036
law 1087
subst 1085 1034 254 1086 1088
subst 1040 1041 277 1083 1089
* 294 1
* 291 1
+ 1092 1066
= 1091 1093
* 81 134
+ 1095 5
* 1096 1
* 1095 1
+ 1098 50
= 1097 1099
all 1100
spec 71 254 117
spec 1101 276 1102
spec 1094 45 1103
subst 1033 1036 277 1090 1104
refl 1030
law 1106
subst 1032 1024 277 1105 1107
+ 1 1027
= 1028 1109
spec 47 17 117
refl 1025
law 1112
subst 1110 1023 17 1111 1113
subst 1029 1030 278 1108 1114
* 295 1
* 82 1
+ 1117 1091
= 1116 1118
+ 98 5
* 1120 1
* 98 1
+ 1122 50
= 1121 1123
all 1124
spec 71 17 117
spec 1125 277 1126
spec 1119 45 1127
subst 1022 1025 278 1115 1128
refl 1019
law 1130
subst 1021 1013 278 1129 1131
+ 1 1016
= 1017 1133
spec 47 251 117
refl 1014
law 1136
subst 1134 1012 251 1135 1137
subst 1018 1019 279 1132 1138
* 296 1
* 290 1
+ 1141 1116
= 1140 1142
* 82 118
+ 1144 5
* 1145 1
* 1144 1
+ 1147 50
= 1146 1148
all 1149
spec 71 251 117
spec 1150 278 1151
spec 1143 45 1152
subst 1011 1014 279 1139 1153
refl 1008
law 1155
subst 1010 1002 279 1154 1156
+ 1 1005
= 1006 1158
spec 47 250 117
refl 1003
law 1161
subst 1159 1001 250 1160 1162
subst 1007 1008 280 1157 1163
* 297 1
* 289 1
+ 1166 1140
= 1165 1167
* 17 134
+ 1169 5
* 1170 1
* 1169 1
+ 1172 50
= 1171 1173
all 1174
spec 71 250 117
spec 1175 279 1176
spec 1168 45 1177
subst 1000 1003 280 1164 1178
= 239 46
= 231 1
+ 251 17
+ 250 1182
+ 277 1183
+ 290 82
+ 289 1185
+ 294 1186
= 1187 1
+ 17 276
+ 251 1189
+ 250 1190
+ 254 1191
+ 82 293
+ 290 1193
+ 289 1194
+ 291 1195
= 1196 1
+ 254 1190
+ 250 1198
+ 291 1194
+ 289 1200
= 1201 325
= 1200 1
+ 254 1189
+ 251 1204
+ 291 1193
+ 290 1206
= 1207 327
+ 291 376
+ 82 503
= 1209 1210
+ 1095 8
+ 1095 1
+ 5 1213
= 1212 1214
all 1215
spec 34 254 117
spec 1216 17 1217
spec 1211 276 1218
refl 1205
law 1220
subst 1208 1204 278 1219 1221
+ 291 327
+ 290 503
= 1223 1224
spec 1216 251 1217
spec 1225 1189 1226
subst 1203 1205 279 1222 1227
refl 1199
law 1229
subst 1202 1198 279 1228 1230
+ 291 325
+ 289 503
= 1232 1233
spec 1216 250 1217
spec 1234 1190 1235
subst 1197 1199 280 1231 1236
+ 276 1183
+ 254 1238
+ 293 1186
+ 291 1240
= 1241 503
= 1240 1
+ 17 73
+ 251 1244
+ 250 1245
+ 255 1246
+ 82 74
+ 290 1248
+ 289 1249
+ 292 1250
= 1251 1
+ 255 1245
+ 250 1253
+ 292 1249
+ 289 1255
= 1256 325
= 1255 1
+ 255 1244
+ 251 1259
+ 292 1248
+ 290 1261
= 1262 327
+ 292 376
+ 82 505
= 1264 1265
+ 1070 8
+ 1070 1
+ 5 1268
= 1267 1269
all 1270
spec 34 255 117
spec 1271 17 1272
spec 1266 73 1273
refl 1260
law 1275
subst 1263 1259 1189 1274 1276
+ 292 327
+ 290 505
= 1278 1279
spec 1271 251 1272
spec 1280 1244 1281
subst 1258 1260 1190 1277 1282
refl 1254
law 1284
subst 1257 1253 1190 1283 1285
+ 292 325
+ 289 505
= 1287 1288
spec 1271 250 1272
spec 1289 1245 1290
subst 1252 1254 1191 1286 1291
+ 73 1183
+ 255 1293
+ 74 1186
+ 292 1295
= 1296 505
= 1295 1
+ 73 1182
+ 250 1299
+ 74 1185
+ 289 1301
= 1302 325
= 1301 1
+ 73 17
+ 251 1305
+ 74 82
+ 290 1307
= 1308 327
+ 1 74
= 588 1310
spec 15 73 117
spec 1311 17 1312
refl 1306
law 1314
subst 1309 1305 1244 1313 1315
+ 74 327
+ 290 588
= 1317 1318
+ 76 8
+ 76 1
+ 5 1321
= 1320 1322
all 1323
spec 34 73 117
spec 1324 251 1325
spec 1319 17 1326
subst 1304 1306 1245 1316 1327
refl 1300
law 1329
subst 1303 1299 1245 1328 1330
+ 74 325
+ 289 588
= 1332 1333
spec 1324 250 1325
spec 1334 1182 1335
subst 1298 1300 1246 1331 1336
refl 1294
law 1338
subst 1297 1293 1246 1337 1339
+ 293 1
+ 292 588
= 1341 1342
+ 1071 1
= 1344 1267
all 1345
spec 23 255 117
spec 1346 73 1347
spec 1343 1183 1348
subst 1243 1294 1247 1340 1349
subst 1243 1247 1191 1292 1350
refl 1239
law 1352
subst 1242 1238 1191 1351 1353
+ 294 1
+ 291 1341
= 1355 1356
+ 1096 1
= 1358 1212
all 1359
spec 23 254 117
spec 1360 276 1361
spec 1357 1183 1362
subst 1188 1239 1192 1354 1363
subst 1188 1192 280 1237 1364
+ 277 79
+ 294 230
= 1367 1355
= 230 1
+ 250 251
+ 17 1370
+ 289 290
+ 82 1372
= 1373 1
+ 17 251
+ 250 1375
+ 82 290
+ 289 1377
= 1378 325
+ 1 82
= 376 1380
spec 15 17 117
spec 1381 251 1382
refl 1376
law 1384
subst 1379 1375 1182 1383 1385
+ 82 325
+ 289 376
= 1387 1388
+ 98 8
+ 5 166
= 1390 1391
all 1392
spec 34 17 117
spec 1393 250 1394
spec 1389 251 1395
subst 1374 1376 1183 1386 1396
= 230 376
= 229 1
+ 251 250
+ 1 290
= 327 1401
spec 15 251 117
spec 1402 250 1403
+ 251 77
+ 290 123
= 1406 327
spec 919 1 920
refl 1405
law 1409
subst 1407 77 250 1408 1410
+ 1 123
= 229 1412
spec 910 5 911
refl 78
law 1415
subst 1413 75 251 1414 1416
subst 1399 1405 1400 1411 1417
subst 1399 1400 1370 1404 1418
refl 79
law 1420
subst 1398 78 1370 1419 1421
subst 1369 1371 1183 1397 1422
refl 1366
law 1424
subst 1368 79 1183 1423 1425
+ 1 230
= 231 1427
= 227 1
+ 254 255
+ 73 1430
+ 291 292
+ 74 1432
= 1433 1
+ 73 255
+ 254 1435
+ 74 292
+ 291 1437
= 1438 503
spec 1311 255 1312
refl 1436
law 1441
subst 1439 1435 276 1440 1442
+ 74 503
+ 291 588
= 1444 1445
spec 1324 254 1325
spec 1446 255 1447
subst 1434 1436 277 1443 1448
= 227 588
= 226 1
+ 255 254
+ 1 292
= 505 1453
spec 15 255 117
spec 1454 254 1455
+ 255 99
+ 292 225
= 1458 505
spec 919 98 920
refl 1457
law 1461
subst 1459 99 254 1460 1462
+ 1 225
= 226 1464
spec 910 96 911
refl 100
law 1467
subst 1465 97 255 1466 1468
subst 1451 1457 1452 1463 1469
subst 1451 1452 1430 1456 1470
refl 101
law 1472
subst 1450 100 1430 1471 1473
subst 1429 1431 277 1449 1474
refl 102
law 1476
subst 1428 101 277 1475 1477
subst 1181 1366 1184 1426 1478
subst 1181 1184 280 1365 1479
refl 178
law 1481
subst 1180 102 280 1480 1482
subst 997 998 280 1179 1483
subst 996 178 280 1484 244
subst 708 712 709 994 1485
subst 708 709 280 711 1486
refl 705
law 1488
subst 707 180 280 1487 1489
+ 1 241
= 268 1491
= 195 1
+ 82 937
+ 252 1494
+ 249 1495
+ 81 1496
+ 98 939
+ 282 1498
+ 252 1499
+ 73 1500
= 1501 1
+ 81 1495
+ 249 1503
+ 73 1499
+ 252 1505
= 1506 304
= 1505 1
+ 81 1494
+ 252 1509
+ 73 1498
+ 282 1511
= 1512 329
= 1511 1
+ 82 938
+ 98 940
= 1516 166
refl 1515
law 1518
subst 1517 938 272 956 1519
+ 73 166
+ 98 584
= 1521 1522
spec 591 82 592
spec 1523 937 1524
subst 1514 1515 273 1520 1525
refl 1510
law 1527
subst 1513 1509 273 1526 1528
spec 848 1494 849
subst 1508 1510 274 1529 1530
refl 1504
law 1532
subst 1507 1503 274 1531 1533
spec 857 1495 858
subst 1502 1504 275 1534 1535
= 195 584
= 194 1
+ 252 937
+ 249 1539
+ 82 1540
+ 282 939
+ 252 1542
+ 98 1543
= 1544 1
+ 82 1539
+ 249 1546
+ 98 1542
+ 252 1548
= 1549 304
+ 98 329
+ 282 166
= 1551 1552
spec 384 252 385
spec 1553 937 1554
refl 1547
law 1556
subst 1550 1546 1495 1555 1557
spec 896 1539 897
subst 1545 1547 1496 1558 1559
= 194 166
= 193 1
+ 252 256
+ 249 253
+ 1563 1564
+ 282 283
+ 1566 1563
= 1567 1
+ 249 937
+ 252 1569
+ 282 304
+ 252 329
= 1571 1572
spec 337 249 338
spec 1573 937 1574
+ 256 1564
+ 252 1576
+ 283 1563
+ 282 1578
= 1579 329
= 1578 1
+ 249 959
+ 283 256
+ 252 1583
= 1584 304
refl 1582
law 1586
subst 1585 959 937 963 1587
spec 818 253 819
subst 1581 1582 1569 1588 1589
refl 1577
law 1591
subst 1580 1576 1569 1590 1592
+ 1566 1
= 1594 808
spec 684 256 685
spec 1595 1564 1596
subst 1568 1577 1570 1593 1597
subst 1568 1570 1540 1575 1598
+ 1563 172
+ 1566 171
= 1601 1594
= 171 1
* 74 887
+ 5 96
* 76 1605
= 1606 1
+ 84 104
+ 83 103
= 1609 1
+ 249 104
+ 252 103
= 1612 304
refl 1611
law 1614
subst 1613 104 253 967 1615
= 1609 971
refl 1608
law 1618
subst 1617 84 249 912 1619
subst 1610 1611 1564 1616 1620
* 76 8
+ 83 77
= 1622 1623
* 118 8
+ 123 119
= 1625 1626
all 1627
spec 65 74 117
spec 1628 1 1629
spec 1624 98 1630
subst 1607 1608 1564 1621 1631
= 171 77
+ 1 96
= 381 1634
spec 15 98 117
spec 1635 1 1636
refl 172
law 1638
subst 1633 166 887 1637 1639
subst 1603 1604 1564 1632 1640
refl 1600
law 1642
subst 1602 172 1564 1641 1643
+ 1 171
= 193 1645
= 155 1
+ 17 81
* 118 1648
= 1649 1
+ 219 216
= 1651 1
+ 282 216
= 1653 329
refl 1612
law 1655
subst 1654 103 256 973 1656
+ 1 216
= 1651 1658
refl 1609
law 1660
subst 1659 83 252 921 1661
subst 1652 1612 1563 1657 1662
* 118 25
+ 219 119
= 1664 1665
* 134 8
+ 139 135
= 1667 1668
all 1669
spec 65 76 117
spec 1670 5 1671
spec 1666 96 1672
subst 1650 1609 1563 1663 1673
= 155 119
+ 81 1
+ 1 81
= 1676 1677
spec 15 96 117
spec 1678 5 1679
refl 171
law 1681
subst 1675 163 1605 1680 1682
subst 1647 1606 1563 1674 1683
refl 173
law 1685
subst 1646 171 1563 1684 1686
subst 1562 1600 1565 1644 1687
subst 1562 1565 1540 1599 1688
refl 174
law 1690
subst 1561 173 1540 1689 1691
subst 1538 1541 1496 1560 1692
refl 175
law 1694
subst 1537 174 1496 1693 1695
subst 1493 1497 275 1536 1696
refl 236
law 1698
subst 1492 175 275 1697 1699
subst 270 705 281 1490 1700
subst 270 281 267 704 1701
subst 269 236 267 1702 1699
+ 280 275
+ 297 288
= 1705 1
+ 249 265
+ 250 1707
+ 289 304
+ 252 325
= 1709 1710
+ 1169 8
+ 1169 1
+ 5 1713
= 1712 1714
all 1715
spec 34 250 117
spec 1716 249 1717
spec 1711 265 1718
+ 279 275
+ 250 1720
+ 296 288
+ 289 1722
= 1723 325
= 1722 1
+ 249 264
+ 251 1726
+ 290 304
+ 252 327
= 1728 1729
+ 1144 8
+ 1144 1
+ 5 1732
= 1731 1733
all 1734
spec 34 251 117
spec 1735 249 1736
spec 1730 264 1737
+ 278 275
+ 251 1739
+ 295 288
+ 290 1741
= 1742 327
= 1741 1
+ 252 262
+ 249 1745
+ 17 1746
+ 282 315
+ 252 1748
+ 82 1749
= 1750 1
+ 17 1745
+ 249 1752
+ 82 1748
+ 252 1754
= 1755 304
+ 82 329
+ 282 376
= 1757 1758
spec 1393 252 1394
spec 1759 262 1760
refl 1753
law 1762
subst 1756 1752 264 1761 1763
+ 82 304
+ 252 376
= 1765 1766
spec 1393 249 1394
spec 1767 1745 1768
subst 1751 1753 1726 1764 1769
+ 277 275
+ 17 1771
+ 294 288
+ 82 1773
= 1774 376
= 1773 1
+ 253 259
+ 82 1777
+ 252 1778
+ 249 1779
+ 254 1780
+ 256 312
+ 98 1782
+ 282 1783
+ 252 1784
+ 291 1785
= 1786 1
+ 254 1779
+ 249 1788
+ 291 1784
+ 252 1790
= 1791 304
= 1790 1
+ 254 1778
+ 252 1794
+ 291 1783
+ 282 1796
= 1797 329
= 1796 1
+ 254 1777
+ 82 1800
+ 291 1782
+ 98 1802
= 1803 166
+ 291 433
+ 256 503
= 1805 1806
spec 1216 253 1217
spec 1807 259 1808
refl 1801
law 1810
subst 1804 1800 261 1809 1811
+ 291 166
+ 98 503
= 1813 1814
spec 1216 82 1217
spec 1815 1777 1816
subst 1799 1801 262 1812 1817
refl 1795
law 1819
subst 1798 1794 262 1818 1820
+ 291 329
+ 282 503
= 1822 1823
spec 1216 252 1217
spec 1824 1778 1825
subst 1793 1795 1745 1821 1826
refl 1789
law 1828
subst 1792 1788 1745 1827 1829
+ 291 304
+ 252 503
= 1831 1832
spec 1216 249 1217
spec 1833 1779 1834
subst 1787 1789 1746 1830 1835
+ 276 275
+ 254 1837
+ 293 288
+ 291 1839
= 1840 503
= 1839 1
+ 253 258
+ 82 1843
+ 252 1844
+ 249 1845
+ 255 1846
+ 256 311
+ 98 1848
+ 282 1849
+ 252 1850
+ 292 1851
= 1852 1
+ 255 1845
+ 249 1854
+ 292 1850
+ 252 1856
= 1857 304
= 1856 1
+ 255 1844
+ 252 1860
+ 292 1849
+ 282 1862
= 1863 329
= 1862 1
+ 255 1843
+ 82 1866
+ 292 1848
+ 98 1868
= 1869 166
+ 292 433
+ 256 505
= 1871 1872
spec 1271 253 1272
spec 1873 258 1874
refl 1867
law 1876
subst 1870 1866 1777 1875 1877
+ 292 166
+ 98 505
= 1879 1880
spec 1271 82 1272
spec 1881 1843 1882
subst 1865 1867 1778 1878 1883
refl 1861
law 1885
subst 1864 1860 1778 1884 1886
+ 292 329
+ 282 505
= 1888 1889
spec 1271 252 1272
spec 1890 1844 1891
subst 1859 1861 1779 1887 1892
refl 1855
law 1894
subst 1858 1854 1779 1893 1895
+ 292 304
+ 252 505
= 1897 1898
spec 1271 249 1272
spec 1899 1845 1900
subst 1853 1855 1780 1896 1901
+ 73 275
+ 255 1903
+ 74 288
+ 292 1905
= 1906 505
= 1905 1
+ 73 274
+ 249 1909
+ 74 287
+ 252 1911
= 1912 304
= 1911 1
+ 73 273
+ 252 1915
+ 74 286
+ 282 1917
= 1918 329
= 1917 1
+ 73 272
+ 82 1921
+ 74 285
+ 98 1923
= 1924 166
= 1923 1
+ 73 271
+ 253 1927
+ 74 284
+ 256 1929
= 1930 433
= 1929 1
+ 73 81
+ 256 1933
+ 74 73
+ 283 1935
= 1936 437
spec 1311 81 1312
refl 1934
law 1939
subst 1937 1933 257 1938 1940
+ 74 437
+ 283 588
= 1942 1943
spec 1324 256 1325
spec 1944 81 1945
subst 1932 1934 258 1941 1946
refl 1928
law 1948
subst 1931 1927 258 1947 1949
+ 74 433
+ 256 588
= 1951 1952
spec 1324 253 1325
spec 1953 271 1954
subst 1926 1928 1843 1950 1955
refl 1922
law 1957
subst 1925 1921 1843 1956 1958
+ 74 166
+ 98 588
= 1960 1961
spec 1324 82 1325
spec 1962 272 1963
subst 1920 1922 1844 1959 1964
refl 1916
law 1966
subst 1919 1915 1844 1965 1967
+ 74 329
+ 282 588
= 1969 1970
spec 1324 252 1325
spec 1971 273 1972
subst 1914 1916 1845 1968 1973
refl 1910
law 1975
subst 1913 1909 1845 1974 1976
+ 74 304
+ 252 588
= 1978 1979
spec 1324 249 1325
spec 1980 274 1981
subst 1908 1910 1846 1977 1982
refl 1904
law 1984
subst 1907 1903 1846 1983 1985
spec 1343 275 1348
subst 1842 1904 1847 1986 1987
subst 1842 1847 1780 1902 1988
refl 1838
law 1990
subst 1841 1837 1780 1989 1991
spec 1357 275 1362
subst 1776 1838 1781 1992 1993
subst 1776 1781 1746 1836 1994
refl 1772
law 1996
subst 1775 1771 1746 1995 1997
+ 295 1
+ 82 1355
= 1999 2000
+ 1120 1
= 2002 1390
all 2003
spec 23 17 117
spec 2004 277 2005
spec 2001 275 2006
subst 1744 1772 1747 1998 2007
subst 1744 1747 1726 1770 2008
refl 1740
law 2010
subst 1743 1739 1726 2009 2011
+ 296 1
+ 290 1999
= 2013 2014
+ 1145 1
= 2016 1731
all 2017
spec 23 251 117
spec 2018 278 2019
spec 2015 275 2020
subst 1725 1740 1727 2012 2021
subst 1725 1727 1707 1738 2022
refl 1721
law 2024
subst 1724 1720 1707 2023 2025
+ 289 2013
= 714 2027
+ 1170 1
= 2029 1712
all 2030
spec 23 250 117
spec 2031 279 2032
spec 2028 275 2033
subst 1706 1721 1708 2026 2034
subst 1706 1708 267 1719 2035
+ 280 183
+ 297 233
= 2038 714
= 233 1
+ 275 0
add0 275
law 2042
+ 275 182
+ 288 232
= 2045 693
= 232 1
* 280 0
mul0 280
law 2049
= 232 720
refl 182
law 2052
subst 2051 102 280 1480 2053
subst 2047 2048 0 2050 2054
refl 2044
law 2056
subst 2046 182 0 2055 2057
+ 1 232
= 233 2059
= 223 1
* 275 45
* 288 45
= 2063 1
* 249 45
* 274 45
+ 2065 2066
* 252 45
* 287 45
+ 2068 2069
= 2070 1
+ 249 2066
+ 252 2069
= 2073 304
= 2069 1
* 273 45
+ 2068 2076
* 282 45
* 286 45
+ 2078 2079
= 2080 1
+ 252 2076
+ 282 2079
= 2083 329
= 2079 1
* 272 45
+ 1026 2086
* 98 45
* 285 45
+ 2088 2089
= 2090 1
+ 82 2086
+ 98 2089
= 2093 166
= 2089 1
* 253 45
* 271 45
+ 2096 2097
* 256 45
* 284 45
+ 2099 2100
= 2101 1
+ 253 2097
+ 256 2100
= 2104 433
= 2100 1
* 81 45
+ 2099 2107
* 283 45
+ 2109 1046
= 2110 1
+ 256 2107
+ 283 1046
= 2113 437
spec 47 81 117
refl 2112
law 2116
subst 2114 2107 81 2115 2117
+ 1 1046
= 2110 2119
spec 47 256 117
refl 2108
law 2122
subst 2120 2099 256 2121 2123
subst 2111 2112 271 2118 2124
* 284 1
* 283 1
* 73 1
+ 2127 2128
= 2126 2129
* 637 1
* 509 1
+ 2132 50
= 2131 2133
all 2134
spec 71 256 117
spec 2135 81 2136
spec 2130 45 2137
subst 2106 2108 271 2125 2138
refl 2103
law 2140
subst 2105 2097 271 2139 2141
+ 1 2100
= 2101 2143
spec 47 253 117
refl 2098
law 2146
subst 2144 2096 253 2145 2147
subst 2102 2103 272 2142 2148
* 285 1
* 256 1
+ 2151 2126
= 2150 2152
* 652 1
+ 2127 50
= 2154 2155
all 2156
spec 71 253 117
spec 2157 271 2158
spec 2153 45 2159
subst 2095 2098 272 2149 2160
refl 2092
law 2162
subst 2094 2086 272 2161 2163
+ 1 2089
= 2090 2165
spec 47 82 117
refl 2087
law 2168
subst 2166 1026 82 2167 2169
subst 2091 2092 273 2164 2170
* 286 1
+ 1122 2150
= 2172 2173
* 163 1
* 96 1
+ 2176 50
= 2175 2177
all 2178
spec 71 82 117
spec 2179 272 2180
spec 2174 45 2181
subst 2085 2087 273 2171 2182
refl 2082
law 2184
subst 2084 2076 273 2183 2185
+ 1 2079
= 2080 2187
spec 47 252 117
refl 2077
law 2190
subst 2188 2068 252 2189 2191
subst 2081 2082 274 2186 2192
* 287 1
* 282 1
+ 2195 2172
= 2194 2196
* 681 1
* 332 1
+ 2199 50
= 2198 2200
all 2201
spec 71 252 117
spec 2202 273 2203
spec 2197 45 2204
subst 2075 2077 274 2193 2205
refl 2072
law 2207
subst 2074 2066 274 2206 2208
+ 1 2069
= 2070 2210
spec 47 249 117
refl 2067
law 2213
subst 2211 2065 249 2212 2214
subst 2071 2072 275 2209 2215
* 288 1
* 252 1
+ 2218 2194
= 2217 2219
* 696 1
+ 2195 50
= 2221 2222
all 2223
spec 71 249 117
spec 2224 274 2225
spec 2220 45 2226
subst 2064 2067 275 2216 2227
= 223 46
refl 181
law 2230
subst 2229 107 275 987 2231
subst 2061 2062 275 2228 2232
refl 183
law 2234
subst 2060 181 275 2233 2235
subst 2040 2044 2041 2058 2236
subst 2040 2041 275 2043 2237
refl 2037
law 2239
subst 2039 183 275 2238 2240
+ 1 233
= 234 2242
= 191 1
+ 17 1430
+ 251 2245
+ 250 2246
+ 73 2247
+ 82 1432
+ 290 2249
+ 289 2250
+ 74 2251
= 2252 1
+ 73 2246
+ 250 2254
+ 74 2250
+ 289 2256
= 2257 325
= 2256 1
+ 73 2245
+ 251 2260
+ 74 2249
+ 290 2262
= 2263 327
= 2262 1
+ 17 1431
+ 82 1433
= 2267 376
refl 2266
law 2269
subst 2268 1431 277 1449 2270
+ 74 376
+ 82 588
= 2272 2273
spec 1324 17 1325
spec 2274 1430 2275
subst 2265 2266 278 2271 2276
refl 2261
law 2278
subst 2264 2260 278 2277 2279
spec 1319 2245 1326
subst 2259 2261 279 2280 2281
refl 2255
law 2283
subst 2258 2254 279 2282 2284
spec 1334 2246 1335
subst 2253 2255 280 2285 2286
= 191 588
= 190 1
+ 251 1430
+ 250 2290
+ 17 2291
+ 290 1432
+ 289 2293
+ 82 2294
= 2295 1
+ 17 2290
+ 250 2297
+ 82 2293
+ 289 2299
= 2300 325
+ 82 327
+ 290 376
= 2302 2303
spec 1393 251 1394
spec 2304 1430 2305
refl 2298
law 2307
subst 2301 2297 2246 2306 2308
spec 1389 2290 1395
subst 2296 2298 2247 2309 2310
= 190 376
= 189 1
+ 251 255
+ 250 254
+ 2314 2315
+ 290 292
+ 289 291
+ 2317 2318
= 2319 1
+ 250 1430
+ 251 2321
+ 290 325
+ 289 327
= 2323 2324
spec 1735 250 1736
spec 2325 1430 2326
+ 255 2315
+ 251 2328
+ 292 2318
+ 290 2330
= 2331 327
= 2330 1
+ 250 1452
+ 292 291
+ 289 2335
= 2336 325
refl 2334
law 2338
subst 2337 1452 1430 1456 2339
spec 1289 254 1290
subst 2333 2334 2321 2340 2341
refl 2329
law 2343
subst 2332 2328 2321 2342 2344
+ 2317 1
= 2346 1279
spec 2018 255 2019
spec 2347 2315 2348
subst 2320 2329 2322 2345 2349
subst 2320 2322 2291 2327 2350
+ 2314 167
+ 2317 188
= 2353 2346
= 188 1
* 76 887
* 118 1605
= 2357 1
+ 77 99
+ 123 225
= 2360 1
+ 250 99
+ 289 225
= 2363 325
refl 2362
law 2365
subst 2364 99 254 1460 2366
= 2360 1464
refl 2359
law 2369
subst 2368 77 250 1408 2370
subst 2361 2362 2315 2367 2371
spec 1670 1 1671
spec 1627 98 2373
subst 2358 2359 2315 2372 2374
= 188 119
refl 167
law 2377
subst 2376 166 887 1637 2378
subst 2355 2356 2315 2375 2379
refl 2352
law 2381
subst 2354 167 2315 2380 2382
+ 1 188
= 189 2384
= 151 1
* 74 1605
* 76 1648
= 2388 1
+ 75 97
+ 228 224
= 2391 1
+ 251 97
+ 290 224
= 2394 327
refl 2393
law 2396
subst 2395 97 255 1466 2397
+ 1 224
= 2391 2399
refl 2390
law 2401
subst 2400 75 251 1414 2402
subst 2392 2393 2314 2398 2403
* 76 25
+ 228 77
= 2405 2406
spec 1628 5 1629
spec 2407 96 2408
subst 2389 2390 2314 2404 2409
= 151 77
refl 165
law 2412
subst 2411 163 1605 1680 2413
subst 2386 2387 2314 2410 2414
refl 168
law 2416
subst 2385 165 2314 2415 2417
subst 2313 2352 2316 2383 2418
subst 2313 2316 2291 2351 2419
refl 169
law 2421
subst 2312 168 2291 2420 2422
subst 2289 2292 2247 2311 2423
refl 170
law 2425
subst 2288 169 2247 2424 2426
subst 2244 2248 280 2287 2427
refl 185
law 2429
subst 2243 170 280 2428 2430
subst 235 2037 1704 2241 2431
subst 235 1704 267 2036 2432
subst 235 267 236 1703 2433
subst 235 236 186 248 2434
mp 187 215 2435
intro 2436
+ 46 240
+ 223 720
= 2438 2439
= 1 231
subst 2441 102 107 117 1477
+ 181 179
refl 2443
law 2444
subst 2440 107 102 2442 2445
mp 184 2437 2446
mp 176 177 2447
intro 2448
mp 162 164 2449
intro 2450
mp 149 117 2451
intro 2452
gen 2453
mp 110 117 2454
intro 2455
dne 2456
mp 133 117 2457
intro 2458
gen 2459
mp 113 117 2460
intro 2461
dne 2462
intro 2463
mp 116 117 2464
+ 227 121
+ 218 125
= 2466 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
* 118 73
* 134 81
+ 2475 2476
+ 76 2477
+ 2478 137
* 134 73
+ 2480 216
+ 74 2481
+ 2482 141
= 2479 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
+ 96 17
* 76 2491
+ 2492 119
+ 82 2493
+ 227 2494
* 118 2491
+ 2496 77
+ 98 2497
+ 218 2498
= 2495 2499
imp 2500 89
all 2501
imp 2502 89
spec 2488 1120 117
* 74 1120
* 76 381
+ 2505 2506
+ 17 2507
+ 101 2508
* 76 1120
* 74 381
+ 2510 2511
+ 82 2512
+ 106 2513
= 2509 2514
spec 2501 381 117
* 80 45
* 87 0
+ 2517 2518
* 87 45
* 80 0
+ 2520 2521
= 2519 2522
+ 2509 2522
+ 2514 2522
= 2524 2525
+ 81 5
* 118 2527
+ 2492 2528
+ 82 2529
+ 227 2530
+ 2531 1
* 76 2527
+ 2496 2533
+ 98 2534
+ 218 2535
+ 2536 1
= 2532 2537
= 2531 2536
imp 2538 2539
* 118 834
* 134 1305
+ 2541 2542
+ 98 2543
+ 2478 2544
+ 2545 1
= 2546 8
= 2545 5
imp 2547 2548
all 2549
spec 40 2509 117
spec 2550 2514 2551
spec 2540 2522 2552
mp 2526 2553 117
intro 2554
+ 73 221
* 2556 45
+ 74 230
* 2558 0
+ 2557 2559
+ 2531 2560
= 2561 1
+ 2514 2519
+ 2536 2560
= 2537 2564
* 2558 45
* 2556 0
+ 2566 2567
= 1 2568
refl 2519
law 2570
subst 2569 2519 2522 117 2571
refl 2525
law 2573
subst 2565 2522 2519 2572 2574
+ 2536 2568
= 1 2576
= 2576 1
+ 255 271
+ 254 2579
+ 253 2580
+ 82 2581
+ 252 2582
+ 249 2583
+ 2584 1246
+ 292 284
+ 291 2586
+ 256 2587
+ 98 2588
+ 282 2589
+ 252 2590
+ 2591 1250
= 2592 1
+ 2583 1246
+ 249 2594
+ 2590 1250
+ 252 2596
= 2597 304
= 2596 1
+ 2582 1246
+ 252 2600
+ 2589 1250
+ 282 2602
= 2603 329
= 2602 1
+ 2581 1246
+ 82 2606
+ 2588 1250
+ 98 2608
= 2609 166
= 2608 1
+ 2580 1246
+ 253 2612
+ 2587 1250
+ 256 2614
= 2615 433
= 2614 1
+ 17 259
+ 251 2618
+ 250 2619
+ 254 2620
+ 82 312
+ 290 2622
+ 289 2623
+ 291 2624
= 2625 1
+ 254 2619
+ 250 2627
+ 291 2623
+ 289 2629
= 2630 325
= 2629 1
+ 254 2618
+ 251 2633
+ 291 2622
+ 290 2635
= 2636 327
spec 1211 259 1218
refl 2634
law 2639
subst 2637 2633 412 2638 2640
spec 1225 2618 1226
subst 2632 2634 413 2641 2642
refl 2628
law 2644
subst 2631 2627 413 2643 2645
spec 1234 2619 1235
subst 2626 2628 414 2646 2647
+ 2579 1246
+ 254 2649
+ 2586 1250
+ 291 2651
= 2652 503
= 2651 1
+ 17 258
+ 251 2655
+ 250 2656
+ 255 2657
+ 82 311
+ 290 2659
+ 289 2660
+ 292 2661
= 2662 1
+ 255 2656
+ 250 2664
+ 292 2660
+ 289 2666
= 2667 325
= 2666 1
+ 255 2655
+ 251 2670
+ 292 2659
+ 290 2672
= 2673 327
spec 1266 258 1273
refl 2671
law 2676
subst 2674 2670 2618 2675 2677
spec 1280 2655 1281
subst 2669 2671 2619 2678 2679
refl 2665
law 2681
subst 2668 2664 2619 2680 2682
spec 1289 2656 1290
subst 2663 2665 2620 2683 2684
+ 271 1246
+ 255 2686
+ 284 1250
+ 292 2688
= 2689 505
= 2688 1
+ 17 257
+ 251 2692
+ 250 2693
+ 256 2694
+ 82 310
+ 290 2696
+ 289 2697
+ 283 2698
= 2699 1
+ 256 2693
+ 250 2701
+ 283 2697
+ 289 2703
= 2704 325
= 2703 1
+ 256 2692
+ 251 2707
+ 283 2696
+ 290 2709
= 2710 327
spec 532 257 533
refl 2708
law 2713
subst 2711 2707 2655 2712 2714
spec 541 2692 542
subst 2706 2708 2656 2715 2716
refl 2702
law 2718
subst 2705 2701 2656 2717 2719
spec 550 2693 551
subst 2700 2702 2657 2720 2721
+ 81 1246
+ 256 2723
+ 73 1250
+ 283 2725
= 2726 437
= 2725 1
+ 81 1245
+ 250 2729
+ 73 1249
+ 289 2731
= 2732 325
= 2731 1
+ 81 1244
+ 251 2735
+ 73 1248
+ 290 2737
= 2738 327
spec 609 73 610
refl 2736
law 2741
subst 2739 2735 2692 2740 2742
spec 618 1244 619
subst 2734 2736 2693 2743 2744
refl 2730
law 2746
subst 2733 2729 2693 2745 2747
spec 627 1245 628
subst 2728 2730 2694 2748 2749
refl 2724
law 2751
subst 2727 2723 2694 2750 2752
spec 636 1246 642
subst 2691 2724 2695 2753 2754
subst 2691 2695 2657 2722 2755
refl 2687
law 2757
subst 2690 2686 2657 2756 2758
+ 2586 1
+ 292 634
= 2760 2761
spec 1346 271 1347
spec 2762 1246 2763
subst 2654 2687 2658 2759 2764
subst 2654 2658 2620 2685 2765
refl 2650
law 2767
subst 2653 2649 2620 2766 2768
+ 2587 1
+ 291 2760
= 2770 2771
spec 1360 2579 1361
spec 2772 1246 2773
subst 2617 2650 2621 2769 2774
subst 2617 2621 414 2648 2775
refl 2613
law 2777
subst 2616 2612 414 2776 2778
+ 2588 1
+ 256 2770
= 2780 2781
spec 655 2580 656
spec 2782 1246 2783
subst 2611 2613 415 2779 2784
subst 2611 415 358 461 2785
refl 2607
law 2787
subst 2610 2606 358 2786 2788
+ 2589 1
+ 98 2780
= 2790 2791
spec 669 2581 670
spec 2792 1246 2793
subst 2605 2607 359 2789 2794
subst 2605 359 308 405 2795
refl 2601
law 2797
subst 2604 2600 308 2796 2798
+ 2590 1
+ 282 2790
= 2800 2801
spec 684 2582 685
spec 2802 1246 2803
subst 2599 2601 309 2799 2804
subst 2599 309 266 349 2805
refl 2595
law 2807
subst 2598 2594 266 2806 2808
+ 2591 1
+ 252 2800
= 2810 2811
spec 700 2583 701
spec 2812 1246 2813
subst 2593 2595 267 2809 2814
+ 2584 2519
+ 2591 2568
= 2817 2810
= 2568 1
+ 1246 0
add0 1246
law 2821
+ 1246 2518
+ 1250 2567
+ 1250 1
= 2824 2825
= 2567 1
* 781 0
mul0 781
law 2829
= 2567 720
= 2556 1
= 2556 584
refl 87
law 2834
subst 2833 86 724 930 2835
subst 2832 822 781 860 2836
refl 2518
law 2838
subst 2831 87 781 2837 2839
subst 2827 2828 0 2830 2840
refl 2823
law 2842
subst 2826 2518 0 2841 2843
+ 1 2567
= 2568 2845
= 2566 1
* 1246 45
* 1250 45
= 2849 1
* 1245 45
+ 1001 2851
* 1249 45
+ 1004 2853
= 2854 1
+ 250 2851
+ 289 2853
= 2857 325
= 2853 1
* 1244 45
+ 1012 2860
* 1248 45
+ 1015 2862
= 2863 1
+ 251 2860
+ 290 2862
= 2866 327
= 2862 1
+ 1023 1046
+ 1026 1049
= 2870 1
+ 17 1046
+ 82 1049
= 2873 376
refl 2872
law 2875
subst 2874 1046 73 1055 2876
= 2870 1059
refl 2869
law 2879
subst 2878 1023 17 1111 2880
subst 2871 2872 1244 2877 2881
* 1248 1
+ 1117 84
= 2883 2884
spec 1125 73 1126
spec 2885 45 2886
subst 2868 2869 1244 2882 2887
refl 2865
law 2889
subst 2867 2860 1244 2888 2890
+ 1 2862
= 2863 2892
refl 2861
law 2894
subst 2893 1012 251 1135 2895
subst 2864 2865 1245 2891 2896
* 1249 1
+ 1141 2883
= 2898 2899
spec 1150 1244 1151
spec 2900 45 2901
subst 2859 2861 1245 2897 2902
refl 2856
law 2904
subst 2858 2851 1245 2903 2905
+ 1 2853
= 2854 2907
refl 2852
law 2909
subst 2908 1001 250 1160 2910
subst 2855 2856 1246 2906 2911
* 1250 1
+ 1166 2898
= 2913 2914
spec 1175 1245 1176
spec 2915 45 2916
subst 2850 2852 1246 2912 2917
= 2566 46
= 2558 1
= 2558 588
refl 80
law 2922
subst 2921 79 1183 1423 2923
subst 2920 1293 1246 1337 2924
refl 2517
law 2926
subst 2919 80 1246 2925 2927
subst 2847 2848 1246 2918 2928
subst 2846 2517 1246 2929 2571
subst 2819 2823 2820 2844 2930
subst 2819 2820 1246 2822 2931
refl 2816
law 2933
subst 2818 2519 1246 2932 2934
+ 1 2568
= 2576 2936
= 2536 1
+ 82 1430
+ 252 2939
+ 249 2940
+ 272 2941
+ 98 1432
+ 282 2943
+ 252 2944
+ 285 2945
= 2946 1
+ 82 2580
+ 252 2948
+ 249 2949
+ 253 2950
+ 98 2587
+ 282 2952
+ 252 2953
+ 256 2954
= 2955 1
+ 253 2949
+ 249 2957
+ 256 2953
+ 252 2959
= 2960 304
= 2959 1
+ 253 2948
+ 252 2963
+ 256 2952
+ 282 2965
= 2966 329
spec 752 2580 753
refl 2964
law 2969
subst 2967 2963 2582 2968 2970
spec 760 2948 761
subst 2962 2964 2583 2971 2972
refl 2958
law 2974
subst 2961 2957 2583 2973 2975
spec 769 2949 770
subst 2956 2958 2584 2976 2977
+ 271 2941
+ 253 2979
+ 284 2945
+ 256 2981
= 2982 433
= 2981 1
+ 255 81
+ 254 2985
+ 82 2986
+ 252 2987
+ 249 2988
+ 256 2989
+ 292 73
+ 291 2991
+ 98 2992
+ 282 2993
+ 252 2994
+ 283 2995
= 2996 1
+ 256 2988
+ 249 2998
+ 283 2994
+ 252 3000
= 3001 304
= 3000 1
+ 256 2987
+ 252 3004
+ 283 2993
+ 282 3006
= 3007 329
= 3006 1
+ 256 2986
+ 82 3010
+ 283 2992
+ 98 3012
= 3013 166
= 3012 1
+ 256 2985
+ 254 3016
+ 283 2991
+ 291 3018
= 3019 503
spec 508 81 516
refl 3017
law 3022
subst 3020 3016 2579 3021 3023
spec 523 2985 524
subst 3015 3017 2580 3024 3025
refl 3011
law 3027
subst 3014 3010 2580 3026 3028
spec 801 2986 802
subst 3009 3011 2948 3029 3030
refl 3005
law 3032
subst 3008 3004 2948 3031 3033
spec 809 2987 810
subst 3003 3005 2949 3034 3035
refl 2999
law 3037
subst 3002 2998 2949 3036 3038
spec 818 2988 819
subst 2997 2999 2950 3039 3040
+ 81 2941
+ 256 3042
+ 73 2945
+ 283 3044
= 3045 437
= 3044 1
+ 81 2940
+ 249 3048
+ 73 2944
+ 252 3050
= 3051 304
= 3050 1
+ 81 2939
+ 252 3054
+ 73 2943
+ 282 3056
= 3057 329
= 3056 1
+ 81 1430
+ 82 3060
+ 73 1432
+ 98 3062
= 3063 166
= 3062 1
+ 81 255
+ 254 3066
+ 73 292
+ 291 3068
= 3069 503
spec 840 255 841
refl 3067
law 3072
subst 3070 3066 2985 3071 3073
spec 600 255 601
subst 3065 3067 2986 3074 3075
refl 3061
law 3077
subst 3064 3060 2986 3076 3078
spec 1523 1430 1524
subst 3059 3061 2987 3079 3080
refl 3055
law 3082
subst 3058 3054 2987 3081 3083
spec 848 2939 849
subst 3053 3055 2988 3084 3085
refl 3049
law 3087
subst 3052 3048 2988 3086 3088
spec 857 2940 858
subst 3047 3049 2989 3089 3090
refl 3043
law 3092
subst 3046 3042 2989 3091 3093
spec 636 2941 642
subst 2984 3043 2990 3094 3095
subst 2984 2990 2950 3041 3096
refl 2980
law 3098
subst 2983 2979 2950 3097 3099
spec 651 2941 657
subst 2947 2980 2951 3100 3101
subst 2947 2951 2584 2978 3102
+ 272 2513
+ 285 2535
= 3105 649
= 2535 1
+ 252 1430
+ 249 3108
+ 82 3109
+ 282 1432
+ 252 3111
+ 98 3112
= 3113 1
+ 82 3108
+ 249 3115
+ 98 3111
+ 252 3117
= 3118 304
spec 1553 1430 1554
refl 3116
law 3121
subst 3119 3115 2940 3120 3122
spec 896 3108 897
subst 3114 3116 2941 3123 3124
= 2535 166
= 2534 1
+ 252 254
+ 249 255
+ 3128 3129
+ 282 291
+ 252 292
+ 3131 3132
= 3133 1
+ 249 1430
+ 252 3135
spec 1573 1430 1574
+ 254 3129
+ 252 3138
+ 291 3132
+ 282 3140
= 3141 329
spec 1833 255 1834
refl 3139
law 3144
subst 3142 3138 3135 3143 3145
+ 3131 1
= 3147 1823
spec 684 254 685
spec 3148 3129 3149
subst 3134 3139 3136 3146 3150
subst 3134 3136 3109 3137 3151
+ 3128 2511
+ 3131 2533
= 3154 3147
= 2533 1
* 74 1634
+ 5 81
* 76 3158
= 3159 1
+ 84 97
+ 83 224
= 3162 1
+ 249 97
+ 252 224
= 3165 304
refl 3164
law 3167
subst 3166 97 255 1466 3168
= 3162 2399
refl 3161
law 3171
subst 3170 84 249 912 3172
subst 3163 3164 3129 3169 3173
spec 1624 96 1630
subst 3160 3161 3129 3174 3175
= 2533 77
spec 1678 1 1679
refl 2511
law 3179
subst 3177 381 1634 3178 3180
subst 3156 3157 3129 3176 3181
refl 3153
law 3183
subst 3155 2511 3129 3182 3184
+ 1 2533
= 2534 3186
= 2496 1
+ 5 98
* 76 3189
+ 17 96
* 118 3191
= 3192 1
+ 83 99
+ 219 225
= 3195 1
+ 252 99
+ 282 225
= 3198 329
refl 3197
law 3200
subst 3199 99 254 1460 3201
= 3195 1464
refl 3194
law 3204
subst 3203 83 252 921 3205
subst 3196 3197 3128 3202 3206
spec 1666 98 1672
subst 3193 3194 3128 3207 3208
= 2496 119
spec 1635 5 1636
refl 2510
law 3212
subst 3210 1120 3189 3211 3213
subst 3188 3190 3128 3209 3214
refl 2512
law 3216
subst 3187 2510 3128 3215 3217
subst 3127 3153 3130 3185 3218
subst 3127 3130 3109 3152 3219
refl 2513
law 3221
subst 3126 2512 3109 3220 3222
subst 3107 3110 2941 3125 3223
refl 3104
law 3225
subst 3106 2513 2941 3224 3226
+ 1 2535
= 2536 3228
refl 2514
law 3230
subst 3229 106 272 982 3231
subst 2938 3104 2942 3227 3232
subst 2938 2942 2584 3103 3233
refl 2563
law 3235
subst 2937 2514 2584 3234 3236
subst 2578 2816 2585 2935 3237
subst 2578 2585 267 2815 3238
subst 2577 2563 267 3239 3236
+ 256 73
+ 255 3241
+ 254 3242
+ 253 3243
+ 17 3244
+ 251 3245
+ 250 3246
+ 3247 781
+ 283 74
+ 292 3249
+ 291 3250
+ 256 3251
+ 82 3252
+ 290 3253
+ 289 3254
+ 3255 785
= 3256 1
+ 3246 781
+ 250 3258
+ 3254 785
+ 289 3260
= 3261 325
= 3260 1
+ 3245 781
+ 251 3264
+ 3253 785
+ 290 3266
= 3267 327
= 3266 1
+ 3244 781
+ 17 3270
+ 3252 785
+ 82 3272
= 3273 376
= 3272 1
+ 82 260
+ 252 3276
+ 249 3277
+ 253 3278
+ 98 313
+ 282 3280
+ 252 3281
+ 256 3282
= 3283 1
+ 253 3277
+ 249 3285
+ 256 3281
+ 252 3287
= 3288 304
= 3287 1
+ 253 3276
+ 252 3291
+ 256 3280
+ 282 3293
= 3294 329
spec 752 260 753
refl 3292
law 3297
subst 3295 3291 262 3296 3298
spec 760 3276 761
subst 3290 3292 1745 3299 3300
refl 3286
law 3302
subst 3289 3285 1745 3301 3303
spec 769 3277 770
subst 3284 3286 1746 3304 3305
+ 3243 781
+ 253 3307
+ 3251 785
+ 256 3309
= 3310 433
= 3309 1
+ 82 259
+ 252 3313
+ 249 3314
+ 254 3315
+ 98 312
+ 282 3317
+ 252 3318
+ 291 3319
= 3320 1
+ 254 3314
+ 249 3322
+ 291 3318
+ 252 3324
= 3325 304
= 3324 1
+ 254 3313
+ 252 3328
+ 291 3317
+ 282 3330
= 3331 329
spec 1815 259 1816
refl 3329
law 3334
subst 3332 3328 3276 3333 3335
spec 1824 3313 1825
subst 3327 3329 3277 3336 3337
refl 3323
law 3339
subst 3326 3322 3277 3338 3340
spec 1833 3314 1834
subst 3321 3323 3278 3341 3342
+ 3242 781
+ 254 3344
+ 3250 785
+ 291 3346
= 3347 503
= 3346 1
+ 82 258
+ 252 3350
+ 249 3351
+ 255 3352
+ 98 311
+ 282 3354
+ 252 3355
+ 292 3356
= 3357 1
+ 255 3351
+ 249 3359
+ 292 3355
+ 252 3361
= 3362 304
= 3361 1
+ 255 3350
+ 252 3365
+ 292 3354
+ 282 3367
= 3368 329
spec 1881 258 1882
refl 3366
law 3371
subst 3369 3365 3313 3370 3372
spec 1890 3350 1891
subst 3364 3366 3314 3373 3374
refl 3360
law 3376
subst 3363 3359 3314 3375 3377
spec 1899 3351 1900
subst 3358 3360 3315 3378 3379
+ 3241 781
+ 255 3381
+ 3249 785
+ 292 3383
= 3384 505
= 3383 1
+ 82 257
+ 252 3387
+ 249 3388
+ 256 3389
+ 98 310
+ 282 3391
+ 252 3392
+ 283 3393
= 3394 1
+ 256 3388
+ 249 3396
+ 283 3392
+ 252 3398
= 3399 304
= 3398 1
+ 256 3387
+ 252 3402
+ 283 3391
+ 282 3404
= 3405 329
spec 801 257 802
refl 3403
law 3408
subst 3406 3402 3350 3407 3409
spec 809 3387 810
subst 3401 3403 3351 3410 3411
refl 3397
law 3413
subst 3400 3396 3351 3412 3414
spec 818 3388 819
subst 3395 3397 3352 3415 3416
+ 73 781
+ 256 3418
+ 74 785
+ 283 3420
= 3421 437
= 3420 1
+ 73 780
+ 249 3424
+ 74 784
+ 252 3426
= 3427 304
= 3426 1
+ 73 779
+ 252 3430
+ 74 783
+ 282 3432
= 3433 329
= 3432 1
+ 82 1933
+ 98 1935
= 3437 166
refl 3436
law 3439
subst 3438 1933 257 1938 3440
spec 1962 81 1963
subst 3435 3436 3387 3441 3442
refl 3431
law 3444
subst 3434 3430 3387 3443 3445
spec 1971 779 1972
subst 3429 3431 3388 3446 3447
refl 3425
law 3449
subst 3428 3424 3388 3448 3450
spec 1980 780 1981
subst 3423 3425 3389 3451 3452
refl 3419
law 3454
subst 3422 3418 3389 3453 3455
+ 3249 1
= 3457 1943
spec 640 73 641
spec 3458 781 3459
subst 3386 3419 3390 3456 3460
subst 3386 3390 3352 3417 3461
refl 3382
law 3463
subst 3385 3381 3352 3462 3464
+ 3250 1
+ 292 3457
= 3466 3467
spec 1346 3241 1347
spec 3468 781 3469
subst 3349 3382 3353 3465 3470
subst 3349 3353 3315 3380 3471
refl 3345
law 3473
subst 3348 3344 3315 3472 3474
+ 3251 1
+ 291 3466
= 3476 3477
spec 1360 3242 1361
spec 3478 781 3479
subst 3312 3345 3316 3475 3480
subst 3312 3316 3278 3343 3481
refl 3308
law 3483
subst 3311 3307 3278 3482 3484
+ 3252 1
+ 256 3476
= 3486 3487
spec 655 3243 656
spec 3488 781 3489
subst 3275 3308 3279 3485 3490
subst 3275 3279 1746 3306 3491
refl 3271
law 3493
subst 3274 3270 1746 3492 3494
+ 3253 1
+ 82 3486
= 3496 3497
spec 2004 3244 2005
spec 3498 781 3499
subst 3269 3271 1747 3495 3500
subst 3269 1747 1726 1770 3501
refl 3265
law 3503
subst 3268 3264 1726 3502 3504
+ 3254 1
+ 290 3496
= 3506 3507
spec 2018 3245 2019
spec 3508 781 3509
subst 3263 3265 1727 3505 3510
subst 3263 1727 1707 1738 3511
refl 3259
law 3513
subst 3262 3258 1707 3512 3514
+ 3255 1
+ 289 3506
= 3516 3517
spec 2031 3246 2032
spec 3518 781 3519
subst 3257 3259 1708 3515 3520
subst 3257 1708 267 1719 3521
+ 3247 2522
+ 3255 2560
= 3524 3516
= 2560 1
+ 781 0
add0 781
law 3528
+ 781 2521
+ 785 2559
+ 785 1
= 3531 3532
= 2559 1
* 1246 0
mul0 1246
law 3536
= 2559 720
refl 2521
law 3539
subst 3538 80 1246 2925 3540
subst 3534 3535 0 3537 3541
refl 3530
law 3543
subst 3533 2521 0 3542 3544
+ 1 2559
= 2560 3546
= 2557 1
* 781 45
* 785 45
= 3550 1
* 780 45
+ 2065 3552
* 784 45
+ 2068 3554
= 3555 1
+ 249 3552
+ 252 3554
= 3558 304
= 3554 1
* 779 45
+ 2068 3561
* 783 45
+ 2078 3563
= 3564 1
+ 252 3561
+ 282 3563
= 3567 329
= 3563 1
+ 1026 2107
+ 2088 1046
= 3571 1
+ 82 2107
+ 98 1046
= 3574 166
refl 3573
law 3576
subst 3575 2107 81 2115 3577
= 3571 2119
refl 3570
law 3580
subst 3579 1026 82 2167 3581
subst 3572 3573 779 3578 3582
* 783 1
+ 1122 2128
= 3584 3585
spec 2179 81 2180
spec 3586 45 3587
subst 3569 3570 779 3583 3588
refl 3566
law 3590
subst 3568 3561 779 3589 3591
+ 1 3563
= 3564 3593
refl 3562
law 3595
subst 3594 2068 252 2189 3596
subst 3565 3566 780 3592 3597
* 784 1
+ 2195 3584
= 3599 3600
spec 2202 779 2203
spec 3601 45 3602
subst 3560 3562 780 3598 3603
refl 3557
law 3605
subst 3559 3552 780 3604 3606
+ 1 3554
= 3555 3608
refl 3553
law 3610
subst 3609 2065 249 2212 3611
subst 3556 3557 781 3607 3612
* 785 1
+ 2218 3599
= 3614 3615
spec 2224 780 2225
spec 3616 45 3617
subst 3551 3553 781 3613 3618
= 2557 46
refl 2520
law 3621
subst 3620 87 781 2837 3622
subst 3548 3549 781 3619 3623
refl 2522
law 3625
subst 3547 2520 781 3624 3626
subst 3526 3530 3527 3545 3627
subst 3526 3527 781 3529 3628
refl 3523
law 3630
subst 3525 2522 781 3629 3631
+ 1 2560
= 2561 3633
= 2531 1
+ 17 937
+ 251 3636
+ 250 3637
+ 277 3638
+ 82 939
+ 290 3640
+ 289 3641
+ 294 3642
= 3643 1
+ 253 3242
+ 17 3645
+ 251 3646
+ 250 3647
+ 254 3648
+ 256 3250
+ 82 3650
+ 290 3651
+ 289 3652
+ 291 3653
= 3654 1
+ 254 3647
+ 250 3656
+ 291 3652
+ 289 3658
= 3659 325
= 3658 1
+ 254 3646
+ 251 3662
+ 291 3651
+ 290 3664
= 3665 327
= 3664 1
+ 254 3645
+ 17 3668
+ 291 3650
+ 82 3670
= 3671 376
spec 1807 3242 1808
refl 3669
law 3674
subst 3672 3668 3244 3673 3675
spec 1211 3645 1218
subst 3667 3669 3245 3676 3677
refl 3663
law 3679
subst 3666 3662 3245 3678 3680
spec 1225 3646 1226
subst 3661 3663 3246 3681 3682
refl 3657
law 3684
subst 3660 3656 3246 3683 3685
spec 1234 3647 1235
subst 3655 3657 3247 3686 3687
+ 276 3638
+ 254 3689
+ 293 3642
+ 291 3691
= 3692 503
= 3691 1
+ 253 3241
+ 17 3695
+ 251 3696
+ 250 3697
+ 255 3698
+ 256 3249
+ 82 3700
+ 290 3701
+ 289 3702
+ 292 3703
= 3704 1
+ 255 3697
+ 250 3706
+ 292 3702
+ 289 3708
= 3709 325
= 3708 1
+ 255 3696
+ 251 3712
+ 292 3701
+ 290 3714
= 3715 327
= 3714 1
+ 255 3695
+ 17 3718
+ 292 3700
+ 82 3720
= 3721 376
spec 1873 3241 1874
refl 3719
law 3724
subst 3722 3718 3645 3723 3725
spec 1266 3695 1273
subst 3717 3719 3646 3726 3727
refl 3713
law 3729
subst 3716 3712 3646 3728 3730
spec 1280 3696 1281
subst 3711 3713 3647 3731 3732
refl 3707
law 3734
subst 3710 3706 3647 3733 3735
spec 1289 3697 1290
subst 3705 3707 3648 3736 3737
+ 73 3638
+ 255 3739
+ 74 3642
+ 292 3741
= 3742 505
= 3741 1
+ 73 3637
+ 250 3745
+ 74 3641
+ 289 3747
= 3748 325
= 3747 1
+ 73 3636
+ 251 3751
+ 74 3640
+ 290 3753
= 3754 327
= 3753 1
+ 73 937
+ 17 3757
+ 74 939
+ 82 3759
= 3760 376
= 3759 1
+ 73 256
+ 253 3763
+ 74 283
+ 256 3765
= 3766 433
spec 1311 256 1312
refl 3764
law 3769
subst 3767 3763 3241 3768 3770
spec 1953 256 1954
subst 3762 3764 3695 3771 3772
refl 3758
law 3774
subst 3761 3757 3695 3773 3775
spec 2274 937 2275
subst 3756 3758 3696 3776 3777
refl 3752
law 3779
subst 3755 3751 3696 3778 3780
spec 1319 3636 1326
subst 3750 3752 3697 3781 3782
refl 3746
law 3784
subst 3749 3745 3697 3783 3785
spec 1334 3637 1335
subst 3744 3746 3698 3786 3787
refl 3740
law 3789
subst 3743 3739 3698 3788 3790
spec 1343 3638 1348
subst 3694 3740 3699 3791 3792
subst 3694 3699 3648 3738 3793
refl 3690
law 3795
subst 3693 3689 3648 3794 3796
spec 1357 3638 1362
subst 3644 3690 3649 3797 3798
subst 3644 3649 3247 3688 3799
+ 277 2508
+ 294 2530
= 3802 1355
= 2530 1
+ 251 937
+ 250 3805
+ 17 3806
+ 290 939
+ 289 3808
+ 82 3809
= 3810 1
+ 17 3805
+ 250 3812
+ 82 3808
+ 289 3814
= 3815 325
spec 2304 937 2305
refl 3813
law 3818
subst 3816 3812 3637 3817 3819
spec 1389 3805 1395
subst 3811 3813 3638 3820 3821
= 2530 376
= 2529 1
+ 251 253
+ 250 256
+ 3825 3826
+ 290 256
+ 289 283
+ 3828 3829
= 3830 1
+ 250 937
+ 251 3832
spec 2325 937 2326
+ 253 3826
+ 251 3835
+ 256 3829
+ 290 3837
= 3838 327
spec 458 256 459
refl 3836
law 3841
subst 3839 3835 3832 3840 3842
+ 3828 1
= 3844 448
spec 2018 253 2019
spec 3845 3826 3846
subst 3831 3836 3833 3843 3847
subst 3831 3833 3806 3834 3848
+ 3825 2506
+ 3828 2528
= 3851 3844
= 2528 1
* 76 1634
* 118 3158
= 3855 1
+ 77 103
+ 123 216
= 3858 1
+ 250 103
+ 289 216
= 3861 325
refl 3860
law 3863
subst 3862 103 256 973 3864
= 3858 1658
refl 3857
law 3867
subst 3866 77 250 1408 3868
subst 3859 3860 3826 3865 3869
spec 1627 96 2373
subst 3856 3857 3826 3870 3871
= 2528 119
refl 2506
law 3874
subst 3873 381 1634 3178 3875
subst 3853 3854 3826 3872 3876
refl 3850
law 3878
subst 3852 2506 3826 3877 3879
+ 1 2528
= 2529 3881
= 2492 1
* 74 3189
* 76 3191
= 3885 1
+ 75 104
+ 228 103
= 3888 1
+ 251 104
+ 290 103
= 3891 327
refl 3890
law 3893
subst 3892 104 253 967 3894
= 3888 971
refl 3887
law 3897
subst 3896 75 251 1414 3898
subst 3889 3890 3825 3895 3899
spec 2407 98 2408
subst 3886 3887 3825 3900 3901
= 2492 77
refl 2505
law 3904
subst 3903 1120 3189 3211 3905
subst 3883 3884 3825 3902 3906
refl 2507
law 3908
subst 3882 2505 3825 3907 3909
subst 3824 3850 3827 3880 3910
subst 3824 3827 3806 3849 3911
refl 2508
law 3913
subst 3823 2507 3806 3912 3914
subst 3804 3807 3638 3822 3915
refl 3801
law 3917
subst 3803 2508 3638 3916 3918
+ 1 2530
= 2531 3920
refl 2509
law 3922
subst 3921 101 277 1475 3923
subst 3635 3801 3639 3919 3924
subst 3635 3639 3247 3800 3925
refl 2524
law 3927
subst 3634 2509 3247 3926 3928
subst 2562 3523 3248 3632 3929
subst 2562 3248 267 3522 3930
subst 2562 267 2563 3240 3931
subst 2562 2563 2525 2575 3932
mp 2526 2555 3933
intro 3934
+ 46 2567
+ 2557 720
= 3936 3937
= 1 2558
subst 3939 80 87 117 2923
+ 2520 2518
refl 3941
law 3942
subst 3938 87 80 3940 3943
mp 2523 3935 3944
mp 2515 2516 3945
intro 3946
mp 2503 2504 3947
intro 3948
mp 2490 117 3949
intro 3950
gen 3951
mp 91 117 3952
intro 3953
dne 3954
mp 2474 117 3955
intro 3956
gen 3957
mp 94 117 3958
intro 3959
dne 3960
intro 3961
mp 115 2465 3962
intro 3963
gen 3964
gen 3965
gen 3966
gen 3967
gen 3968
gen 3969
gen 3970
gen 3971
intro 3972
+ 82 17
* 3974 5
= 3975 1
* 1 18
* 5 3974
= 3978 1
* 1 17
+ 3980 55
* 5 82
* 5 17
+ 3982 3983
= 3984 1
+ 61 55
* 82 5
+ 3987 3983
+ 3987 1
= 3988 3989
spec 57 1 117
spec 56 5 3991
refl 3986
law 3993
subst 3990 55 50 3992 3994
+ 1 3983
= 3984 3996
spec 56 17 3991
refl 3981
law 3999
subst 3997 3980 61 3998 4000
subst 3985 3986 68 3995 4001
* 5 376
+ 3982 50
= 4003 4004
spec 65 1 117
spec 64 17 4006
spec 4005 5 4007
subst 3979 3981 68 4002 4008
* 3974 1
* 1 3974
= 4010 4011
spec 57 18 117
spec 4012 1 4013
subst 3976 3977 68 4009 4014
gen 4015
gen 4016
gen 4017
mp 72 3973 4018
intro 4019
s 1
+ 5 4021
* 17 4022
* 17 4021
+ 60 4024
= 4023 4025
imp 63 4026
all 4027
+ 1 0
* 5 4029
* 5 0
+ 50 4031
= 4030 4032
ind 63
+ 5 0
* 17 4035
= 4036 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 4040 4041
* 17 0
= 1 4043
mul0 5
law 4045
refl 4031
law 4047
subst 4044 4031 0 4046 4048
refl 4039
law 4050
subst 4042 0 4031 4049 4051
= 1 4040
add0 50
law 4054
subst 4053 4039 50 4055 4051
subst 4038 4039 4032 4052 4056
= 4036 61
add0 1
law 4059
refl 4030
law 4061
subst 4058 4029 1 4060 4062
subst 4037 50 4032 4057 4063
mp 4033 4034 4064
+ 17 6
* 82 4066
= 4067 1
* 17 9
s 18
* 82 4070
= 4071 1
+ 59 17
* 82 18
+ 4074 82
= 4075 1
+ 62 17
* 82 17
+ 4078 3987
+ 4079 82
= 4080 1
+ 61 17
+ 60 4082
+ 3987 82
+ 4078 4084
+ 4078 1
= 4085 4086
* 82 6
= 1 4088
mulS 17 1
law 4090
refl 4024
law 4092
subst 4089 4024 4082 4091 4093
refl 4083
law 4095
subst 4087 4082 4024 4094 4096
+ 4079 1
+ 4078 3989
= 4098 4099
* 98 82
+ 4101 5
+ 4102 1
+ 4101 8
= 4103 4104
all 4105
spec 23 60 117
spec 4106 61 4107
spec 4100 17 4108
subst 4081 4083 4025 4097 4109
= 4075 1380
refl 4073
law 4112
subst 4111 59 62 117 4113
subst 4076 4077 4025 4110 4114
mulS 17 8
law 4116
subst 4072 4073 4025 4115 4117
= 4067 1117
addS 5 1
law 4120
refl 4023
law 4122
subst 4119 4022 9 4121 4123
subst 4068 4069 4025 4118 4124
intro 4125
gen 4126
mp 4028 4065 4127
gen 4128
gen 4129
mp 66 4020 4130
intro 4131
* 5 4021
* 4021 5
= 4133 4134
imp 56 4135
all 4136
= 720 42
ind 56
= 4031 1
* 0 5
= 1 4141
spec 43 1 117
refl 42
law 4144
subst 4142 42 0 4143 4145
mul0 1
law 4147
subst 4140 0 42 4146 4148
mp 4138 4139 4149
* 17 6
= 4151 1
+ 50 5
+ 60 17
= 4154 1
+ 55 5
* 6 17
= 1 4157
spec 53 1 117
spec 52 5 4159
refl 4134
law 4161
subst 4158 4134 4156 4160 4162
+ 1 17
= 4154 4164
refl 4153
law 4166
subst 4165 50 55 117 4167
subst 4155 4156 4134 4163 4168
mulS 5 1
law 4170
subst 4152 4153 4134 4169 4171
intro 4172
gen 4173
mp 4137 4150 4174
gen 4175
mp 58 4132 4176
intro 4177
* 6 4021
+ 4133 4021
= 4179 4180
imp 52 4181
all 4182
* 4021 0
+ 720 0
= 4184 4185
ind 52
* 6 0
= 4188 1
= 0 1
+ 4031 0
= 1 4191
add0 720
law 4193
refl 4185
law 4195
subst 4192 4185 720 4194 4196
= 1 4031
refl 720
law 4199
subst 4198 720 0 4148 4200
subst 4190 720 4185 4197 4201
mul0 4021
law 4203
subst 4189 0 4185 4202 4204
mp 4186 4187 4205
s 17
* 4207 6
= 4208 1
+ 49 6
* 4207 5
+ 4211 4207
= 4212 1
+ 51 6
+ 60 5
+ 4215 4207
= 4216 1
+ 51 5
s 4218
+ 4215 17
s 4220
= 4221 1
+ 4153 1
s 4223
+ 4154 5
s 4225
= 4226 1
+ 4153 4021
+ 4154 6
+ 1 6
= 4229 4230
= 1 4151
refl 4133
law 4233
subst 4232 4133 4153 4171 4234
refl 4228
law 4236
subst 4231 4153 4133 4235 4237
= 1 4229
addS 4153 1
law 4240
subst 4239 4228 4224 4241 4237
subst 4227 4228 4180 4238 4242
= 4221 4021
+ 4215 1
+ 4041 5
= 4245 4246
+ 4078 5
+ 4248 1
+ 4086 5
= 4249 4250
all 4251
spec 29 50 117
spec 4252 1 4253
spec 4247 5 4254
refl 4219
law 4256
subst 4244 4218 4223 4255 4257
subst 4222 4224 4180 4243 4258
addS 51 5
law 4260
subst 4217 4219 4180 4259 4261
+ 1 4207
= 4212 4263
refl 4210
law 4265
subst 4264 49 51 117 4266
subst 4213 4214 4180 4262 4267
mulS 6 1
law 4269
subst 4209 4210 4180 4268 4270
intro 4271
gen 4272
mp 4183 4206 4273
gen 4274
mp 54 4178 4275
intro 4276
* 5 45
= 4278 1
+ 720 1
+ 4031 5
= 4281 1
spec 3 1 117
= 4281 13
refl 4280
law 4285
subst 4284 720 0 4148 4286
subst 4282 2 1 4283 4287
mulS 1 0
law 4289
subst 4279 4280 1 4288 4290
gen 4291
mp 48 4277 4292
intro 4293
* 0 4021
= 4295 0
imp 43 4296
all 4297
* 0 0
= 4299 0
ind 43
mul0 0
law 4302
mp 4300 4301 4303
* 0 6
= 4305 1
+ 42 0
+ 4141 0
= 4308 1
add0 42
law 4310
subst 4309 42 0 117 4311
mulS 0 1
law 4313
subst 4306 4307 0 4312 4314
intro 4315
gen 4316
mp 4298 4304 4317
mp 44 4294 4318
intro 4319
+ 17 4021
= 4321 4022
imp 4322 37
imp 38 4323
all 4324
= 4035 4029
= 5 1
imp 4326 4327
ind 38
= 17 1
+ 17 0
= 4331 1
subst 4332 4029 1 4060 117
= 1 4331
add0 5
law 4335
refl 4035
law 4337
subst 4334 4035 5 4336 4338
subst 4330 4035 1 4333 4339
intro 4340
mp 4328 4329 4341
s 25
= 4343 9
inj 25 8
law 4345
+ 82 5
s 4347
= 4348 1
+ 82 6
= 4350 1
subst 4351 4022 9 4121 117
= 1 4350
addS 17 1
law 4354
refl 4321
law 4356
subst 4353 4321 4343 4355 4357
subst 4349 4321 9 4352 4358
mp 4344 4346 4359
mp 36 117 4360
intro 4361
intro 4362
gen 4363
mp 4325 4342 4364
gen 4365
gen 4366
mp 41 4320 4367
intro 4368
+ 82 18
= 4370 1
+ 3974 5
= 4372 1
+ 5 17
+ 4374 1
+ 17 82
+ 4376 1
+ 17 376
= 4377 4378
+ 4347 1
+ 82 8
= 4380 4381
all 4382
spec 23 5 117
spec 4383 17 4384
spec 4379 1 4385
= 4372 13
spec 1381 5 1382
refl 19
law 4389
subst 4387 18 4374 4388 4390
subst 4373 4375 31 4386 4391
= 1 4372
+ 3974 1
+ 82 25
= 4394 4395
spec 2004 5 2005
spec 4396 1 4397
subst 4393 19 20 4398 4390
subst 4371 19 31 4392 4399
gen 4400
gen 4401
gen 4402
mp 35 4369 4403
intro 4404
+ 17 13
+ 4347 17
= 1 4407
spec 2004 1 2005
spec 4382 5 4409
refl 26
law 4411
subst 4408 26 4406 4410 4412
= 4370 376
= 25 4164
spec 15 5 117
spec 4415 1 4416
refl 20
law 4418
subst 4414 8 13 4417 4419
subst 4371 4406 26 4413 4420
subst 4373 20 26 4421 4398
gen 4422
gen 4423
gen 4424
mp 30 4405 4425
intro 4426
+ 18 4021
+ 17 4022
= 4428 4429
imp 21 4430
all 4431
+ 8 0
+ 5 4029
= 4433 4434
ind 21
+ 18 0
= 4437 1
= 18 25
= 1 4035
refl 4029
law 4441
subst 4440 4029 1 4060 4442
refl 8
law 4444
subst 4439 1 4029 4443 4445
add0 8
law 4447
subst 4438 8 4434 4446 4448
mp 4435 4436 4449
+ 3974 6
= 4451 1
s 19
s 4372
= 4454 1
s 20
s 4370
= 4457 1
+ 17 9
+ 82 4070
= 4460 376
= 1 4066
refl 4022
law 4463
subst 4462 4022 9 4121 4464
refl 4459
law 4466
subst 4461 9 4022 4465 4467
= 1 4460
addS 17 8
law 4470
subst 4469 4459 4456 4471 4467
subst 4458 4459 4429 4468 4472
= 4454 4021
refl 4453
law 4475
subst 4474 19 20 117 4476
subst 4455 4456 4429 4473 4477
addS 18 1
law 4479
subst 4452 4453 4429 4478 4480
intro 4481
gen 4482
mp 4432 4450 4483
gen 4484
gen 4485
mp 24 4427 4486
intro 4487
+ 4021 5
= 4022 4489
imp 14 4490
all 4491
= 4029 2
ind 14
= 4035 1
+ 0 5
= 1 4496
refl 2
law 4498
subst 4497 2 1 4283 4499
subst 4495 1 2 4500 4060
mp 4493 4494 4501
= 4066 1
= 4070 1
s 13
+ 6 17
= 1 4506
spec 11 1 117
spec 10 5 4508
refl 4489
law 4510
subst 4507 4489 4505 4509 4511
= 4070 4021
refl 9
law 4514
subst 4513 8 13 117 4515
subst 4504 4505 4489 4512 4516
subst 4503 9 4489 4517 4121
intro 4518
gen 4519
mp 4492 4502 4520
gen 4521
mp 16 4488 4522
intro 4523
+ 6 4021
s 4022
= 4525 4526
imp 10 4527
all 4528
+ 4021 0
s 4029
= 4530 4531
ind 10
+ 6 0
= 4534 1
= 6 4021
refl 4021
law 4537
subst 4536 1 4029 4443 4538
add0 4021
law 4540
subst 4535 4021 4531 4539 4541
mp 4532 4533 4542
+ 4207 6
= 4544 1
s 7
+ 4207 5
s 4547
= 4548 1
s 9
s 4070
= 4551 4021
refl 4550
law 4553
subst 4552 9 4022 4465 4554
= 4548 4021
refl 4546
law 4557
subst 4556 7 9 117 4558
subst 4549 4550 4526 4555 4559
addS 6 1
law 4561
subst 4545 4546 4526 4560 4562
intro 4563
gen 4564
mp 4529 4543 4565
gen 4566
mp 12 4524 4567
intro 4568
+ 0 4021
= 4570 4021
imp 3 4571
all 4572
+ 0 0
= 4574 0
ind 3
add0 0
law 4577
mp 4575 4576 4578
+ 0 6
= 4580 1
s 2
s 4496
= 4583 4021
refl 4582
law 4585
subst 4584 2 1 117 4586
addS 0 1
law 4588
subst 4581 4582 4021 4587 4589
intro 4590
gen 4591
mp 4573 4579 4592
mp 4 4569 4593"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, ((((n2 + ((n1 * n4) + (n0 * n5))) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((n3 + ((n0 * n4) + (n1 * n5))) + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((n2 + ((n1 * n4) + (n0 * n5))) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((n3 + ((n0 * n4) + (n1 * n5))) + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (∃ n9 : Nat, (((n2 + ((n1 * n4) + (n0 * n5))) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((n3 + ((n0 * n4) + (n1 * n5))) + (n6 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, (((n2 + ((n1 * n4) + (n0 * n5))) + (n7 + ((n1 * n8) + (n0 * n9)))) = ((n3 + ((n0 * n4) + (n1 * n5))) + (n6 + ((n0 * n8) + (n1 * n9))))))))))))))))) :=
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
