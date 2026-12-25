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
imp 25 18
imp 25 26
imp 27 18
all 28
all 29
all 30
all 31"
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
imp 92 87
imp 93 93
hyp
v n6
* 96 1
+ 81 97
+ 0 98
+ 74 99
* 96 5
+ 101 77
+ 0 102
+ 73 103
= 100 104
imp 105 87
all 106
imp 107 87
imp 108 87
all 109
imp 110 87
v n7
* 112 1
+ 101 113
+ 0 114
+ 76 115
* 112 5
+ 117 97
+ 0 118
+ 74 119
= 116 120
imp 121 87
all 122
imp 123 87
imp 124 87
all 125
imp 126 87
* 76 17
+ 128 97
+ 0 129
+ 74 130
* 96 17
+ 132 77
+ 0 133
+ 73 134
= 131 135
imp 136 87
all 137
imp 138 87
spec 125 5 95
spec 137 1 95
* 80 45
* 85 0
+ 142 143
* 85 45
* 80 0
+ 145 146
= 144 147
+ 80 147
+ 85 147
= 149 150
+ 128 101
+ 0 152
+ 74 153
+ 154 1
+ 132 81
+ 0 156
+ 73 157
+ 158 1
= 155 159
= 154 158
imp 160 161
* 96 73
* 112 17
+ 163 164
+ 0 165
+ 76 166
+ 167 1
= 168 8
= 167 5
imp 169 170
all 171
spec 40 80 95
spec 172 85 173
spec 162 147 174
mp 151 175 95
intro 176
* 158 45
* 154 0
+ 178 179
+ 154 180
= 181 1
+ 85 144
+ 158 180
= 159 184
* 154 45
* 158 0
+ 186 187
= 1 188
refl 144
law 190
subst 189 144 147 95 191
refl 150
law 193
subst 185 147 144 192 194
* 1 74
* 1 76
* 5 74
* 5 76
+ 17 73
+ 199 200
+ 198 201
+ 197 202
+ 196 203
+ 158 188
= 1 205
= 205 1
+ 199 17
+ 196 208
+ 198 73
+ 197 210
+ 209 211
* 17 96
+ 213 73
+ 199 214
* 5 96
* 17 76
+ 217 74
+ 216 218
+ 215 219
= 220 1
+ 208 211
+ 196 222
+ 214 219
+ 199 224
+ 199 1
= 225 226
= 224 1
+ 198 200
+ 197 229
+ 199 230
+ 73 74
+ 217 232
+ 216 233
+ 213 234
= 235 1
+ 199 229
+ 197 237
+ 213 233
+ 216 239
+ 216 1
= 240 241
+ 217 1
+ 213 243
+ 213 1
+ 217 245
= 244 246
* 73 112
+ 248 8
+ 248 1
+ 5 250
= 249 251
all 252
spec 34 199 95
spec 253 198 254
spec 247 200 255
refl 238
law 257
subst 242 237 202 256 258
+ 213 241
+ 216 245
= 260 261
spec 253 197 254
spec 262 229 263
subst 236 238 203 259 264
+ 17 211
+ 199 266
+ 73 219
+ 213 268
= 269 245
= 268 1
+ 17 210
+ 197 272
+ 73 218
+ 216 274
= 275 241
+ 73 243
+ 73 1
+ 217 278
= 277 279
+ 74 8
+ 74 1
+ 5 282
= 281 283
all 284
spec 34 17 95
spec 285 198 286
spec 280 73 287
refl 273
law 289
subst 276 272 229 288 290
+ 73 241
+ 216 278
= 292 293
spec 285 197 286
spec 294 210 295
subst 271 273 230 291 296
refl 267
law 298
subst 270 266 230 297 299
+ 214 1
+ 213 278
= 301 302
+ 248 5
+ 304 1
= 305 249
all 306
spec 23 199 95
spec 307 17 308
spec 303 211 309
subst 228 267 231 300 310
subst 228 231 203 265 311
refl 223
law 313
subst 227 222 203 312 314
+ 215 1
+ 199 301
= 316 317
+ 213 5
+ 319 1
+ 213 8
= 320 321
all 322
spec 23 196 95
spec 323 208 324
spec 318 211 325
subst 221 223 204 315 326
+ 209 144
+ 215 188
= 329 316
= 188 1
+ 211 0
add0 211
law 333
+ 211 143
+ 219 187
+ 219 1
= 336 337
= 187 1
* 209 0
mul0 209
law 341
* 1 0
= 187 343
= 158 1
+ 196 199
+ 17 346
+ 199 213
+ 73 348
= 349 1
+ 17 199
+ 196 351
+ 73 213
+ 199 353
= 354 226
+ 1 73
= 278 356
spec 15 17 95
spec 357 199 358
refl 352
law 360
subst 355 351 208 359 361
+ 73 226
+ 199 278
= 363 364
spec 285 196 286
spec 365 199 366
subst 350 352 209 362 367
= 158 278
= 157 1
+ 0 346
spec 3 346 95
= 157 2
= 156 1
+ 199 196
+ 1 213
= 245 376
spec 15 199 95
spec 377 196 378
+ 199 82
+ 213 81
= 381 245
= 77 197
spec 57 74 95
spec 383 1 384
refl 380
law 386
subst 382 82 196 385 387
+ 1 81
= 156 389
* 1 96
= 97 391
spec 57 76 95
spec 392 5 393
refl 83
law 395
subst 390 81 199 394 396
subst 374 380 375 388 397
subst 374 375 346 379 398
refl 84
law 400
subst 373 83 346 399 401
subst 370 371 346 372 402
refl 85
law 404
subst 369 84 346 403 405
subst 345 347 209 368 406
refl 143
law 408
subst 344 85 209 407 409
subst 339 340 0 342 410
refl 335
law 412
subst 338 143 0 411 413
+ 1 187
= 188 415
= 186 1
* 211 45
* 219 45
= 419 1
* 197 45
* 210 45
+ 421 422
* 216 45
* 218 45
+ 424 425
= 426 1
+ 197 422
+ 216 425
= 429 241
= 425 1
* 198 45
* 73 45
+ 432 433
* 217 45
* 74 45
+ 435 436
= 437 1
+ 198 433
+ 217 436
= 440 243
spec 47 73 95
refl 439
law 443
subst 441 433 73 442 444
+ 1 436
= 437 446
spec 47 198 95
refl 434
law 449
subst 447 432 198 448 450
subst 438 439 210 445 451
* 218 1
* 217 1
+ 454 82
= 453 455
* 73 96
+ 457 5
* 458 1
* 457 1
+ 460 50
= 459 461
all 462
spec 71 198 95
spec 463 73 464
spec 456 45 465
subst 431 434 210 452 466
refl 428
law 468
subst 430 422 210 467 469
+ 1 425
= 426 471
spec 47 197 95
refl 423
law 474
subst 472 421 197 473 475
subst 427 428 211 470 476
* 219 1
* 216 1
+ 479 453
= 478 480
* 17 112
+ 482 5
* 483 1
* 482 1
+ 485 50
= 484 486
all 487
spec 71 197 95
spec 488 210 489
spec 481 45 490
subst 420 423 211 477 491
= 186 46
= 154 1
+ 197 198
+ 73 495
+ 216 217
+ 74 497
= 498 1
+ 73 198
+ 197 500
+ 74 217
+ 216 502
= 503 241
+ 1 74
= 282 505
spec 15 73 95
spec 506 198 507
refl 501
law 509
subst 504 500 210 508 510
+ 74 241
+ 216 282
= 512 513
+ 76 8
+ 76 1
+ 5 516
= 515 517
all 518
spec 34 73 95
spec 519 197 520
spec 514 198 521
subst 499 501 211 511 522
= 154 282
= 153 1
+ 0 495
spec 3 495 95
= 153 2
= 152 1
+ 198 197
+ 1 217
= 243 531
spec 15 198 95
spec 532 197 533
+ 198 77
+ 217 101
= 536 243
spec 392 1 393
refl 535
law 539
subst 537 77 197 538 540
+ 1 101
= 152 542
spec 383 5 384
refl 78
law 545
subst 543 75 198 544 546
subst 529 535 530 541 547
subst 529 530 495 534 548
refl 79
law 550
subst 528 78 495 549 551
subst 525 526 495 527 552
refl 80
law 554
subst 524 79 495 553 555
subst 494 496 211 523 556
refl 142
law 558
subst 493 80 211 557 559
subst 417 418 211 492 560
subst 416 142 211 561 191
subst 331 335 332 414 562
subst 331 332 211 334 563
refl 328
law 565
subst 330 144 211 564 566
+ 1 188
= 205 568
refl 183
law 570
subst 569 85 209 407 571
subst 207 328 212 567 572
subst 207 212 204 327 573
subst 206 183 204 574 571
+ 211 209
+ 219 215
= 577 1
+ 196 202
+ 197 579
+ 216 226
+ 199 241
= 581 582
+ 482 8
+ 482 1
+ 5 585
= 584 586
all 587
spec 34 197 95
spec 588 196 589
spec 583 202 590
+ 210 209
+ 197 592
+ 218 215
+ 216 594
= 595 241
= 594 1
+ 196 201
+ 198 598
+ 217 226
+ 199 243
= 600 601
+ 457 8
+ 457 1
+ 5 604
= 603 605
all 606
spec 34 198 95
spec 607 196 608
spec 602 201 609
+ 73 209
+ 198 611
+ 74 215
+ 217 613
= 614 243
= 613 1
+ 73 208
+ 196 617
+ 74 214
+ 199 619
= 620 226
= 619 1
+ 73 17
+ 199 623
+ 74 73
+ 213 625
= 626 245
spec 506 17 507
refl 624
law 629
subst 627 623 200 628 630
+ 74 245
+ 213 282
= 632 633
spec 519 199 520
spec 634 17 635
subst 622 624 201 631 636
refl 618
law 638
subst 621 617 201 637 639
+ 74 226
+ 199 282
= 641 642
spec 519 196 520
spec 643 208 644
subst 616 618 598 640 645
refl 612
law 647
subst 615 611 598 646 648
+ 218 1
+ 217 282
= 650 651
+ 458 1
= 653 603
all 654
spec 23 198 95
spec 655 73 656
spec 652 209 657
subst 597 612 599 649 658
subst 597 599 579 610 659
refl 593
law 661
subst 596 592 579 660 662
+ 216 650
= 337 664
+ 483 1
= 666 584
all 667
spec 23 197 95
spec 668 210 669
spec 665 209 670
subst 578 593 580 663 671
subst 578 580 204 591 672
+ 211 147
+ 219 180
= 675 337
= 180 1
+ 209 0
add0 209
law 679
+ 209 146
+ 215 179
= 682 316
= 179 1
* 211 0
mul0 211
law 686
= 179 343
refl 146
law 689
subst 688 80 211 557 690
subst 684 685 0 687 691
refl 681
law 693
subst 683 146 0 692 694
+ 1 179
= 180 696
= 178 1
* 209 45
* 215 45
= 700 1
* 196 45
* 208 45
+ 702 703
* 199 45
* 214 45
+ 705 706
= 707 1
+ 196 703
+ 199 706
= 710 226
= 706 1
* 17 45
+ 705 713
* 213 45
+ 715 433
= 716 1
+ 199 713
+ 213 433
= 719 245
spec 47 17 95
refl 718
law 722
subst 720 713 17 721 723
+ 1 433
= 716 725
spec 47 199 95
refl 714
law 728
subst 726 705 199 727 729
subst 717 718 208 724 730
* 214 1
* 213 1
* 73 1
+ 733 734
= 732 735
* 304 1
* 248 1
+ 738 50
= 737 739
all 740
spec 71 199 95
spec 741 17 742
spec 736 45 743
subst 712 714 208 731 744
refl 709
law 746
subst 711 703 208 745 747
+ 1 706
= 707 749
spec 47 196 95
refl 704
law 752
subst 750 702 196 751 753
subst 708 709 209 748 754
* 215 1
* 199 1
+ 757 732
= 756 758
* 319 1
+ 733 50
= 760 761
all 762
spec 71 196 95
spec 763 208 764
spec 759 45 765
subst 701 704 209 755 766
= 178 46
refl 145
law 769
subst 768 85 209 407 770
subst 698 699 209 767 771
refl 147
law 773
subst 697 145 209 772 774
subst 677 681 678 695 775
subst 677 678 209 680 776
refl 674
law 778
subst 676 147 209 777 779
+ 1 180
= 181 781
refl 149
law 783
subst 782 80 211 557 784
subst 182 674 576 780 785
subst 182 576 204 673 786
subst 182 204 183 575 787
subst 182 183 150 195 788
mp 151 177 789
intro 790
+ 46 187
+ 178 343
= 792 793
= 1 154
subst 795 80 85 95 555
+ 145 143
refl 797
law 798
subst 794 85 80 796 799
mp 148 791 800
mp 86 141 801
intro 802
mp 139 140 803
intro 804
mp 127 95 805
intro 806
gen 807
mp 89 95 808
intro 809
dne 810
mp 111 95 811
intro 812
gen 813
mp 92 95 814
intro 815
dne 816
intro 817
mp 94 95 818
mp 94 819 818
intro 820
gen 821
gen 822
gen 823
gen 824
intro 825
* 623 5
= 827 1
* 1 18
* 5 623
= 830 1
* 1 17
+ 832 55
* 5 73
* 5 17
+ 834 835
= 836 1
+ 61 55
* 73 5
+ 839 835
+ 839 1
= 840 841
spec 57 1 95
spec 56 5 843
refl 838
law 845
subst 842 55 50 844 846
+ 1 835
= 836 848
spec 56 17 843
refl 833
law 851
subst 849 832 61 850 852
subst 837 838 68 847 853
* 5 278
+ 834 50
= 855 856
spec 65 1 95
spec 64 17 858
spec 857 5 859
subst 831 833 68 854 860
* 623 1
* 1 623
= 862 863
spec 57 18 95
spec 864 1 865
subst 828 829 68 861 866
gen 867
gen 868
gen 869
mp 72 826 870
intro 871
s 1
+ 5 873
* 17 874
* 17 873
+ 60 876
= 875 877
imp 63 878
all 879
+ 1 0
* 5 881
* 5 0
+ 50 883
= 882 884
ind 63
+ 5 0
* 17 887
= 888 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 892 893
* 17 0
= 1 895
mul0 5
law 897
refl 883
law 899
subst 896 883 0 898 900
refl 891
law 902
subst 894 0 883 901 903
= 1 892
add0 50
law 906
subst 905 891 50 907 903
subst 890 891 884 904 908
= 888 61
add0 1
law 911
refl 882
law 913
subst 910 881 1 912 914
subst 889 50 884 909 915
mp 885 886 916
+ 17 6
* 73 918
= 919 1
* 17 9
s 18
* 73 922
= 923 1
+ 59 17
* 73 18
+ 926 73
= 927 1
+ 62 17
* 73 17
+ 930 839
+ 931 73
= 932 1
+ 61 17
+ 60 934
+ 839 73
+ 930 936
+ 930 1
= 937 938
* 73 6
= 1 940
mulS 17 1
law 942
refl 876
law 944
subst 941 876 934 943 945
refl 935
law 947
subst 939 934 876 946 948
+ 931 1
+ 930 841
= 950 951
* 74 73
+ 953 5
+ 954 1
+ 953 8
= 955 956
all 957
spec 23 60 95
spec 958 61 959
spec 952 17 960
subst 933 935 877 949 961
= 927 356
refl 925
law 964
subst 963 59 62 95 965
subst 928 929 877 962 966
mulS 17 8
law 968
subst 924 925 877 967 969
= 919 734
addS 5 1
law 972
refl 875
law 974
subst 971 874 9 973 975
subst 920 921 877 970 976
intro 977
gen 978
mp 880 917 979
gen 980
gen 981
mp 66 872 982
intro 983
* 5 873
* 873 5
= 985 986
imp 56 987
all 988
= 343 42
ind 56
= 883 1
* 0 5
= 1 993
spec 43 1 95
refl 42
law 996
subst 994 42 0 995 997
mul0 1
law 999
subst 992 0 42 998 1000
mp 990 991 1001
* 17 6
= 1003 1
+ 50 5
+ 60 17
= 1006 1
+ 55 5
* 6 17
= 1 1009
spec 53 1 95
spec 52 5 1011
refl 986
law 1013
subst 1010 986 1008 1012 1014
+ 1 17
= 1006 1016
refl 1005
law 1018
subst 1017 50 55 95 1019
subst 1007 1008 986 1015 1020
mulS 5 1
law 1022
subst 1004 1005 986 1021 1023
intro 1024
gen 1025
mp 989 1002 1026
gen 1027
mp 58 984 1028
intro 1029
* 6 873
+ 985 873
= 1031 1032
imp 52 1033
all 1034
* 873 0
+ 343 0
= 1036 1037
ind 52
* 6 0
= 1040 1
= 0 1
+ 883 0
= 1 1043
add0 343
law 1045
refl 1037
law 1047
subst 1044 1037 343 1046 1048
= 1 883
refl 343
law 1051
subst 1050 343 0 1000 1052
subst 1042 343 1037 1049 1053
mul0 873
law 1055
subst 1041 0 1037 1054 1056
mp 1038 1039 1057
s 17
* 1059 6
= 1060 1
+ 49 6
* 1059 5
+ 1063 1059
= 1064 1
+ 51 6
+ 60 5
+ 1067 1059
= 1068 1
+ 51 5
s 1070
+ 1067 17
s 1072
= 1073 1
+ 1005 1
s 1075
+ 1006 5
s 1077
= 1078 1
+ 1005 873
+ 1006 6
+ 1 6
= 1081 1082
= 1 1003
refl 985
law 1085
subst 1084 985 1005 1023 1086
refl 1080
law 1088
subst 1083 1005 985 1087 1089
= 1 1081
addS 1005 1
law 1092
subst 1091 1080 1076 1093 1089
subst 1079 1080 1032 1090 1094
= 1073 873
+ 1067 1
+ 893 5
= 1097 1098
+ 930 5
+ 1100 1
+ 938 5
= 1101 1102
all 1103
spec 29 50 95
spec 1104 1 1105
spec 1099 5 1106
refl 1071
law 1108
subst 1096 1070 1075 1107 1109
subst 1074 1076 1032 1095 1110
addS 51 5
law 1112
subst 1069 1071 1032 1111 1113
+ 1 1059
= 1064 1115
refl 1062
law 1117
subst 1116 49 51 95 1118
subst 1065 1066 1032 1114 1119
mulS 6 1
law 1121
subst 1061 1062 1032 1120 1122
intro 1123
gen 1124
mp 1035 1058 1125
gen 1126
mp 54 1030 1127
intro 1128
* 5 45
= 1130 1
+ 343 1
+ 883 5
= 1133 1
spec 3 1 95
= 1133 13
refl 1132
law 1137
subst 1136 343 0 1000 1138
subst 1134 2 1 1135 1139
mulS 1 0
law 1141
subst 1131 1132 1 1140 1142
gen 1143
mp 48 1129 1144
intro 1145
* 0 873
= 1147 0
imp 43 1148
all 1149
* 0 0
= 1151 0
ind 43
mul0 0
law 1154
mp 1152 1153 1155
* 0 6
= 1157 1
+ 42 0
+ 993 0
= 1160 1
add0 42
law 1162
subst 1161 42 0 95 1163
mulS 0 1
law 1165
subst 1158 1159 0 1164 1166
intro 1167
gen 1168
mp 1150 1156 1169
mp 44 1146 1170
intro 1171
+ 17 873
= 1173 874
imp 1174 37
imp 38 1175
all 1176
= 887 881
= 5 1
imp 1178 1179
ind 38
= 17 1
+ 17 0
= 1183 1
subst 1184 881 1 912 95
= 1 1183
add0 5
law 1187
refl 887
law 1189
subst 1186 887 5 1188 1190
subst 1182 887 1 1185 1191
intro 1192
mp 1180 1181 1193
s 25
= 1195 9
inj 25 8
law 1197
+ 73 5
s 1199
= 1200 1
+ 73 6
= 1202 1
subst 1203 874 9 973 95
= 1 1202
addS 17 1
law 1206
refl 1173
law 1208
subst 1205 1173 1195 1207 1209
subst 1201 1173 9 1204 1210
mp 1196 1198 1211
mp 36 95 1212
intro 1213
intro 1214
gen 1215
mp 1177 1194 1216
gen 1217
gen 1218
mp 41 1172 1219
intro 1220
+ 73 18
= 1222 1
+ 623 5
= 1224 1
+ 5 17
+ 1226 1
+ 200 1
+ 17 278
= 1228 1229
+ 1199 1
+ 73 8
= 1231 1232
all 1233
spec 23 5 95
spec 1234 17 1235
spec 1230 1 1236
= 1224 13
spec 357 5 358
refl 19
law 1240
subst 1238 18 1226 1239 1241
subst 1225 1227 31 1237 1242
= 1 1224
+ 623 1
+ 73 25
= 1245 1246
+ 74 5
+ 1248 1
= 1249 281
all 1250
spec 23 17 95
spec 1251 5 1252
spec 1247 1 1253
subst 1244 19 20 1254 1241
subst 1223 19 31 1243 1255
gen 1256
gen 1257
gen 1258
mp 35 1221 1259
intro 1260
+ 17 13
+ 1199 17
= 1 1263
spec 1251 1 1252
spec 1233 5 1265
refl 26
law 1267
subst 1264 26 1262 1266 1268
= 1222 278
= 25 1016
spec 15 5 95
spec 1271 1 1272
refl 20
law 1274
subst 1270 8 13 1273 1275
subst 1223 1262 26 1269 1276
subst 1225 20 26 1277 1254
gen 1278
gen 1279
gen 1280
mp 30 1261 1281
intro 1282
+ 18 873
+ 17 874
= 1284 1285
imp 21 1286
all 1287
+ 8 0
+ 5 881
= 1289 1290
ind 21
+ 18 0
= 1293 1
= 18 25
= 1 887
refl 881
law 1297
subst 1296 881 1 912 1298
refl 8
law 1300
subst 1295 1 881 1299 1301
add0 8
law 1303
subst 1294 8 1290 1302 1304
mp 1291 1292 1305
+ 623 6
= 1307 1
s 19
s 1224
= 1310 1
s 20
s 1222
= 1313 1
+ 17 9
+ 73 922
= 1316 278
= 1 918
refl 874
law 1319
subst 1318 874 9 973 1320
refl 1315
law 1322
subst 1317 9 874 1321 1323
= 1 1316
addS 17 8
law 1326
subst 1325 1315 1312 1327 1323
subst 1314 1315 1285 1324 1328
= 1310 873
refl 1309
law 1331
subst 1330 19 20 95 1332
subst 1311 1312 1285 1329 1333
addS 18 1
law 1335
subst 1308 1309 1285 1334 1336
intro 1337
gen 1338
mp 1288 1306 1339
gen 1340
gen 1341
mp 24 1283 1342
intro 1343
+ 873 5
= 874 1345
imp 14 1346
all 1347
= 881 2
ind 14
= 887 1
+ 0 5
= 1 1352
refl 2
law 1354
subst 1353 2 1 1135 1355
subst 1351 1 2 1356 912
mp 1349 1350 1357
= 918 1
= 922 1
s 13
+ 6 17
= 1 1362
spec 11 1 95
spec 10 5 1364
refl 1345
law 1366
subst 1363 1345 1361 1365 1367
= 922 873
refl 9
law 1370
subst 1369 8 13 95 1371
subst 1360 1361 1345 1368 1372
subst 1359 9 1345 1373 973
intro 1374
gen 1375
mp 1348 1358 1376
gen 1377
mp 16 1344 1378
intro 1379
+ 6 873
s 874
= 1381 1382
imp 10 1383
all 1384
+ 873 0
s 881
= 1386 1387
ind 10
+ 6 0
= 1390 1
= 6 873
refl 873
law 1393
subst 1392 1 881 1299 1394
add0 873
law 1396
subst 1391 873 1387 1395 1397
mp 1388 1389 1398
+ 1059 6
= 1400 1
s 7
+ 1059 5
s 1403
= 1404 1
s 9
s 922
= 1407 873
refl 1406
law 1409
subst 1408 9 874 1321 1410
= 1404 873
refl 1402
law 1413
subst 1412 7 9 95 1414
subst 1405 1406 1382 1411 1415
addS 6 1
law 1417
subst 1401 1402 1382 1416 1418
intro 1419
gen 1420
mp 1385 1399 1421
gen 1422
mp 12 1380 1423
intro 1424
+ 0 873
= 1426 873
imp 3 1427
all 1428
+ 0 0
= 1430 0
ind 3
add0 0
law 1433
mp 1431 1432 1434
+ 0 6
= 1436 1
s 2
s 1352
= 1439 873
refl 1438
law 1441
subst 1440 2 1 95 1442
addS 0 1
law 1444
subst 1437 1438 873 1443 1445
intro 1446
gen 1447
mp 1429 1435 1448
mp 4 1425 1449"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (0 + ((n1 * n4) + (n0 * n5)))) = (n3 + (0 + ((n0 * n4) + (n1 * n5))))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (0 + ((n1 * n4) + (n0 * n5)))) = (n3 + (0 + ((n0 * n4) + (n1 * n5))))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (0 + ((n1 * n4) + (n0 * n5)))) = (n3 + (0 + ((n0 * n4) + (n1 * n5))))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 + (0 + ((n1 * n4) + (n0 * n5)))) = (n3 + (0 + ((n0 * n4) + (n1 * n5))))) → False)) → False) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (0 + ((n1 * n4) + (n0 * n5)))) = (n3 + (0 + ((n0 * n4) + (n1 * n5))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (0 + ((n1 * n4) + (n0 * n5)))) = (n3 + (0 + ((n0 * n4) + (n1 * n5)))))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (0 + ((n1 * n4) + (n0 * n5)))) = (n3 + (0 + ((n0 * n4) + (n1 * n5))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n2 + (0 + ((n1 * n4) + (n0 * n5)))) = (n3 + (0 + ((n0 * n4) + (n1 * n5))))))))))))) :=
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
