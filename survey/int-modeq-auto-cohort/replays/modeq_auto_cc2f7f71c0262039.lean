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
v n9
* 1 2
v n5
v n8
* 4 5
+ 3 6
v n2
+ 7 8
v n1
* 5 10
v n0
* 2 12
+ 11 13
+ 9 14
+ 0 15
v n6
* 4 2
* 1 5
+ 18 19
v n3
+ 20 21
* 2 10
* 5 12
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
+ 8 14
+ 0 36
+ 21 25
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
v n4
* 96 76
v n5
* 98 74
+ 97 99
+ 100 17
+ 101 78
+ 73 102
* 98 76
* 96 74
+ 104 105
+ 106 82
+ 107 85
+ 81 108
= 103 109
imp 110 89
all 111
imp 112 89
imp 113 89
all 114
imp 115 89
imp 95 116
imp 116 95
hyp
v n10
* 120 1
+ 83 121
+ 82 122
+ 74 123
* 120 5
+ 125 77
+ 96 126
+ 73 127
= 124 128
imp 129 89
all 130
imp 131 89
imp 132 89
all 133
imp 134 89
v n11
* 136 1
+ 125 137
+ 96 138
+ 76 139
* 136 5
+ 141 121
+ 98 142
+ 74 143
= 140 144
imp 145 89
all 146
imp 147 89
imp 148 89
all 149
imp 150 89
+ 81 17
* 76 152
+ 153 121
+ 82 154
+ 74 155
* 120 152
+ 157 77
+ 96 158
+ 73 159
= 156 160
imp 161 89
all 162
imp 163 89
+ 98 5
spec 149 165 119
* 74 165
+ 96 1
* 76 168
+ 167 169
+ 17 170
+ 73 171
* 76 165
* 74 168
+ 173 174
+ 82 175
+ 81 176
= 172 177
spec 162 168 119
* 103 45
* 109 0
+ 180 181
* 109 45
* 103 0
+ 183 184
= 182 185
+ 172 185
+ 177 185
= 187 188
* 120 165
+ 153 190
+ 82 191
+ 74 192
+ 193 1
+ 157 173
+ 96 195
+ 73 196
+ 197 1
= 194 198
= 193 197
imp 199 200
+ 73 82
* 120 202
* 136 152
+ 203 204
+ 96 205
+ 76 206
+ 207 1
= 208 8
= 207 5
imp 209 210
all 211
spec 40 172 119
spec 212 177 213
spec 201 185 214
mp 189 215 119
intro 216
* 81 120
+ 218 104
+ 219 96
* 120 17
+ 221 83
+ 220 222
+ 73 223
* 224 45
* 98 120
* 81 76
+ 226 227
+ 228 82
* 76 17
+ 230 125
+ 229 231
+ 74 232
* 233 0
+ 225 234
+ 193 235
= 236 1
+ 177 182
+ 197 235
= 198 239
* 233 45
* 224 0
+ 241 242
= 1 243
refl 182
law 245
subst 244 182 185 119 246
refl 188
law 248
subst 240 185 182 247 249
* 1 74
* 1 76
* 5 74
* 5 76
+ 81 73
+ 104 255
+ 99 256
+ 97 257
+ 105 258
+ 82 259
+ 17 260
+ 254 261
+ 253 262
+ 252 263
+ 251 264
+ 197 243
= 1 266
= 266 1
+ 104 81
+ 105 269
+ 82 270
+ 254 271
+ 251 272
+ 99 73
+ 97 274
+ 17 275
+ 253 276
+ 252 277
+ 273 278
* 17 120
+ 218 73
+ 104 281
+ 96 282
+ 280 283
+ 254 284
* 5 120
* 17 76
+ 227 74
+ 226 288
+ 82 289
+ 287 290
+ 286 291
+ 285 292
= 293 1
+ 272 278
+ 251 295
+ 284 292
+ 254 297
+ 254 1
= 298 299
= 297 1
+ 253 261
+ 252 302
+ 254 303
+ 73 74
+ 218 305
+ 227 306
+ 226 307
+ 104 308
+ 96 309
+ 82 310
+ 287 311
+ 286 312
+ 280 313
= 314 1
+ 254 302
+ 252 316
+ 280 312
+ 286 318
+ 286 1
= 319 320
+ 287 1
+ 280 322
+ 280 1
+ 287 324
= 323 325
* 82 136
+ 327 8
+ 327 1
+ 5 329
= 328 330
all 331
spec 34 254 119
spec 332 253 333
spec 326 261 334
refl 317
law 336
subst 321 316 263 335 337
+ 280 320
+ 286 324
= 339 340
spec 332 252 333
spec 341 302 342
subst 315 317 264 338 343
+ 271 278
+ 254 345
+ 283 292
+ 280 347
= 348 324
= 347 1
+ 17 259
+ 253 351
+ 252 352
+ 82 353
+ 82 309
+ 287 355
+ 286 356
+ 96 357
= 358 1
+ 82 352
+ 252 360
+ 96 356
+ 286 362
= 363 320
= 362 1
+ 82 351
+ 253 366
+ 96 355
+ 287 368
= 369 322
+ 82 1
+ 96 371
+ 82 168
= 372 373
+ 98 8
+ 98 1
+ 5 376
= 375 377
all 378
spec 34 82 119
spec 379 17 380
spec 374 259 381
refl 367
law 383
subst 370 366 261 382 384
+ 96 322
+ 287 168
= 386 387
spec 379 253 380
spec 388 351 389
subst 365 367 302 385 390
refl 361
law 392
subst 364 360 302 391 393
+ 96 320
+ 286 168
= 395 396
spec 379 252 380
spec 397 352 398
subst 359 361 303 394 399
+ 270 278
+ 82 401
+ 282 292
+ 96 403
= 404 168
= 403 1
+ 17 258
+ 253 407
+ 252 408
+ 105 409
+ 82 308
+ 287 411
+ 286 412
+ 104 413
= 414 1
+ 105 408
+ 252 416
+ 104 412
+ 286 418
= 419 320
= 418 1
+ 105 407
+ 253 422
+ 104 411
+ 287 424
= 425 322
+ 104 371
+ 104 1
+ 82 428
= 427 429
+ 218 8
+ 218 1
+ 5 432
= 431 433
all 434
spec 34 105 119
spec 435 17 436
spec 430 258 437
refl 423
law 439
subst 426 422 351 438 440
+ 104 322
+ 287 428
= 442 443
spec 435 253 436
spec 444 407 445
subst 421 423 352 441 446
refl 417
law 448
subst 420 416 352 447 449
+ 104 320
+ 286 428
= 451 452
spec 435 252 436
spec 453 408 454
subst 415 417 353 450 455
+ 269 278
+ 105 457
+ 281 292
+ 104 459
= 460 428
= 459 1
+ 99 255
+ 97 463
+ 17 464
+ 253 465
+ 252 466
+ 104 467
+ 227 305
+ 226 469
+ 82 470
+ 287 471
+ 286 472
+ 218 473
= 474 1
+ 104 466
+ 252 476
+ 218 472
+ 286 478
= 479 320
= 478 1
+ 104 465
+ 253 482
+ 218 471
+ 287 484
= 485 322
= 484 1
+ 104 464
+ 17 488
+ 218 470
+ 82 490
= 491 371
= 490 1
+ 104 463
+ 97 494
+ 218 469
+ 226 496
+ 226 1
= 497 498
+ 227 1
+ 218 500
+ 227 432
= 501 502
* 73 136
+ 504 8
+ 504 1
+ 5 506
= 505 507
all 508
spec 34 104 119
spec 509 99 510
spec 503 255 511
refl 495
law 513
subst 499 494 257 512 514
+ 218 498
+ 226 432
= 516 517
spec 509 97 510
spec 518 463 519
subst 493 495 258 515 520
refl 489
law 522
subst 492 488 258 521 523
+ 218 371
+ 82 432
= 525 526
spec 509 17 510
spec 527 464 528
subst 487 489 407 524 529
refl 483
law 531
subst 486 482 407 530 532
+ 218 322
+ 287 432
= 534 535
spec 509 253 510
spec 536 465 537
subst 481 483 408 533 538
refl 477
law 540
subst 480 476 408 539 541
+ 218 320
+ 286 432
= 543 544
spec 509 252 510
spec 545 466 546
subst 475 477 409 542 547
+ 81 278
+ 104 549
+ 73 292
+ 218 551
= 552 432
= 551 1
+ 81 277
+ 252 555
+ 73 291
+ 286 557
= 558 320
= 557 1
+ 81 276
+ 253 561
+ 73 290
+ 287 563
= 564 322
= 563 1
+ 81 275
+ 17 567
+ 73 289
+ 82 569
= 570 371
= 569 1
+ 81 274
+ 97 573
+ 73 288
+ 226 575
= 576 498
+ 73 500
+ 73 1
+ 227 579
= 578 580
+ 74 8
+ 74 1
+ 5 583
= 582 584
all 585
spec 34 81 119
spec 586 99 587
spec 581 73 588
refl 574
law 590
subst 577 573 463 589 591
+ 73 498
+ 226 579
= 593 594
spec 586 97 587
spec 595 274 596
subst 572 574 464 592 597
refl 568
law 599
subst 571 567 464 598 600
+ 73 371
+ 82 579
= 602 603
spec 586 17 587
spec 604 275 605
subst 566 568 465 601 606
refl 562
law 608
subst 565 561 465 607 609
+ 73 322
+ 287 579
= 611 612
spec 586 253 587
spec 613 276 614
subst 560 562 466 610 615
refl 556
law 617
subst 559 555 466 616 618
+ 73 320
+ 286 579
= 620 621
spec 586 252 587
spec 622 277 623
subst 554 556 467 619 624
refl 550
law 626
subst 553 549 467 625 627
+ 281 1
+ 218 579
= 629 630
+ 504 5
+ 632 1
= 633 505
all 634
spec 23 104 119
spec 635 81 636
spec 631 278 637
subst 462 550 468 628 638
subst 462 468 409 548 639
refl 458
law 641
subst 461 457 409 640 642
+ 282 1
+ 104 629
= 644 645
+ 218 5
+ 647 1
= 648 431
all 649
spec 23 105 119
spec 650 269 651
spec 646 278 652
subst 406 458 410 643 653
subst 406 410 353 456 654
refl 402
law 656
subst 405 401 353 655 657
+ 283 1
+ 96 644
= 659 660
+ 165 1
= 662 375
all 663
spec 23 82 119
spec 664 270 665
spec 661 278 666
subst 350 402 354 658 667
subst 350 354 303 400 668
refl 346
law 670
subst 349 345 303 669 671
+ 284 1
+ 280 659
= 673 674
+ 327 5
+ 676 1
= 677 328
all 678
spec 23 254 119
spec 679 271 680
spec 675 278 681
subst 301 346 304 672 682
subst 301 304 264 344 683
refl 296
law 685
subst 300 295 264 684 686
+ 285 1
+ 254 673
= 688 689
+ 280 5
+ 691 1
+ 280 8
= 692 693
all 694
spec 23 251 119
spec 695 272 696
spec 690 278 697
subst 294 296 265 687 698
+ 273 182
+ 285 243
= 701 688
= 243 1
+ 278 0
add0 278
law 705
+ 278 181
+ 292 242
+ 292 1
= 708 709
= 242 1
* 273 0
mul0 273
law 713
* 1 0
= 242 715
= 224 1
+ 105 104
+ 82 718
+ 254 719
+ 251 720
+ 81 721
+ 104 218
+ 96 723
+ 280 724
+ 254 725
+ 73 726
= 727 1
+ 81 720
+ 251 729
+ 73 725
+ 254 731
= 732 299
= 731 1
+ 81 719
+ 254 735
+ 73 724
+ 280 737
= 738 324
= 737 1
+ 81 718
+ 82 741
+ 73 723
+ 96 743
= 744 168
= 743 1
+ 81 104
+ 105 747
+ 73 218
+ 104 749
= 750 428
+ 1 73
= 579 752
spec 15 81 119
spec 753 104 754
refl 748
law 756
subst 751 747 269 755 757
+ 73 428
+ 104 579
= 759 760
spec 586 105 587
spec 761 104 762
subst 746 748 270 758 763
refl 742
law 765
subst 745 741 270 764 766
+ 73 168
+ 96 579
= 768 769
spec 586 82 587
spec 770 718 771
subst 740 742 271 767 772
refl 736
law 774
subst 739 735 271 773 775
+ 73 324
+ 280 579
= 777 778
spec 586 254 587
spec 779 719 780
subst 734 736 272 776 781
refl 730
law 783
subst 733 729 272 782 784
+ 73 299
+ 254 579
= 786 787
spec 586 251 587
spec 788 720 789
subst 728 730 273 785 790
= 224 579
= 223 1
+ 251 254
+ 719 794
+ 254 280
+ 724 796
= 797 1
+ 254 718
+ 251 799
+ 82 800
+ 280 723
+ 254 802
+ 96 803
= 804 1
+ 82 799
+ 251 806
+ 96 802
+ 254 808
= 809 299
+ 96 324
+ 280 168
= 811 812
spec 379 254 380
spec 813 718 814
refl 807
law 816
subst 810 806 720 815 817
+ 96 299
+ 254 168
= 819 820
spec 379 251 380
spec 821 799 822
subst 805 807 721 818 823
+ 718 794
+ 82 825
+ 723 796
+ 96 827
= 828 168
= 827 1
+ 254 104
+ 251 831
+ 105 832
+ 280 218
+ 254 834
+ 104 835
= 836 1
+ 105 831
+ 251 838
+ 104 834
+ 254 840
= 841 299
+ 104 324
+ 280 428
= 843 844
spec 435 254 436
spec 845 104 846
refl 839
law 848
subst 842 838 799 847 849
+ 104 299
+ 254 428
= 851 852
spec 435 251 436
spec 853 831 854
subst 837 839 800 850 855
+ 104 794
+ 105 857
+ 218 796
+ 104 859
= 860 428
= 859 1
+ 104 254
+ 251 863
+ 218 280
+ 254 865
= 866 299
+ 1 218
= 432 868
spec 15 104 119
spec 869 254 870
refl 864
law 872
subst 867 863 831 871 873
+ 218 299
+ 254 432
= 875 876
spec 509 251 510
spec 877 254 878
subst 862 864 832 874 879
refl 858
law 881
subst 861 857 832 880 882
+ 723 1
+ 104 432
= 884 885
spec 650 104 651
spec 886 794 887
subst 830 858 833 883 888
subst 830 833 800 856 889
refl 826
law 891
subst 829 825 800 890 892
+ 724 1
+ 96 884
= 894 895
spec 664 718 665
spec 896 794 897
subst 798 826 801 893 898
subst 798 801 721 824 899
+ 719 85
+ 724 222
= 902 894
= 222 1
+ 254 251
+ 1 280
= 324 906
spec 15 254 119
spec 907 251 908
+ 254 84
+ 280 83
= 911 324
= 77 252
spec 57 74 119
spec 913 1 914
refl 910
law 916
subst 912 84 251 915 917
+ 1 83
= 222 919
* 1 120
= 121 921
spec 57 76 119
spec 922 5 923
refl 85
law 925
subst 920 83 254 924 926
subst 904 910 905 918 927
subst 904 905 794 909 928
refl 901
law 930
subst 903 85 794 929 931
+ 1 222
= 223 933
= 220 1
+ 718 82
+ 723 96
= 937 1
+ 82 104
+ 105 939
+ 104 168
+ 96 428
= 941 942
spec 435 82 436
spec 943 104 944
+ 104 82
+ 105 946
+ 218 96
+ 104 948
= 949 428
spec 869 82 870
refl 947
law 952
subst 950 946 939 951 953
spec 886 82 887
subst 938 947 940 954 955
subst 938 940 719 945 956
+ 1 96
= 220 958
spec 869 105 870
refl 107
law 961
subst 959 106 718 960 962
subst 935 936 719 957 963
refl 108
law 965
subst 934 107 719 964 966
subst 793 901 795 932 967
subst 793 795 721 900 968
refl 109
law 970
subst 792 108 721 969 971
subst 717 722 273 791 972
refl 181
law 974
subst 716 109 273 973 975
subst 711 712 0 714 976
refl 707
law 978
subst 710 181 0 977 979
+ 1 242
= 243 981
= 241 1
* 278 45
* 292 45
= 985 1
* 252 45
* 277 45
+ 987 988
* 286 45
* 291 45
+ 990 991
= 992 1
+ 252 988
+ 286 991
= 995 320
= 991 1
* 253 45
* 276 45
+ 998 999
* 287 45
* 290 45
+ 1001 1002
= 1003 1
+ 253 999
+ 287 1002
= 1006 322
= 1002 1
* 17 45
* 275 45
+ 1009 1010
* 82 45
* 289 45
+ 1012 1013
= 1014 1
+ 17 1010
+ 82 1013
= 1017 371
= 1013 1
* 97 45
* 274 45
+ 1020 1021
* 226 45
* 288 45
+ 1023 1024
= 1025 1
+ 97 1021
+ 226 1024
= 1028 498
= 1024 1
* 99 45
* 73 45
+ 1031 1032
* 227 45
* 74 45
+ 1034 1035
= 1036 1
+ 99 1032
+ 227 1035
= 1039 500
spec 47 73 119
refl 1038
law 1042
subst 1040 1032 73 1041 1043
+ 1 1035
= 1036 1045
spec 47 99 119
refl 1033
law 1048
subst 1046 1031 99 1047 1049
subst 1037 1038 274 1044 1050
* 288 1
* 227 1
+ 1053 84
= 1052 1054
* 73 120
+ 1056 5
* 1057 1
* 1056 1
+ 1059 50
= 1058 1060
all 1061
spec 71 99 119
spec 1062 73 1063
spec 1055 45 1064
subst 1030 1033 274 1051 1065
refl 1027
law 1067
subst 1029 1021 274 1066 1068
+ 1 1024
= 1025 1070
spec 47 97 119
refl 1022
law 1073
subst 1071 1020 97 1072 1074
subst 1026 1027 275 1069 1075
* 289 1
* 226 1
+ 1078 1052
= 1077 1079
* 81 136
+ 1081 5
* 1082 1
* 1081 1
+ 1084 50
= 1083 1085
all 1086
spec 71 97 119
spec 1087 274 1088
spec 1080 45 1089
subst 1019 1022 275 1076 1090
refl 1016
law 1092
subst 1018 1010 275 1091 1093
+ 1 1013
= 1014 1095
spec 47 17 119
refl 1011
law 1098
subst 1096 1009 17 1097 1099
subst 1015 1016 276 1094 1100
* 290 1
* 82 1
+ 1103 1077
= 1102 1104
+ 96 5
* 1106 1
* 96 1
+ 1108 50
= 1107 1109
all 1110
spec 71 17 119
spec 1111 275 1112
spec 1105 45 1113
subst 1008 1011 276 1101 1114
refl 1005
law 1116
subst 1007 999 276 1115 1117
+ 1 1002
= 1003 1119
spec 47 253 119
refl 1000
law 1122
subst 1120 998 253 1121 1123
subst 1004 1005 277 1118 1124
* 291 1
* 287 1
+ 1127 1102
= 1126 1128
* 82 120
+ 1130 5
* 1131 1
* 1130 1
+ 1133 50
= 1132 1134
all 1135
spec 71 253 119
spec 1136 276 1137
spec 1129 45 1138
subst 997 1000 277 1125 1139
refl 994
law 1141
subst 996 988 277 1140 1142
+ 1 991
= 992 1144
spec 47 252 119
refl 989
law 1147
subst 1145 987 252 1146 1148
subst 993 994 278 1143 1149
* 292 1
* 286 1
+ 1152 1126
= 1151 1153
* 17 136
+ 1155 5
* 1156 1
* 1155 1
+ 1158 50
= 1157 1159
all 1160
spec 71 252 119
spec 1161 277 1162
spec 1154 45 1163
subst 986 989 278 1150 1164
= 241 46
= 233 1
+ 17 100
+ 253 1168
+ 252 1169
+ 73 1170
+ 82 228
+ 287 1172
+ 286 1173
+ 74 1174
= 1175 1
+ 73 1169
+ 252 1177
+ 74 1173
+ 286 1179
= 1180 320
= 1179 1
+ 73 1168
+ 253 1183
+ 74 1172
+ 287 1185
= 1186 322
= 1185 1
+ 73 100
+ 17 1189
+ 74 228
+ 82 1191
= 1192 371
= 1191 1
+ 73 99
+ 97 1195
+ 74 227
+ 226 1197
= 1198 498
+ 1 74
= 583 1200
spec 15 73 119
spec 1201 99 1202
refl 1196
law 1204
subst 1199 1195 274 1203 1205
+ 74 498
+ 226 583
= 1207 1208
+ 76 8
+ 76 1
+ 5 1211
= 1210 1212
all 1213
spec 34 73 119
spec 1214 97 1215
spec 1209 99 1216
subst 1194 1196 275 1206 1217
refl 1190
law 1219
subst 1193 1189 275 1218 1220
+ 74 371
+ 82 583
= 1222 1223
spec 1214 17 1215
spec 1224 100 1225
subst 1188 1190 276 1221 1226
refl 1184
law 1228
subst 1187 1183 276 1227 1229
+ 74 322
+ 287 583
= 1231 1232
spec 1214 253 1215
spec 1233 1168 1234
subst 1182 1184 277 1230 1235
refl 1178
law 1237
subst 1181 1177 277 1236 1238
+ 74 320
+ 286 583
= 1240 1241
spec 1214 252 1215
spec 1242 1169 1243
subst 1176 1178 278 1239 1244
= 233 583
= 232 1
+ 252 253
+ 1168 1248
+ 286 287
+ 1172 1250
= 1251 1
+ 253 100
+ 252 1253
+ 17 1254
+ 287 228
+ 286 1256
+ 82 1257
= 1258 1
+ 17 1253
+ 252 1260
+ 82 1256
+ 286 1262
= 1263 320
+ 82 322
+ 287 371
= 1265 1266
+ 96 8
+ 5 168
= 1268 1269
all 1270
spec 34 17 119
spec 1271 253 1272
spec 1267 100 1273
refl 1261
law 1275
subst 1264 1260 1169 1274 1276
+ 82 320
+ 286 371
= 1278 1279
spec 1271 252 1272
spec 1280 1253 1281
subst 1259 1261 1170 1277 1282
+ 100 1248
+ 17 1284
+ 228 1250
+ 82 1286
= 1287 371
= 1286 1
+ 253 99
+ 252 1290
+ 97 1291
+ 287 227
+ 286 1293
+ 226 1294
= 1295 1
+ 97 1290
+ 252 1297
+ 226 1293
+ 286 1299
= 1300 320
+ 226 322
+ 287 498
= 1302 1303
+ 1081 8
+ 1081 1
+ 5 1306
= 1305 1307
all 1308
spec 34 97 119
spec 1309 253 1310
spec 1304 99 1311
refl 1298
law 1313
subst 1301 1297 1253 1312 1314
+ 226 320
+ 286 498
= 1316 1317
spec 1309 252 1310
spec 1318 1290 1319
subst 1296 1298 1254 1315 1320
+ 99 1248
+ 97 1322
+ 227 1250
+ 226 1324
= 1325 498
= 1324 1
+ 99 253
+ 252 1328
+ 227 287
+ 286 1330
= 1331 320
+ 1 227
= 500 1333
spec 15 99 119
spec 1334 253 1335
refl 1329
law 1337
subst 1332 1328 1290 1336 1338
+ 227 320
+ 286 500
= 1340 1341
+ 1056 8
+ 1056 1
+ 5 1344
= 1343 1345
all 1346
spec 34 99 119
spec 1347 252 1348
spec 1342 253 1349
subst 1327 1329 1291 1339 1350
refl 1323
law 1352
subst 1326 1322 1291 1351 1353
+ 228 1
+ 226 500
= 1355 1356
+ 1082 1
= 1358 1305
all 1359
spec 23 97 119
spec 1360 99 1361
spec 1357 1248 1362
subst 1289 1323 1292 1354 1363
subst 1289 1292 1254 1321 1364
refl 1285
law 1366
subst 1288 1284 1254 1365 1367
+ 1172 1
+ 82 1355
= 1369 1370
+ 1106 1
= 1372 1268
all 1373
spec 23 17 119
spec 1374 100 1375
spec 1371 1248 1376
subst 1252 1285 1255 1368 1377
subst 1252 1255 1170 1283 1378
+ 1168 78
+ 1172 231
= 1381 1369
= 231 1
+ 253 252
+ 1 287
= 322 1385
spec 15 253 119
spec 1386 252 1387
+ 253 77
+ 287 125
= 1390 322
spec 922 1 923
refl 1389
law 1393
subst 1391 77 252 1392 1394
+ 1 125
= 231 1396
spec 913 5 914
refl 78
law 1399
subst 1397 75 253 1398 1400
subst 1383 1389 1384 1395 1401
subst 1383 1384 1248 1388 1402
refl 1380
law 1404
subst 1382 78 1248 1403 1405
+ 1 231
= 232 1407
= 229 1
+ 17 99
+ 97 1410
+ 226 371
+ 82 498
= 1412 1413
spec 1309 17 1310
spec 1414 99 1415
+ 99 17
+ 97 1417
+ 227 82
+ 226 1419
= 1420 498
spec 1334 17 1335
refl 1418
law 1423
subst 1421 1417 1410 1422 1424
spec 1357 17 1362
subst 1409 1418 1411 1425 1426
subst 1409 1411 1168 1416 1427
refl 102
law 1429
subst 1408 101 1168 1428 1430
subst 1247 1380 1249 1406 1431
subst 1247 1249 1170 1379 1432
refl 103
law 1434
subst 1246 102 1170 1433 1435
subst 1167 1171 278 1245 1436
refl 180
law 1438
subst 1166 103 278 1437 1439
subst 983 984 278 1165 1440
subst 982 180 278 1441 246
subst 703 707 704 980 1442
subst 703 704 278 706 1443
refl 700
law 1445
subst 702 182 278 1444 1446
+ 1 243
= 266 1448
= 197 1
= 197 579
= 196 1
= 196 168
= 195 1
+ 251 105
+ 831 1455
+ 834 831
= 1457 1
+ 251 718
+ 254 1459
+ 280 299
+ 254 324
= 1461 1462
spec 332 251 333
spec 1463 718 1464
+ 104 1455
+ 254 1466
+ 218 831
+ 280 1468
= 1469 324
= 1468 1
+ 251 106
+ 254 219
= 1473 299
refl 1472
law 1475
subst 1474 106 718 960 1476
spec 877 105 878
subst 1471 1472 1459 1477 1478
refl 1467
law 1480
subst 1470 1466 1459 1479 1481
+ 834 1
+ 280 432
= 1483 1484
spec 679 104 680
spec 1485 1455 1486
subst 1458 1467 1460 1482 1487
subst 1458 1460 800 1465 1488
+ 831 174
+ 834 173
= 1491 1483
= 173 1
* 74 958
+ 5 98
* 76 1495
= 1496 1
* 74 96
+ 84 1498
* 76 98
+ 83 1500
= 1501 1
+ 251 1498
+ 254 1500
= 1504 299
spec 913 96 914
refl 1503
law 1507
subst 1505 1498 105 1506 1508
+ 1 1500
= 1501 1510
refl 1499
law 1512
subst 1511 84 251 915 1513
subst 1502 1503 1455 1509 1514
* 76 8
+ 83 77
= 1516 1517
* 120 8
+ 125 121
= 1519 1520
all 1521
spec 65 74 119
spec 1522 1 1523
spec 1518 96 1524
subst 1497 1499 1455 1515 1525
= 173 77
+ 1 98
= 376 1528
spec 15 96 119
spec 1529 1 1530
refl 174
law 1532
subst 1527 168 958 1531 1533
subst 1493 1494 1455 1526 1534
refl 1490
law 1536
subst 1492 174 1455 1535 1537
+ 1 173
= 195 1539
= 157 1
+ 17 81
* 120 1542
= 1543 1
* 120 81
+ 221 1545
= 1546 1
+ 280 1545
= 1548 324
spec 922 98 923
refl 1504
law 1551
subst 1549 1500 104 1550 1552
+ 1 1545
= 1546 1554
refl 1501
law 1556
subst 1555 83 254 924 1557
subst 1547 1504 831 1553 1558
* 120 25
+ 221 121
= 1560 1561
* 136 8
+ 141 137
= 1563 1564
all 1565
spec 65 76 119
spec 1566 5 1567
spec 1562 98 1568
subst 1544 1501 831 1559 1569
= 157 121
+ 81 1
+ 1 81
= 1572 1573
spec 15 98 119
spec 1574 5 1575
refl 173
law 1577
subst 1571 165 1495 1576 1578
subst 1541 1496 831 1570 1579
refl 175
law 1581
subst 1540 173 831 1580 1582
subst 1454 1490 1456 1538 1583
subst 1454 1456 800 1489 1584
refl 176
law 1586
subst 1453 175 800 1585 1587
subst 1452 801 721 824 1588
refl 177
law 1590
subst 1451 176 721 1589 1591
subst 1450 722 273 791 1592
refl 238
law 1594
subst 1449 177 273 1593 1595
subst 268 700 279 1447 1596
subst 268 279 265 699 1597
subst 267 238 265 1598 1595
+ 278 273
+ 292 285
= 1601 1
+ 251 263
+ 252 1603
+ 286 299
+ 254 320
= 1605 1606
+ 1155 8
+ 1155 1
+ 5 1609
= 1608 1610
all 1611
spec 34 252 119
spec 1612 251 1613
spec 1607 263 1614
+ 277 273
+ 252 1616
+ 291 285
+ 286 1618
= 1619 320
= 1618 1
+ 251 262
+ 253 1622
+ 287 299
+ 254 322
= 1624 1625
+ 1130 8
+ 1130 1
+ 5 1628
= 1627 1629
all 1630
spec 34 253 119
spec 1631 251 1632
spec 1626 262 1633
+ 276 273
+ 253 1635
+ 290 285
+ 287 1637
= 1638 322
= 1637 1
+ 254 260
+ 251 1641
+ 17 1642
+ 280 310
+ 254 1644
+ 82 1645
= 1646 1
+ 17 1641
+ 251 1648
+ 82 1644
+ 254 1650
= 1651 299
+ 82 324
+ 280 371
= 1653 1654
spec 1271 254 1272
spec 1655 260 1656
refl 1649
law 1658
subst 1652 1648 262 1657 1659
+ 82 299
+ 254 371
= 1661 1662
spec 1271 251 1272
spec 1663 1641 1664
subst 1647 1649 1622 1660 1665
+ 275 273
+ 17 1667
+ 289 285
+ 82 1669
= 1670 371
= 1669 1
+ 105 257
+ 82 1673
+ 254 1674
+ 251 1675
+ 97 1676
+ 104 307
+ 96 1678
+ 280 1679
+ 254 1680
+ 226 1681
= 1682 1
+ 97 1675
+ 251 1684
+ 226 1680
+ 254 1686
= 1687 299
= 1686 1
+ 97 1674
+ 254 1690
+ 226 1679
+ 280 1692
= 1693 324
= 1692 1
+ 97 1673
+ 82 1696
+ 226 1678
+ 96 1698
= 1699 168
+ 226 428
+ 104 498
= 1701 1702
spec 1309 105 1310
spec 1703 257 1704
refl 1697
law 1706
subst 1700 1696 259 1705 1707
+ 226 168
+ 96 498
= 1709 1710
spec 1309 82 1310
spec 1711 1673 1712
subst 1695 1697 260 1708 1713
refl 1691
law 1715
subst 1694 1690 260 1714 1716
+ 226 324
+ 280 498
= 1718 1719
spec 1309 254 1310
spec 1720 1674 1721
subst 1689 1691 1641 1717 1722
refl 1685
law 1724
subst 1688 1684 1641 1723 1725
+ 226 299
+ 254 498
= 1727 1728
spec 1309 251 1310
spec 1729 1675 1730
subst 1683 1685 1642 1726 1731
+ 274 273
+ 97 1733
+ 288 285
+ 226 1735
= 1736 498
= 1735 1
+ 105 256
+ 82 1739
+ 254 1740
+ 251 1741
+ 99 1742
+ 104 306
+ 96 1744
+ 280 1745
+ 254 1746
+ 227 1747
= 1748 1
+ 99 1741
+ 251 1750
+ 227 1746
+ 254 1752
= 1753 299
= 1752 1
+ 99 1740
+ 254 1756
+ 227 1745
+ 280 1758
= 1759 324
= 1758 1
+ 99 1739
+ 82 1762
+ 227 1744
+ 96 1764
= 1765 168
+ 227 428
+ 104 500
= 1767 1768
spec 1347 105 1348
spec 1769 256 1770
refl 1763
law 1772
subst 1766 1762 1673 1771 1773
+ 227 168
+ 96 500
= 1775 1776
spec 1347 82 1348
spec 1777 1739 1778
subst 1761 1763 1674 1774 1779
refl 1757
law 1781
subst 1760 1756 1674 1780 1782
+ 227 324
+ 280 500
= 1784 1785
spec 1347 254 1348
spec 1786 1740 1787
subst 1755 1757 1675 1783 1788
refl 1751
law 1790
subst 1754 1750 1675 1789 1791
+ 227 299
+ 254 500
= 1793 1794
spec 1347 251 1348
spec 1795 1741 1796
subst 1749 1751 1676 1792 1797
+ 73 273
+ 99 1799
+ 74 285
+ 227 1801
= 1802 500
= 1801 1
+ 73 272
+ 251 1805
+ 74 284
+ 254 1807
= 1808 299
= 1807 1
+ 73 271
+ 254 1811
+ 74 283
+ 280 1813
= 1814 324
= 1813 1
+ 73 270
+ 82 1817
+ 74 282
+ 96 1819
= 1820 168
= 1819 1
+ 73 269
+ 105 1823
+ 74 281
+ 104 1825
= 1826 428
= 1825 1
+ 73 81
+ 104 1829
+ 74 73
+ 218 1831
= 1832 432
spec 1201 81 1202
refl 1830
law 1835
subst 1833 1829 255 1834 1836
+ 74 432
+ 218 583
= 1838 1839
spec 1214 104 1215
spec 1840 81 1841
subst 1828 1830 256 1837 1842
refl 1824
law 1844
subst 1827 1823 256 1843 1845
+ 74 428
+ 104 583
= 1847 1848
spec 1214 105 1215
spec 1849 269 1850
subst 1822 1824 1739 1846 1851
refl 1818
law 1853
subst 1821 1817 1739 1852 1854
+ 74 168
+ 96 583
= 1856 1857
spec 1214 82 1215
spec 1858 270 1859
subst 1816 1818 1740 1855 1860
refl 1812
law 1862
subst 1815 1811 1740 1861 1863
+ 74 324
+ 280 583
= 1865 1866
spec 1214 254 1215
spec 1867 271 1868
subst 1810 1812 1741 1864 1869
refl 1806
law 1871
subst 1809 1805 1741 1870 1872
+ 74 299
+ 254 583
= 1874 1875
spec 1214 251 1215
spec 1876 272 1877
subst 1804 1806 1742 1873 1878
refl 1800
law 1880
subst 1803 1799 1742 1879 1881
+ 288 1
+ 227 583
= 1883 1884
+ 1057 1
= 1886 1343
all 1887
spec 23 99 119
spec 1888 73 1889
spec 1885 273 1890
subst 1738 1800 1743 1882 1891
subst 1738 1743 1676 1798 1892
refl 1734
law 1894
subst 1737 1733 1676 1893 1895
+ 289 1
+ 226 1883
= 1897 1898
spec 1360 274 1361
spec 1899 273 1900
subst 1672 1734 1677 1896 1901
subst 1672 1677 1642 1732 1902
refl 1668
law 1904
subst 1671 1667 1642 1903 1905
+ 290 1
+ 82 1897
= 1907 1908
spec 1374 275 1375
spec 1909 273 1910
subst 1640 1668 1643 1906 1911
subst 1640 1643 1622 1666 1912
refl 1636
law 1914
subst 1639 1635 1622 1913 1915
+ 291 1
+ 287 1907
= 1917 1918
+ 1131 1
= 1920 1627
all 1921
spec 23 253 119
spec 1922 276 1923
spec 1919 273 1924
subst 1621 1636 1623 1916 1925
subst 1621 1623 1603 1634 1926
refl 1617
law 1928
subst 1620 1616 1603 1927 1929
+ 286 1917
= 709 1931
+ 1156 1
= 1933 1608
all 1934
spec 23 252 119
spec 1935 277 1936
spec 1932 273 1937
subst 1602 1617 1604 1930 1938
subst 1602 1604 265 1615 1939
+ 278 185
+ 292 235
= 1942 709
= 235 1
+ 273 0
add0 273
law 1946
+ 273 184
+ 285 234
= 1949 688
= 234 1
* 278 0
mul0 278
law 1953
= 234 715
refl 184
law 1956
subst 1955 103 278 1437 1957
subst 1951 1952 0 1954 1958
refl 1948
law 1960
subst 1950 184 0 1959 1961
+ 1 234
= 235 1963
= 225 1
* 273 45
* 285 45
= 1967 1
* 251 45
* 272 45
+ 1969 1970
* 254 45
* 284 45
+ 1972 1973
= 1974 1
+ 251 1970
+ 254 1973
= 1977 299
= 1973 1
* 271 45
+ 1972 1980
* 280 45
* 283 45
+ 1982 1983
= 1984 1
+ 254 1980
+ 280 1983
= 1987 324
= 1983 1
* 270 45
+ 1012 1990
* 96 45
* 282 45
+ 1992 1993
= 1994 1
+ 82 1990
+ 96 1993
= 1997 168
= 1993 1
* 105 45
* 269 45
+ 2000 2001
* 104 45
* 281 45
+ 2003 2004
= 2005 1
+ 105 2001
+ 104 2004
= 2008 428
= 2004 1
* 81 45
+ 2003 2011
* 218 45
+ 2013 1032
= 2014 1
+ 104 2011
+ 218 1032
= 2017 432
spec 47 81 119
refl 2016
law 2020
subst 2018 2011 81 2019 2021
+ 1 1032
= 2014 2023
spec 47 104 119
refl 2012
law 2026
subst 2024 2003 104 2025 2027
subst 2015 2016 269 2022 2028
* 281 1
* 218 1
* 73 1
+ 2031 2032
= 2030 2033
* 632 1
* 504 1
+ 2036 50
= 2035 2037
all 2038
spec 71 104 119
spec 2039 81 2040
spec 2034 45 2041
subst 2010 2012 269 2029 2042
refl 2007
law 2044
subst 2009 2001 269 2043 2045
+ 1 2004
= 2005 2047
spec 47 105 119
refl 2002
law 2050
subst 2048 2000 105 2049 2051
subst 2006 2007 270 2046 2052
* 282 1
* 104 1
+ 2055 2030
= 2054 2056
* 647 1
+ 2031 50
= 2058 2059
all 2060
spec 71 105 119
spec 2061 269 2062
spec 2057 45 2063
subst 1999 2002 270 2053 2064
refl 1996
law 2066
subst 1998 1990 270 2065 2067
+ 1 1993
= 1994 2069
spec 47 82 119
refl 1991
law 2072
subst 2070 1012 82 2071 2073
subst 1995 1996 271 2068 2074
* 283 1
+ 1108 2054
= 2076 2077
* 165 1
* 98 1
+ 2080 50
= 2079 2081
all 2082
spec 71 82 119
spec 2083 270 2084
spec 2078 45 2085
subst 1989 1991 271 2075 2086
refl 1986
law 2088
subst 1988 1980 271 2087 2089
+ 1 1983
= 1984 2091
spec 47 254 119
refl 1981
law 2094
subst 2092 1972 254 2093 2095
subst 1985 1986 272 2090 2096
* 284 1
* 280 1
+ 2099 2076
= 2098 2100
* 676 1
* 327 1
+ 2103 50
= 2102 2104
all 2105
spec 71 254 119
spec 2106 271 2107
spec 2101 45 2108
subst 1979 1981 272 2097 2109
refl 1976
law 2111
subst 1978 1970 272 2110 2112
+ 1 1973
= 1974 2114
spec 47 251 119
refl 1971
law 2117
subst 2115 1969 251 2116 2118
subst 1975 1976 273 2113 2119
* 285 1
* 254 1
+ 2122 2098
= 2121 2123
* 691 1
+ 2099 50
= 2125 2126
all 2127
spec 71 251 119
spec 2128 272 2129
spec 2124 45 2130
subst 1968 1971 273 2120 2131
= 225 46
refl 183
law 2134
subst 2133 109 273 973 2135
subst 1965 1966 273 2132 2136
refl 185
law 2138
subst 1964 183 273 2137 2139
subst 1944 1948 1945 1962 2140
subst 1944 1945 273 1947 2141
refl 1941
law 2143
subst 1943 185 273 2142 2144
+ 1 235
= 236 2146
= 193 1
= 193 583
= 192 1
= 192 371
= 191 1
+ 252 97
+ 1290 2153
+ 286 226
+ 1293 2155
= 2156 1
+ 252 100
+ 253 2158
+ 287 320
+ 286 322
= 2160 2161
spec 1631 252 1632
spec 2162 100 2163
+ 99 2153
+ 253 2165
+ 227 2155
+ 287 2167
= 2168 322
= 2167 1
+ 99 97
+ 252 2171
+ 227 226
+ 286 2173
= 2174 320
spec 1334 97 1335
refl 2172
law 2177
subst 2175 2171 100 2176 2178
spec 1342 97 1349
subst 2170 2172 2158 2179 2180
refl 2166
law 2182
subst 2169 2165 2158 2181 2183
+ 1293 1
+ 287 500
= 2185 2186
spec 1922 99 1923
spec 2187 2153 2188
subst 2157 2166 2159 2184 2189
subst 2157 2159 1254 2164 2190
+ 1290 169
+ 1293 190
= 2193 2185
= 190 1
* 76 958
* 120 1495
= 2197 1
* 76 96
+ 77 2199
* 120 98
+ 125 2201
= 2202 1
+ 252 2199
+ 286 2201
= 2205 320
spec 922 96 923
refl 2204
law 2208
subst 2206 2199 97 2207 2209
+ 1 2201
= 2202 2211
refl 2200
law 2213
subst 2212 77 252 1392 2214
subst 2203 2204 2153 2210 2215
spec 1566 1 1567
spec 1521 96 2217
subst 2198 2200 2153 2216 2218
= 190 121
refl 169
law 2221
subst 2220 168 958 1531 2222
subst 2195 2196 2153 2219 2223
refl 2192
law 2225
subst 2194 169 2153 2224 2226
+ 1 190
= 191 2228
= 153 1
* 74 1495
* 76 1542
= 2232 1
* 74 98
+ 75 2234
* 76 81
+ 230 2236
= 2237 1
+ 253 2234
+ 287 2236
= 2240 322
spec 913 98 914
refl 2239
law 2243
subst 2241 2234 99 2242 2244
+ 1 2236
= 2237 2246
refl 2235
law 2248
subst 2247 75 253 1398 2249
subst 2238 2239 1290 2245 2250
* 76 25
+ 230 77
= 2252 2253
spec 1522 5 1523
spec 2254 98 2255
subst 2233 2235 1290 2251 2256
= 153 77
refl 167
law 2259
subst 2258 165 1495 1576 2260
subst 2230 2231 1290 2257 2261
refl 170
law 2263
subst 2229 167 1290 2262 2264
subst 2152 2192 2154 2227 2265
subst 2152 2154 1254 2191 2266
refl 171
law 2268
subst 2151 170 1254 2267 2269
subst 2150 1255 1170 1283 2270
refl 172
law 2272
subst 2149 171 1170 2271 2273
subst 2148 1171 278 1245 2274
refl 187
law 2276
subst 2147 172 278 2275 2277
subst 237 1941 1600 2145 2278
subst 237 1600 265 1940 2279
subst 237 265 238 1599 2280
subst 237 238 188 250 2281
mp 189 217 2282
intro 2283
+ 46 242
+ 225 715
= 2285 2286
= 1 233
subst 2288 103 109 119 1435
+ 183 181
refl 2290
law 2291
subst 2287 109 103 2289 2292
mp 186 2284 2293
mp 178 179 2294
intro 2295
mp 164 166 2296
intro 2297
mp 151 119 2298
intro 2299
gen 2300
mp 112 119 2301
intro 2302
dne 2303
mp 135 119 2304
intro 2305
gen 2306
mp 115 119 2307
intro 2308
dne 2309
intro 2310
mp 118 119 2311
+ 229 122
+ 74 2313
+ 220 126
+ 73 2315
= 2314 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
+ 1081 1056
+ 2324 96
+ 2325 138
+ 76 2326
+ 504 218
+ 2328 98
+ 2329 142
+ 74 2330
= 2327 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
+ 98 17
* 76 2339
+ 2340 121
+ 229 2341
+ 74 2342
* 120 2339
+ 2344 77
+ 220 2345
+ 73 2346
= 2343 2347
imp 2348 89
all 2349
imp 2350 89
spec 2336 1106 119
* 74 1106
* 76 376
+ 2353 2354
+ 101 2355
+ 73 2356
* 76 1106
* 74 376
+ 2358 2359
+ 107 2360
+ 81 2361
= 2357 2362
spec 2349 376 119
* 80 45
* 87 0
+ 2365 2366
* 87 45
* 80 0
+ 2368 2369
= 2367 2370
+ 2357 2370
+ 2362 2370
= 2372 2373
+ 81 5
* 120 2375
+ 2340 2376
+ 229 2377
+ 74 2378
+ 2379 1
* 76 2375
+ 2344 2381
+ 220 2382
+ 73 2383
+ 2384 1
= 2380 2385
= 2379 2384
imp 2386 2387
+ 81 82
* 120 2389
+ 73 17
* 136 2391
+ 2390 2392
+ 2325 2393
+ 76 2394
+ 2395 1
= 2396 8
= 2395 5
imp 2397 2398
all 2399
spec 40 2357 119
spec 2400 2362 2401
spec 2388 2370 2402
mp 2374 2403 119
intro 2404
+ 96 222
+ 73 2406
* 2407 45
+ 82 231
+ 74 2409
* 2410 0
+ 2408 2411
+ 2379 2412
= 2413 1
+ 2362 2367
+ 2384 2412
= 2385 2416
* 2410 45
* 2407 0
+ 2418 2419
= 1 2420
refl 2367
law 2422
subst 2421 2367 2370 119 2423
refl 2373
law 2425
subst 2417 2370 2367 2424 2426
+ 2384 2420
= 1 2428
= 2428 1
+ 99 269
+ 97 2431
+ 105 2432
+ 82 2433
+ 254 2434
+ 251 2435
+ 17 73
+ 253 2437
+ 252 2438
+ 2436 2439
+ 227 281
+ 226 2441
+ 104 2442
+ 96 2443
+ 280 2444
+ 254 2445
+ 82 74
+ 287 2447
+ 286 2448
+ 2446 2449
= 2450 1
+ 2435 2439
+ 251 2452
+ 2445 2449
+ 254 2454
= 2455 299
= 2454 1
+ 2434 2439
+ 254 2458
+ 2444 2449
+ 280 2460
= 2461 324
= 2460 1
+ 2433 2439
+ 82 2464
+ 2443 2449
+ 96 2466
= 2467 168
= 2466 1
+ 2432 2439
+ 105 2470
+ 2442 2449
+ 104 2472
= 2473 428
= 2472 1
+ 17 257
+ 253 2476
+ 252 2477
+ 97 2478
+ 82 307
+ 287 2480
+ 286 2481
+ 226 2482
= 2483 1
+ 97 2477
+ 252 2485
+ 226 2481
+ 286 2487
= 2488 320
= 2487 1
+ 97 2476
+ 253 2491
+ 226 2480
+ 287 2493
= 2494 322
spec 1414 257 1415
refl 2492
law 2497
subst 2495 2491 407 2496 2498
spec 1304 2476 1311
subst 2490 2492 408 2499 2500
refl 2486
law 2502
subst 2489 2485 408 2501 2503
spec 1318 2477 1319
subst 2484 2486 409 2504 2505
+ 2431 2439
+ 97 2507
+ 2441 2449
+ 226 2509
= 2510 498
= 2509 1
+ 17 256
+ 253 2513
+ 252 2514
+ 99 2515
+ 82 306
+ 287 2517
+ 286 2518
+ 227 2519
= 2520 1
+ 99 2514
+ 252 2522
+ 227 2518
+ 286 2524
= 2525 320
= 2524 1
+ 99 2513
+ 253 2528
+ 227 2517
+ 287 2530
= 2531 322
+ 227 371
+ 82 500
= 2533 2534
spec 1347 17 1348
spec 2535 256 2536
refl 2529
law 2538
subst 2532 2528 2476 2537 2539
+ 227 322
= 2541 2186
spec 1347 253 1348
spec 2542 2513 2543
subst 2527 2529 2477 2540 2544
refl 2523
law 2546
subst 2526 2522 2477 2545 2547
spec 1342 2514 1349
subst 2521 2523 2478 2548 2549
+ 269 2439
+ 99 2551
+ 281 2449
+ 227 2553
= 2554 500
= 2553 1
+ 17 255
+ 253 2557
+ 252 2558
+ 104 2559
+ 82 305
+ 287 2561
+ 286 2562
+ 218 2563
= 2564 1
+ 104 2558
+ 252 2566
+ 218 2562
+ 286 2568
= 2569 320
= 2568 1
+ 104 2557
+ 253 2572
+ 218 2561
+ 287 2574
= 2575 322
spec 527 255 528
refl 2573
law 2578
subst 2576 2572 2513 2577 2579
spec 536 2557 537
subst 2571 2573 2514 2580 2581
refl 2567
law 2583
subst 2570 2566 2514 2582 2584
spec 545 2558 546
subst 2565 2567 2515 2585 2586
+ 81 2439
+ 104 2588
+ 73 2449
+ 218 2590
= 2591 432
= 2590 1
+ 81 2438
+ 252 2594
+ 73 2448
+ 286 2596
= 2597 320
= 2596 1
+ 81 2437
+ 253 2600
+ 73 2447
+ 287 2602
= 2603 322
spec 604 73 605
refl 2601
law 2606
subst 2604 2600 2557 2605 2607
spec 613 2437 614
subst 2599 2601 2558 2608 2609
refl 2595
law 2611
subst 2598 2594 2558 2610 2612
spec 622 2438 623
subst 2593 2595 2559 2613 2614
refl 2589
law 2616
subst 2592 2588 2559 2615 2617
spec 631 2439 637
subst 2556 2589 2560 2618 2619
subst 2556 2560 2515 2587 2620
refl 2552
law 2622
subst 2555 2551 2515 2621 2623
+ 2441 1
+ 227 629
= 2625 2626
spec 1888 269 1889
spec 2627 2439 2628
subst 2512 2552 2516 2624 2629
subst 2512 2516 2478 2550 2630
refl 2508
law 2632
subst 2511 2507 2478 2631 2633
+ 2442 1
+ 226 2625
= 2635 2636
spec 1360 2431 1361
spec 2637 2439 2638
subst 2475 2508 2479 2634 2639
subst 2475 2479 409 2506 2640
refl 2471
law 2642
subst 2474 2470 409 2641 2643
+ 2443 1
+ 104 2635
= 2645 2646
spec 650 2432 651
spec 2647 2439 2648
subst 2469 2471 410 2644 2649
subst 2469 410 353 456 2650
refl 2465
law 2652
subst 2468 2464 353 2651 2653
+ 2444 1
+ 96 2645
= 2655 2656
spec 664 2433 665
spec 2657 2439 2658
subst 2463 2465 354 2654 2659
subst 2463 354 303 400 2660
refl 2459
law 2662
subst 2462 2458 303 2661 2663
+ 2445 1
+ 280 2655
= 2665 2666
spec 679 2434 680
spec 2667 2439 2668
subst 2457 2459 304 2664 2669
subst 2457 304 264 344 2670
refl 2453
law 2672
subst 2456 2452 264 2671 2673
+ 2446 1
+ 254 2665
= 2675 2676
spec 695 2435 696
spec 2677 2439 2678
subst 2451 2453 265 2674 2679
+ 2436 2367
+ 2446 2420
= 2682 2675
= 2420 1
+ 2439 0
add0 2439
law 2686
+ 2439 2366
+ 2449 2419
+ 2449 1
= 2689 2690
= 2419 1
+ 82 81
+ 254 2693
+ 251 2694
* 2695 0
mul0 2695
law 2697
= 2419 715
= 2407 1
+ 254 82
+ 251 2701
+ 81 2702
+ 280 96
+ 254 2704
+ 73 2705
= 2706 1
+ 81 2701
+ 251 2708
+ 73 2704
+ 254 2710
= 2711 299
= 2710 1
+ 254 2389
+ 73 96
+ 280 2715
= 2716 324
spec 753 82 754
refl 2714
law 2719
subst 2717 2389 2693 2718 2720
spec 779 82 780
subst 2713 2714 2694 2721 2722
refl 2709
law 2724
subst 2712 2708 2694 2723 2725
spec 788 2701 789
subst 2707 2709 2695 2726 2727
= 2407 579
= 2406 1
+ 82 794
+ 96 796
= 2732 1
+ 82 254
+ 251 2734
+ 96 280
+ 254 2736
= 2737 299
= 168 958
spec 15 82 119
spec 2739 254 2740
refl 2735
law 2742
subst 2738 2734 2701 2741 2743
spec 821 254 822
subst 2733 2735 2702 2744 2745
= 2406 168
refl 86
law 2748
subst 2747 85 794 929 2749
subst 2730 2731 2702 2746 2750
refl 87
law 2752
subst 2729 86 2702 2751 2753
subst 2700 2703 2695 2728 2754
refl 2366
law 2756
subst 2699 87 2695 2755 2757
subst 2692 2696 0 2698 2758
refl 2688
law 2760
subst 2691 2366 0 2759 2761
+ 1 2419
= 2420 2763
= 2418 1
* 2439 45
* 2449 45
= 2767 1
* 2438 45
+ 987 2769
* 2448 45
+ 990 2771
= 2772 1
+ 252 2769
+ 286 2771
= 2775 320
= 2771 1
* 2437 45
+ 998 2778
* 2447 45
+ 1001 2780
= 2781 1
+ 253 2778
+ 287 2780
= 2784 322
= 2780 1
+ 1009 1032
+ 1012 1035
= 2788 1
+ 17 1032
+ 82 1035
= 2791 371
refl 2790
law 2793
subst 2792 1032 73 1041 2794
= 2788 1045
refl 2787
law 2797
subst 2796 1009 17 1097 2798
subst 2789 2790 2437 2795 2799
* 2447 1
+ 1103 84
= 2801 2802
spec 1111 73 1112
spec 2803 45 2804
subst 2786 2787 2437 2800 2805
refl 2783
law 2807
subst 2785 2778 2437 2806 2808
+ 1 2780
= 2781 2810
refl 2779
law 2812
subst 2811 998 253 1121 2813
subst 2782 2783 2438 2809 2814
* 2448 1
+ 1127 2801
= 2816 2817
spec 1136 2437 1137
spec 2818 45 2819
subst 2777 2779 2438 2815 2820
refl 2774
law 2822
subst 2776 2769 2438 2821 2823
+ 1 2771
= 2772 2825
refl 2770
law 2827
subst 2826 987 252 1146 2828
subst 2773 2774 2439 2824 2829
* 2449 1
+ 1152 2816
= 2831 2832
spec 1161 2438 1162
spec 2833 45 2834
subst 2768 2770 2439 2830 2835
= 2418 46
= 2410 1
+ 253 17
+ 252 2839
+ 73 2840
+ 287 82
+ 286 2842
+ 74 2843
= 2844 1
+ 73 2839
+ 252 2846
+ 74 2842
+ 286 2848
= 2849 320
= 2848 1
+ 253 2391
+ 74 82
+ 287 2853
= 2854 322
spec 1201 17 1202
refl 2852
law 2857
subst 2855 2391 2437 2856 2858
spec 1233 17 1234
subst 2851 2852 2438 2859 2860
refl 2847
law 2862
subst 2850 2846 2438 2861 2863
spec 1242 2839 1243
subst 2845 2847 2439 2864 2865
= 2410 583
= 2409 1
+ 17 1248
+ 82 1250
= 2870 1
+ 17 253
+ 252 2872
+ 82 287
+ 286 2874
= 2875 320
+ 1 82
= 371 2877
spec 15 17 119
spec 2878 253 2879
refl 2873
law 2881
subst 2876 2872 2839 2880 2882
spec 1280 253 1281
subst 2871 2873 2840 2883 2884
= 2409 371
refl 79
law 2887
subst 2886 78 1248 1403 2888
subst 2868 2869 2840 2885 2889
refl 80
law 2891
subst 2867 79 2840 2890 2892
subst 2838 2841 2439 2866 2893
refl 2365
law 2895
subst 2837 80 2439 2894 2896
subst 2765 2766 2439 2836 2897
subst 2764 2365 2439 2898 2423
subst 2684 2688 2685 2762 2899
subst 2684 2685 2439 2687 2900
refl 2681
law 2902
subst 2683 2367 2439 2901 2903
+ 1 2420
= 2428 2905
= 2384 1
+ 99 104
+ 97 2908
+ 105 2909
+ 82 2910
+ 254 2911
+ 251 2912
+ 81 2913
+ 227 218
+ 226 2915
+ 104 2916
+ 96 2917
+ 280 2918
+ 254 2919
+ 73 2920
= 2921 1
+ 81 2912
+ 251 2923
+ 73 2919
+ 254 2925
= 2926 299
= 2925 1
+ 81 2911
+ 254 2929
+ 73 2918
+ 280 2931
= 2932 324
= 2931 1
+ 81 2910
+ 82 2935
+ 73 2917
+ 96 2937
= 2938 168
= 2937 1
+ 81 2909
+ 105 2941
+ 73 2916
+ 104 2943
= 2944 428
= 2943 1
+ 81 2908
+ 97 2947
+ 73 2915
+ 226 2949
= 2950 498
= 2949 1
+ 99 747
+ 227 749
= 2954 500
refl 2953
law 2956
subst 2955 747 269 755 2957
spec 581 104 588
subst 2952 2953 2431 2958 2959
refl 2948
law 2961
subst 2951 2947 2431 2960 2962
spec 595 2908 596
subst 2946 2948 2432 2963 2964
refl 2942
law 2966
subst 2945 2941 2432 2965 2967
spec 761 2909 762
subst 2940 2942 2433 2968 2969
refl 2936
law 2971
subst 2939 2935 2433 2970 2972
spec 770 2910 771
subst 2934 2936 2434 2973 2974
refl 2930
law 2976
subst 2933 2929 2434 2975 2977
spec 779 2911 780
subst 2928 2930 2435 2978 2979
refl 2924
law 2981
subst 2927 2923 2435 2980 2982
spec 788 2912 789
subst 2922 2924 2436 2983 2984
= 2384 579
= 2383 1
+ 254 100
+ 251 2988
+ 719 2989
+ 280 228
+ 254 2991
+ 724 2992
= 2993 1
+ 254 2910
+ 251 2995
+ 82 2996
+ 280 2917
+ 254 2998
+ 96 2999
= 3000 1
+ 82 2995
+ 251 3002
+ 96 2998
+ 254 3004
= 3005 299
spec 813 2910 814
refl 3003
law 3008
subst 3006 3002 2912 3007 3009
spec 821 2995 822
subst 3001 3003 2913 3010 3011
+ 718 2989
+ 82 3013
+ 723 2992
+ 96 3015
= 3016 168
= 3015 1
+ 254 2909
+ 251 3019
+ 105 3020
+ 280 2916
+ 254 3022
+ 104 3023
= 3024 1
+ 105 3019
+ 251 3026
+ 104 3022
+ 254 3028
= 3029 299
spec 845 2909 846
refl 3027
law 3032
subst 3030 3026 2995 3031 3033
spec 853 3019 854
subst 3025 3027 2996 3034 3035
+ 104 2989
+ 105 3037
+ 218 2992
+ 104 3039
= 3040 428
= 3039 1
+ 104 2988
+ 251 3043
+ 218 2991
+ 254 3045
= 3046 299
= 3045 1
+ 104 100
+ 254 3049
+ 218 228
+ 280 3051
= 3052 324
= 3051 1
+ 104 99
+ 97 3055
+ 218 227
+ 226 3057
= 3058 498
spec 869 99 870
refl 3056
law 3061
subst 3059 3055 2908 3060 3062
spec 518 99 519
subst 3054 3056 2909 3063 3064
refl 3050
law 3066
subst 3053 3049 2909 3065 3067
+ 218 324
= 3069 1484
spec 509 254 510
spec 3070 100 3071
subst 3048 3050 3019 3068 3072
refl 3044
law 3074
subst 3047 3043 3019 3073 3075
spec 877 2988 878
subst 3042 3044 3020 3076 3077
refl 3038
law 3079
subst 3041 3037 3020 3078 3080
spec 886 2989 887
subst 3018 3038 3021 3081 3082
subst 3018 3021 2996 3036 3083
refl 3014
law 3085
subst 3017 3013 2996 3084 3086
spec 896 2989 897
subst 2994 3014 2997 3087 3088
subst 2994 2997 2913 3012 3089
+ 719 2360
+ 724 2382
= 3092 894
= 2382 1
+ 254 97
+ 251 99
+ 3095 3096
+ 280 226
+ 254 227
+ 3098 3099
= 3100 1
+ 251 100
+ 254 3102
spec 1463 100 1464
+ 97 3096
+ 254 3105
+ 226 3099
+ 280 3107
= 3108 324
spec 1729 99 1730
refl 3106
law 3111
subst 3109 3105 3102 3110 3112
+ 3098 1
= 3114 1719
spec 679 97 680
spec 3115 3096 3116
subst 3101 3106 3103 3113 3117
subst 3101 3103 2989 3104 3118
+ 3095 2359
+ 3098 2381
= 3121 3114
= 2381 1
* 74 1528
+ 5 81
* 76 3125
= 3126 1
+ 84 2234
+ 83 2236
= 3129 1
+ 251 2234
+ 254 2236
= 3132 299
refl 3131
law 3134
subst 3133 2234 99 2242 3135
= 3129 2246
refl 3128
law 3138
subst 3137 84 251 915 3139
subst 3130 3131 3096 3136 3140
spec 1518 98 1524
subst 3127 3128 3096 3141 3142
= 2381 77
spec 1574 1 1575
refl 2359
law 3146
subst 3144 376 1528 3145 3147
subst 3123 3124 3096 3143 3148
refl 3120
law 3150
subst 3122 2359 3096 3149 3151
+ 1 2381
= 2382 3153
= 2344 1
+ 5 96
* 76 3156
+ 17 98
* 120 3158
= 3159 1
+ 83 2199
+ 221 2201
= 3162 1
+ 254 2199
+ 280 2201
= 3165 324
refl 3164
law 3167
subst 3166 2199 97 2207 3168
= 3162 2211
refl 3161
law 3171
subst 3170 83 254 924 3172
subst 3163 3164 3095 3169 3173
spec 1562 96 1568
subst 3160 3161 3095 3174 3175
= 2344 121
spec 1529 5 1530
refl 2358
law 3179
subst 3177 1106 3156 3178 3180
subst 3155 3157 3095 3176 3181
refl 2360
law 3183
subst 3154 2358 3095 3182 3184
subst 3094 3120 3097 3152 3185
subst 3094 3097 2989 3119 3186
refl 3091
law 3188
subst 3093 2360 2989 3187 3189
+ 1 2382
= 2383 3191
refl 2361
law 3193
subst 3192 107 719 964 3194
subst 2987 3091 2990 3190 3195
subst 2987 2990 2913 3090 3196
refl 2362
law 3198
subst 2986 2361 2913 3197 3199
subst 2907 2914 2436 2985 3200
refl 2415
law 3202
subst 2906 2362 2436 3201 3203
subst 2430 2681 2440 2904 3204
subst 2430 2440 265 2680 3205
subst 2429 2415 265 3206 3203
+ 104 73
+ 99 3208
+ 97 3209
+ 105 3210
+ 17 3211
+ 253 3212
+ 252 3213
+ 3214 2695
+ 218 74
+ 227 3216
+ 226 3217
+ 104 3218
+ 82 3219
+ 287 3220
+ 286 3221
+ 96 73
+ 280 3223
+ 254 3224
+ 3222 3225
= 3226 1
+ 3213 2695
+ 252 3228
+ 3221 3225
+ 286 3230
= 3231 320
= 3230 1
+ 3212 2695
+ 253 3234
+ 3220 3225
+ 287 3236
= 3237 322
= 3236 1
+ 3211 2695
+ 17 3240
+ 3219 3225
+ 82 3242
= 3243 371
= 3242 1
+ 82 258
+ 254 3246
+ 251 3247
+ 105 3248
+ 96 308
+ 280 3250
+ 254 3251
+ 104 3252
= 3253 1
+ 105 3247
+ 251 3255
+ 104 3251
+ 254 3257
= 3258 299
= 3257 1
+ 105 3246
+ 254 3261
+ 104 3250
+ 280 3263
= 3264 324
spec 943 258 944
refl 3262
law 3267
subst 3265 3261 260 3266 3268
spec 845 3246 846
subst 3260 3262 1641 3269 3270
refl 3256
law 3272
subst 3259 3255 1641 3271 3273
spec 853 3247 854
subst 3254 3256 1642 3274 3275
+ 3210 2695
+ 105 3277
+ 3218 3225
+ 104 3279
= 3280 428
= 3279 1
+ 82 257
+ 254 3283
+ 251 3284
+ 97 3285
+ 96 307
+ 280 3287
+ 254 3288
+ 226 3289
= 3290 1
+ 97 3284
+ 251 3292
+ 226 3288
+ 254 3294
= 3295 299
= 3294 1
+ 97 3283
+ 254 3298
+ 226 3287
+ 280 3300
= 3301 324
spec 1711 257 1712
refl 3299
law 3304
subst 3302 3298 3246 3303 3305
spec 1720 3283 1721
subst 3297 3299 3247 3306 3307
refl 3293
law 3309
subst 3296 3292 3247 3308 3310
spec 1729 3284 1730
subst 3291 3293 3248 3311 3312
+ 3209 2695
+ 97 3314
+ 3217 3225
+ 226 3316
= 3317 498
= 3316 1
+ 82 256
+ 254 3320
+ 251 3321
+ 99 3322
+ 96 306
+ 280 3324
+ 254 3325
+ 227 3326
= 3327 1
+ 99 3321
+ 251 3329
+ 227 3325
+ 254 3331
= 3332 299
= 3331 1
+ 99 3320
+ 254 3335
+ 227 3324
+ 280 3337
= 3338 324
spec 1777 256 1778
refl 3336
law 3341
subst 3339 3335 3283 3340 3342
spec 1786 3320 1787
subst 3334 3336 3284 3343 3344
refl 3330
law 3346
subst 3333 3329 3284 3345 3347
spec 1795 3321 1796
subst 3328 3330 3285 3348 3349
+ 3208 2695
+ 99 3351
+ 3216 3225
+ 227 3353
= 3354 500
= 3353 1
+ 82 255
+ 254 3357
+ 251 3358
+ 104 3359
+ 96 305
+ 280 3361
+ 254 3362
+ 218 3363
= 3364 1
+ 104 3358
+ 251 3366
+ 218 3362
+ 254 3368
= 3369 299
= 3368 1
+ 104 3357
+ 254 3372
+ 218 3361
+ 280 3374
= 3375 324
+ 218 168
+ 96 432
= 3377 3378
spec 509 82 510
spec 3379 255 3380
refl 3373
law 3382
subst 3376 3372 3320 3381 3383
spec 3070 3357 3071
subst 3371 3373 3321 3384 3385
refl 3367
law 3387
subst 3370 3366 3321 3386 3388
spec 877 3358 878
subst 3365 3367 3322 3389 3390
+ 73 2695
+ 104 3392
+ 74 3225
+ 218 3394
= 3395 432
= 3394 1
+ 73 2694
+ 251 3398
+ 74 3224
+ 254 3400
= 3401 299
= 3400 1
+ 73 2693
+ 254 3404
+ 74 3223
+ 280 3406
= 3407 324
= 3406 1
+ 82 1829
+ 96 1831
= 3411 168
refl 3410
law 3413
subst 3412 1829 255 1834 3414
spec 1858 81 1859
subst 3409 3410 3357 3415 3416
refl 3405
law 3418
subst 3408 3404 3357 3417 3419
spec 1867 2693 1868
subst 3403 3405 3358 3420 3421
refl 3399
law 3423
subst 3402 3398 3358 3422 3424
spec 1876 2694 1877
subst 3397 3399 3359 3425 3426
refl 3393
law 3428
subst 3396 3392 3359 3427 3429
+ 3216 1
= 3431 1839
spec 635 73 636
spec 3432 2695 3433
subst 3356 3393 3360 3430 3434
subst 3356 3360 3322 3391 3435
refl 3352
law 3437
subst 3355 3351 3322 3436 3438
+ 3217 1
+ 227 3431
= 3440 3441
spec 1888 3208 1889
spec 3442 2695 3443
subst 3319 3352 3323 3439 3444
subst 3319 3323 3285 3350 3445
refl 3315
law 3447
subst 3318 3314 3285 3446 3448
+ 3218 1
+ 226 3440
= 3450 3451
spec 1360 3209 1361
spec 3452 2695 3453
subst 3282 3315 3286 3449 3454
subst 3282 3286 3248 3313 3455
refl 3278
law 3457
subst 3281 3277 3248 3456 3458
+ 3219 1
+ 104 3450
= 3460 3461
spec 650 3210 651
spec 3462 2695 3463
subst 3245 3278 3249 3459 3464
subst 3245 3249 1642 3276 3465
refl 3241
law 3467
subst 3244 3240 1642 3466 3468
+ 3220 1
+ 82 3460
= 3470 3471
spec 1374 3211 1375
spec 3472 2695 3473
subst 3239 3241 1643 3469 3474
subst 3239 1643 1622 1666 3475
refl 3235
law 3477
subst 3238 3234 1622 3476 3478
+ 3221 1
+ 287 3470
= 3480 3481
spec 1922 3212 1923
spec 3482 2695 3483
subst 3233 3235 1623 3479 3484
subst 3233 1623 1603 1634 3485
refl 3229
law 3487
subst 3232 3228 1603 3486 3488
+ 3222 1
+ 286 3480
= 3490 3491
spec 1935 3213 1936
spec 3492 2695 3493
subst 3227 3229 1604 3489 3494
subst 3227 1604 265 1615 3495
+ 3214 2370
+ 3222 2412
= 3498 3490
= 2412 1
+ 2695 0
add0 2695
law 3502
+ 2695 2369
+ 3225 2411
+ 3225 1
= 3505 3506
= 2411 1
* 2439 0
mul0 2439
law 3510
= 2411 715
refl 2369
law 3513
subst 3512 80 2439 2894 3514
subst 3508 3509 0 3511 3515
refl 3504
law 3517
subst 3507 2369 0 3516 3518
+ 1 2411
= 2412 3520
= 2408 1
* 2695 45
* 3225 45
= 3524 1
* 2694 45
+ 1969 3526
* 3224 45
+ 1972 3528
= 3529 1
+ 251 3526
+ 254 3528
= 3532 299
= 3528 1
* 2693 45
+ 1972 3535
* 3223 45
+ 1982 3537
= 3538 1
+ 254 3535
+ 280 3537
= 3541 324
= 3537 1
+ 1012 2011
+ 1992 1032
= 3545 1
+ 82 2011
+ 96 1032
= 3548 168
refl 3547
law 3550
subst 3549 2011 81 2019 3551
= 3545 2023
refl 3544
law 3554
subst 3553 1012 82 2071 3555
subst 3546 3547 2693 3552 3556
* 3223 1
+ 1108 2032
= 3558 3559
spec 2083 81 2084
spec 3560 45 3561
subst 3543 3544 2693 3557 3562
refl 3540
law 3564
subst 3542 3535 2693 3563 3565
+ 1 3537
= 3538 3567
refl 3536
law 3569
subst 3568 1972 254 2093 3570
subst 3539 3540 2694 3566 3571
* 3224 1
+ 2099 3558
= 3573 3574
spec 2106 2693 2107
spec 3575 45 3576
subst 3534 3536 2694 3572 3577
refl 3531
law 3579
subst 3533 3526 2694 3578 3580
+ 1 3528
= 3529 3582
refl 3527
law 3584
subst 3583 1969 251 2116 3585
subst 3530 3531 2695 3581 3586
* 3225 1
+ 2122 3573
= 3588 3589
spec 2128 2694 2129
spec 3590 45 3591
subst 3525 3527 2695 3587 3592
= 2408 46
refl 2368
law 3595
subst 3594 87 2695 2755 3596
subst 3522 3523 2695 3593 3597
refl 2370
law 3599
subst 3521 2368 2695 3598 3600
subst 3500 3504 3501 3519 3601
subst 3500 3501 2695 3503 3602
refl 3497
law 3604
subst 3499 2370 2695 3603 3605
+ 1 2412
= 2413 3607
= 2379 1
+ 17 2910
+ 253 3610
+ 252 3611
+ 73 3612
+ 82 2917
+ 287 3614
+ 286 3615
+ 74 3616
= 3617 1
+ 73 3611
+ 252 3619
+ 74 3615
+ 286 3621
= 3622 320
= 3621 1
+ 73 3610
+ 253 3625
+ 74 3614
+ 287 3627
= 3628 322
= 3627 1
+ 73 2910
+ 17 3631
+ 74 2917
+ 82 3633
= 3634 371
= 3633 1
+ 73 2909
+ 105 3637
+ 74 2916
+ 104 3639
= 3640 428
= 3639 1
+ 73 2908
+ 97 3643
+ 74 2915
+ 226 3645
= 3646 498
= 3645 1
+ 73 104
+ 99 3649
+ 74 218
+ 227 3651
= 3652 500
spec 1201 104 1202
refl 3650
law 3655
subst 3653 3649 3208 3654 3656
+ 74 500
= 3658 1884
spec 1214 99 1215
spec 3659 104 3660
subst 3648 3650 3209 3657 3661
refl 3644
law 3663
subst 3647 3643 3209 3662 3664
spec 1209 2908 1216
subst 3642 3644 3210 3665 3666
refl 3638
law 3668
subst 3641 3637 3210 3667 3669
spec 1849 2909 1850
subst 3636 3638 3211 3670 3671
refl 3632
law 3673
subst 3635 3631 3211 3672 3674
spec 1224 2910 1225
subst 3630 3632 3212 3675 3676
refl 3626
law 3678
subst 3629 3625 3212 3677 3679
spec 1233 3610 1234
subst 3624 3626 3213 3680 3681
refl 3620
law 3683
subst 3623 3619 3213 3682 3684
spec 1242 3611 1243
subst 3618 3620 3214 3685 3686
= 2379 583
= 2378 1
+ 253 718
+ 252 3690
+ 1168 3691
+ 287 723
+ 286 3693
+ 1172 3694
= 3695 1
+ 253 2910
+ 252 3697
+ 17 3698
+ 287 2917
+ 286 3700
+ 82 3701
= 3702 1
+ 17 3697
+ 252 3704
+ 82 3700
+ 286 3706
= 3707 320
spec 1267 2910 1273
refl 3705
law 3710
subst 3708 3704 3611 3709 3711
spec 1280 3697 1281
subst 3703 3705 3612 3712 3713
+ 100 3691
+ 17 3715
+ 228 3694
+ 82 3717
= 3718 371
= 3717 1
+ 105 2908
+ 253 3721
+ 252 3722
+ 97 3723
+ 104 2915
+ 287 3725
+ 286 3726
+ 226 3727
= 3728 1
+ 97 3722
+ 252 3730
+ 226 3726
+ 286 3732
= 3733 320
= 3732 1
+ 97 3721
+ 253 3736
+ 226 3725
+ 287 3738
= 3739 322
spec 1703 2908 1704
refl 3737
law 3742
subst 3740 3736 2910 3741 3743
spec 1304 3721 1311
subst 3735 3737 3697 3744 3745
refl 3731
law 3747
subst 3734 3730 3697 3746 3748
spec 1318 3722 1319
subst 3729 3731 3698 3749 3750
+ 99 3691
+ 97 3752
+ 227 3694
+ 226 3754
= 3755 498
= 3754 1
+ 99 3690
+ 252 3758
+ 227 3693
+ 286 3760
= 3761 320
= 3760 1
+ 99 718
+ 253 3764
+ 227 723
+ 287 3766
= 3767 322
spec 1769 104 1770
refl 3765
law 3770
subst 3768 3764 3721 3769 3771
spec 2542 718 2543
subst 3763 3765 3722 3772 3773
refl 3759
law 3775
subst 3762 3758 3722 3774 3776
spec 1342 3690 1349
subst 3757 3759 3723 3777 3778
refl 3753
law 3780
subst 3756 3752 3723 3779 3781
spec 1357 3691 1362
subst 3720 3753 3724 3782 3783
subst 3720 3724 3698 3751 3784
refl 3716
law 3786
subst 3719 3715 3698 3785 3787
spec 1371 3691 1376
subst 3696 3716 3699 3788 3789
subst 3696 3699 3612 3714 3790
+ 1168 2355
+ 1172 2377
= 3793 1369
= 2377 1
+ 253 105
+ 252 104
+ 3796 3797
+ 287 104
+ 286 218
+ 3799 3800
= 3801 1
+ 252 718
+ 253 3803
spec 2162 718 2163
+ 105 3797
+ 253 3806
+ 104 3800
+ 287 3808
= 3809 322
spec 453 104 454
refl 3807
law 3812
subst 3810 3806 3803 3811 3813
+ 3799 1
= 3815 443
spec 1922 105 1923
spec 3816 3797 3817
subst 3802 3807 3804 3814 3818
subst 3802 3804 3691 3805 3819
+ 3796 2354
+ 3799 2376
= 3822 3815
= 2376 1
* 76 1528
* 120 3125
= 3826 1
+ 77 1500
+ 125 1545
= 3829 1
+ 252 1500
+ 286 1545
= 3832 320
refl 3831
law 3834
subst 3833 1500 104 1550 3835
= 3829 1554
refl 3828
law 3838
subst 3837 77 252 1392 3839
subst 3830 3831 3797 3836 3840
spec 1521 98 2217
subst 3827 3828 3797 3841 3842
= 2376 121
refl 2354
law 3845
subst 3844 376 1528 3145 3846
subst 3824 3825 3797 3843 3847
refl 3821
law 3849
subst 3823 2354 3797 3848 3850
+ 1 2376
= 2377 3852
= 2340 1
* 74 3156
* 76 3158
= 3856 1
+ 75 1498
+ 230 1500
= 3859 1
+ 253 1498
+ 287 1500
= 3862 322
refl 3861
law 3864
subst 3863 1498 105 1506 3865
= 3859 1510
refl 3858
law 3868
subst 3867 75 253 1398 3869
subst 3860 3861 3796 3866 3870
spec 2254 96 2255
subst 3857 3858 3796 3871 3872
= 2340 77
refl 2353
law 3875
subst 3874 1106 3156 3178 3876
subst 3854 3855 3796 3873 3877
refl 2355
law 3879
subst 3853 2353 3796 3878 3880
subst 3795 3821 3798 3851 3881
subst 3795 3798 3691 3820 3882
refl 3792
law 3884
subst 3794 2355 3691 3883 3885
+ 1 2377
= 2378 3887
refl 2356
law 3889
subst 3888 101 1168 1428 3890
subst 3689 3792 3692 3886 3891
subst 3689 3692 3612 3791 3892
refl 2357
law 3894
subst 3688 2356 3612 3893 3895
subst 3609 3613 3214 3687 3896
refl 2372
law 3898
subst 3608 2357 3214 3897 3899
subst 2414 3497 3215 3606 3900
subst 2414 3215 265 3496 3901
subst 2414 265 2415 3207 3902
subst 2414 2415 2373 2427 3903
mp 2374 2405 3904
intro 3905
+ 46 2419
+ 2408 715
= 3907 3908
= 1 2410
subst 3910 80 87 119 2892
+ 2368 2366
refl 3912
law 3913
subst 3909 87 80 3911 3914
mp 2371 3906 3915
mp 2363 2364 3916
intro 3917
mp 2351 2352 3918
intro 3919
mp 2338 119 3920
intro 3921
gen 3922
mp 91 119 3923
intro 3924
dne 3925
mp 2323 119 3926
intro 3927
gen 3928
mp 94 119 3929
intro 3930
dne 3931
intro 3932
mp 117 2312 3933
intro 3934
gen 3935
gen 3936
gen 3937
gen 3938
gen 3939
gen 3940
gen 3941
gen 3942
intro 3943
+ 82 17
* 3945 5
= 3946 1
* 1 18
* 5 3945
= 3949 1
* 1 17
+ 3951 55
* 5 82
* 5 17
+ 3953 3954
= 3955 1
+ 61 55
* 82 5
+ 3958 3954
+ 3958 1
= 3959 3960
spec 57 1 119
spec 56 5 3962
refl 3957
law 3964
subst 3961 55 50 3963 3965
+ 1 3954
= 3955 3967
spec 56 17 3962
refl 3952
law 3970
subst 3968 3951 61 3969 3971
subst 3956 3957 68 3966 3972
* 5 371
+ 3953 50
= 3974 3975
spec 65 1 119
spec 64 17 3977
spec 3976 5 3978
subst 3950 3952 68 3973 3979
* 3945 1
* 1 3945
= 3981 3982
spec 57 18 119
spec 3983 1 3984
subst 3947 3948 68 3980 3985
gen 3986
gen 3987
gen 3988
mp 72 3944 3989
intro 3990
s 1
+ 5 3992
* 17 3993
* 17 3992
+ 60 3995
= 3994 3996
imp 63 3997
all 3998
+ 1 0
* 5 4000
* 5 0
+ 50 4002
= 4001 4003
ind 63
+ 5 0
* 17 4006
= 4007 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 4011 4012
* 17 0
= 1 4014
mul0 5
law 4016
refl 4002
law 4018
subst 4015 4002 0 4017 4019
refl 4010
law 4021
subst 4013 0 4002 4020 4022
= 1 4011
add0 50
law 4025
subst 4024 4010 50 4026 4022
subst 4009 4010 4003 4023 4027
= 4007 61
add0 1
law 4030
refl 4001
law 4032
subst 4029 4000 1 4031 4033
subst 4008 50 4003 4028 4034
mp 4004 4005 4035
+ 17 6
* 82 4037
= 4038 1
* 17 9
s 18
* 82 4041
= 4042 1
+ 59 17
* 82 18
+ 4045 82
= 4046 1
+ 62 17
* 82 17
+ 4049 3958
+ 4050 82
= 4051 1
+ 61 17
+ 60 4053
+ 3958 82
+ 4049 4055
+ 4049 1
= 4056 4057
* 82 6
= 1 4059
mulS 17 1
law 4061
refl 3995
law 4063
subst 4060 3995 4053 4062 4064
refl 4054
law 4066
subst 4058 4053 3995 4065 4067
+ 4050 1
+ 4049 3960
= 4069 4070
* 96 82
+ 4072 5
+ 4073 1
+ 4072 8
= 4074 4075
all 4076
spec 23 60 119
spec 4077 61 4078
spec 4071 17 4079
subst 4052 4054 3996 4068 4080
= 4046 2877
refl 4044
law 4083
subst 4082 59 62 119 4084
subst 4047 4048 3996 4081 4085
mulS 17 8
law 4087
subst 4043 4044 3996 4086 4088
= 4038 1103
addS 5 1
law 4091
refl 3994
law 4093
subst 4090 3993 9 4092 4094
subst 4039 4040 3996 4089 4095
intro 4096
gen 4097
mp 3999 4036 4098
gen 4099
gen 4100
mp 66 3991 4101
intro 4102
* 5 3992
* 3992 5
= 4104 4105
imp 56 4106
all 4107
= 715 42
ind 56
= 4002 1
* 0 5
= 1 4112
spec 43 1 119
refl 42
law 4115
subst 4113 42 0 4114 4116
mul0 1
law 4118
subst 4111 0 42 4117 4119
mp 4109 4110 4120
* 17 6
= 4122 1
+ 50 5
+ 60 17
= 4125 1
+ 55 5
* 6 17
= 1 4128
spec 53 1 119
spec 52 5 4130
refl 4105
law 4132
subst 4129 4105 4127 4131 4133
+ 1 17
= 4125 4135
refl 4124
law 4137
subst 4136 50 55 119 4138
subst 4126 4127 4105 4134 4139
mulS 5 1
law 4141
subst 4123 4124 4105 4140 4142
intro 4143
gen 4144
mp 4108 4121 4145
gen 4146
mp 58 4103 4147
intro 4148
* 6 3992
+ 4104 3992
= 4150 4151
imp 52 4152
all 4153
* 3992 0
+ 715 0
= 4155 4156
ind 52
* 6 0
= 4159 1
= 0 1
+ 4002 0
= 1 4162
add0 715
law 4164
refl 4156
law 4166
subst 4163 4156 715 4165 4167
= 1 4002
refl 715
law 4170
subst 4169 715 0 4119 4171
subst 4161 715 4156 4168 4172
mul0 3992
law 4174
subst 4160 0 4156 4173 4175
mp 4157 4158 4176
s 17
* 4178 6
= 4179 1
+ 49 6
* 4178 5
+ 4182 4178
= 4183 1
+ 51 6
+ 60 5
+ 4186 4178
= 4187 1
+ 51 5
s 4189
+ 4186 17
s 4191
= 4192 1
+ 4124 1
s 4194
+ 4125 5
s 4196
= 4197 1
+ 4124 3992
+ 4125 6
+ 1 6
= 4200 4201
= 1 4122
refl 4104
law 4204
subst 4203 4104 4124 4142 4205
refl 4199
law 4207
subst 4202 4124 4104 4206 4208
= 1 4200
addS 4124 1
law 4211
subst 4210 4199 4195 4212 4208
subst 4198 4199 4151 4209 4213
= 4192 3992
+ 4186 1
+ 4012 5
= 4216 4217
+ 4049 5
+ 4219 1
+ 4057 5
= 4220 4221
all 4222
spec 29 50 119
spec 4223 1 4224
spec 4218 5 4225
refl 4190
law 4227
subst 4215 4189 4194 4226 4228
subst 4193 4195 4151 4214 4229
addS 51 5
law 4231
subst 4188 4190 4151 4230 4232
+ 1 4178
= 4183 4234
refl 4181
law 4236
subst 4235 49 51 119 4237
subst 4184 4185 4151 4233 4238
mulS 6 1
law 4240
subst 4180 4181 4151 4239 4241
intro 4242
gen 4243
mp 4154 4177 4244
gen 4245
mp 54 4149 4246
intro 4247
* 5 45
= 4249 1
+ 715 1
+ 4002 5
= 4252 1
spec 3 1 119
= 4252 13
refl 4251
law 4256
subst 4255 715 0 4119 4257
subst 4253 2 1 4254 4258
mulS 1 0
law 4260
subst 4250 4251 1 4259 4261
gen 4262
mp 48 4248 4263
intro 4264
* 0 3992
= 4266 0
imp 43 4267
all 4268
* 0 0
= 4270 0
ind 43
mul0 0
law 4273
mp 4271 4272 4274
* 0 6
= 4276 1
+ 42 0
+ 4112 0
= 4279 1
add0 42
law 4281
subst 4280 42 0 119 4282
mulS 0 1
law 4284
subst 4277 4278 0 4283 4285
intro 4286
gen 4287
mp 4269 4275 4288
mp 44 4265 4289
intro 4290
+ 17 3992
= 4292 3993
imp 4293 37
imp 38 4294
all 4295
= 4006 4000
= 5 1
imp 4297 4298
ind 38
= 17 1
+ 17 0
= 4302 1
subst 4303 4000 1 4031 119
= 1 4302
add0 5
law 4306
refl 4006
law 4308
subst 4305 4006 5 4307 4309
subst 4301 4006 1 4304 4310
intro 4311
mp 4299 4300 4312
s 25
= 4314 9
inj 25 8
law 4316
+ 82 5
s 4318
= 4319 1
+ 82 6
= 4321 1
subst 4322 3993 9 4092 119
= 1 4321
addS 17 1
law 4325
refl 4292
law 4327
subst 4324 4292 4314 4326 4328
subst 4320 4292 9 4323 4329
mp 4315 4317 4330
mp 36 119 4331
intro 4332
intro 4333
gen 4334
mp 4296 4313 4335
gen 4336
gen 4337
mp 41 4291 4338
intro 4339
+ 82 18
= 4341 1
+ 3945 5
= 4343 1
+ 5 17
+ 4345 1
+ 17 82
+ 4347 1
+ 17 371
= 4348 4349
+ 4318 1
+ 82 8
= 4351 4352
all 4353
spec 23 5 119
spec 4354 17 4355
spec 4350 1 4356
= 4343 13
spec 2878 5 2879
refl 19
law 4360
subst 4358 18 4345 4359 4361
subst 4344 4346 31 4357 4362
= 1 4343
+ 3945 1
+ 82 25
= 4365 4366
spec 1374 5 1375
spec 4367 1 4368
subst 4364 19 20 4369 4361
subst 4342 19 31 4363 4370
gen 4371
gen 4372
gen 4373
mp 35 4340 4374
intro 4375
+ 17 13
+ 4318 17
= 1 4378
spec 1374 1 1375
spec 4353 5 4380
refl 26
law 4382
subst 4379 26 4377 4381 4383
= 4341 371
= 25 4135
spec 15 5 119
spec 4386 1 4387
refl 20
law 4389
subst 4385 8 13 4388 4390
subst 4342 4377 26 4384 4391
subst 4344 20 26 4392 4369
gen 4393
gen 4394
gen 4395
mp 30 4376 4396
intro 4397
+ 18 3992
+ 17 3993
= 4399 4400
imp 21 4401
all 4402
+ 8 0
+ 5 4000
= 4404 4405
ind 21
+ 18 0
= 4408 1
= 18 25
= 1 4006
refl 4000
law 4412
subst 4411 4000 1 4031 4413
refl 8
law 4415
subst 4410 1 4000 4414 4416
add0 8
law 4418
subst 4409 8 4405 4417 4419
mp 4406 4407 4420
+ 3945 6
= 4422 1
s 19
s 4343
= 4425 1
s 20
s 4341
= 4428 1
+ 17 9
+ 82 4041
= 4431 371
= 1 4037
refl 3993
law 4434
subst 4433 3993 9 4092 4435
refl 4430
law 4437
subst 4432 9 3993 4436 4438
= 1 4431
addS 17 8
law 4441
subst 4440 4430 4427 4442 4438
subst 4429 4430 4400 4439 4443
= 4425 3992
refl 4424
law 4446
subst 4445 19 20 119 4447
subst 4426 4427 4400 4444 4448
addS 18 1
law 4450
subst 4423 4424 4400 4449 4451
intro 4452
gen 4453
mp 4403 4421 4454
gen 4455
gen 4456
mp 24 4398 4457
intro 4458
+ 3992 5
= 3993 4460
imp 14 4461
all 4462
= 4000 2
ind 14
= 4006 1
+ 0 5
= 1 4467
refl 2
law 4469
subst 4468 2 1 4254 4470
subst 4466 1 2 4471 4031
mp 4464 4465 4472
= 4037 1
= 4041 1
s 13
+ 6 17
= 1 4477
spec 11 1 119
spec 10 5 4479
refl 4460
law 4481
subst 4478 4460 4476 4480 4482
= 4041 3992
refl 9
law 4485
subst 4484 8 13 119 4486
subst 4475 4476 4460 4483 4487
subst 4474 9 4460 4488 4092
intro 4489
gen 4490
mp 4463 4473 4491
gen 4492
mp 16 4459 4493
intro 4494
+ 6 3992
s 3993
= 4496 4497
imp 10 4498
all 4499
+ 3992 0
s 4000
= 4501 4502
ind 10
+ 6 0
= 4505 1
= 6 3992
refl 3992
law 4508
subst 4507 1 4000 4414 4509
add0 3992
law 4511
subst 4506 3992 4502 4510 4512
mp 4503 4504 4513
+ 4178 6
= 4515 1
s 7
+ 4178 5
s 4518
= 4519 1
s 9
s 4041
= 4522 3992
refl 4521
law 4524
subst 4523 9 3993 4436 4525
= 4519 3992
refl 4517
law 4528
subst 4527 7 9 119 4529
subst 4520 4521 4497 4526 4530
addS 6 1
law 4532
subst 4516 4517 4497 4531 4533
intro 4534
gen 4535
mp 4500 4514 4536
gen 4537
mp 12 4495 4538
intro 4539
+ 0 3992
= 4541 3992
imp 3 4542
all 4543
+ 0 0
= 4545 0
ind 3
add0 0
law 4548
mp 4546 4547 4549
+ 0 6
= 4551 1
s 2
s 4467
= 4554 3992
refl 4553
law 4556
subst 4555 2 1 119 4557
addS 0 1
law 4559
subst 4552 4553 3992 4558 4560
intro 4561
gen 4562
mp 4544 4550 4563
mp 4 4540 4564"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + ((((n5 * n0) + (n4 * n1)) + n7) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((((n4 * n0) + (n5 * n1)) + n6) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + ((((n5 * n0) + (n4 * n1)) + n7) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((((n4 * n0) + (n5 * n1)) + n6) + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False)) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + ((((n5 * n0) + (n4 * n1)) + n7) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((((n4 * n0) + (n5 * n1)) + n6) + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n7 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n6 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n2 + ((((n5 * n0) + (n4 * n1)) + n7) + ((n1 * n8) + (n0 * n9)))) = (n3 + ((((n4 * n0) + (n5 * n1)) + n6) + ((n0 * n8) + (n1 * n9))))))))))))))))) :=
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
