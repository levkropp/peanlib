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
* 26 0
v n2
* 28 11
+ 27 29
* 28 12
* 26 1
+ 31 32
* 28 5
* 26 2
+ 34 35
* 36 3
* 26 5
* 28 2
+ 38 39
* 40 6
+ 37 41
+ 33 42
+ 30 43
* 28 0
* 26 11
+ 45 46
* 26 12
* 28 1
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
* 76 77
v n3
* 100 75
+ 99 101
* 100 84
* 76 85
+ 103 104
v n10
* 100 106
* 76 79
+ 107 108
* 109 5
* 76 106
* 100 79
+ 111 112
* 113 1
+ 110 114
+ 105 115
+ 102 116
* 100 77
* 76 75
+ 118 119
* 76 84
* 100 85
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
* 85 79
+ 136 99
* 85 84
+ 119 138
v n11
* 76 140
* 85 106
+ 141 142
* 143 5
* 85 140
+ 145 111
* 146 1
+ 144 147
+ 139 148
+ 137 149
* 85 77
+ 108 151
* 85 75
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
* 17 84
+ 101 180
* 17 85
* 100 76
+ 182 183
* 17 79
+ 185 118
* 186 5
* 17 77
+ 112 188
* 189 1
+ 187 190
+ 184 191
+ 181 192
* 17 75
+ 194 103
* 17 76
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
* 106 17
+ 241 86
+ 84 242
+ 75 243
* 244 76
* 79 17
* 106 5
+ 246 247
+ 85 248
+ 77 249
* 250 100
+ 245 251
+ 217 252
= 253 1
+ 202 207
+ 221 252
= 222 256
* 250 76
* 244 100
+ 258 259
= 1 260
refl 207
law 262
subst 261 207 210 98 263
refl 213
law 265
subst 257 210 207 264 266
* 1 188
* 1 185
* 1 118
* 1 112
* 5 188
* 5 185
* 5 118
* 5 112
+ 103 101
+ 122 276
+ 183 277
+ 194 278
+ 180 279
+ 182 280
+ 196 281
+ 275 282
+ 274 283
+ 273 284
+ 272 285
+ 271 286
+ 270 287
+ 269 288
+ 268 289
+ 221 260
= 1 291
= 291 1
+ 122 103
+ 194 294
+ 196 295
+ 275 296
+ 272 297
+ 270 298
+ 269 299
+ 183 101
+ 180 301
+ 182 302
+ 274 303
+ 273 304
+ 271 305
+ 268 306
+ 300 307
* 5 107
* 5 108
* 17 112
* 17 111
+ 121 119
+ 118 313
+ 122 314
+ 312 315
+ 311 316
+ 310 317
+ 309 318
* 5 111
* 17 107
* 17 108
+ 104 99
+ 101 323
+ 103 324
+ 322 325
+ 321 326
+ 320 327
+ 275 328
+ 319 329
= 330 1
+ 268 288
+ 269 332
+ 275 1
+ 309 334
+ 309 1
+ 275 336
= 335 337
* 17 141
+ 339 8
+ 339 1
+ 5 341
= 340 342
all 343
spec 34 269 98
spec 344 268 345
spec 338 288 346
+ 299 307
+ 269 348
+ 318 329
+ 309 350
= 351 336
= 350 1
+ 268 287
+ 270 354
+ 310 334
+ 310 1
+ 275 357
= 356 358
* 17 142
+ 360 8
+ 360 1
+ 5 362
= 361 363
all 364
spec 34 270 98
spec 365 268 366
spec 359 287 367
+ 298 307
+ 270 369
+ 317 329
+ 310 371
= 372 357
= 371 1
+ 271 285
+ 268 375
+ 272 376
+ 119 99
+ 121 378
+ 104 379
+ 118 380
+ 101 381
+ 103 382
+ 122 383
+ 312 384
+ 322 385
+ 321 386
+ 320 387
+ 275 388
+ 311 389
= 390 1
+ 272 375
+ 268 392
+ 311 388
+ 275 394
= 395 334
+ 320 1
+ 311 397
+ 311 1
+ 320 399
= 398 400
* 100 111
+ 402 8
+ 402 1
+ 5 404
= 403 405
all 406
spec 34 272 98
spec 407 271 408
spec 401 285 409
refl 393
law 411
subst 396 392 287 410 412
+ 311 334
+ 275 399
= 414 415
spec 407 268 408
spec 416 375 417
subst 391 393 354 413 418
+ 297 307
+ 272 420
+ 316 329
+ 311 422
= 423 399
= 422 1
+ 274 282
+ 273 426
+ 271 427
+ 268 428
+ 275 429
+ 322 384
+ 321 431
+ 320 432
+ 275 433
+ 312 434
= 435 1
+ 275 428
+ 268 437
+ 312 433
+ 275 439
= 440 334
= 439 1
+ 275 427
+ 271 443
+ 312 432
+ 320 445
= 446 397
= 445 1
+ 275 426
+ 273 449
+ 312 431
+ 321 451
+ 321 1
= 452 453
+ 322 1
+ 312 455
+ 312 1
+ 322 457
= 456 458
* 100 145
+ 460 8
+ 460 1
+ 5 462
= 461 463
all 464
spec 34 275 98
spec 465 274 466
spec 459 282 467
refl 450
law 469
subst 454 449 284 468 470
+ 312 453
+ 321 457
= 472 473
spec 465 273 466
spec 474 426 475
subst 448 450 285 471 476
refl 444
law 478
subst 447 443 285 477 479
+ 312 397
+ 320 457
= 481 482
spec 465 271 466
spec 483 427 484
subst 442 444 375 480 485
refl 438
law 487
subst 441 437 375 486 488
+ 312 334
+ 275 457
= 490 491
spec 465 268 466
spec 492 428 493
subst 436 438 376 489 494
+ 296 307
+ 275 496
+ 315 329
+ 312 498
= 499 457
= 498 1
+ 274 281
+ 273 502
+ 271 503
+ 268 504
+ 196 505
+ 322 383
+ 321 507
+ 320 508
+ 275 509
+ 122 510
= 511 1
+ 196 504
+ 268 513
+ 122 509
+ 275 515
= 516 334
= 515 1
+ 196 503
+ 271 519
+ 122 508
+ 320 521
= 522 397
= 521 1
+ 196 502
+ 273 525
+ 122 507
+ 321 527
= 528 453
+ 122 455
+ 122 1
+ 322 531
= 530 532
+ 121 8
+ 121 1
+ 5 535
= 534 536
all 537
spec 34 196 98
spec 538 274 539
spec 533 281 540
refl 526
law 542
subst 529 525 426 541 543
+ 122 453
+ 321 531
= 545 546
spec 538 273 539
spec 547 502 548
subst 524 526 427 544 549
refl 520
law 551
subst 523 519 427 550 552
+ 122 397
+ 320 531
= 554 555
spec 538 271 539
spec 556 503 557
subst 518 520 428 553 558
refl 514
law 560
subst 517 513 428 559 561
+ 122 334
+ 275 531
= 563 564
spec 538 268 539
spec 565 504 566
subst 512 514 429 562 567
+ 295 307
+ 196 569
+ 314 329
+ 122 571
= 572 531
= 571 1
+ 180 278
+ 182 575
+ 274 576
+ 273 577
+ 271 578
+ 268 579
+ 194 580
+ 101 380
+ 103 582
+ 322 583
+ 321 584
+ 320 585
+ 275 586
+ 118 587
= 588 1
+ 194 579
+ 268 590
+ 118 586
+ 275 592
= 593 334
= 592 1
+ 194 578
+ 271 596
+ 118 585
+ 320 598
= 599 397
= 598 1
+ 194 577
+ 273 602
+ 118 584
+ 321 604
= 605 453
= 604 1
+ 194 576
+ 274 608
+ 118 583
+ 322 610
= 611 455
= 610 1
+ 194 575
+ 182 614
+ 118 582
+ 103 616
+ 103 1
= 617 618
+ 101 1
+ 118 620
+ 118 1
+ 101 622
= 621 623
+ 108 8
+ 108 1
+ 5 626
= 625 627
all 628
spec 34 194 98
spec 629 180 630
spec 624 278 631
refl 615
law 633
subst 619 614 280 632 634
+ 118 618
+ 103 622
= 636 637
spec 629 182 630
spec 638 575 639
subst 613 615 281 635 640
refl 609
law 642
subst 612 608 281 641 643
+ 118 455
+ 322 622
= 645 646
spec 629 274 630
spec 647 576 648
subst 607 609 502 644 649
refl 603
law 651
subst 606 602 502 650 652
+ 118 453
+ 321 622
= 654 655
spec 629 273 630
spec 656 577 657
subst 601 603 503 653 658
refl 597
law 660
subst 600 596 503 659 661
+ 118 397
+ 320 622
= 663 664
spec 629 271 630
spec 665 578 666
subst 595 597 504 662 667
refl 591
law 669
subst 594 590 504 668 670
+ 118 334
+ 275 622
= 672 673
spec 629 268 630
spec 674 579 675
subst 589 591 505 671 676
+ 294 307
+ 194 678
+ 313 329
+ 118 680
= 681 622
= 680 1
+ 183 276
+ 180 684
+ 182 685
+ 274 686
+ 273 687
+ 271 688
+ 268 689
+ 122 690
+ 104 378
+ 101 692
+ 103 693
+ 322 694
+ 321 695
+ 320 696
+ 275 697
+ 121 698
= 699 1
+ 122 689
+ 268 701
+ 121 697
+ 275 703
= 704 334
= 703 1
+ 122 688
+ 271 707
+ 121 696
+ 320 709
= 710 397
= 709 1
+ 122 687
+ 273 713
+ 121 695
+ 321 715
= 716 453
= 715 1
+ 122 686
+ 274 719
+ 121 694
+ 322 721
= 722 455
= 721 1
+ 122 685
+ 182 725
+ 121 693
+ 103 727
= 728 618
= 727 1
+ 122 684
+ 180 731
+ 121 692
+ 101 733
= 734 620
+ 104 1
+ 121 736
+ 104 535
= 737 738
+ 153 8
+ 153 1
+ 5 741
= 740 742
all 743
spec 34 122 98
spec 744 183 745
spec 739 276 746
refl 732
law 748
subst 735 731 278 747 749
+ 121 620
+ 101 535
= 751 752
spec 744 180 745
spec 753 684 754
subst 730 732 575 750 755
refl 726
law 757
subst 729 725 575 756 758
+ 121 618
+ 103 535
= 760 761
spec 744 182 745
spec 762 685 763
subst 724 726 576 759 764
refl 720
law 766
subst 723 719 576 765 767
+ 121 455
+ 322 535
= 769 770
spec 744 274 745
spec 771 686 772
subst 718 720 577 768 773
refl 714
law 775
subst 717 713 577 774 776
+ 121 453
+ 321 535
= 778 779
spec 744 273 745
spec 780 687 781
subst 712 714 578 777 782
refl 708
law 784
subst 711 707 578 783 785
+ 121 397
+ 320 535
= 787 788
spec 744 271 745
spec 789 688 790
subst 706 708 579 786 791
refl 702
law 793
subst 705 701 579 792 794
+ 121 334
+ 275 535
= 796 797
spec 744 268 745
spec 798 689 799
subst 700 702 580 795 800
+ 103 307
+ 122 802
+ 119 329
+ 121 804
= 805 535
= 804 1
+ 103 306
+ 268 808
+ 119 328
+ 275 810
= 811 334
= 810 1
+ 103 305
+ 271 814
+ 119 327
+ 320 816
= 817 397
= 816 1
+ 103 304
+ 273 820
+ 119 326
+ 321 822
= 823 453
= 822 1
+ 103 303
+ 274 826
+ 119 325
+ 322 828
= 829 455
= 828 1
+ 103 302
+ 182 832
+ 119 324
+ 103 834
= 835 618
= 834 1
+ 103 301
+ 180 838
+ 119 323
+ 101 840
= 841 620
+ 119 736
+ 119 1
+ 104 844
= 843 845
+ 151 8
+ 151 1
+ 5 848
= 847 849
all 850
spec 34 103 98
spec 851 183 852
spec 846 101 853
refl 839
law 855
subst 842 838 684 854 856
+ 119 620
+ 101 844
= 858 859
spec 851 180 852
spec 860 301 861
subst 837 839 685 857 862
refl 833
law 864
subst 836 832 685 863 865
+ 119 618
+ 103 844
= 867 868
spec 851 182 852
spec 869 302 870
subst 831 833 686 866 871
refl 827
law 873
subst 830 826 686 872 874
+ 119 455
+ 322 844
= 876 877
spec 851 274 852
spec 878 303 879
subst 825 827 687 875 880
refl 821
law 882
subst 824 820 687 881 883
+ 119 453
+ 321 844
= 885 886
spec 851 273 852
spec 887 304 888
subst 819 821 688 884 889
refl 815
law 891
subst 818 814 688 890 892
+ 119 397
+ 320 844
= 894 895
spec 851 271 852
spec 896 305 897
subst 813 815 689 893 898
refl 809
law 900
subst 812 808 689 899 901
+ 119 334
+ 275 844
= 903 904
spec 851 268 852
spec 905 306 906
subst 807 809 690 902 907
refl 803
law 909
subst 806 802 690 908 910
+ 313 1
+ 121 844
= 912 913
+ 153 5
+ 915 1
= 916 740
all 917
spec 23 122 98
spec 918 103 919
spec 914 307 920
subst 683 803 691 911 921
subst 683 691 580 801 922
refl 679
law 924
subst 682 678 580 923 925
+ 314 1
+ 118 912
= 927 928
+ 108 5
+ 930 1
= 931 625
all 932
spec 23 194 98
spec 933 294 934
spec 929 307 935
subst 574 679 581 926 936
subst 574 581 505 677 937
refl 570
law 939
subst 573 569 505 938 940
+ 315 1
+ 122 927
= 942 943
+ 121 5
+ 945 1
= 946 534
all 947
spec 23 196 98
spec 948 295 949
spec 944 307 950
subst 501 570 506 941 951
subst 501 506 429 568 952
refl 497
law 954
subst 500 496 429 953 955
+ 316 1
+ 312 942
= 957 958
+ 460 5
+ 960 1
= 961 461
all 962
spec 23 275 98
spec 963 296 964
spec 959 307 965
subst 425 497 430 956 966
subst 425 430 376 495 967
refl 421
law 969
subst 424 420 376 968 970
+ 317 1
+ 311 957
= 972 973
+ 402 5
+ 975 1
= 976 403
all 977
spec 23 272 98
spec 978 297 979
spec 974 307 980
subst 374 421 377 971 981
subst 374 377 354 419 982
refl 370
law 984
subst 373 369 354 983 985
+ 318 1
+ 310 972
= 987 988
+ 360 5
+ 990 1
= 991 361
all 992
spec 23 270 98
spec 993 298 994
spec 989 307 995
subst 353 370 355 986 996
subst 353 355 332 368 997
refl 349
law 999
subst 352 348 332 998 1000
+ 319 1
+ 309 987
= 1002 1003
+ 339 5
+ 1005 1
= 1006 340
all 1007
spec 23 269 98
spec 1008 299 1009
spec 1004 307 1010
subst 331 349 333 1001 1011
subst 331 333 290 347 1012
+ 300 207
+ 319 260
= 1015 1002
= 260 1
+ 274 301
+ 271 1018
+ 182 180
+ 273 1020
+ 268 1021
+ 1019 1022
+ 322 323
+ 320 1024
+ 321 276
+ 275 1026
+ 1025 1027
= 1028 1
+ 268 305
+ 271 1030
+ 320 334
+ 275 397
= 1032 1033
* 17 145
+ 1035 8
+ 1035 1
+ 5 1037
= 1036 1038
all 1039
spec 34 271 98
spec 1040 268 1041
spec 1034 305 1042
+ 1018 1022
+ 271 1044
+ 1024 1027
+ 320 1046
= 1047 397
= 1046 1
+ 273 303
+ 268 1050
+ 274 1051
+ 321 325
+ 275 1053
+ 322 1054
= 1055 1
+ 274 1050
+ 268 1057
+ 322 1053
+ 275 1059
= 1060 334
+ 322 453
+ 321 455
= 1062 1063
* 100 142
+ 1065 8
+ 1065 1
+ 5 1067
= 1066 1068
all 1069
spec 34 274 98
spec 1070 273 1071
spec 1064 303 1072
refl 1058
law 1074
subst 1061 1057 305 1073 1075
+ 322 334
+ 275 455
= 1077 1078
spec 1070 268 1071
spec 1079 1050 1080
subst 1056 1058 1030 1076 1081
+ 301 1022
+ 274 1083
+ 323 1027
+ 322 1085
= 1086 455
= 1085 1
+ 180 101
+ 182 1089
+ 273 1090
+ 268 1091
+ 183 1092
+ 101 99
+ 103 1094
+ 321 1095
+ 275 1096
+ 104 1097
= 1098 1
+ 183 1091
+ 268 1100
+ 104 1096
+ 275 1102
= 1103 334
= 1102 1
+ 183 1090
+ 273 1106
+ 104 1095
+ 321 1108
= 1109 453
= 1108 1
+ 183 1089
+ 182 1112
+ 104 1094
+ 103 1114
= 1115 618
+ 104 620
+ 101 736
= 1117 1118
+ 138 8
+ 138 1
+ 5 1121
= 1120 1122
all 1123
spec 34 183 98
spec 1124 180 1125
spec 1119 101 1126
refl 1113
law 1128
subst 1116 1112 302 1127 1129
+ 104 618
+ 103 736
= 1131 1132
spec 1124 182 1125
spec 1133 1089 1134
subst 1111 1113 303 1130 1135
refl 1107
law 1137
subst 1110 1106 303 1136 1138
+ 104 453
+ 321 736
= 1140 1141
spec 1124 273 1125
spec 1142 1090 1143
subst 1105 1107 1050 1139 1144
refl 1101
law 1146
subst 1104 1100 1050 1145 1147
+ 104 334
+ 275 736
= 1149 1150
spec 1124 268 1125
spec 1151 1091 1152
subst 1099 1101 1051 1148 1153
+ 101 1022
+ 183 1155
+ 99 1027
+ 104 1157
= 1158 736
= 1157 1
+ 101 1021
+ 268 1161
+ 99 1026
+ 275 1163
= 1164 334
= 1163 1
+ 101 1020
+ 273 1167
+ 99 276
+ 321 1169
= 1170 453
= 1169 1
+ 182 181
+ 103 102
= 1174 618
+ 99 1
+ 1 99
= 1176 1177
spec 15 101 98
spec 1178 180 1179
refl 1173
law 1181
subst 1175 181 1089 1180 1182
+ 99 618
+ 103 1176
= 1184 1185
+ 136 8
+ 136 1
+ 5 1188
= 1187 1189
all 1190
spec 34 101 98
spec 1191 182 1192
spec 1186 180 1193
subst 1172 1173 1090 1183 1194
refl 1168
law 1196
subst 1171 1167 1090 1195 1197
+ 99 453
+ 321 1176
= 1199 1200
spec 1191 273 1192
spec 1201 1020 1202
subst 1166 1168 1091 1198 1203
refl 1162
law 1205
subst 1165 1161 1091 1204 1206
+ 99 334
+ 275 1176
= 1208 1209
spec 1191 268 1192
spec 1210 1021 1211
subst 1160 1162 1092 1207 1212
refl 1156
law 1214
subst 1159 1155 1092 1213 1215
+ 323 1
+ 104 1176
= 1217 1218
+ 138 5
+ 1220 1
= 1221 1120
all 1222
spec 23 183 98
spec 1223 101 1224
spec 1219 1022 1225
subst 1088 1156 1093 1216 1226
subst 1088 1093 1051 1154 1227
refl 1084
law 1229
subst 1087 1083 1051 1228 1230
+ 1024 1
+ 322 1217
= 1232 1233
+ 1065 5
+ 1235 1
= 1236 1066
all 1237
spec 23 274 98
spec 1238 301 1239
spec 1234 1022 1240
subst 1049 1084 1052 1231 1241
subst 1049 1052 1030 1082 1242
refl 1045
law 1244
subst 1048 1044 1030 1243 1245
+ 1025 1
+ 320 1232
= 1247 1248
+ 1035 5
+ 1250 1
= 1251 1036
all 1252
spec 23 271 98
spec 1253 1018 1254
spec 1249 1022 1255
subst 1029 1045 1031 1246 1256
subst 1029 1031 307 1043 1257
+ 1019 206
+ 1025 259
= 1260 1247
= 259 1
* 1 77
* 5 79
+ 85 84
+ 1264 1265
+ 1263 1266
* 1267 17
* 17 106
+ 84 75
+ 1269 1270
+ 1264 1271
* 1272 100
= 1273 1
* 1263 17
* 1266 17
+ 1275 1276
* 1264 100
* 1271 100
+ 1278 1279
= 1280 1
+ 268 1276
+ 275 1279
= 1283 334
= 1279 1
* 1264 17
* 1265 17
+ 1286 1287
* 1269 100
* 1270 100
+ 1289 1290
= 1291 1
+ 273 1287
+ 321 1290
= 1294 453
= 1290 1
* 85 17
* 84 17
+ 1297 1298
* 84 100
* 75 100
+ 1300 1301
= 1302 1
+ 182 1298
+ 103 1301
= 1305 618
* 75 1
* 1 75
= 1307 1308
spec 53 84 98
spec 1309 17 1310
refl 1304
law 1312
subst 1306 1298 180 1311 1313
+ 1 1301
= 1302 1315
* 84 1
* 1 84
= 1317 1318
spec 53 85 98
spec 1319 17 1320
refl 1299
law 1322
subst 1316 1297 182 1321 1323
subst 1303 1304 1020 1314 1324
* 1270 1
+ 1317 1307
= 1326 1327
+ 75 5
* 1329 1
+ 1307 46
= 1330 1331
all 1332
spec 67 85 98
spec 1333 84 1334
spec 1328 17 1335
subst 1296 1299 1020 1325 1336
refl 1293
law 1338
subst 1295 1287 1020 1337 1339
+ 1 1290
= 1291 1341
= 1289 1
* 5 246
* 106 100
* 17 1345
= 1346 57
* 106 1
* 1 106
= 1348 1349
spec 53 79 98
spec 1350 17 1351
refl 1344
law 1353
subst 1347 246 185 1352 1354
* 1269 1
* 17 1348
= 1356 1357
* 100 5
* 1359 1
* 100 46
= 1360 1361
all 1362
spec 73 5 98
spec 1363 79 1364
spec 1358 17 1365
subst 1343 1344 273 1355 1366
refl 1288
law 1368
subst 1342 1286 273 1367 1369
subst 1292 1293 1021 1340 1370
* 1271 1
+ 1356 1326
= 1372 1373
* 100 140
+ 1375 5
* 1376 1
* 1375 1
+ 1378 46
= 1377 1379
all 1380
spec 67 1264 98
spec 1381 1265 1382
spec 1374 17 1383
subst 1285 1288 1021 1371 1384
refl 1282
law 1386
subst 1284 1276 1021 1385 1387
+ 1 1279
= 1280 1389
= 1278 1
* 77 17
* 1 1392
* 79 100
* 5 1394
= 1395 46
* 1 79
= 80 1397
spec 53 77 98
spec 1398 17 1399
refl 1393
law 1401
subst 1396 1392 188 1400 1402
* 1264 1
* 5 80
= 1404 1405
spec 73 1 98
spec 72 77 1407
spec 1406 17 1408
subst 1391 1393 268 1403 1409
refl 1277
law 1411
subst 1390 1275 268 1410 1412
subst 1281 1282 1022 1388 1413
* 1272 1
+ 1404 1372
= 1415 1416
+ 1269 5
* 1418 1
+ 1356 46
= 1419 1420
all 1421
spec 67 1263 98
spec 1422 1266 1423
spec 1417 17 1424
subst 1274 1277 1022 1414 1425
* 1 100
= 259 1427
= 244 1
+ 1264 85
+ 1263 1430
+ 84 1431
+ 1269 84
+ 1264 1433
+ 75 1434
= 1435 1
+ 84 1430
+ 1263 1437
+ 75 1433
+ 1264 1439
+ 1264 1
= 1440 1441
= 1439 1
+ 84 85
+ 1264 1444
+ 75 84
+ 1269 1446
+ 1269 1
= 1447 1448
+ 75 1
+ 1 75
= 1450 1451
spec 15 84 98
spec 1452 85 1453
refl 1445
law 1455
subst 1449 1444 1265 1454 1456
+ 75 1448
+ 1269 1450
= 1458 1459
+ 77 8
+ 77 1
+ 5 1462
= 1461 1463
all 1464
spec 34 84 98
spec 1465 1264 1466
spec 1460 85 1467
subst 1443 1445 1266 1457 1468
refl 1438
law 1470
subst 1442 1437 1266 1469 1471
+ 75 1441
+ 1264 1450
= 1473 1474
spec 1465 1263 1466
spec 1475 1430 1476
subst 1436 1438 1267 1472 1477
= 244 1450
= 243 1
+ 1263 1264
+ 85 1481
+ 1264 1269
+ 84 1483
= 1484 1
+ 85 1264
+ 1263 1486
+ 84 1269
+ 1264 1488
= 1489 1441
+ 84 1
+ 1 84
= 1491 1492
spec 15 85 98
spec 1493 1264 1494
refl 1487
law 1496
subst 1490 1486 1430 1495 1497
+ 84 1441
+ 1264 1491
= 1499 1500
+ 75 8
+ 5 1450
= 1502 1503
all 1504
spec 34 85 98
spec 1505 1263 1506
spec 1501 1264 1507
subst 1485 1487 1431 1498 1508
= 243 1491
= 242 1
+ 1264 1263
+ 1 1269
= 1448 1513
spec 15 1264 98
spec 1514 1263 1515
+ 1264 87
+ 1269 86
= 1518 1448
spec 1398 1 1399
refl 1517
law 1521
subst 1519 87 1263 1520 1522
+ 1 86
= 242 1524
spec 1350 5 1351
refl 88
law 1527
subst 1525 86 1264 1526 1528
subst 1511 1517 1512 1523 1529
subst 1511 1512 1481 1516 1530
refl 89
law 1532
subst 1510 88 1481 1531 1533
subst 1480 1482 1431 1509 1534
refl 90
law 1536
subst 1479 89 1431 1535 1537
subst 1429 1432 1267 1478 1538
refl 206
law 1540
subst 1428 90 1267 1539 1541
subst 1262 1268 1022 1426 1542
refl 1259
law 1544
subst 1261 206 1022 1543 1545
+ 1 259
= 260 1547
= 258 1
* 5 77
+ 76 75
+ 1550 1551
+ 1397 1552
* 1553 100
* 5 106
+ 85 77
+ 185 1556
+ 1555 1557
* 1558 76
= 1559 1
* 1397 100
* 1552 100
+ 1561 1562
* 1555 76
* 1557 76
+ 1564 1565
= 1566 1
+ 271 1562
+ 320 1565
= 1569 397
= 1565 1
* 1550 100
* 1551 100
+ 1572 1573
* 185 76
* 1556 76
+ 1575 1576
= 1577 1
+ 274 1573
+ 322 1576
= 1580 455
= 1576 1
* 76 100
+ 1583 1301
* 85 76
* 77 76
+ 1585 1586
= 1587 1
+ 183 1301
+ 104 1586
= 1590 736
= 87 1263
spec 53 75 98
spec 1592 100 1593
refl 1589
law 1595
subst 1591 1301 101 1594 1596
+ 1 1586
= 1587 1598
* 85 1
* 1 85
= 1600 1601
spec 53 76 98
spec 1602 100 1603
refl 1584
law 1605
subst 1599 1583 183 1604 1606
subst 1588 1589 301 1597 1607
* 1556 1
+ 1600 87
= 1609 1610
+ 84 5
* 1612 1
+ 1317 46
= 1613 1614
all 1615
spec 67 76 98
spec 1616 75 1617
spec 1611 100 1618
subst 1582 1584 301 1608 1619
refl 1579
law 1621
subst 1581 1573 301 1620 1622
+ 1 1576
= 1577 1624
= 1575 1
* 77 100
* 5 1627
* 79 76
* 17 1629
= 1630 57
spec 1398 100 1399
refl 1628
law 1633
subst 1631 1627 118 1632 1634
* 185 1
* 17 80
= 1636 1637
spec 1363 77 1364
spec 1638 100 1639
subst 1626 1628 274 1635 1640
refl 1574
law 1642
subst 1625 1572 274 1641 1643
subst 1578 1579 1018 1623 1644
* 1557 1
+ 1636 1609
= 1646 1647
+ 107 5
* 1649 1
* 107 1
+ 1651 46
= 1650 1652
all 1653
spec 67 1550 98
spec 1654 1551 1655
spec 1648 100 1656
subst 1571 1574 1018 1645 1657
refl 1568
law 1659
subst 1570 1562 1018 1658 1660
+ 1 1565
= 1566 1662
= 1564 1
* 1 1394
* 106 76
* 5 1666
= 1667 46
spec 1350 100 1351
refl 1665
law 1670
subst 1668 1394 112 1669 1671
* 1555 1
* 5 1348
= 1673 1674
spec 72 79 1407
spec 1675 100 1676
subst 1664 1665 271 1672 1677
refl 1563
law 1679
subst 1663 1561 271 1678 1680
subst 1567 1568 1019 1661 1681
* 1558 1
+ 1673 1646
= 1683 1684
* 17 140
+ 1686 5
* 1687 1
* 1686 1
+ 1689 46
= 1688 1690
all 1691
spec 67 1397 98
spec 1692 1552 1693
spec 1685 100 1694
subst 1560 1563 1019 1682 1695
* 1 76
= 258 1697
= 250 1
+ 1550 76
+ 1397 1700
+ 75 1701
+ 185 85
+ 1555 1703
+ 77 1704
= 1705 1
+ 75 1700
+ 1397 1707
+ 77 1703
+ 1555 1709
+ 1555 1
= 1710 1711
= 1709 1
+ 75 76
+ 1550 1714
+ 77 85
+ 185 1716
+ 185 1
= 1717 1718
+ 1 77
= 1462 1720
spec 15 75 98
spec 1721 76 1722
refl 1715
law 1724
subst 1719 1714 1551 1723 1725
+ 77 1718
+ 185 1462
= 1727 1728
+ 79 8
+ 79 1
+ 5 1731
= 1730 1732
all 1733
spec 34 75 98
spec 1734 1550 1735
spec 1729 76 1736
subst 1713 1715 1552 1726 1737
refl 1708
law 1739
subst 1712 1707 1552 1738 1740
+ 77 1711
+ 1555 1462
= 1742 1743
spec 1734 1397 1735
spec 1744 1700 1745
subst 1706 1708 1553 1741 1746
= 250 1462
= 249 1
+ 1397 1550
+ 76 1750
+ 1555 185
+ 85 1752
= 1753 1
+ 76 1550
+ 1397 1755
+ 85 185
+ 1555 1757
= 1758 1711
+ 85 1
+ 1 85
= 1760 1761
spec 15 76 98
spec 1762 1550 1763
refl 1756
law 1765
subst 1759 1755 1700 1764 1766
+ 85 1711
+ 1555 1760
= 1768 1769
+ 84 8
+ 5 1491
= 1771 1772
all 1773
spec 34 76 98
spec 1774 1397 1775
spec 1770 1550 1776
subst 1754 1756 1701 1767 1777
= 249 1760
= 248 1
+ 1550 1397
+ 1 185
= 1718 1782
spec 15 1550 98
spec 1783 1397 1784
+ 1550 80
+ 185 247
= 1787 1718
spec 1350 1 1351
refl 1786
law 1790
subst 1788 80 1397 1789 1791
+ 1 247
= 248 1793
spec 1398 5 1399
refl 81
law 1796
subst 1794 78 1550 1795 1797
subst 1780 1786 1781 1792 1798
subst 1780 1781 1750 1785 1799
refl 82
law 1801
subst 1779 81 1750 1800 1802
subst 1749 1751 1701 1778 1803
refl 83
law 1805
subst 1748 82 1701 1804 1806
subst 1699 1702 1553 1747 1807
refl 205
law 1809
subst 1698 83 1553 1808 1810
subst 1549 1554 1019 1696 1811
subst 1548 205 1019 1812 263
subst 1017 1259 1023 1546 1813
subst 1017 1023 307 1258 1814
refl 1014
law 1816
subst 1016 207 307 1815 1817
+ 1 260
= 291 1819
= 221 1
+ 196 122
+ 275 1822
+ 272 1823
+ 270 1824
+ 269 1825
+ 195 1826
+ 122 121
+ 312 1828
+ 311 1829
+ 310 1830
+ 309 1831
+ 120 1832
= 1833 1
+ 196 294
+ 275 1835
+ 272 1836
+ 270 1837
+ 269 1838
+ 194 1839
+ 122 313
+ 312 1841
+ 311 1842
+ 310 1843
+ 309 1844
+ 118 1845
= 1846 1
+ 194 1838
+ 269 1848
+ 118 1844
+ 309 1850
= 1851 336
= 1850 1
+ 194 1837
+ 270 1854
+ 118 1843
+ 310 1856
= 1857 357
= 1856 1
+ 194 1836
+ 272 1860
+ 118 1842
+ 311 1862
= 1863 399
= 1862 1
+ 194 1835
+ 275 1866
+ 118 1841
+ 312 1868
= 1869 457
+ 118 531
+ 122 622
= 1871 1872
spec 629 196 630
spec 1873 294 1874
refl 1867
law 1876
subst 1870 1866 296 1875 1877
+ 118 457
+ 312 622
= 1879 1880
spec 629 275 630
spec 1881 1835 1882
subst 1865 1867 297 1878 1883
refl 1861
law 1885
subst 1864 1860 297 1884 1886
+ 118 399
+ 311 622
= 1888 1889
spec 629 272 630
spec 1890 1836 1891
subst 1859 1861 298 1887 1892
refl 1855
law 1894
subst 1858 1854 298 1893 1895
+ 118 357
+ 310 622
= 1897 1898
spec 629 270 630
spec 1899 1837 1900
subst 1853 1855 299 1896 1901
refl 1849
law 1903
subst 1852 1848 299 1902 1904
+ 118 336
+ 309 622
= 1906 1907
spec 629 269 630
spec 1908 1838 1909
subst 1847 1849 300 1905 1910
+ 103 1826
+ 194 1912
+ 119 1832
+ 118 1914
= 1915 622
= 1914 1
+ 103 1825
+ 269 1918
+ 119 1831
+ 309 1920
= 1921 336
= 1920 1
+ 103 1824
+ 270 1924
+ 119 1830
+ 310 1926
= 1927 357
= 1926 1
+ 103 1823
+ 272 1930
+ 119 1829
+ 311 1932
= 1933 399
= 1932 1
+ 103 1822
+ 275 1936
+ 119 1828
+ 312 1938
= 1939 457
= 1938 1
+ 103 122
+ 196 1942
+ 119 121
+ 122 1944
= 1945 531
+ 1 119
= 844 1947
spec 15 103 98
spec 1948 122 1949
refl 1943
law 1951
subst 1946 1942 294 1950 1952
+ 119 531
+ 122 844
= 1954 1955
spec 851 196 852
spec 1956 122 1957
subst 1941 1943 1835 1953 1958
refl 1937
law 1960
subst 1940 1936 1835 1959 1961
+ 119 457
+ 312 844
= 1963 1964
spec 851 275 852
spec 1965 1822 1966
subst 1935 1937 1836 1962 1967
refl 1931
law 1969
subst 1934 1930 1836 1968 1970
+ 119 399
+ 311 844
= 1972 1973
spec 851 272 852
spec 1974 1823 1975
subst 1929 1931 1837 1971 1976
refl 1925
law 1978
subst 1928 1924 1837 1977 1979
+ 119 357
+ 310 844
= 1981 1982
spec 851 270 852
spec 1983 1824 1984
subst 1923 1925 1838 1980 1985
refl 1919
law 1987
subst 1922 1918 1838 1986 1988
+ 119 336
+ 309 844
= 1990 1991
spec 851 269 852
spec 1992 1825 1993
subst 1917 1919 1839 1989 1994
refl 1913
law 1996
subst 1916 1912 1839 1995 1997
+ 120 1
+ 118 844
= 1999 2000
spec 933 103 934
spec 2001 1826 2002
subst 1834 1913 1840 1998 2003
subst 1834 1840 300 1911 2004
= 221 1999
= 220 1
+ 272 275
+ 270 2008
+ 269 2009
+ 1822 2010
+ 311 312
+ 310 2012
+ 309 2013
+ 1828 2014
= 2015 1
+ 275 122
+ 272 2017
+ 270 2018
+ 269 2019
+ 196 2020
+ 312 121
+ 311 2022
+ 310 2023
+ 309 2024
+ 122 2025
= 2026 1
+ 196 2019
+ 269 2028
+ 122 2024
+ 309 2030
= 2031 336
= 2030 1
+ 196 2018
+ 270 2034
+ 122 2023
+ 310 2036
= 2037 357
= 2036 1
+ 196 2017
+ 272 2040
+ 122 2022
+ 311 2042
= 2043 399
+ 122 457
+ 312 531
= 2045 2046
spec 538 275 539
spec 2047 122 2048
refl 2041
law 2050
subst 2044 2040 1823 2049 2051
+ 122 399
+ 311 531
= 2053 2054
spec 538 272 539
spec 2055 2017 2056
subst 2039 2041 1824 2052 2057
refl 2035
law 2059
subst 2038 2034 1824 2058 2060
+ 122 357
+ 310 531
= 2062 2063
spec 538 270 539
spec 2064 2018 2065
subst 2033 2035 1825 2061 2066
refl 2029
law 2068
subst 2032 2028 1825 2067 2069
+ 122 336
+ 309 531
= 2071 2072
spec 538 269 539
spec 2073 2019 2074
subst 2027 2029 1826 2070 2075
+ 122 2010
+ 196 2077
+ 121 2014
+ 122 2079
= 2080 531
= 2079 1
+ 122 2009
+ 269 2083
+ 121 2013
+ 309 2085
= 2086 336
= 2085 1
+ 122 2008
+ 270 2089
+ 121 2012
+ 310 2091
= 2092 357
= 2091 1
+ 122 275
+ 272 2095
+ 121 312
+ 311 2097
= 2098 399
+ 1 121
= 535 2100
spec 15 122 98
spec 2101 275 2102
refl 2096
law 2104
subst 2099 2095 2017 2103 2105
+ 121 399
+ 311 535
= 2107 2108
spec 744 272 745
spec 2109 275 2110
subst 2094 2096 2018 2106 2111
refl 2090
law 2113
subst 2093 2089 2018 2112 2114
+ 121 357
+ 310 535
= 2116 2117
spec 744 270 745
spec 2118 2008 2119
subst 2088 2090 2019 2115 2120
refl 2084
law 2122
subst 2087 2083 2019 2121 2123
+ 121 336
+ 309 535
= 2125 2126
spec 744 269 745
spec 2127 2009 2128
subst 2082 2084 2020 2124 2129
refl 2078
law 2131
subst 2081 2077 2020 2130 2132
+ 1828 1
+ 122 535
= 2134 2135
spec 948 122 949
spec 2136 2010 2137
subst 2016 2078 2021 2133 2138
subst 2016 2021 1826 2076 2139
+ 1822 200
+ 1828 219
= 2142 2134
= 219 1
+ 269 270
+ 2008 2145
+ 309 310
+ 2012 2147
= 2148 1
+ 270 275
+ 269 2150
+ 272 2151
+ 310 312
+ 309 2153
+ 311 2154
= 2155 1
+ 272 2150
+ 269 2157
+ 311 2153
+ 309 2159
= 2160 336
+ 311 357
+ 310 399
= 2162 2163
spec 407 270 408
spec 2164 275 2165
refl 2158
law 2167
subst 2161 2157 2009 2166 2168
+ 311 336
+ 309 399
= 2170 2171
spec 407 269 408
spec 2172 2150 2173
subst 2156 2158 2010 2169 2174
+ 275 2145
+ 272 2176
+ 312 2147
+ 311 2178
= 2179 399
= 2178 1
+ 275 270
+ 269 2182
+ 312 310
+ 309 2184
= 2185 336
+ 1 312
= 457 2187
spec 15 275 98
spec 2188 270 2189
refl 2183
law 2191
subst 2186 2182 2150 2190 2192
+ 312 336
+ 309 457
= 2194 2195
spec 465 269 466
spec 2196 270 2197
subst 2181 2183 2151 2193 2198
refl 2177
law 2200
subst 2180 2176 2151 2199 2201
+ 2012 1
+ 311 457
= 2203 2204
spec 978 275 979
spec 2205 2145 2206
subst 2149 2177 2152 2202 2207
subst 2149 2152 2010 2175 2208
+ 2008 199
+ 2012 110
= 2211 2203
= 110 1
* 118 1
+ 1636 2214
* 107 5
* 108 5
+ 2216 2217
= 2218 1
+ 269 2214
+ 309 2217
= 2221 336
= 2217 1
* 100 1263
* 76 1264
= 2225 1
* 1427 77
* 5 76
* 2228 1
* 76 1
* 5 2230
= 2229 2231
spec 72 100 1407
spec 2232 77 2233
* 100 1
* 2235 77
* 76 5
* 2237 79
= 2238 1397
= 2230 1697
spec 53 100 98
spec 2240 1 2241
refl 2236
law 2243
subst 2239 2235 1427 2242 2244
= 1 2238
* 2237 1
* 76 46
= 2247 2248
* 85 5
* 2250 1
* 85 46
= 2251 2252
all 2253
spec 73 100 98
spec 2254 1 2255
spec 2249 77 2256
subst 2246 2236 2224 2257 2244
subst 2226 2236 2227 2245 2258
subst 2226 2227 270 2234 2259
* 100 87
* 76 86
= 2262 2230
refl 2261
law 2264
subst 2263 87 1263 1520 2265
* 108 1
* 76 80
= 2267 2268
spec 2254 77 2255
spec 2269 1 2270
subst 2223 2261 2224 2266 2271
subst 2223 2224 270 2260 2272
refl 2220
law 2274
subst 2222 2214 270 2273 2275
+ 1 2217
= 2218 2277
= 2216 1
* 17 1397
* 100 1555
= 2281 1
* 1 17
* 2283 79
* 5 100
* 2285 1
* 5 2235
= 2286 2287
spec 72 17 1407
spec 2288 79 2289
* 57 79
* 1359 106
= 2292 1349
= 2235 1427
spec 53 17 98
spec 2294 1 2295
refl 2291
law 2297
subst 2293 57 2283 2296 2298
= 1 2292
all 2249
spec 73 17 98
spec 2301 1 2302
spec 1362 79 2303
subst 2300 2291 2280 2304 2298
subst 2282 2291 2284 2299 2305
subst 2282 2284 269 2290 2306
* 100 247
= 2308 2235
refl 1637
law 2310
subst 2309 80 1397 1789 2311
* 100 1348
= 1651 2313
spec 2301 79 2302
spec 2314 1 2315
subst 2279 1637 2280 2312 2316
subst 2279 2280 269 2307 2317
refl 2215
law 2319
subst 2278 1636 269 2318 2320
subst 2219 2220 2145 2276 2321
+ 1651 2267
= 125 2323
+ 141 5
* 2325 1
* 141 1
+ 2327 46
= 2326 2328
all 2329
spec 67 185 98
spec 2330 118 2331
spec 2324 1 2332
subst 2213 2215 2145 2322 2333
refl 2210
law 2335
subst 2212 199 2145 2334 2336
+ 1 110
= 219 2338
= 171 1
+ 188 112
* 2341 5
+ 112 111
* 2343 17
= 2344 1
* 188 5
* 112 5
+ 2346 2347
* 112 17
* 111 17
+ 2349 2350
= 2351 1
+ 272 2347
+ 311 2350
= 2354 399
= 2350 1
* 100 1264
* 76 1269
= 2358 1
* 2285 79
* 196 1
* 17 2230
= 2361 2362
spec 1363 100 1364
spec 2363 79 2364
* 1359 79
* 76 17
* 2367 106
= 2368 1349
spec 2240 5 2241
refl 2366
law 2371
subst 2369 1359 2285 2370 2372
= 1 2368
* 2367 1
* 76 57
= 2375 2376
spec 2254 5 2255
spec 2377 79 2378
subst 2374 2366 2357 2379 2372
subst 2359 2366 2360 2373 2380
subst 2359 2360 275 2365 2381
* 100 86
* 76 241
= 2384 2230
refl 2383
law 2386
subst 2385 86 1264 1526 2387
* 111 1
* 76 1348
= 2389 2390
spec 2254 79 2255
spec 2391 5 2392
subst 2356 2383 2357 2388 2393
subst 2356 2357 275 2382 2394
refl 2353
law 2396
subst 2355 2347 275 2395 2397
+ 1 2350
= 2351 2399
= 2349 1
* 17 1550
* 100 185
= 2403 1
* 5 17
* 2405 77
* 17 100
* 2407 1
* 17 2235
= 2408 2409
spec 1363 17 1364
spec 2410 77 2411
* 56 77
* 100 17
* 2414 79
= 2415 1397
spec 2294 5 2295
refl 2413
law 2418
subst 2416 56 2405 2417 2419
= 1 2415
* 2414 1
* 100 57
= 2422 2423
spec 2301 5 2302
spec 2424 77 2425
subst 2421 2413 2402 2426 2419
subst 2404 2413 2406 2420 2427
subst 2404 2406 272 2412 2428
* 17 78
* 100 246
= 2431 2235
refl 2430
law 2433
subst 2432 78 1550 1795 2434
* 112 1
* 100 80
= 2436 2437
spec 2301 77 2302
spec 2438 5 2439
subst 2401 2430 2402 2435 2440
subst 2401 2402 272 2429 2441
refl 2348
law 2443
subst 2400 2346 272 2442 2444
subst 2352 2353 2008 2398 2445
* 2343 1
+ 2436 2389
= 2447 2448
+ 111 5
* 2450 1
+ 2389 46
= 2451 2452
all 2453
spec 67 188 98
spec 2454 112 2455
spec 2449 5 2456
subst 2345 2348 2008 2446 2457
= 171 2283
+ 111 1
+ 1 111
= 2460 2461
spec 15 112 98
spec 2462 188 2463
refl 198
law 2465
subst 2459 189 2341 2464 2466
subst 2340 2342 2008 2458 2467
refl 200
law 2469
subst 2339 198 2008 2468 2470
subst 2144 2210 2146 2337 2471
subst 2144 2146 2010 2209 2472
refl 2141
law 2474
subst 2143 200 2010 2473 2475
+ 1 219
= 220 2477
spec 2101 196 2102
refl 201
law 2480
subst 2478 197 1822 2479 2481
subst 2007 2141 2011 2476 2482
subst 2007 2011 1826 2140 2483
refl 202
law 2485
subst 2006 201 1826 2484 2486
subst 1821 1827 300 2005 2487
refl 255
law 2489
subst 1820 202 300 2488 2490
subst 293 1014 308 1818 2491
subst 293 308 290 1013 2492
subst 292 255 290 2493 2490
+ 307 300
+ 329 319
= 2496 1
+ 306 300
+ 268 2498
+ 328 319
+ 275 2500
= 2501 334
= 2500 1
+ 270 286
+ 269 2504
+ 271 2505
+ 311 387
+ 310 2507
+ 309 2508
+ 320 2509
= 2510 1
+ 271 2504
+ 269 2512
+ 320 2508
+ 309 2514
= 2515 336
+ 320 357
+ 310 397
= 2517 2518
spec 1040 270 1041
spec 2519 286 2520
refl 2513
law 2522
subst 2516 2512 288 2521 2523
+ 320 336
+ 309 397
= 2525 2526
spec 1040 269 1041
spec 2527 2504 2528
subst 2511 2513 289 2524 2529
+ 305 300
+ 271 2531
+ 327 319
+ 320 2533
= 2534 397
= 2533 1
+ 272 284
+ 270 2537
+ 269 2538
+ 273 2539
+ 311 386
+ 310 2541
+ 309 2542
+ 321 2543
= 2544 1
+ 273 2538
+ 269 2546
+ 321 2542
+ 309 2548
= 2549 336
= 2548 1
+ 273 2537
+ 270 2552
+ 321 2541
+ 310 2554
= 2555 357
+ 321 399
+ 311 453
= 2557 2558
* 100 141
+ 2560 8
+ 2560 1
+ 5 2562
= 2561 2563
all 2564
spec 34 273 98
spec 2565 272 2566
spec 2559 284 2567
refl 2553
law 2569
subst 2556 2552 286 2568 2570
+ 321 357
+ 310 453
= 2572 2573
spec 2565 270 2566
spec 2574 2537 2575
subst 2551 2553 2504 2571 2576
refl 2547
law 2578
subst 2550 2546 2504 2577 2579
+ 321 336
+ 309 453
= 2581 2582
spec 2565 269 2566
spec 2583 2538 2584
subst 2545 2547 2505 2580 2585
+ 304 300
+ 273 2587
+ 326 319
+ 321 2589
= 2590 453
= 2589 1
+ 272 283
+ 270 2593
+ 269 2594
+ 274 2595
+ 311 385
+ 310 2597
+ 309 2598
+ 322 2599
= 2600 1
+ 274 2594
+ 269 2602
+ 322 2598
+ 309 2604
= 2605 336
= 2604 1
+ 274 2593
+ 270 2608
+ 322 2597
+ 310 2610
= 2611 357
+ 322 399
+ 311 455
= 2613 2614
spec 1070 272 1071
spec 2615 283 2616
refl 2609
law 2618
subst 2612 2608 2537 2617 2619
+ 322 357
+ 310 455
= 2621 2622
spec 1070 270 1071
spec 2623 2593 2624
subst 2607 2609 2538 2620 2625
refl 2603
law 2627
subst 2606 2602 2538 2626 2628
+ 322 336
+ 309 455
= 2630 2631
spec 1070 269 1071
spec 2632 2594 2633
subst 2601 2603 2539 2629 2634
+ 303 300
+ 274 2636
+ 325 319
+ 322 2638
= 2639 455
= 2638 1
+ 196 280
+ 275 2642
+ 272 2643
+ 270 2644
+ 269 2645
+ 182 2646
+ 122 382
+ 312 2648
+ 311 2649
+ 310 2650
+ 309 2651
+ 103 2652
= 2653 1
+ 182 2645
+ 269 2655
+ 103 2651
+ 309 2657
= 2658 336
= 2657 1
+ 182 2644
+ 270 2661
+ 103 2650
+ 310 2663
= 2664 357
= 2663 1
+ 182 2643
+ 272 2667
+ 103 2649
+ 311 2669
= 2670 399
= 2669 1
+ 182 2642
+ 275 2673
+ 103 2648
+ 312 2675
= 2676 457
+ 103 531
+ 122 618
= 2678 2679
+ 119 8
+ 5 844
= 2681 2682
all 2683
spec 34 182 98
spec 2684 196 2685
spec 2680 280 2686
refl 2674
law 2688
subst 2677 2673 282 2687 2689
+ 103 457
+ 312 618
= 2691 2692
spec 2684 275 2685
spec 2693 2642 2694
subst 2672 2674 283 2690 2695
refl 2668
law 2697
subst 2671 2667 283 2696 2698
+ 103 399
+ 311 618
= 2700 2701
spec 2684 272 2685
spec 2702 2643 2703
subst 2666 2668 2593 2699 2704
refl 2662
law 2706
subst 2665 2661 2593 2705 2707
+ 103 357
+ 310 618
= 2709 2710
spec 2684 270 2685
spec 2711 2644 2712
subst 2660 2662 2594 2708 2713
refl 2656
law 2715
subst 2659 2655 2594 2714 2716
+ 103 336
+ 309 618
= 2718 2719
spec 2684 269 2685
spec 2720 2645 2721
subst 2654 2656 2595 2717 2722
+ 302 300
+ 182 2724
+ 324 319
+ 103 2726
= 2727 618
= 2726 1
+ 196 279
+ 275 2730
+ 272 2731
+ 270 2732
+ 269 2733
+ 180 2734
+ 122 381
+ 312 2736
+ 311 2737
+ 310 2738
+ 309 2739
+ 101 2740
= 2741 1
+ 180 2733
+ 269 2743
+ 101 2739
+ 309 2745
= 2746 336
= 2745 1
+ 180 2732
+ 270 2749
+ 101 2738
+ 310 2751
= 2752 357
= 2751 1
+ 180 2731
+ 272 2755
+ 101 2737
+ 311 2757
= 2758 399
= 2757 1
+ 180 2730
+ 275 2761
+ 101 2736
+ 312 2763
= 2764 457
+ 101 531
+ 122 620
= 2766 2767
+ 99 8
+ 5 1176
= 2769 2770
all 2771
spec 34 180 98
spec 2772 196 2773
spec 2768 279 2774
refl 2762
law 2776
subst 2765 2761 2642 2775 2777
+ 101 457
+ 312 620
= 2779 2780
spec 2772 275 2773
spec 2781 2730 2782
subst 2760 2762 2643 2778 2783
refl 2756
law 2785
subst 2759 2755 2643 2784 2786
+ 101 399
+ 311 620
= 2788 2789
spec 2772 272 2773
spec 2790 2731 2791
subst 2754 2756 2644 2787 2792
refl 2750
law 2794
subst 2753 2749 2644 2793 2795
+ 101 357
+ 310 620
= 2797 2798
spec 2772 270 2773
spec 2799 2732 2800
subst 2748 2750 2645 2796 2801
refl 2744
law 2803
subst 2747 2743 2645 2802 2804
+ 101 336
+ 309 620
= 2806 2807
spec 2772 269 2773
spec 2808 2733 2809
subst 2742 2744 2646 2805 2810
+ 301 300
+ 180 2812
+ 323 319
+ 101 2814
= 2815 620
= 2814 1
+ 194 277
+ 196 2818
+ 275 2819
+ 272 2820
+ 270 2821
+ 269 2822
+ 183 2823
+ 118 379
+ 122 2825
+ 312 2826
+ 311 2827
+ 310 2828
+ 309 2829
+ 104 2830
= 2831 1
+ 183 2822
+ 269 2833
+ 104 2829
+ 309 2835
= 2836 336
= 2835 1
+ 183 2821
+ 270 2839
+ 104 2828
+ 310 2841
= 2842 357
= 2841 1
+ 183 2820
+ 272 2845
+ 104 2827
+ 311 2847
= 2848 399
= 2847 1
+ 183 2819
+ 275 2851
+ 104 2826
+ 312 2853
= 2854 457
= 2853 1
+ 183 2818
+ 196 2857
+ 104 2825
+ 122 2859
= 2860 531
+ 104 622
+ 118 736
= 2862 2863
spec 1124 194 1125
spec 2864 277 2865
refl 2858
law 2867
subst 2861 2857 279 2866 2868
+ 104 531
+ 122 736
= 2870 2871
spec 1124 196 1125
spec 2872 2818 2873
subst 2856 2858 2730 2869 2874
refl 2852
law 2876
subst 2855 2851 2730 2875 2877
+ 104 457
+ 312 736
= 2879 2880
spec 1124 275 1125
spec 2881 2819 2882
subst 2850 2852 2731 2878 2883
refl 2846
law 2885
subst 2849 2845 2731 2884 2886
+ 104 399
+ 311 736
= 2888 2889
spec 1124 272 1125
spec 2890 2820 2891
subst 2844 2846 2732 2887 2892
refl 2840
law 2894
subst 2843 2839 2732 2893 2895
+ 104 357
+ 310 736
= 2897 2898
spec 1124 270 1125
spec 2899 2821 2900
subst 2838 2840 2733 2896 2901
refl 2834
law 2903
subst 2837 2833 2733 2902 2904
+ 104 336
+ 309 736
= 2906 2907
spec 1124 269 1125
spec 2908 2822 2909
subst 2832 2834 2734 2905 2910
+ 101 300
+ 183 2912
+ 99 319
+ 104 2914
= 2915 736
= 2914 1
+ 101 299
+ 269 2918
+ 99 318
+ 309 2920
= 2921 336
= 2920 1
+ 101 298
+ 270 2924
+ 99 317
+ 310 2926
= 2927 357
= 2926 1
+ 101 297
+ 272 2930
+ 99 316
+ 311 2932
= 2933 399
= 2932 1
+ 101 296
+ 275 2936
+ 99 315
+ 312 2938
= 2939 457
= 2938 1
+ 101 295
+ 196 2942
+ 99 314
+ 122 2944
= 2945 531
= 2944 1
+ 101 294
+ 194 2948
+ 99 313
+ 118 2950
= 2951 622
= 2950 1
+ 101 103
+ 122 2954
+ 99 119
+ 121 2956
= 2957 535
spec 1178 103 1179
refl 2955
law 2960
subst 2958 2954 276 2959 2961
+ 99 535
+ 121 1176
= 2963 2964
spec 1191 122 1192
spec 2965 103 2966
subst 2953 2955 277 2962 2967
refl 2949
law 2969
subst 2952 2948 277 2968 2970
+ 99 622
+ 118 1176
= 2972 2973
spec 1191 194 1192
spec 2974 294 2975
subst 2947 2949 2818 2971 2976
refl 2943
law 2978
subst 2946 2942 2818 2977 2979
+ 99 531
+ 122 1176
= 2981 2982
spec 1191 196 1192
spec 2983 295 2984
subst 2941 2943 2819 2980 2985
refl 2937
law 2987
subst 2940 2936 2819 2986 2988
+ 99 457
+ 312 1176
= 2990 2991
spec 1191 275 1192
spec 2992 296 2993
subst 2935 2937 2820 2989 2994
refl 2931
law 2996
subst 2934 2930 2820 2995 2997
+ 99 399
+ 311 1176
= 2999 3000
spec 1191 272 1192
spec 3001 297 3002
subst 2929 2931 2821 2998 3003
refl 2925
law 3005
subst 2928 2924 2821 3004 3006
+ 99 357
+ 310 1176
= 3008 3009
spec 1191 270 1192
spec 3010 298 3011
subst 2923 2925 2822 3007 3012
refl 2919
law 3014
subst 2922 2918 2822 3013 3015
+ 99 336
+ 309 1176
= 3017 3018
spec 1191 269 1192
spec 3019 299 3020
subst 2917 2919 2823 3016 3021
refl 2913
law 3023
subst 2916 2912 2823 3022 3024
spec 1219 300 1225
subst 2817 2913 2824 3025 3026
subst 2817 2824 2734 2911 3027
refl 2813
law 3029
subst 2816 2812 2734 3028 3030
+ 324 1
+ 101 1217
= 3032 3033
+ 99 5
+ 3035 1
= 3036 2769
all 3037
spec 23 180 98
spec 3038 301 3039
spec 3034 300 3040
subst 2729 2813 2735 3031 3041
subst 2729 2735 2646 2811 3042
refl 2725
law 3044
subst 2728 2724 2646 3043 3045
+ 325 1
+ 103 3032
= 3047 3048
+ 119 5
+ 3050 1
= 3051 2681
all 3052
spec 23 182 98
spec 3053 302 3054
spec 3049 300 3055
subst 2641 2725 2647 3046 3056
subst 2641 2647 2595 2723 3057
refl 2637
law 3059
subst 2640 2636 2595 3058 3060
+ 326 1
+ 322 3047
= 3062 3063
spec 1238 303 1239
spec 3064 300 3065
subst 2592 2637 2596 3061 3066
subst 2592 2596 2539 2635 3067
refl 2588
law 3069
subst 2591 2587 2539 3068 3070
+ 327 1
+ 321 3062
= 3072 3073
+ 2560 5
+ 3075 1
= 3076 2561
all 3077
spec 23 273 98
spec 3078 304 3079
spec 3074 300 3080
subst 2536 2588 2540 3071 3081
subst 2536 2540 2505 2586 3082
refl 2532
law 3084
subst 2535 2531 2505 3083 3085
+ 328 1
+ 320 3072
= 3087 3088
spec 1253 305 1254
spec 3089 300 3090
subst 2503 2532 2506 3086 3091
subst 2503 2506 289 2530 3092
refl 2499
law 3094
subst 2502 2498 289 3093 3095
+ 329 1
+ 275 3087
= 3097 3098
+ 312 5
+ 3100 1
+ 312 8
= 3101 3102
all 3103
spec 23 268 98
spec 3104 306 3105
spec 3099 300 3106
subst 2497 2499 290 3096 3107
+ 307 210
+ 329 252
= 3110 3097
= 252 1
+ 275 294
+ 270 3113
+ 196 194
+ 272 3115
+ 269 3116
+ 3114 3117
+ 312 313
+ 310 3119
+ 122 118
+ 311 3121
+ 309 3122
+ 3120 3123
= 3124 1
+ 269 298
+ 270 3126
+ 310 336
+ 309 357
= 3128 3129
spec 365 269 366
spec 3130 298 3131
+ 3113 3117
+ 270 3133
+ 3119 3123
+ 310 3135
= 3136 357
= 3135 1
+ 272 296
+ 269 3139
+ 275 3140
+ 311 315
+ 309 3142
+ 312 3143
= 3144 1
+ 275 3139
+ 269 3146
+ 312 3142
+ 309 3148
= 3149 336
+ 312 399
= 3151 2204
spec 465 272 466
spec 3152 296 3153
refl 3147
law 3155
subst 3150 3146 298 3154 3156
spec 2196 3139 2197
subst 3145 3147 3126 3157 3158
+ 294 3117
+ 275 3160
+ 313 3123
+ 312 3162
= 3163 457
= 3162 1
+ 196 195
+ 272 3166
+ 269 3167
+ 122 3168
+ 122 120
+ 311 3170
+ 309 3171
+ 121 3172
= 3173 1
+ 122 3167
+ 269 3175
+ 121 3171
+ 309 3177
= 3178 336
= 3177 1
+ 122 3166
+ 272 3181
+ 121 3170
+ 311 3183
= 3184 399
= 3183 1
+ 122 195
+ 196 3187
+ 121 120
+ 122 3189
= 3190 531
+ 121 622
+ 118 535
= 3192 3193
spec 744 194 745
spec 3194 103 3195
refl 3188
law 3197
subst 3191 3187 295 3196 3198
+ 121 531
= 3200 2135
spec 744 196 745
spec 3201 195 3202
subst 3186 3188 296 3199 3203
refl 3182
law 3205
subst 3185 3181 296 3204 3206
spec 2109 3166 2110
subst 3180 3182 3139 3207 3208
refl 3176
law 3210
subst 3179 3175 3139 3209 3211
spec 2127 3167 2128
subst 3174 3176 3140 3212 3213
+ 103 3117
+ 122 3215
+ 119 3123
+ 121 3217
= 3218 535
= 3217 1
+ 103 3116
+ 269 3221
+ 119 3122
+ 309 3223
= 3224 336
= 3223 1
+ 103 3115
+ 272 3227
+ 119 3121
+ 311 3229
= 3230 399
= 3229 1
+ 103 194
+ 196 3233
+ 119 118
+ 122 3235
= 3236 531
spec 1948 194 1949
refl 3234
law 3239
subst 3237 3233 195 3238 3240
spec 1956 194 1957
subst 3232 3234 3166 3241 3242
refl 3228
law 3244
subst 3231 3227 3166 3243 3245
spec 1974 3115 1975
subst 3226 3228 3167 3246 3247
refl 3222
law 3249
subst 3225 3221 3167 3248 3250
spec 1992 3116 1993
subst 3220 3222 3168 3251 3252
refl 3216
law 3254
subst 3219 3215 3168 3253 3255
spec 914 3117 920
subst 3165 3216 3169 3256 3257
subst 3165 3169 3140 3214 3258
refl 3161
law 3260
subst 3164 3160 3140 3259 3261
+ 3119 1
+ 312 912
= 3263 3264
spec 963 294 964
spec 3265 3117 3266
subst 3138 3161 3141 3262 3267
subst 3138 3141 3126 3159 3268
refl 3134
law 3270
subst 3137 3133 3126 3269 3271
+ 3120 1
+ 310 3263
= 3273 3274
spec 993 3113 994
spec 3275 3117 3276
subst 3125 3134 3127 3272 3277
subst 3125 3127 300 3132 3278
+ 3114 209
+ 3120 251
= 3281 3273
= 251 1
* 1553 17
* 1558 100
= 3285 1
* 1397 17
* 1552 17
+ 3287 3288
* 1555 100
* 1557 100
+ 3290 3291
= 3292 1
+ 269 3288
+ 309 3291
= 3295 336
= 3291 1
* 1550 17
* 1551 17
+ 3298 3299
* 185 100
* 1556 100
+ 3301 3302
= 3303 1
+ 272 3299
+ 311 3302
= 3306 399
= 3302 1
* 75 17
+ 2367 3309
* 85 100
+ 3311 1627
= 3312 1
+ 196 3309
+ 122 1627
= 3315 531
spec 1592 17 1593
refl 3314
law 3318
subst 3316 3309 194 3317 3319
+ 1 1627
= 3312 3321
spec 1602 17 1603
refl 3310
law 3324
subst 3322 2367 196 3323 3325
subst 3313 3314 3115 3320 3326
spec 1611 17 1618
subst 3308 3310 3115 3327 3328
refl 3305
law 3330
subst 3307 3299 3115 3329 3331
+ 1 3302
= 3303 3333
= 3301 1
* 5 1392
* 17 1394
= 3337 57
refl 3336
law 3339
subst 3338 1392 188 1400 3340
spec 1638 17 1639
subst 3335 3336 272 3341 3342
refl 3300
law 3344
subst 3334 3298 272 3343 3345
subst 3304 3305 3116 3332 3346
spec 1648 17 1656
subst 3297 3300 3116 3347 3348
refl 3294
law 3350
subst 3296 3288 3116 3349 3351
+ 1 3291
= 3292 3353
= 3290 1
* 1 246
* 5 1345
= 3357 46
refl 3356
law 3359
subst 3358 246 185 1352 3360
spec 1675 17 1676
subst 3355 3356 269 3361 3362
refl 3289
law 3364
subst 3354 3287 269 3363 3365
subst 3293 3294 3117 3352 3366
spec 1685 17 1694
subst 3286 3289 3117 3367 3368
= 251 1427
refl 209
law 3371
subst 3370 83 1553 1808 3372
subst 3283 3284 3117 3369 3373
refl 3280
law 3375
subst 3282 209 3117 3374 3376
+ 1 251
= 252 3378
= 245 1
* 1267 100
* 1272 76
= 3382 1
* 1263 100
* 1266 100
+ 3384 3385
* 1264 76
* 1271 76
+ 3387 3388
= 3389 1
+ 270 3385
+ 310 3388
= 3392 357
= 3388 1
* 1265 100
+ 1278 3395
* 1269 76
* 1270 76
+ 3397 3398
= 3399 1
+ 275 3395
+ 312 3398
= 3402 457
= 3398 1
+ 3311 1300
* 84 76
* 75 76
+ 3406 3407
= 3408 1
+ 122 1300
+ 121 3407
= 3411 535
spec 1309 100 1310
refl 3410
law 3414
subst 3412 1300 103 3413 3415
+ 1 3407
= 3408 3417
spec 1319 100 1320
refl 3405
law 3420
subst 3418 3311 122 3419 3421
subst 3409 3410 294 3416 3422
spec 1328 100 1335
subst 3404 3405 294 3423 3424
refl 3401
law 3426
subst 3403 3395 294 3425 3427
+ 1 3398
= 3399 3429
= 3397 1
* 17 1666
= 3432 57
refl 1395
law 3434
subst 3433 1394 112 1669 3435
spec 1358 100 1365
subst 3431 1395 275 3436 3437
refl 3396
law 3439
subst 3430 1278 275 3438 3440
subst 3400 3401 3113 3428 3441
spec 1374 100 1383
subst 3394 3396 3113 3442 3443
refl 3391
law 3445
subst 3393 3385 3113 3444 3446
+ 1 3388
= 3389 3448
= 3387 1
* 1 1627
* 5 1629
= 3452 46
refl 3451
law 3454
subst 3453 1627 118 1632 3455
spec 1406 100 1408
subst 3450 3451 270 3456 3457
refl 3386
law 3459
subst 3449 3384 270 3458 3460
subst 3390 3391 3114 3447 3461
spec 1417 100 1424
subst 3383 3386 3114 3462 3463
= 245 1697
refl 208
law 3466
subst 3465 90 1267 1539 3467
subst 3380 3381 3114 3464 3468
refl 210
law 3470
subst 3379 208 3114 3469 3471
subst 3112 3280 3118 3377 3472
subst 3112 3118 300 3279 3473
refl 3109
law 3475
subst 3111 210 300 3474 3476
+ 1 252
= 253 3478
= 217 1
+ 274 184
+ 273 3481
+ 271 3482
+ 268 3483
+ 1089 3484
+ 322 105
+ 321 3486
+ 320 3487
+ 275 3488
+ 1094 3489
= 3490 1
+ 182 301
+ 274 3492
+ 273 3493
+ 271 3494
+ 268 3495
+ 180 3496
+ 103 323
+ 322 3498
+ 321 3499
+ 320 3500
+ 275 3501
+ 101 3502
= 3503 1
+ 180 3495
+ 268 3505
+ 101 3501
+ 275 3507
= 3508 334
= 3507 1
+ 180 3494
+ 271 3511
+ 101 3500
+ 320 3513
= 3514 397
= 3513 1
+ 180 3493
+ 273 3517
+ 101 3499
+ 321 3519
= 3520 453
= 3519 1
+ 180 3492
+ 274 3523
+ 101 3498
+ 322 3525
= 3526 455
+ 101 618
+ 103 620
= 3528 3529
spec 2772 182 2773
spec 3530 301 3531
refl 3524
law 3533
subst 3527 3523 303 3532 3534
+ 101 455
+ 322 620
= 3536 3537
spec 2772 274 2773
spec 3538 3492 3539
subst 3522 3524 304 3535 3540
refl 3518
law 3542
subst 3521 3517 304 3541 3543
+ 101 453
+ 321 620
= 3545 3546
spec 2772 273 2773
spec 3547 3493 3548
subst 3516 3518 305 3544 3549
refl 3512
law 3551
subst 3515 3511 305 3550 3552
+ 101 397
+ 320 620
= 3554 3555
spec 2772 271 2773
spec 3556 3494 3557
subst 3510 3512 306 3553 3558
refl 3506
law 3560
subst 3509 3505 306 3559 3561
+ 101 334
+ 275 620
= 3563 3564
spec 2772 268 2773
spec 3565 3495 3566
subst 3504 3506 307 3562 3567
+ 101 3484
+ 180 3569
+ 99 3489
+ 101 3571
= 3572 620
= 3571 1
+ 101 3483
+ 268 3575
+ 99 3488
+ 275 3577
= 3578 334
= 3577 1
+ 101 3482
+ 271 3581
+ 99 3487
+ 320 3583
= 3584 397
= 3583 1
+ 101 3481
+ 273 3587
+ 99 3486
+ 321 3589
= 3590 453
= 3589 1
+ 101 184
+ 274 3593
+ 99 105
+ 322 3595
= 3596 455
= 3595 1
+ 101 183
+ 182 3599
+ 99 104
+ 103 3601
= 3602 618
spec 1178 183 1179
refl 3600
law 3605
subst 3603 3599 301 3604 3606
spec 1186 183 1193
subst 3598 3600 3492 3607 3608
refl 3594
law 3610
subst 3597 3593 3492 3609 3611
+ 99 455
+ 322 1176
= 3613 3614
spec 1191 274 1192
spec 3615 184 3616
subst 3592 3594 3493 3612 3617
refl 3588
law 3619
subst 3591 3587 3493 3618 3620
spec 1201 3481 1202
subst 3586 3588 3494 3621 3622
refl 3582
law 3624
subst 3585 3581 3494 3623 3625
+ 99 397
+ 320 1176
= 3627 3628
spec 1191 271 1192
spec 3629 3482 3630
subst 3580 3582 3495 3626 3631
refl 3576
law 3633
subst 3579 3575 3495 3632 3634
spec 1210 3483 1211
subst 3574 3576 3496 3635 3636
refl 3570
law 3638
subst 3573 3569 3496 3637 3639
+ 1094 1
+ 101 1176
= 3641 3642
spec 3038 101 3039
spec 3643 3484 3644
subst 3491 3570 3497 3640 3645
subst 3491 3497 307 3568 3646
+ 1089 192
+ 1094 216
= 3649 3641
= 216 1
+ 273 274
+ 271 3652
+ 268 3653
+ 184 3654
+ 321 322
+ 320 3656
+ 275 3657
+ 105 3658
= 3659 1
+ 274 183
+ 273 3661
+ 271 3662
+ 268 3663
+ 182 3664
+ 322 104
+ 321 3666
+ 320 3667
+ 275 3668
+ 103 3669
= 3670 1
+ 182 3663
+ 268 3672
+ 103 3668
+ 275 3674
= 3675 334
= 3674 1
+ 182 3662
+ 271 3678
+ 103 3667
+ 320 3680
= 3681 397
= 3680 1
+ 182 3661
+ 273 3684
+ 103 3666
+ 321 3686
= 3687 453
+ 103 455
+ 322 618
= 3689 3690
spec 2684 274 2685
spec 3691 183 3692
refl 3685
law 3694
subst 3688 3684 3481 3693 3695
+ 103 453
+ 321 618
= 3697 3698
spec 2684 273 2685
spec 3699 3661 3700
subst 3683 3685 3482 3696 3701
refl 3679
law 3703
subst 3682 3678 3482 3702 3704
+ 103 397
+ 320 618
= 3706 3707
spec 2684 271 2685
spec 3708 3662 3709
subst 3677 3679 3483 3705 3710
refl 3673
law 3712
subst 3676 3672 3483 3711 3713
+ 103 334
+ 275 618
= 3715 3716
spec 2684 268 2685
spec 3717 3663 3718
subst 3671 3673 3484 3714 3719
+ 183 3654
+ 182 3721
+ 104 3658
+ 103 3723
= 3724 618
= 3723 1
+ 183 3653
+ 268 3727
+ 104 3657
+ 275 3729
= 3730 334
= 3729 1
+ 183 3652
+ 271 3733
+ 104 3656
+ 320 3735
= 3736 397
= 3735 1
+ 183 274
+ 273 3739
+ 104 322
+ 321 3741
= 3742 453
+ 1 104
= 736 3744
spec 15 183 98
spec 3745 274 3746
refl 3740
law 3748
subst 3743 3739 3661 3747 3749
spec 1142 274 1143
subst 3738 3740 3662 3750 3751
refl 3734
law 3753
subst 3737 3733 3662 3752 3754
+ 104 397
+ 320 736
= 3756 3757
spec 1124 271 1125
spec 3758 3652 3759
subst 3732 3734 3663 3755 3760
refl 3728
law 3762
subst 3731 3727 3663 3761 3763
spec 1151 3653 1152
subst 3726 3728 3664 3764 3765
refl 3722
law 3767
subst 3725 3721 3664 3766 3768
+ 105 1
= 3770 1132
spec 3053 183 3054
spec 3771 3654 3772
subst 3660 3722 3665 3769 3773
subst 3660 3665 3484 3720 3774
= 216 3770
= 215 1
+ 268 271
+ 3652 3778
+ 275 320
+ 3656 3780
= 3781 1
+ 271 274
+ 268 3783
+ 273 3784
+ 320 322
+ 275 3786
+ 321 3787
= 3788 1
+ 273 3783
+ 268 3790
+ 321 3786
+ 275 3792
= 3793 334
+ 321 397
+ 320 453
= 3795 3796
spec 2565 271 2566
spec 3797 274 3798
refl 3791
law 3800
subst 3794 3790 3653 3799 3801
+ 321 334
+ 275 453
= 3803 3804
spec 2565 268 2566
spec 3805 3783 3806
subst 3789 3791 3654 3802 3807
+ 274 3778
+ 273 3809
+ 322 3780
+ 321 3811
= 3812 453
= 3811 1
+ 274 271
+ 268 3815
+ 322 320
+ 275 3817
= 3818 334
+ 1 322
= 455 3820
spec 15 274 98
spec 3821 271 3822
refl 3816
law 3824
subst 3819 3815 3783 3823 3825
spec 1079 271 1080
subst 3814 3816 3784 3826 3827
refl 3810
law 3829
subst 3813 3809 3784 3828 3830
+ 3656 1
= 3832 1063
spec 3078 274 3079
spec 3833 3778 3834
subst 3782 3810 3785 3831 3835
subst 3782 3785 3654 3808 3836
+ 3652 190
+ 3656 124
= 3839 3832
= 124 1
* 2341 1
* 2343 5
= 3843 1
* 188 1
+ 3845 2436
* 111 5
+ 2347 3847
= 3848 1
+ 268 2436
+ 275 3847
= 3851 334
= 3847 1
* 100 1397
* 76 1555
= 3855 1
* 1427 79
spec 2232 79 2233
* 2235 79
* 2237 106
= 3860 1349
refl 3859
law 3862
subst 3861 2235 1427 2242 3863
= 1 3860
spec 2249 79 2256
subst 3865 3859 3854 3866 3863
subst 3856 3859 3857 3864 3867
subst 3856 3857 271 3858 3868
* 76 247
= 3870 2230
refl 2437
law 3872
subst 3871 80 1397 1789 3873
spec 2391 1 2392
subst 3853 2437 3854 3874 3875
subst 3853 3854 271 3869 3876
refl 3850
law 3878
subst 3852 2436 271 3877 3879
+ 1 3847
= 3848 3881
= 2347 1
* 17 1263
= 2357 1
* 2283 77
spec 2288 77 2289
* 57 77
= 2366 1397
refl 3888
law 3890
subst 3889 57 2283 2296 3891
= 1 2366
spec 1362 77 2303
subst 3893 3888 3884 3894 3891
subst 3885 3888 3886 3892 3895
subst 3885 3886 268 3887 3896
* 17 87
= 2383 2235
refl 3898
law 3900
subst 3899 87 1263 1520 3901
spec 2438 1 2439
subst 3883 3898 3884 3902 3903
subst 3883 3884 268 3897 3904
refl 3846
law 3906
subst 3882 3845 268 3905 3907
subst 3849 3850 3778 3880 3908
spec 2449 1 2456
subst 3844 3846 3778 3909 3910
= 124 51
refl 190
law 3913
subst 3912 189 2341 2464 3914
subst 3841 3842 3778 3911 3915
refl 3838
law 3917
subst 3840 190 3778 3916 3918
+ 1 124
= 215 3920
= 167 1
* 185 5
* 118 5
+ 3923 3924
* 107 17
* 108 17
+ 3926 3927
= 3928 1
+ 273 3924
+ 321 3927
= 3931 453
= 3927 1
* 100 1550
* 76 185
= 3935 1
* 2285 77
spec 2363 77 2364
* 1359 77
* 2367 79
= 3940 1397
refl 3939
law 3942
subst 3941 1359 2285 2370 3943
= 1 3940
spec 2377 77 2378
subst 3945 3939 3934 3946 3943
subst 3936 3939 3937 3944 3947
subst 3936 3937 274 3938 3948
* 100 78
* 76 246
= 3951 2230
refl 3950
law 3953
subst 3952 78 1550 1795 3954
spec 2269 5 2270
subst 3933 3950 3934 3955 3956
subst 3933 3934 274 3949 3957
refl 3930
law 3959
subst 3932 3924 274 3958 3960
+ 1 3927
= 3928 3962
= 3926 1
* 17 1264
* 100 1269
= 3966 1
* 2405 79
spec 2410 79 2411
* 56 79
* 2414 106
= 3971 1349
refl 3970
law 3973
subst 3972 56 2405 2417 3974
= 1 3971
spec 2424 79 2425
subst 3976 3970 3965 3977 3974
subst 3967 3970 3968 3975 3978
subst 3967 3968 273 3969 3979
* 17 86
* 100 241
= 3982 2235
refl 3981
law 3984
subst 3983 86 1264 1526 3985
spec 2314 5 2315
subst 3964 3981 3965 3986 3987
subst 3964 3965 273 3980 3988
refl 3925
law 3990
subst 3963 3923 273 3989 3991
subst 3929 3930 3652 3961 3992
spec 2324 5 2332
subst 3922 3925 3652 3993 3994
refl 191
law 3996
subst 3921 187 3652 3995 3997
subst 3777 3838 3779 3919 3998
subst 3777 3779 3654 3837 3999
refl 192
law 4001
subst 3776 191 3654 4000 4002
subst 3651 3655 3484 3775 4003
refl 3648
law 4005
subst 3650 192 3484 4004 4006
+ 1 216
= 217 4008
refl 193
law 4010
subst 4009 181 1089 1180 4011
subst 3480 3648 3485 4007 4012
subst 3480 3485 307 3647 4013
refl 212
law 4015
subst 3479 193 307 4014 4016
subst 254 3109 2495 3477 4017
subst 254 2495 290 3108 4018
subst 254 290 255 2494 4019
subst 254 255 213 267 4020
mp 214 240 4021
intro 4022
+ 1697 259
+ 245 1427
= 4024 4025
= 1 250
subst 4027 83 90 98 1806
+ 208 206
refl 4029
law 4030
subst 4026 90 83 4028 4031
mp 211 4023 4032
mp 203 204 4033
intro 4034
mp 178 179 4035
intro 4036
mp 166 98 4037
intro 4038
gen 4039
mp 94 98 4040
intro 4041
dne 4042
mp 135 98 4043
intro 4044
gen 4045
mp 97 98 4046
intro 4047
dne 4048
intro 4049
gen 4050
gen 4051
gen 4052
gen 4053
gen 4054
gen 4055
gen 4056
gen 4057
intro 4058
s 1
* 56 4060
* 5 4060
* 17 4062
= 4061 4063
imp 71 4064
all 4065
* 46 0
* 1 0
* 5 4068
= 4067 4069
ind 71
* 56 0
= 4072 1
= 0 1
* 5 0
* 17 0
= 4076 57
= 1 4075
mul0 1
law 4079
refl 4068
law 4081
subst 4078 4068 0 4080 4082
refl 4075
law 4084
subst 4077 0 4068 4083 4085
= 1 4076
mul0 5
law 4088
subst 4087 4075 0 4089 4085
subst 4074 4075 4069 4086 4090
mul0 46
law 4092
subst 4073 0 4069 4091 4093
mp 4070 4071 4094
* 2414 6
= 4096 1
+ 69 56
* 2414 5
+ 4099 2414
= 4100 1
+ 70 56
* 100 56
+ 4103 2414
= 4104 1
+ 46 5
* 17 4106
+ 56 17
* 100 4108
= 4109 2235
* 17 6
= 1 4111
mulS 5 1
law 4113
refl 4062
law 4115
subst 4112 4062 4106 4114 4116
refl 4107
law 4118
subst 4110 4106 4062 4117 4119
= 1 4109
+ 56 1
* 100 4122
+ 4103 2235
= 4123 4124
* 76 8
+ 2237 2230
= 4126 4127
all 4128
spec 61 17 98
spec 4129 46 4130
spec 4125 5 4131
subst 4121 4107 4102 4132 4119
subst 4105 4107 4063 4120 4133
+ 1 2414
= 4100 4135
refl 4098
law 4137
subst 4136 69 70 98 4138
subst 4101 4102 4063 4134 4139
mulS 56 1
law 4141
subst 4097 4098 4063 4140 4142
intro 4143
gen 4144
mp 4066 4095 4145
gen 4146
gen 4147
mp 74 4059 4148
intro 4149
+ 100 17
* 4151 5
= 4152 1
* 1 18
* 5 4151
= 4155 1
+ 2283 51
+ 2285 2405
= 4158 1
+ 57 51
+ 1359 2405
+ 1359 1
= 4161 4162
spec 53 1 98
spec 52 5 4164
refl 4160
law 4166
subst 4163 51 46 4165 4167
+ 1 2405
= 4158 4169
spec 52 17 4164
refl 4157
law 4172
subst 4170 2283 57 4171 4173
subst 4159 4160 64 4168 4174
+ 100 1
* 5 4176
+ 2285 46
= 4177 4178
spec 61 1 98
spec 60 17 4180
spec 4179 5 4181
subst 4156 4157 64 4175 4182
* 4151 1
* 1 4151
= 4184 4185
spec 53 18 98
spec 4186 1 4187
subst 4153 4154 64 4183 4188
gen 4189
gen 4190
gen 4191
mp 68 4150 4192
intro 4193
+ 5 4060
* 17 4195
* 17 4060
+ 56 4197
= 4196 4198
imp 59 4199
all 4200
+ 1 0
* 5 4202
+ 46 4075
= 4203 4204
ind 59
+ 5 0
* 17 4207
= 4208 1
= 56 1
+ 46 0
+ 56 0
= 4212 4122
refl 4211
law 4214
subst 4213 0 4075 4090 4215
= 1 4212
add0 46
law 4218
subst 4217 4211 46 4219 4215
subst 4210 4211 4204 4216 4220
= 4208 57
add0 1
law 4223
refl 4203
law 4225
subst 4222 4202 1 4224 4226
subst 4209 46 4204 4221 4227
mp 4205 4206 4228
+ 17 6
* 100 4230
= 4231 1
* 17 9
s 18
* 100 4234
= 4235 1
+ 55 17
* 100 18
+ 4238 100
= 4239 1
+ 58 17
+ 2414 1359
+ 4242 100
= 4243 1
+ 57 17
+ 56 4245
+ 1359 100
+ 2414 4247
+ 2414 1
= 4248 4249
* 100 6
= 1 4251
mulS 17 1
law 4253
refl 4197
law 4255
subst 4252 4197 4245 4254 4256
refl 4246
law 4258
subst 4250 4245 4197 4257 4259
+ 4242 1
+ 2414 4162
= 4261 4262
+ 1583 5
+ 4264 1
+ 1583 8
= 4265 4266
all 4267
spec 23 56 98
spec 4268 57 4269
spec 4263 17 4270
subst 4244 4246 4198 4260 4271
+ 1 100
= 4239 4273
refl 4237
law 4275
subst 4274 55 58 98 4276
subst 4240 4241 4198 4272 4277
mulS 17 8
law 4279
subst 4236 4237 4198 4278 4280
= 4231 2235
addS 5 1
law 4283
refl 4196
law 4285
subst 4282 4195 9 4284 4286
subst 4232 4233 4198 4281 4287
intro 4288
gen 4289
mp 4201 4229 4290
gen 4291
gen 4292
mp 62 4194 4293
intro 4294
* 4060 5
= 4062 4296
imp 52 4297
all 4298
= 4068 42
ind 52
= 4075 1
* 0 5
= 1 4303
spec 43 1 98
refl 42
law 4306
subst 4304 42 0 4305 4307
subst 4302 0 42 4308 4080
mp 4300 4301 4309
= 4111 1
= 4108 1
+ 51 5
* 6 17
= 1 4314
spec 49 1 98
spec 48 5 4316
refl 4296
law 4318
subst 4315 4296 4313 4317 4319
+ 1 17
= 4108 4321
refl 4106
law 4323
subst 4322 46 51 98 4324
subst 4312 4313 4296 4320 4325
subst 4311 4106 4296 4326 4114
intro 4327
gen 4328
mp 4299 4310 4329
gen 4330
mp 54 4295 4331
intro 4332
* 6 4060
+ 4062 4060
= 4334 4335
imp 48 4336
all 4337
* 4060 0
+ 4068 0
= 4339 4340
ind 48
* 6 0
= 4343 1
+ 4075 0
= 1 4345
add0 4068
law 4347
refl 4340
law 4349
subst 4346 4340 4068 4348 4350
subst 4074 4068 4340 4351 4083
mul0 4060
law 4353
subst 4344 0 4340 4352 4354
mp 4341 4342 4355
s 17
* 4357 6
= 4358 1
+ 45 6
* 4357 5
+ 4361 4357
= 4362 1
+ 47 6
+ 56 5
+ 4365 4357
= 4366 1
+ 47 5
s 4368
+ 4365 17
s 4370
= 4371 1
+ 4106 1
s 4373
+ 4108 5
s 4375
= 4376 1
+ 4106 4060
+ 4108 6
+ 1 6
= 4379 4380
refl 4378
law 4382
subst 4381 4106 4062 4117 4383
= 1 4379
addS 4106 1
law 4386
subst 4385 4378 4374 4387 4383
subst 4377 4378 4335 4384 4388
= 4371 4060
+ 4365 1
+ 4122 5
= 4391 4392
+ 2414 5
+ 4394 1
+ 4249 5
= 4395 4396
all 4397
spec 29 46 98
spec 4398 1 4399
spec 4393 5 4400
refl 4369
law 4402
subst 4390 4368 4373 4401 4403
subst 4372 4374 4335 4389 4404
addS 47 5
law 4406
subst 4367 4369 4335 4405 4407
+ 1 4357
= 4362 4409
refl 4360
law 4411
subst 4410 45 47 98 4412
subst 4363 4364 4335 4408 4413
mulS 6 1
law 4415
subst 4359 4360 4335 4414 4416
intro 4417
gen 4418
mp 4338 4356 4419
gen 4420
mp 50 4333 4421
intro 4422
* 0 4060
= 4424 0
imp 43 4425
all 4426
* 0 0
= 4428 0
ind 43
mul0 0
law 4431
mp 4429 4430 4432
* 0 6
= 4434 1
+ 42 0
+ 4303 0
= 4437 1
add0 42
law 4439
subst 4438 42 0 98 4440
mulS 0 1
law 4442
subst 4435 4436 0 4441 4443
intro 4444
gen 4445
mp 4427 4433 4446
mp 44 4423 4447
intro 4448
+ 17 4060
= 4450 4195
imp 4451 37
imp 38 4452
all 4453
= 4207 4202
= 5 1
imp 4455 4456
ind 38
= 17 1
+ 17 0
= 4460 1
subst 4461 4202 1 4224 98
= 1 4460
add0 5
law 4464
refl 4207
law 4466
subst 4463 4207 5 4465 4467
subst 4459 4207 1 4462 4468
intro 4469
mp 4457 4458 4470
s 25
= 4472 9
inj 25 8
law 4474
+ 100 5
s 4476
= 4477 1
+ 100 6
= 4479 1
subst 4480 4195 9 4284 98
= 1 4479
addS 17 1
law 4483
refl 4450
law 4485
subst 4482 4450 4472 4484 4486
subst 4478 4450 9 4481 4487
mp 4473 4475 4488
mp 36 98 4489
intro 4490
intro 4491
gen 4492
mp 4454 4471 4493
gen 4494
gen 4495
mp 41 4449 4496
intro 4497
+ 100 18
= 4499 1
+ 4151 5
= 4501 1
+ 5 17
+ 4503 1
+ 17 100
+ 4505 1
+ 17 4176
= 4506 4507
+ 4476 1
+ 100 8
= 4509 4510
all 4511
spec 23 5 98
spec 4512 17 4513
spec 4508 1 4514
= 4501 13
= 4176 4273
spec 15 17 98
spec 4517 5 4518
refl 19
law 4520
subst 4516 18 4503 4519 4521
subst 4502 4504 31 4515 4522
= 1 4501
+ 4151 1
+ 100 25
= 4525 4526
+ 76 5
+ 4528 1
+ 76 8
= 4529 4530
all 4531
spec 23 17 98
spec 4532 5 4533
spec 4527 1 4534
subst 4524 19 20 4535 4521
subst 4500 19 31 4523 4536
gen 4537
gen 4538
gen 4539
mp 35 4498 4540
intro 4541
+ 17 13
+ 4476 17
= 1 4544
spec 4532 1 4533
spec 4511 5 4546
refl 26
law 4548
subst 4545 26 4543 4547 4549
= 4499 4176
= 25 4321
spec 15 5 98
spec 4552 1 4553
refl 20
law 4555
subst 4551 8 13 4554 4556
subst 4500 4543 26 4550 4557
subst 4502 20 26 4558 4535
gen 4559
gen 4560
gen 4561
mp 30 4542 4562
intro 4563
+ 18 4060
+ 17 4195
= 4565 4566
imp 21 4567
all 4568
+ 8 0
+ 5 4202
= 4570 4571
ind 21
+ 18 0
= 4574 1
= 18 25
= 1 4207
refl 4202
law 4578
subst 4577 4202 1 4224 4579
refl 8
law 4581
subst 4576 1 4202 4580 4582
add0 8
law 4584
subst 4575 8 4571 4583 4585
mp 4572 4573 4586
+ 4151 6
= 4588 1
s 19
s 4501
= 4591 1
s 20
s 4499
= 4594 1
+ 17 9
+ 100 4234
= 4597 4176
= 1 4230
refl 4195
law 4600
subst 4599 4195 9 4284 4601
refl 4596
law 4603
subst 4598 9 4195 4602 4604
= 1 4597
addS 17 8
law 4607
subst 4606 4596 4593 4608 4604
subst 4595 4596 4566 4605 4609
= 4591 4060
refl 4590
law 4612
subst 4611 19 20 98 4613
subst 4592 4593 4566 4610 4614
addS 18 1
law 4616
subst 4589 4590 4566 4615 4617
intro 4618
gen 4619
mp 4569 4587 4620
gen 4621
gen 4622
mp 24 4564 4623
intro 4624
+ 4060 5
= 4195 4626
imp 14 4627
all 4628
= 4202 2
ind 14
= 4207 1
+ 0 5
= 1 4633
spec 3 1 98
refl 2
law 4636
subst 4634 2 1 4635 4637
subst 4632 1 2 4638 4224
mp 4630 4631 4639
= 4230 1
= 4234 1
s 13
+ 6 17
= 1 4644
spec 11 1 98
spec 10 5 4646
refl 4626
law 4648
subst 4645 4626 4643 4647 4649
= 4234 4060
refl 9
law 4652
subst 4651 8 13 98 4653
subst 4642 4643 4626 4650 4654
subst 4641 9 4626 4655 4284
intro 4656
gen 4657
mp 4629 4640 4658
gen 4659
mp 16 4625 4660
intro 4661
+ 6 4060
s 4195
= 4663 4664
imp 10 4665
all 4666
+ 4060 0
s 4202
= 4668 4669
ind 10
+ 6 0
= 4672 1
= 6 4060
refl 4060
law 4675
subst 4674 1 4202 4580 4676
add0 4060
law 4678
subst 4673 4060 4669 4677 4679
mp 4670 4671 4680
+ 4357 6
= 4682 1
s 7
+ 4357 5
s 4685
= 4686 1
s 9
s 4234
= 4689 4060
refl 4688
law 4691
subst 4690 9 4195 4602 4692
= 4686 4060
refl 4684
law 4695
subst 4694 7 9 98 4696
subst 4687 4688 4664 4693 4697
addS 6 1
law 4699
subst 4683 4684 4664 4698 4700
intro 4701
gen 4702
mp 4667 4681 4703
gen 4704
mp 12 4662 4705
intro 4706
+ 0 4060
= 4708 4060
imp 3 4709
all 4710
+ 0 0
= 4712 0
ind 3
add0 0
law 4715
mp 4713 4714 4716
+ 0 6
= 4718 1
s 2
s 4633
= 4721 4060
refl 4720
law 4723
subst 4722 2 1 98 4724
addS 0 1
law 4726
subst 4719 4720 4060 4725 4727
intro 4728
gen 4729
mp 4711 4717 4730
mp 4 4707 4731"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((n6 * n2) + (n7 * n3)) + (((n7 * n4) + (n6 * n5)) + ((((n7 * n0) + (n6 * n1)) * n8) + (((n6 * n0) + (n7 * n1)) * n9)))) = (((n7 * n2) + (n6 * n3)) + (((n6 * n4) + (n7 * n5)) + ((((n6 * n0) + (n7 * n1)) * n8) + (((n7 * n0) + (n6 * n1)) * n9))))) → False)) → False) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n5 + ((n1 * n8) + (n0 * n9)))) = (n3 + (n4 + ((n0 * n8) + (n1 * n9))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((((n6 * n2) + (n7 * n3)) + (((n7 * n4) + (n6 * n5)) + ((((n7 * n0) + (n6 * n1)) * n8) + (((n6 * n0) + (n7 * n1)) * n9)))) = (((n7 * n2) + (n6 * n3)) + (((n6 * n4) + (n7 * n5)) + ((((n6 * n0) + (n7 * n1)) * n8) + (((n7 * n0) + (n6 * n1)) * n9)))))))))))))))) :=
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
