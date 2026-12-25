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
+ 0 1
v n2
v n6
v n1
* 4 5
v n0
* 0 7
+ 6 8
+ 3 9
+ 2 10
v n4
+ 4 12
v n3
* 0 5
* 4 7
+ 15 16
+ 14 17
+ 13 18
= 11 19
bot
imp 20 21
all 22
imp 23 21
imp 24 21
all 25
imp 26 21
+ 1 10
+ 12 18
= 28 29
imp 30 21
all 31
imp 32 21
imp 33 21
all 34
imp 35 21
imp 27 36
imp 36 27
imp 38 21
imp 37 39
imp 40 21
all 41
all 42
all 43
all 44
all 45
all 46"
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
v n5
v n6
* 74 5
v n7
* 76 1
+ 75 77
+ 17 78
+ 73 79
v n4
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
+ 76 73
+ 96 79
+ 74 81
+ 98 86
= 97 99
imp 100 89
all 101
imp 102 89
imp 103 89
all 104
imp 105 89
imp 95 106
imp 106 95
hyp
v n8
* 110 1
+ 83 111
+ 82 112
+ 74 113
* 110 5
+ 115 77
+ 81 116
+ 73 117
= 114 118
imp 119 89
all 120
imp 121 89
imp 122 89
all 123
imp 124 89
v n9
* 126 1
+ 115 127
+ 81 128
+ 76 129
* 126 5
+ 131 111
+ 73 132
+ 74 133
= 130 134
imp 135 89
all 136
imp 137 89
imp 138 89
all 139
imp 140 89
* 76 17
+ 142 111
+ 82 143
+ 74 144
* 110 17
+ 146 77
+ 81 147
+ 73 148
= 145 149
imp 150 89
all 151
imp 152 89
spec 139 5 109
+ 45 1
* 76 155
+ 75 156
+ 17 157
+ 73 158
* 74 155
+ 83 160
+ 82 161
+ 81 162
= 159 163
spec 151 155 109
* 97 45
* 99 0
+ 166 167
* 99 45
* 97 0
+ 169 170
= 168 171
+ 159 171
+ 163 171
= 173 174
+ 45 5
* 110 176
+ 142 177
+ 82 178
+ 74 179
+ 180 1
* 76 176
+ 146 182
+ 81 183
+ 73 184
+ 185 1
= 181 186
= 180 185
imp 187 188
* 110 82
+ 45 17
* 126 191
+ 190 192
+ 81 193
+ 76 194
+ 195 1
= 196 8
= 195 5
imp 197 198
all 199
spec 40 159 109
spec 200 163 201
spec 189 171 202
mp 175 203 109
intro 204
+ 146 83
+ 81 206
+ 96 207
* 208 45
+ 110 74
+ 142 115
+ 82 211
+ 210 212
* 213 0
+ 209 214
+ 180 215
= 216 1
+ 163 168
+ 185 215
= 186 219
* 213 45
* 208 0
+ 221 222
= 1 223
refl 168
law 225
subst 224 168 171 109 226
refl 174
law 228
subst 220 171 168 227 229
* 1 74
* 1 76
* 5 74
* 5 76
+ 74 76
+ 73 235
+ 81 236
+ 82 237
+ 17 238
+ 234 239
+ 233 240
+ 232 241
+ 231 242
+ 185 223
= 1 244
= 244 1
+ 81 74
+ 82 247
+ 234 248
+ 231 249
+ 73 76
+ 17 251
+ 233 252
+ 232 253
+ 250 254
* 17 110
+ 81 251
+ 256 257
+ 234 258
* 5 110
* 17 76
+ 74 110
+ 82 262
+ 261 263
+ 260 264
+ 259 265
= 266 1
+ 249 254
+ 231 268
+ 258 265
+ 234 270
+ 234 1
= 271 272
= 270 1
+ 233 239
+ 232 275
+ 234 276
+ 76 110
+ 74 278
+ 73 279
+ 81 280
+ 82 281
+ 261 282
+ 260 283
+ 256 284
= 285 1
+ 234 275
+ 232 287
+ 256 283
+ 260 289
+ 260 1
= 290 291
+ 261 1
+ 256 293
+ 256 1
+ 261 295
= 294 296
* 82 126
+ 298 8
+ 298 1
+ 5 300
= 299 301
all 302
spec 34 234 109
spec 303 233 304
spec 297 239 305
refl 288
law 307
subst 292 287 241 306 308
+ 256 291
+ 260 295
= 310 311
spec 303 232 304
spec 312 275 313
subst 286 288 242 309 314
+ 248 254
+ 234 316
+ 257 265
+ 256 318
= 319 295
= 318 1
+ 17 237
+ 233 322
+ 232 323
+ 82 324
+ 82 280
+ 261 326
+ 260 327
+ 81 328
= 329 1
+ 82 323
+ 232 331
+ 81 327
+ 260 333
= 334 291
= 333 1
+ 82 322
+ 233 337
+ 81 326
+ 261 339
= 340 293
+ 82 1
+ 81 342
+ 81 1
+ 82 344
= 343 345
+ 73 8
+ 73 1
+ 5 348
= 347 349
all 350
spec 34 82 109
spec 351 17 352
spec 346 237 353
refl 338
law 355
subst 341 337 239 354 356
+ 81 293
+ 261 344
= 358 359
spec 351 233 352
spec 360 322 361
subst 336 338 275 357 362
refl 332
law 364
subst 335 331 275 363 365
+ 81 291
+ 260 344
= 367 368
spec 351 232 352
spec 369 323 370
subst 330 332 276 366 371
+ 247 254
+ 82 373
+ 251 265
+ 81 375
= 376 344
= 375 1
+ 17 236
+ 233 379
+ 232 380
+ 81 381
+ 82 279
+ 261 383
+ 260 384
+ 73 385
= 386 1
+ 81 380
+ 232 388
+ 73 384
+ 260 390
= 391 291
= 390 1
+ 81 379
+ 233 394
+ 73 383
+ 261 396
= 397 293
+ 73 342
+ 82 348
= 399 400
+ 74 8
+ 74 1
+ 5 403
= 402 404
all 405
spec 34 81 109
spec 406 17 407
spec 401 236 408
refl 395
law 410
subst 398 394 322 409 411
+ 73 293
+ 261 348
= 413 414
spec 406 233 407
spec 415 379 416
subst 393 395 323 412 417
refl 389
law 419
subst 392 388 323 418 420
+ 73 291
+ 260 348
= 422 423
spec 406 232 407
spec 424 380 425
subst 387 389 324 421 426
+ 74 254
+ 81 428
+ 76 265
+ 73 430
= 431 348
= 430 1
+ 74 253
+ 232 434
+ 76 264
+ 260 436
= 437 291
= 436 1
+ 74 252
+ 233 440
+ 76 263
+ 261 442
= 443 293
= 442 1
+ 74 251
+ 17 446
+ 76 262
+ 82 448
= 449 342
+ 76 403
+ 76 1
+ 74 452
= 451 453
+ 110 8
+ 110 1
+ 5 456
= 455 457
all 458
spec 34 74 109
spec 459 73 460
spec 454 76 461
refl 447
law 463
subst 450 446 236 462 464
+ 76 342
+ 82 452
= 466 467
spec 459 17 460
spec 468 251 469
subst 445 447 379 465 470
refl 441
law 472
subst 444 440 379 471 473
+ 76 293
+ 261 452
= 475 476
spec 459 233 460
spec 477 252 478
subst 439 441 380 474 479
refl 435
law 481
subst 438 434 380 480 482
+ 76 291
+ 260 452
= 484 485
spec 459 232 460
spec 486 253 487
subst 433 435 381 483 488
refl 429
law 490
subst 432 428 381 489 491
+ 251 1
+ 73 452
= 493 494
+ 74 5
+ 496 1
= 497 402
all 498
spec 23 81 109
spec 499 74 500
spec 495 254 501
subst 378 429 382 492 502
subst 378 382 324 427 503
refl 374
law 505
subst 377 373 324 504 506
+ 257 1
+ 81 493
= 508 509
+ 73 5
+ 511 1
= 512 347
all 513
spec 23 82 109
spec 514 247 515
spec 510 254 516
subst 321 374 325 507 517
subst 321 325 276 372 518
refl 317
law 520
subst 320 316 276 519 521
+ 258 1
+ 256 508
= 523 524
+ 298 5
+ 526 1
= 527 299
all 528
spec 23 234 109
spec 529 248 530
spec 525 254 531
subst 274 317 277 522 532
subst 274 277 242 315 533
refl 269
law 535
subst 273 268 242 534 536
+ 259 1
+ 234 523
= 538 539
+ 256 5
+ 541 1
+ 256 8
= 542 543
all 544
spec 23 231 109
spec 545 249 546
spec 540 254 547
subst 267 269 243 537 548
+ 250 168
+ 259 223
= 551 538
= 223 1
+ 254 0
add0 254
law 555
+ 254 167
+ 265 222
+ 265 1
= 558 559
= 222 1
* 250 0
mul0 250
law 563
* 1 0
= 222 565
= 208 1
+ 234 82
+ 231 568
+ 247 569
+ 256 81
+ 234 571
+ 251 572
= 573 1
+ 82 74
+ 234 575
+ 231 576
+ 81 577
+ 81 76
+ 256 579
+ 234 580
+ 73 581
= 582 1
+ 81 576
+ 231 584
+ 73 580
+ 234 586
= 587 272
= 586 1
+ 81 575
+ 234 590
+ 73 579
+ 256 592
= 593 295
+ 73 344
+ 81 348
= 595 596
spec 406 82 407
spec 597 74 598
refl 591
law 600
subst 594 590 248 599 601
+ 73 295
+ 256 348
= 603 604
spec 406 234 407
spec 605 575 606
subst 589 591 249 602 607
refl 585
law 609
subst 588 584 249 608 610
+ 73 272
+ 234 348
= 612 613
spec 406 231 407
spec 614 576 615
subst 583 585 250 611 616
+ 74 569
+ 81 618
+ 76 572
+ 73 620
= 621 348
= 620 1
+ 74 568
+ 231 624
+ 76 571
+ 234 626
= 627 272
= 626 1
+ 74 82
+ 234 630
+ 76 81
+ 256 632
= 633 295
+ 1 76
= 452 635
spec 15 74 109
spec 636 82 637
refl 631
law 639
subst 634 630 575 638 640
+ 76 295
+ 256 452
= 642 643
spec 459 234 460
spec 644 82 645
subst 629 631 576 641 646
refl 625
law 648
subst 628 624 576 647 649
+ 76 272
+ 234 452
= 651 652
spec 459 231 460
spec 653 568 654
subst 623 625 577 650 655
refl 619
law 657
subst 622 618 577 656 658
spec 495 569 501
subst 574 619 578 659 660
subst 574 578 250 617 661
+ 247 86
+ 251 207
= 664 493
= 207 1
+ 231 234
+ 82 667
+ 234 256
+ 81 669
= 670 1
+ 82 234
+ 231 672
+ 81 256
+ 234 674
= 675 272
+ 1 81
= 344 677
spec 15 82 109
spec 678 234 679
refl 673
law 681
subst 676 672 568 680 682
+ 81 272
+ 234 344
= 684 685
spec 351 231 352
spec 686 234 687
subst 671 673 569 683 688
= 207 344
= 206 1
+ 234 231
+ 1 256
= 295 693
spec 15 234 109
spec 694 231 695
+ 234 84
+ 256 83
= 698 295
= 77 232
spec 57 74 109
spec 700 1 701
refl 697
law 703
subst 699 84 231 702 704
+ 1 83
= 206 706
* 1 110
= 111 708
spec 57 76 109
spec 709 5 710
refl 85
law 712
subst 707 83 234 711 713
subst 691 697 692 705 714
subst 691 692 667 696 715
refl 86
law 717
subst 690 85 667 716 718
subst 666 668 569 689 719
refl 663
law 721
subst 665 86 569 720 722
+ 1 207
= 208 724
spec 636 81 637
refl 99
law 727
subst 725 98 247 726 728
subst 567 663 570 723 729
subst 567 570 250 662 730
refl 167
law 732
subst 566 99 250 731 733
subst 561 562 0 564 734
refl 557
law 736
subst 560 167 0 735 737
+ 1 222
= 223 739
= 221 1
* 254 45
* 265 45
= 743 1
* 232 45
* 253 45
+ 745 746
* 260 45
* 264 45
+ 748 749
= 750 1
+ 232 746
+ 260 749
= 753 291
= 749 1
* 233 45
* 252 45
+ 756 757
* 261 45
* 263 45
+ 759 760
= 761 1
+ 233 757
+ 261 760
= 764 293
= 760 1
* 17 45
* 251 45
+ 767 768
* 82 45
* 262 45
+ 770 771
= 772 1
+ 17 768
+ 82 771
= 775 342
= 771 1
* 73 45
* 76 45
+ 778 779
* 74 45
* 110 45
+ 781 782
= 783 1
+ 73 779
+ 74 782
= 786 403
spec 47 76 109
refl 785
law 789
subst 787 779 76 788 790
+ 1 782
= 783 792
spec 47 73 109
refl 780
law 795
subst 793 778 73 794 796
subst 784 785 251 791 797
* 262 1
+ 84 111
= 799 800
+ 76 5
* 802 1
+ 77 50
= 803 804
all 805
spec 71 73 109
spec 806 76 807
spec 801 45 808
subst 777 780 251 798 809
refl 774
law 811
subst 776 768 251 810 812
+ 1 771
= 772 814
spec 47 17 109
refl 769
law 817
subst 815 767 17 816 818
subst 773 774 252 813 819
* 263 1
* 82 1
+ 822 799
= 821 823
+ 81 5
* 825 1
* 81 1
+ 827 50
= 826 828
all 829
spec 71 17 109
spec 830 251 831
spec 824 45 832
subst 766 769 252 820 833
refl 763
law 835
subst 765 757 252 834 836
+ 1 760
= 761 838
spec 47 233 109
refl 758
law 841
subst 839 756 233 840 842
subst 762 763 253 837 843
* 264 1
* 261 1
+ 846 821
= 845 847
* 82 110
+ 849 5
* 850 1
* 849 1
+ 852 50
= 851 853
all 854
spec 71 233 109
spec 855 252 856
spec 848 45 857
subst 755 758 253 844 858
refl 752
law 860
subst 754 746 253 859 861
+ 1 749
= 750 863
spec 47 232 109
refl 747
law 866
subst 864 745 232 865 867
subst 751 752 254 862 868
* 265 1
* 260 1
+ 871 845
= 870 872
* 17 126
+ 874 5
* 875 1
* 874 1
+ 877 50
= 876 878
all 879
spec 71 232 109
spec 880 253 881
spec 873 45 882
subst 744 747 254 869 883
= 221 46
= 213 1
+ 233 17
+ 232 887
+ 251 888
+ 261 82
+ 260 890
+ 262 891
= 892 1
+ 17 76
+ 233 894
+ 232 895
+ 73 896
+ 82 110
+ 261 898
+ 260 899
+ 74 900
= 901 1
+ 73 895
+ 232 903
+ 74 899
+ 260 905
= 906 291
= 905 1
+ 73 894
+ 233 909
+ 74 898
+ 261 911
= 912 293
+ 74 342
+ 82 403
= 914 915
+ 76 8
+ 5 452
= 917 918
all 919
spec 34 73 109
spec 920 17 921
spec 916 76 922
refl 910
law 924
subst 913 909 252 923 925
+ 74 293
+ 261 403
= 927 928
spec 920 233 921
spec 929 894 930
subst 908 910 253 926 931
refl 904
law 933
subst 907 903 253 932 934
+ 74 291
+ 260 403
= 936 937
spec 920 232 921
spec 938 895 939
subst 902 904 254 935 940
+ 76 888
+ 73 942
+ 110 891
+ 74 944
= 945 403
= 944 1
+ 76 887
+ 232 948
+ 110 890
+ 260 950
= 951 291
= 950 1
+ 76 17
+ 233 954
+ 110 82
+ 261 956
= 957 293
+ 1 110
= 456 959
spec 15 76 109
spec 960 17 961
refl 955
law 963
subst 958 954 894 962 964
+ 110 293
+ 261 456
= 966 967
+ 126 8
+ 126 1
+ 5 970
= 969 971
all 972
spec 34 76 109
spec 973 233 974
spec 968 17 975
subst 953 955 895 965 976
refl 949
law 978
subst 952 948 895 977 979
+ 110 291
+ 260 456
= 981 982
spec 973 232 974
spec 983 887 984
subst 947 949 896 980 985
refl 943
law 987
subst 946 942 896 986 988
+ 262 1
+ 74 456
= 990 991
+ 802 1
= 993 917
all 994
spec 23 73 109
spec 995 76 996
spec 992 888 997
subst 893 943 897 989 998
subst 893 897 254 941 999
+ 251 79
+ 262 212
= 1002 990
= 212 1
+ 232 233
+ 17 1005
+ 260 261
+ 82 1007
= 1008 1
+ 17 233
+ 232 1010
+ 82 261
+ 260 1012
= 1013 291
+ 1 82
= 342 1015
spec 15 17 109
spec 1016 233 1017
refl 1011
law 1019
subst 1014 1010 887 1018 1020
+ 82 291
+ 260 342
= 1022 1023
+ 81 8
+ 5 344
= 1025 1026
all 1027
spec 34 17 109
spec 1028 232 1029
spec 1024 233 1030
subst 1009 1011 888 1021 1031
= 212 342
= 211 1
+ 233 232
+ 1 261
= 293 1036
spec 15 233 109
spec 1037 232 1038
+ 233 77
+ 261 115
= 1041 293
spec 709 1 710
refl 1040
law 1044
subst 1042 77 232 1043 1045
+ 1 115
= 211 1047
spec 700 5 701
refl 78
law 1050
subst 1048 75 233 1049 1051
subst 1034 1040 1035 1046 1052
subst 1034 1035 1005 1039 1053
refl 79
law 1055
subst 1033 78 1005 1054 1056
subst 1004 1006 888 1032 1057
refl 1001
law 1059
subst 1003 79 888 1058 1060
+ 1 212
= 213 1062
spec 960 73 961
refl 97
law 1065
subst 1063 96 251 1064 1066
subst 886 1001 889 1061 1067
subst 886 889 254 1000 1068
refl 166
law 1070
subst 885 97 254 1069 1071
subst 741 742 254 884 1072
subst 740 166 254 1073 226
subst 553 557 554 738 1074
subst 553 554 254 556 1075
refl 550
law 1077
subst 552 168 254 1076 1078
+ 1 223
= 244 1080
= 185 1
= 185 348
= 184 1
+ 234 74
+ 231 1085
+ 82 1086
+ 256 76
+ 234 1088
+ 81 1089
= 1090 1
+ 82 1085
+ 231 1092
+ 81 1088
+ 234 1094
= 1095 272
+ 81 295
+ 256 344
= 1097 1098
spec 351 234 352
spec 1099 74 1100
refl 1093
law 1102
subst 1096 1092 576 1101 1103
spec 686 1085 687
subst 1091 1093 577 1104 1105
= 184 344
= 183 1
+ 231 74
+ 234 1109
+ 256 272
+ 234 295
= 1111 1112
spec 303 231 304
spec 1113 74 1114
+ 234 160
+ 256 182
= 1117 295
= 182 1
+ 74 231
spec 636 231 637
+ 781 84
+ 779 83
= 1123 1
+ 74 84
+ 76 83
= 1126 452
refl 1125
law 1128
subst 1127 84 231 702 1129
= 1123 706
spec 47 74 109
refl 1122
law 1133
subst 1131 781 74 1132 1134
subst 1124 1125 1120 1130 1135
+ 779 77
= 156 1137
* 110 8
+ 115 111
= 1139 1140
all 1141
spec 65 74 109
spec 1142 45 1143
spec 1138 1 1144
subst 1119 1122 1120 1136 1145
subst 1119 1120 1109 1121 1146
refl 1116
law 1148
subst 1118 160 1109 1147 1149
+ 1 182
= 183 1151
refl 161
law 1153
subst 1152 83 234 711 1154
subst 1108 1116 1110 1150 1155
subst 1108 1110 1086 1115 1156
refl 162
law 1158
subst 1107 161 1086 1157 1159
subst 1084 1087 577 1106 1160
refl 163
law 1162
subst 1083 162 577 1161 1163
subst 1082 578 250 617 1164
refl 218
law 1166
subst 1081 163 250 1165 1167
subst 246 550 255 1079 1168
subst 246 255 243 549 1169
subst 245 218 243 1170 1167
+ 254 250
+ 265 259
= 1173 1
+ 231 241
+ 232 1175
+ 260 272
+ 234 291
= 1177 1178
+ 874 8
+ 874 1
+ 5 1181
= 1180 1182
all 1183
spec 34 232 109
spec 1184 231 1185
spec 1179 241 1186
+ 253 250
+ 232 1188
+ 264 259
+ 260 1190
= 1191 291
= 1190 1
+ 231 240
+ 233 1194
+ 261 272
+ 234 293
= 1196 1197
+ 849 8
+ 849 1
+ 5 1200
= 1199 1201
all 1202
spec 34 233 109
spec 1203 231 1204
spec 1198 240 1205
+ 252 250
+ 233 1207
+ 263 259
+ 261 1209
= 1210 293
= 1209 1
+ 234 238
+ 231 1213
+ 17 1214
+ 256 281
+ 234 1216
+ 82 1217
= 1218 1
+ 17 1213
+ 231 1220
+ 82 1216
+ 234 1222
= 1223 272
+ 82 295
+ 256 342
= 1225 1226
spec 1028 234 1029
spec 1227 238 1228
refl 1221
law 1230
subst 1224 1220 240 1229 1231
+ 82 272
+ 234 342
= 1233 1234
spec 1028 231 1029
spec 1235 1213 1236
subst 1219 1221 1194 1232 1237
+ 251 250
+ 17 1239
+ 262 259
+ 82 1241
= 1242 342
= 1241 1
+ 81 235
+ 82 1245
+ 234 1246
+ 231 1247
+ 73 1248
+ 73 278
+ 81 1250
+ 256 1251
+ 234 1252
+ 74 1253
= 1254 1
+ 73 1247
+ 231 1256
+ 74 1252
+ 234 1258
= 1259 272
= 1258 1
+ 73 1246
+ 234 1262
+ 74 1251
+ 256 1264
= 1265 295
= 1264 1
+ 73 1245
+ 82 1268
+ 74 1250
+ 81 1270
= 1271 344
+ 74 348
+ 73 403
= 1273 1274
spec 920 81 921
spec 1275 235 1276
refl 1269
law 1278
subst 1272 1268 237 1277 1279
+ 74 344
+ 81 403
= 1281 1282
spec 920 82 921
spec 1283 1245 1284
subst 1267 1269 238 1280 1285
refl 1263
law 1287
subst 1266 1262 238 1286 1288
+ 74 295
+ 256 403
= 1290 1291
spec 920 234 921
spec 1292 1246 1293
subst 1261 1263 1213 1289 1294
refl 1257
law 1296
subst 1260 1256 1213 1295 1297
+ 74 272
+ 234 403
= 1299 1300
spec 920 231 921
spec 1301 1247 1302
subst 1255 1257 1214 1298 1303
+ 76 250
+ 73 1305
+ 110 259
+ 74 1307
= 1308 403
= 1307 1
+ 76 249
+ 231 1311
+ 110 258
+ 234 1313
= 1314 272
= 1313 1
+ 76 248
+ 234 1317
+ 110 257
+ 256 1319
= 1320 295
= 1319 1
+ 76 247
+ 82 1323
+ 110 251
+ 81 1325
= 1326 344
= 1325 1
+ 76 74
+ 81 1329
+ 110 76
+ 73 1331
= 1332 348
spec 960 74 961
refl 1330
law 1335
subst 1333 1329 235 1334 1336
+ 110 348
+ 73 456
= 1338 1339
spec 973 81 974
spec 1340 74 1341
subst 1328 1330 1245 1337 1342
refl 1324
law 1344
subst 1327 1323 1245 1343 1345
+ 110 344
+ 81 456
= 1347 1348
spec 973 82 974
spec 1349 247 1350
subst 1322 1324 1246 1346 1351
refl 1318
law 1353
subst 1321 1317 1246 1352 1354
+ 110 295
+ 256 456
= 1356 1357
spec 973 234 974
spec 1358 248 1359
subst 1316 1318 1247 1355 1360
refl 1312
law 1362
subst 1315 1311 1247 1361 1363
+ 110 272
+ 234 456
= 1365 1366
spec 973 231 974
spec 1367 249 1368
subst 1310 1312 1248 1364 1369
refl 1306
law 1371
subst 1309 1305 1248 1370 1372
spec 992 250 997
subst 1244 1306 1249 1373 1374
subst 1244 1249 1214 1304 1375
refl 1240
law 1377
subst 1243 1239 1214 1376 1378
+ 263 1
+ 82 990
= 1380 1381
+ 825 1
= 1383 1025
all 1384
spec 23 17 109
spec 1385 251 1386
spec 1382 250 1387
subst 1212 1240 1215 1379 1388
subst 1212 1215 1194 1238 1389
refl 1208
law 1391
subst 1211 1207 1194 1390 1392
+ 264 1
+ 261 1380
= 1394 1395
+ 850 1
= 1397 1199
all 1398
spec 23 233 109
spec 1399 252 1400
spec 1396 250 1401
subst 1193 1208 1195 1393 1402
subst 1193 1195 1175 1206 1403
refl 1189
law 1405
subst 1192 1188 1175 1404 1406
+ 260 1394
= 559 1408
+ 875 1
= 1410 1180
all 1411
spec 23 232 109
spec 1412 253 1413
spec 1409 250 1414
subst 1174 1189 1176 1407 1415
subst 1174 1176 243 1187 1416
+ 254 171
+ 265 215
= 1419 559
= 215 1
+ 250 0
add0 250
law 1423
+ 250 170
+ 259 214
= 1426 538
= 214 1
* 254 0
mul0 254
law 1430
= 214 565
refl 170
law 1433
subst 1432 97 254 1069 1434
subst 1428 1429 0 1431 1435
refl 1425
law 1437
subst 1427 170 0 1436 1438
+ 1 214
= 215 1440
= 209 1
* 250 45
* 259 45
= 1444 1
* 231 45
* 249 45
+ 1446 1447
* 234 45
* 258 45
+ 1449 1450
= 1451 1
+ 231 1447
+ 234 1450
= 1454 272
= 1450 1
* 248 45
+ 1449 1457
* 256 45
* 257 45
+ 1459 1460
= 1461 1
+ 234 1457
+ 256 1460
= 1464 295
= 1460 1
* 247 45
+ 770 1467
* 81 45
+ 1469 768
= 1470 1
+ 82 1467
+ 81 768
= 1473 344
= 768 1
+ 1469 781
= 780 1
+ 81 781
= 785 348
refl 1478
law 1480
subst 1479 781 74 1132 1481
+ 1 779
= 780 1483
spec 47 81 109
refl 1476
law 1486
subst 1484 1469 81 1485 1487
subst 1477 1478 247 1482 1488
* 251 1
* 73 1
+ 1491 77
= 1490 1492
* 496 1
+ 84 50
= 1494 1495
all 1496
spec 71 81 109
spec 1497 74 1498
spec 1493 45 1499
subst 1475 1476 247 1489 1500
refl 1472
law 1502
subst 1474 1467 247 1501 1503
+ 1 768
= 1470 1505
spec 47 82 109
refl 1468
law 1508
subst 1506 770 82 1507 1509
subst 1471 1472 248 1504 1510
* 257 1
+ 827 1490
= 1512 1513
* 511 1
+ 1491 50
= 1515 1516
all 1517
spec 71 82 109
spec 1518 247 1519
spec 1514 45 1520
subst 1466 1468 248 1511 1521
refl 1463
law 1523
subst 1465 1457 248 1522 1524
+ 1 1460
= 1461 1526
spec 47 234 109
refl 1458
law 1529
subst 1527 1449 234 1528 1530
subst 1462 1463 249 1525 1531
* 258 1
* 256 1
+ 1534 1512
= 1533 1535
* 526 1
* 298 1
+ 1538 50
= 1537 1539
all 1540
spec 71 234 109
spec 1541 248 1542
spec 1536 45 1543
subst 1456 1458 249 1532 1544
refl 1453
law 1546
subst 1455 1447 249 1545 1547
+ 1 1450
= 1451 1549
spec 47 231 109
refl 1448
law 1552
subst 1550 1446 231 1551 1553
subst 1452 1453 250 1548 1554
* 259 1
* 234 1
+ 1557 1533
= 1556 1558
* 541 1
+ 1534 50
= 1560 1561
all 1562
spec 71 231 109
spec 1563 249 1564
spec 1559 45 1565
subst 1445 1448 250 1555 1566
= 209 46
refl 169
law 1569
subst 1568 99 250 731 1570
subst 1442 1443 250 1567 1571
refl 171
law 1573
subst 1441 169 250 1572 1574
subst 1421 1425 1422 1439 1575
subst 1421 1422 250 1424 1576
refl 1418
law 1578
subst 1420 171 250 1577 1579
+ 1 215
= 216 1581
= 180 1
= 180 403
= 179 1
+ 233 76
+ 232 1586
+ 17 1587
+ 261 110
+ 260 1589
+ 82 1590
= 1591 1
+ 17 1586
+ 232 1593
+ 82 1589
+ 260 1595
= 1596 291
+ 82 293
+ 261 342
= 1598 1599
spec 1028 233 1029
spec 1600 76 1601
refl 1594
law 1603
subst 1597 1593 895 1602 1604
spec 1024 1586 1030
subst 1592 1594 896 1605 1606
= 179 342
= 178 1
+ 232 76
+ 233 1610
+ 261 291
+ 260 293
= 1612 1613
spec 1203 232 1204
spec 1614 76 1615
+ 233 156
+ 261 177
= 1618 293
= 177 1
+ 76 232
spec 960 232 961
+ 782 115
= 1623 1
+ 76 77
+ 110 115
= 1626 456
refl 1625
law 1628
subst 1627 77 232 1043 1629
= 1623 1047
refl 1137
law 1632
subst 1631 779 76 788 1633
subst 1624 1625 1621 1630 1634
* 110 155
+ 782 111
= 1636 1637
* 126 8
+ 131 127
= 1639 1640
all 1641
spec 65 76 109
spec 1642 45 1643
spec 1638 1 1644
subst 1620 1137 1621 1635 1645
subst 1620 1621 1610 1622 1646
refl 1617
law 1648
subst 1619 156 1610 1647 1649
+ 1 177
= 178 1651
refl 157
law 1653
subst 1652 75 233 1049 1654
subst 1609 1617 1611 1650 1655
subst 1609 1611 1587 1616 1656
refl 158
law 1658
subst 1608 157 1587 1657 1659
subst 1585 1588 896 1607 1660
refl 159
law 1662
subst 1584 158 896 1661 1663
subst 1583 897 254 941 1664
refl 173
law 1666
subst 1582 159 254 1665 1667
subst 217 1418 1172 1580 1668
subst 217 1172 243 1417 1669
subst 217 243 218 1171 1670
subst 217 218 174 230 1671
mp 175 205 1672
intro 1673
+ 46 222
+ 209 565
= 1675 1676
= 1 213
subst 1678 97 99 109 1066
+ 169 167
refl 1680
law 1681
subst 1677 99 97 1679 1682
mp 172 1674 1683
mp 164 165 1684
intro 1685
mp 153 154 1686
intro 1687
mp 141 109 1688
intro 1689
gen 1690
mp 102 109 1691
intro 1692
dne 1693
mp 125 109 1694
intro 1695
gen 1696
mp 105 109 1697
intro 1698
dne 1699
intro 1700
mp 108 109 1701
+ 210 113
+ 96 117
= 1703 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
+ 126 76
+ 1712 129
+ 210 133
= 1713 1714
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
* 76 191
+ 1722 111
+ 82 1723
+ 210 1724
* 110 191
+ 1726 77
+ 81 1727
+ 96 1728
= 1725 1729
imp 1730 89
all 1731
imp 1732 89
spec 1719 176 109
* 74 176
+ 1735 77
+ 17 1736
+ 96 1737
+ 182 84
+ 82 1739
+ 98 1740
= 1738 1741
spec 1731 1 109
* 80 45
* 87 0
+ 1744 1745
* 87 45
* 80 0
+ 1747 1748
= 1746 1749
+ 1738 1749
+ 1741 1749
= 1751 1752
+ 1722 115
+ 82 1754
+ 210 1755
+ 1756 1
+ 1726 83
+ 81 1758
+ 96 1759
+ 1760 1
= 1757 1761
= 1756 1760
imp 1762 1763
+ 45 82
* 110 1765
* 126 17
+ 1766 1767
+ 81 1768
+ 1712 1769
+ 1770 1
= 1771 8
= 1770 5
imp 1772 1773
all 1774
spec 40 1738 109
spec 1775 1741 1776
spec 1764 1749 1777
mp 1753 1778 109
intro 1779
+ 73 207
* 1781 45
+ 74 212
* 1783 0
+ 1782 1784
+ 1756 1785
= 1786 1
+ 1741 1746
+ 1760 1785
= 1761 1789
* 1783 45
* 1781 0
+ 1791 1792
= 1 1793
refl 1746
law 1795
subst 1794 1746 1749 109 1796
refl 1752
law 1798
subst 1790 1749 1746 1797 1799
+ 1760 1793
= 1 1801
= 1801 1
+ 17 73
+ 233 1804
+ 232 1805
+ 1248 1806
+ 261 575
+ 260 1808
+ 1253 1809
= 1810 1
+ 1247 1806
+ 231 1812
+ 1252 1809
+ 234 1814
= 1815 272
= 1814 1
+ 1246 1806
+ 234 1818
+ 1251 1809
+ 256 1820
= 1821 295
= 1820 1
+ 1245 1806
+ 82 1824
+ 1250 1809
+ 81 1826
= 1827 344
= 1826 1
+ 235 1806
+ 81 1830
+ 278 1809
+ 73 1832
= 1833 348
= 1832 1
+ 76 1806
+ 74 1836
+ 110 1809
+ 76 1838
= 1839 452
= 1838 1
+ 76 1805
+ 232 1842
+ 110 1808
+ 260 1844
= 1845 291
= 1844 1
+ 76 1804
+ 233 1848
+ 110 575
+ 261 1850
= 1851 293
= 1850 1
+ 17 96
+ 82 210
= 1855 342
refl 1854
law 1857
subst 1856 96 251 1064 1858
+ 110 342
+ 82 456
= 1860 1861
spec 973 17 974
spec 1862 73 1863
subst 1853 1854 252 1859 1864
refl 1849
law 1866
subst 1852 1848 252 1865 1867
spec 968 1804 975
subst 1847 1849 253 1868 1869
refl 1843
law 1871
subst 1846 1842 253 1870 1872
spec 983 1805 984
subst 1841 1843 254 1873 1874
refl 1837
law 1876
subst 1840 1836 254 1875 1877
+ 278 1
+ 76 456
= 1879 1880
+ 110 5
+ 1882 1
= 1883 455
all 1884
spec 23 74 109
spec 1885 76 1886
spec 1881 1806 1887
subst 1835 1837 428 1878 1888
subst 1835 428 381 489 1889
refl 1831
law 1891
subst 1834 1830 381 1890 1892
+ 1250 1
+ 73 1879
= 1894 1895
spec 499 235 500
spec 1896 1806 1897
subst 1829 1831 382 1893 1898
subst 1829 382 324 427 1899
refl 1825
law 1901
subst 1828 1824 324 1900 1902
+ 1251 1
+ 81 1894
= 1904 1905
spec 514 1245 515
spec 1906 1806 1907
subst 1823 1825 325 1903 1908
subst 1823 325 276 372 1909
refl 1819
law 1911
subst 1822 1818 276 1910 1912
+ 1252 1
+ 256 1904
= 1914 1915
spec 529 1246 530
spec 1916 1806 1917
subst 1817 1819 277 1913 1918
subst 1817 277 242 315 1919
refl 1813
law 1921
subst 1816 1812 242 1920 1922
+ 1253 1
+ 234 1914
= 1924 1925
spec 545 1247 546
spec 1926 1806 1927
subst 1811 1813 243 1923 1928
+ 1248 1746
+ 1253 1793
= 1931 1924
= 1793 1
+ 1806 0
add0 1806
law 1935
+ 1806 1745
+ 1809 1792
+ 1809 1
= 1938 1939
= 1792 1
+ 82 81
+ 234 1942
+ 231 1943
* 1944 0
mul0 1944
law 1946
= 1792 565
= 1781 1
+ 81 569
+ 73 572
= 1951 1
+ 81 568
+ 231 1953
+ 73 571
+ 234 1955
= 1956 272
= 1955 1
+ 81 82
+ 234 1959
+ 73 81
+ 256 1961
= 1962 295
+ 1 73
= 348 1964
spec 15 81 109
spec 1965 82 1966
refl 1960
law 1968
subst 1963 1959 1942 1967 1969
spec 605 82 606
subst 1958 1960 1943 1970 1971
refl 1954
law 1973
subst 1957 1953 1943 1972 1974
spec 614 568 615
subst 1952 1954 1944 1975 1976
= 1781 348
refl 87
law 1979
subst 1978 86 569 720 1980
subst 1949 1950 1944 1977 1981
refl 1745
law 1983
subst 1948 87 1944 1982 1984
subst 1941 1945 0 1947 1985
refl 1937
law 1987
subst 1940 1745 0 1986 1988
+ 1 1792
= 1793 1990
= 1791 1
* 1806 45
* 1809 45
= 1994 1
* 1805 45
+ 745 1996
* 1808 45
+ 748 1998
= 1999 1
+ 232 1996
+ 260 1998
= 2002 291
= 1998 1
* 1804 45
+ 756 2005
* 575 45
+ 759 2007
= 2008 1
+ 233 2005
+ 261 2007
= 2011 293
= 2007 1
+ 767 778
+ 770 781
= 2015 1
+ 17 778
+ 82 781
= 2018 342
refl 2017
law 2020
subst 2019 778 73 794 2021
+ 1 781
= 2015 2023
refl 2014
law 2025
subst 2024 767 17 816 2026
subst 2016 2017 1804 2022 2027
* 575 1
+ 822 84
= 2029 2030
spec 830 73 831
spec 2031 45 2032
subst 2013 2014 1804 2028 2033
refl 2010
law 2035
subst 2012 2005 1804 2034 2036
+ 1 2007
= 2008 2038
refl 2006
law 2040
subst 2039 756 233 840 2041
subst 2009 2010 1805 2037 2042
* 1808 1
+ 846 2029
= 2044 2045
spec 855 1804 856
spec 2046 45 2047
subst 2004 2006 1805 2043 2048
refl 2001
law 2050
subst 2003 1996 1805 2049 2051
+ 1 1998
= 1999 2053
refl 1997
law 2055
subst 2054 745 232 865 2056
subst 2000 2001 1806 2052 2057
* 1809 1
+ 871 2044
= 2059 2060
spec 880 1805 881
spec 2061 45 2062
subst 1995 1997 1806 2058 2063
= 1791 46
= 1783 1
+ 73 888
+ 74 891
= 2068 1
+ 73 887
+ 232 2070
+ 74 890
+ 260 2072
= 2073 291
= 2072 1
+ 73 17
+ 233 2076
+ 261 630
= 2078 293
+ 1 74
= 403 2080
spec 15 73 109
spec 2081 17 2082
refl 2077
law 2084
subst 2079 2076 1804 2083 2085
spec 929 17 930
subst 2075 2077 1805 2086 2087
refl 2071
law 2089
subst 2074 2070 1805 2088 2090
spec 938 887 939
subst 2069 2071 1806 2091 2092
= 1783 403
refl 80
law 2095
subst 2094 79 888 1058 2096
subst 2066 2067 1806 2093 2097
refl 1744
law 2099
subst 2065 80 1806 2098 2100
subst 1992 1993 1806 2064 2101
subst 1991 1744 1806 2102 1796
subst 1933 1937 1934 1989 2103
subst 1933 1934 1806 1936 2104
refl 1930
law 2106
subst 1932 1746 1806 2105 2107
+ 1 1793
= 1801 2109
= 1760 1
+ 82 76
+ 234 2112
+ 231 2113
+ 247 2114
+ 81 110
+ 256 2116
+ 234 2117
+ 251 2118
= 2119 1
+ 82 235
+ 234 2121
+ 231 2122
+ 81 2123
+ 81 278
+ 256 2125
+ 234 2126
+ 73 2127
= 2128 1
+ 81 2122
+ 231 2130
+ 73 2126
+ 234 2132
= 2133 272
= 2132 1
+ 81 2121
+ 234 2136
+ 73 2125
+ 256 2138
= 2139 295
spec 597 235 598
refl 2137
law 2142
subst 2140 2136 1246 2141 2143
spec 605 2121 606
subst 2135 2137 1247 2144 2145
refl 2131
law 2147
subst 2134 2130 1247 2146 2148
spec 614 2122 615
subst 2129 2131 1248 2149 2150
+ 74 2114
+ 81 2152
+ 76 2118
+ 73 2154
= 2155 348
= 2154 1
+ 74 2113
+ 231 2158
+ 76 2117
+ 234 2160
= 2161 272
= 2160 1
+ 74 2112
+ 234 2164
+ 76 2116
+ 256 2166
= 2167 295
+ 76 344
+ 81 452
= 2169 2170
spec 459 82 460
spec 2171 76 2172
refl 2165
law 2174
subst 2168 2164 2121 2173 2175
spec 644 2112 645
subst 2163 2165 2122 2176 2177
refl 2159
law 2179
subst 2162 2158 2122 2178 2180
spec 653 2113 654
subst 2157 2159 2123 2181 2182
refl 2153
law 2184
subst 2156 2152 2123 2183 2185
spec 495 2114 501
subst 2120 2153 2124 2186 2187
subst 2120 2124 1248 2151 2188
+ 247 1740
+ 251 1759
= 2191 493
= 1759 1
+ 234 76
+ 231 2194
+ 82 2195
+ 256 110
+ 234 2197
+ 81 2198
= 2199 1
+ 82 2194
+ 231 2201
+ 81 2197
+ 234 2203
= 2204 272
spec 1099 76 1100
refl 2202
law 2207
subst 2205 2201 2113 2206 2208
spec 686 2194 687
subst 2200 2202 2114 2209 2210
= 1759 344
= 1758 1
+ 2194 231
+ 2197 234
= 2215 1
+ 231 76
+ 234 2217
spec 1113 76 1114
+ 76 231
+ 234 2220
+ 110 234
+ 256 2222
= 2223 295
spec 960 231 961
refl 2221
law 2226
subst 2224 2220 2217 2225 2227
+ 2197 1
= 2229 1357
spec 529 76 530
spec 2230 231 2231
subst 2216 2221 2218 2228 2232
subst 2216 2218 2195 2219 2233
+ 2194 84
+ 2197 83
= 2236 2229
refl 2235
law 2238
subst 2237 84 231 702 2239
= 1758 706
= 1726 1
+ 76 234
spec 960 234 961
+ 782 146
= 2245 1
+ 110 146
= 2247 456
refl 1126
law 2249
subst 2248 83 234 711 2250
+ 1 146
= 2245 2252
refl 1123
law 2254
subst 2253 779 76 788 2255
subst 2246 1126 2243 2251 2256
spec 1638 5 1644
subst 2242 1123 2243 2257 2258
subst 2242 2243 2194 2244 2259
refl 1739
law 2261
subst 2241 182 2194 2260 2262
subst 2213 2235 2214 2240 2263
subst 2213 2214 2195 2234 2264
refl 1740
law 2266
subst 2212 1739 2195 2265 2267
subst 2193 2196 2114 2211 2268
refl 2190
law 2270
subst 2192 1740 2114 2269 2271
+ 1 1759
= 1760 2273
refl 1741
law 2275
subst 2274 98 247 726 2276
subst 2111 2190 2115 2272 2277
subst 2111 2115 1248 2189 2278
refl 1788
law 2280
subst 2110 1741 1248 2279 2281
subst 1803 1930 1807 2108 2282
subst 1803 1807 243 1929 2283
subst 1802 1788 243 2284 2281
+ 381 1944
+ 81 73
+ 256 2287
+ 234 2288
+ 385 2289
= 2290 1
+ 380 1944
+ 232 2292
+ 384 2289
+ 260 2294
= 2295 291
= 2294 1
+ 379 1944
+ 233 2298
+ 383 2289
+ 261 2300
= 2301 293
= 2300 1
+ 236 1944
+ 17 2304
+ 279 2289
+ 82 2306
= 2307 342
= 2306 1
+ 235 1944
+ 73 2310
+ 278 2289
+ 74 2312
= 2313 403
= 2312 1
+ 82 579
+ 234 2316
+ 231 2317
+ 74 2318
+ 73 110
+ 81 2320
+ 256 2321
+ 234 2322
+ 76 2323
= 2324 1
+ 74 2317
+ 231 2326
+ 76 2322
+ 234 2328
= 2329 272
= 2328 1
+ 74 2316
+ 234 2332
+ 76 2321
+ 256 2334
= 2335 295
= 2334 1
+ 74 579
+ 82 2338
+ 76 2320
+ 81 2340
= 2341 344
+ 76 348
= 2343 494
spec 459 81 460
spec 2344 76 2345
refl 2339
law 2347
subst 2342 2338 1245 2346 2348
spec 2171 579 2172
subst 2337 2339 1246 2349 2350
refl 2333
law 2352
subst 2336 2332 1246 2351 2353
spec 644 2316 645
subst 2331 2333 1247 2354 2355
refl 2327
law 2357
subst 2330 2326 1247 2356 2358
spec 653 2317 654
subst 2325 2327 1248 2359 2360
+ 76 1944
+ 74 2362
+ 110 2289
+ 76 2364
= 2365 452
= 2364 1
+ 76 1943
+ 231 2368
+ 110 2288
+ 234 2370
= 2371 272
= 2370 1
+ 76 1942
+ 234 2374
+ 110 2287
+ 256 2376
= 2377 295
= 2376 1
+ 82 632
+ 110 73
+ 81 2381
= 2382 344
spec 960 81 961
refl 2380
law 2385
subst 2383 632 579 2384 2386
spec 1349 81 1350
subst 2379 2380 2316 2387 2388
refl 2375
law 2390
subst 2378 2374 2316 2389 2391
spec 1358 1942 1359
subst 2373 2375 2317 2392 2393
refl 2369
law 2395
subst 2372 2368 2317 2394 2396
spec 1367 1943 1368
subst 2367 2369 2318 2397 2398
refl 2363
law 2400
subst 2366 2362 2318 2399 2401
spec 1881 1944 1887
subst 2315 2363 2319 2402 2403
subst 2315 2319 1248 2361 2404
refl 2311
law 2406
subst 2314 2310 1248 2405 2407
+ 279 1
+ 74 1879
= 2409 2410
spec 995 235 996
spec 2411 1944 2412
subst 2309 2311 1249 2408 2413
subst 2309 1249 1214 1304 2414
refl 2305
law 2416
subst 2308 2304 1214 2415 2417
+ 383 1
+ 82 2409
= 2419 2420
spec 1385 236 1386
spec 2421 1944 2422
subst 2303 2305 1215 2418 2423
subst 2303 1215 1194 1238 2424
refl 2299
law 2426
subst 2302 2298 1194 2425 2427
+ 384 1
+ 261 2419
= 2429 2430
spec 1399 379 1400
spec 2431 1944 2432
subst 2297 2299 1195 2428 2433
subst 2297 1195 1175 1206 2434
refl 2293
law 2436
subst 2296 2292 1175 2435 2437
+ 385 1
+ 260 2429
= 2439 2440
spec 1412 380 1413
spec 2441 1944 2442
subst 2291 2293 1176 2438 2443
subst 2291 1176 243 1187 2444
+ 381 1749
+ 385 1785
= 2447 2439
= 1785 1
+ 1944 0
add0 1944
law 2451
+ 1944 1748
+ 2289 1784
+ 2289 1
= 2454 2455
= 1784 1
* 1806 0
mul0 1806
law 2459
= 1784 565
refl 1748
law 2462
subst 2461 80 1806 2098 2463
subst 2457 2458 0 2460 2464
refl 2453
law 2466
subst 2456 1748 0 2465 2467
+ 1 1784
= 1785 2469
= 1782 1
* 1944 45
* 2289 45
= 2473 1
* 1943 45
+ 1446 2475
* 2288 45
+ 1449 2477
= 2478 1
+ 231 2475
+ 234 2477
= 2481 272
= 2477 1
* 1942 45
+ 1449 2484
* 2287 45
+ 1459 2486
= 2487 1
+ 234 2484
+ 256 2486
= 2490 295
= 2486 1
+ 770 1469
+ 1469 778
= 2494 1
+ 82 1469
+ 81 778
= 2497 344
refl 2496
law 2499
subst 2498 1469 81 1485 2500
+ 1 778
= 2494 2502
refl 2493
law 2504
subst 2503 770 82 1507 2505
subst 2495 2496 1942 2501 2506
* 2287 1
+ 827 1491
= 2508 2509
spec 1518 81 1519
spec 2510 45 2511
subst 2492 2493 1942 2507 2512
refl 2489
law 2514
subst 2491 2484 1942 2513 2515
+ 1 2486
= 2487 2517
refl 2485
law 2519
subst 2518 1449 234 1528 2520
subst 2488 2489 1943 2516 2521
* 2288 1
+ 1534 2508
= 2523 2524
spec 1541 1942 1542
spec 2525 45 2526
subst 2483 2485 1943 2522 2527
refl 2480
law 2529
subst 2482 2475 1943 2528 2530
+ 1 2477
= 2478 2532
refl 2476
law 2534
subst 2533 1446 231 1551 2535
subst 2479 2480 1944 2531 2536
* 2289 1
+ 1557 2523
= 2538 2539
spec 1563 1943 1564
spec 2540 45 2541
subst 2474 2476 1944 2537 2542
= 1782 46
refl 1747
law 2545
subst 2544 87 1944 1982 2546
subst 2471 2472 1944 2543 2547
refl 1749
law 2549
subst 2470 1747 1944 2548 2550
subst 2449 2453 2450 2468 2551
subst 2449 2450 1944 2452 2552
refl 2446
law 2554
subst 2448 1749 1944 2553 2555
+ 1 1785
= 1786 2557
= 1756 1
+ 17 74
+ 233 2560
+ 232 2561
+ 251 2562
+ 261 2112
+ 260 2564
+ 262 2565
= 2566 1
+ 17 235
+ 233 2568
+ 232 2569
+ 73 2570
+ 82 278
+ 261 2572
+ 260 2573
+ 74 2574
= 2575 1
+ 73 2569
+ 232 2577
+ 74 2573
+ 260 2579
= 2580 291
= 2579 1
+ 73 2568
+ 233 2583
+ 74 2572
+ 261 2585
= 2586 293
spec 916 235 922
refl 2584
law 2589
subst 2587 2583 379 2588 2590
spec 929 2568 930
subst 2582 2584 380 2591 2592
refl 2578
law 2594
subst 2581 2577 380 2593 2595
spec 938 2569 939
subst 2576 2578 381 2596 2597
+ 76 2562
+ 73 2599
+ 110 2565
+ 74 2601
= 2602 403
= 2601 1
+ 76 2561
+ 232 2605
+ 110 2564
+ 260 2607
= 2608 291
= 2607 1
+ 76 2560
+ 233 2611
+ 110 2112
+ 261 2613
= 2614 293
= 2613 1
+ 17 1329
+ 82 1331
= 2618 342
refl 2617
law 2620
subst 2619 1329 235 1334 2621
spec 1862 74 1863
subst 2616 2617 2568 2622 2623
refl 2612
law 2625
subst 2615 2611 2568 2624 2626
spec 968 2560 975
subst 2610 2612 2569 2627 2628
refl 2606
law 2630
subst 2609 2605 2569 2629 2631
spec 983 2561 984
subst 2604 2606 2570 2632 2633
refl 2600
law 2635
subst 2603 2599 2570 2634 2636
spec 992 2562 997
subst 2567 2600 2571 2637 2638
subst 2567 2571 381 2598 2639
+ 251 1737
+ 262 1755
= 2642 990
= 1755 1
+ 233 74
+ 232 2645
+ 17 2646
+ 261 76
+ 260 2648
+ 82 2649
= 2650 1
+ 17 2645
+ 232 2652
+ 82 2648
+ 260 2654
= 2655 291
spec 1600 74 1601
refl 2653
law 2658
subst 2656 2652 2561 2657 2659
spec 1024 2645 1030
subst 2651 2653 2562 2660 2661
= 1755 342
= 1754 1
+ 2645 232
+ 2648 260
= 2666 1
+ 232 74
+ 233 2668
spec 1614 74 1615
+ 74 232
+ 233 2671
+ 76 260
+ 261 2673
= 2674 293
spec 636 232 637
refl 2672
law 2677
subst 2675 2671 2668 2676 2678
+ 2648 1
= 2680 476
spec 1399 74 1400
spec 2681 232 2682
subst 2667 2672 2669 2679 2683
subst 2667 2669 2646 2670 2684
+ 2645 77
+ 2648 115
= 2687 2680
refl 2686
law 2689
subst 2688 77 232 1043 2690
= 1754 1047
= 1722 1
+ 74 233
spec 636 233 637
+ 781 75
+ 779 142
= 2697 1
+ 74 75
+ 76 142
= 2700 452
refl 2699
law 2702
subst 2701 75 233 1049 2703
+ 1 142
= 2697 2705
refl 2696
law 2707
subst 2706 781 74 1132 2708
subst 2698 2699 2694 2704 2709
spec 1138 5 1144
subst 2693 2696 2694 2710 2711
subst 2693 2694 2645 2695 2712
refl 1736
law 2714
subst 2692 1735 2645 2713 2715
subst 2664 2686 2665 2691 2716
subst 2664 2665 2646 2685 2717
refl 1737
law 2719
subst 2663 1736 2646 2718 2720
subst 2644 2647 2562 2662 2721
refl 2641
law 2723
subst 2643 1737 2562 2722 2724
+ 1 1755
= 1756 2726
refl 1738
law 2728
subst 2727 96 251 1064 2729
subst 2559 2641 2563 2725 2730
subst 2559 2563 381 2640 2731
refl 1751
law 2733
subst 2558 1738 381 2732 2734
subst 1787 2446 2286 2556 2735
subst 1787 2286 243 2445 2736
subst 1787 243 1788 2285 2737
subst 1787 1788 1752 1800 2738
mp 1753 1780 2739
intro 2740
+ 46 1792
+ 1782 565
= 2742 2743
= 1 1783
subst 2745 80 87 109 2096
+ 1747 1745
refl 2747
law 2748
subst 2744 87 80 2746 2749
mp 1750 2741 2750
mp 1742 1743 2751
intro 2752
mp 1733 1734 2753
intro 2754
mp 1721 109 2755
intro 2756
gen 2757
mp 91 109 2758
intro 2759
dne 2760
mp 1711 109 2761
intro 2762
gen 2763
mp 94 109 2764
intro 2765
dne 2766
intro 2767
mp 107 1702 2768
intro 2769
gen 2770
gen 2771
gen 2772
gen 2773
gen 2774
gen 2775
intro 2776
+ 82 17
* 2778 5
= 2779 1
* 1 18
* 5 2778
= 2782 1
* 1 17
+ 2784 55
* 5 82
* 5 17
+ 2786 2787
= 2788 1
+ 61 55
* 82 5
+ 2791 2787
+ 2791 1
= 2792 2793
spec 57 1 109
spec 56 5 2795
refl 2790
law 2797
subst 2794 55 50 2796 2798
+ 1 2787
= 2788 2800
spec 56 17 2795
refl 2785
law 2803
subst 2801 2784 61 2802 2804
subst 2789 2790 68 2799 2805
* 5 342
+ 2786 50
= 2807 2808
spec 65 1 109
spec 64 17 2810
spec 2809 5 2811
subst 2783 2785 68 2806 2812
* 2778 1
* 1 2778
= 2814 2815
spec 57 18 109
spec 2816 1 2817
subst 2780 2781 68 2813 2818
gen 2819
gen 2820
gen 2821
mp 72 2777 2822
intro 2823
s 1
+ 5 2825
* 17 2826
* 17 2825
+ 60 2828
= 2827 2829
imp 63 2830
all 2831
+ 1 0
* 5 2833
* 5 0
+ 50 2835
= 2834 2836
ind 63
+ 5 0
* 17 2839
= 2840 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 2844 2845
* 17 0
= 1 2847
mul0 5
law 2849
refl 2835
law 2851
subst 2848 2835 0 2850 2852
refl 2843
law 2854
subst 2846 0 2835 2853 2855
= 1 2844
add0 50
law 2858
subst 2857 2843 50 2859 2855
subst 2842 2843 2836 2856 2860
= 2840 61
add0 1
law 2863
refl 2834
law 2865
subst 2862 2833 1 2864 2866
subst 2841 50 2836 2861 2867
mp 2837 2838 2868
+ 17 6
* 82 2870
= 2871 1
* 17 9
s 18
* 82 2874
= 2875 1
+ 59 17
* 82 18
+ 2878 82
= 2879 1
+ 62 17
* 82 17
+ 2882 2791
+ 2883 82
= 2884 1
+ 61 17
+ 60 2886
+ 2791 82
+ 2882 2888
+ 2882 1
= 2889 2890
* 82 6
= 1 2892
mulS 17 1
law 2894
refl 2828
law 2896
subst 2893 2828 2886 2895 2897
refl 2887
law 2899
subst 2891 2886 2828 2898 2900
+ 2883 1
+ 2882 2793
= 2902 2903
* 81 82
+ 2905 5
+ 2906 1
+ 2905 8
= 2907 2908
all 2909
spec 23 60 109
spec 2910 61 2911
spec 2904 17 2912
subst 2885 2887 2829 2901 2913
= 2879 1015
refl 2877
law 2916
subst 2915 59 62 109 2917
subst 2880 2881 2829 2914 2918
mulS 17 8
law 2920
subst 2876 2877 2829 2919 2921
= 2871 822
addS 5 1
law 2924
refl 2827
law 2926
subst 2923 2826 9 2925 2927
subst 2872 2873 2829 2922 2928
intro 2929
gen 2930
mp 2832 2869 2931
gen 2932
gen 2933
mp 66 2824 2934
intro 2935
* 5 2825
* 2825 5
= 2937 2938
imp 56 2939
all 2940
= 565 42
ind 56
= 2835 1
* 0 5
= 1 2945
spec 43 1 109
refl 42
law 2948
subst 2946 42 0 2947 2949
mul0 1
law 2951
subst 2944 0 42 2950 2952
mp 2942 2943 2953
* 17 6
= 2955 1
+ 50 5
+ 60 17
= 2958 1
+ 55 5
* 6 17
= 1 2961
spec 53 1 109
spec 52 5 2963
refl 2938
law 2965
subst 2962 2938 2960 2964 2966
+ 1 17
= 2958 2968
refl 2957
law 2970
subst 2969 50 55 109 2971
subst 2959 2960 2938 2967 2972
mulS 5 1
law 2974
subst 2956 2957 2938 2973 2975
intro 2976
gen 2977
mp 2941 2954 2978
gen 2979
mp 58 2936 2980
intro 2981
* 6 2825
+ 2937 2825
= 2983 2984
imp 52 2985
all 2986
* 2825 0
+ 565 0
= 2988 2989
ind 52
* 6 0
= 2992 1
= 0 1
+ 2835 0
= 1 2995
add0 565
law 2997
refl 2989
law 2999
subst 2996 2989 565 2998 3000
= 1 2835
refl 565
law 3003
subst 3002 565 0 2952 3004
subst 2994 565 2989 3001 3005
mul0 2825
law 3007
subst 2993 0 2989 3006 3008
mp 2990 2991 3009
s 17
* 3011 6
= 3012 1
+ 49 6
* 3011 5
+ 3015 3011
= 3016 1
+ 51 6
+ 60 5
+ 3019 3011
= 3020 1
+ 51 5
s 3022
+ 3019 17
s 3024
= 3025 1
+ 2957 1
s 3027
+ 2958 5
s 3029
= 3030 1
+ 2957 2825
+ 2958 6
+ 1 6
= 3033 3034
= 1 2955
refl 2937
law 3037
subst 3036 2937 2957 2975 3038
refl 3032
law 3040
subst 3035 2957 2937 3039 3041
= 1 3033
addS 2957 1
law 3044
subst 3043 3032 3028 3045 3041
subst 3031 3032 2984 3042 3046
= 3025 2825
+ 3019 1
+ 2845 5
= 3049 3050
+ 2882 5
+ 3052 1
+ 2890 5
= 3053 3054
all 3055
spec 29 50 109
spec 3056 1 3057
spec 3051 5 3058
refl 3023
law 3060
subst 3048 3022 3027 3059 3061
subst 3026 3028 2984 3047 3062
addS 51 5
law 3064
subst 3021 3023 2984 3063 3065
+ 1 3011
= 3016 3067
refl 3014
law 3069
subst 3068 49 51 109 3070
subst 3017 3018 2984 3066 3071
mulS 6 1
law 3073
subst 3013 3014 2984 3072 3074
intro 3075
gen 3076
mp 2987 3010 3077
gen 3078
mp 54 2982 3079
intro 3080
* 5 45
= 3082 1
+ 565 1
+ 2835 5
= 3085 1
spec 3 1 109
= 3085 13
refl 3084
law 3089
subst 3088 565 0 2952 3090
subst 3086 2 1 3087 3091
mulS 1 0
law 3093
subst 3083 3084 1 3092 3094
gen 3095
mp 48 3081 3096
intro 3097
* 0 2825
= 3099 0
imp 43 3100
all 3101
* 0 0
= 3103 0
ind 43
mul0 0
law 3106
mp 3104 3105 3107
* 0 6
= 3109 1
+ 42 0
+ 2945 0
= 3112 1
add0 42
law 3114
subst 3113 42 0 109 3115
mulS 0 1
law 3117
subst 3110 3111 0 3116 3118
intro 3119
gen 3120
mp 3102 3108 3121
mp 44 3098 3122
intro 3123
+ 17 2825
= 3125 2826
imp 3126 37
imp 38 3127
all 3128
= 2839 2833
= 5 1
imp 3130 3131
ind 38
= 17 1
+ 17 0
= 3135 1
subst 3136 2833 1 2864 109
= 1 3135
add0 5
law 3139
refl 2839
law 3141
subst 3138 2839 5 3140 3142
subst 3134 2839 1 3137 3143
intro 3144
mp 3132 3133 3145
s 25
= 3147 9
inj 25 8
law 3149
+ 82 5
s 3151
= 3152 1
+ 82 6
= 3154 1
subst 3155 2826 9 2925 109
= 1 3154
addS 17 1
law 3158
refl 3125
law 3160
subst 3157 3125 3147 3159 3161
subst 3153 3125 9 3156 3162
mp 3148 3150 3163
mp 36 109 3164
intro 3165
intro 3166
gen 3167
mp 3129 3146 3168
gen 3169
gen 3170
mp 41 3124 3171
intro 3172
+ 82 18
= 3174 1
+ 2778 5
= 3176 1
+ 5 17
+ 3178 1
+ 17 82
+ 3180 1
+ 17 342
= 3181 3182
+ 3151 1
+ 82 8
= 3184 3185
all 3186
spec 23 5 109
spec 3187 17 3188
spec 3183 1 3189
= 3176 13
spec 1016 5 1017
refl 19
law 3193
subst 3191 18 3178 3192 3194
subst 3177 3179 31 3190 3195
= 1 3176
+ 2778 1
+ 82 25
= 3198 3199
spec 1385 5 1386
spec 3200 1 3201
subst 3197 19 20 3202 3194
subst 3175 19 31 3196 3203
gen 3204
gen 3205
gen 3206
mp 35 3173 3207
intro 3208
+ 17 13
+ 3151 17
= 1 3211
spec 1385 1 1386
spec 3186 5 3213
refl 26
law 3215
subst 3212 26 3210 3214 3216
= 3174 342
= 25 2968
spec 15 5 109
spec 3219 1 3220
refl 20
law 3222
subst 3218 8 13 3221 3223
subst 3175 3210 26 3217 3224
subst 3177 20 26 3225 3202
gen 3226
gen 3227
gen 3228
mp 30 3209 3229
intro 3230
+ 18 2825
+ 17 2826
= 3232 3233
imp 21 3234
all 3235
+ 8 0
+ 5 2833
= 3237 3238
ind 21
+ 18 0
= 3241 1
= 18 25
= 1 2839
refl 2833
law 3245
subst 3244 2833 1 2864 3246
refl 8
law 3248
subst 3243 1 2833 3247 3249
add0 8
law 3251
subst 3242 8 3238 3250 3252
mp 3239 3240 3253
+ 2778 6
= 3255 1
s 19
s 3176
= 3258 1
s 20
s 3174
= 3261 1
+ 17 9
+ 82 2874
= 3264 342
= 1 2870
refl 2826
law 3267
subst 3266 2826 9 2925 3268
refl 3263
law 3270
subst 3265 9 2826 3269 3271
= 1 3264
addS 17 8
law 3274
subst 3273 3263 3260 3275 3271
subst 3262 3263 3233 3272 3276
= 3258 2825
refl 3257
law 3279
subst 3278 19 20 109 3280
subst 3259 3260 3233 3277 3281
addS 18 1
law 3283
subst 3256 3257 3233 3282 3284
intro 3285
gen 3286
mp 3236 3254 3287
gen 3288
gen 3289
mp 24 3231 3290
intro 3291
+ 2825 5
= 2826 3293
imp 14 3294
all 3295
= 2833 2
ind 14
= 2839 1
+ 0 5
= 1 3300
refl 2
law 3302
subst 3301 2 1 3087 3303
subst 3299 1 2 3304 2864
mp 3297 3298 3305
= 2870 1
= 2874 1
s 13
+ 6 17
= 1 3310
spec 11 1 109
spec 10 5 3312
refl 3293
law 3314
subst 3311 3293 3309 3313 3315
= 2874 2825
refl 9
law 3318
subst 3317 8 13 109 3319
subst 3308 3309 3293 3316 3320
subst 3307 9 3293 3321 2925
intro 3322
gen 3323
mp 3296 3306 3324
gen 3325
mp 16 3292 3326
intro 3327
+ 6 2825
s 2826
= 3329 3330
imp 10 3331
all 3332
+ 2825 0
s 2833
= 3334 3335
ind 10
+ 6 0
= 3338 1
= 6 2825
refl 2825
law 3341
subst 3340 1 2833 3247 3342
add0 2825
law 3344
subst 3339 2825 3335 3343 3345
mp 3336 3337 3346
+ 3011 6
= 3348 1
s 7
+ 3011 5
s 3351
= 3352 1
s 9
s 2874
= 3355 2825
refl 3354
law 3357
subst 3356 9 2826 3269 3358
= 3352 2825
refl 3350
law 3361
subst 3360 7 9 109 3362
subst 3353 3354 3330 3359 3363
addS 6 1
law 3365
subst 3349 3350 3330 3364 3366
intro 3367
gen 3368
mp 3333 3347 3369
gen 3370
mp 12 3328 3371
intro 3372
+ 0 2825
= 3374 2825
imp 3 3375
all 3376
+ 0 0
= 3378 0
ind 3
add0 0
law 3381
mp 3379 3380 3382
+ 0 6
= 3384 1
s 2
s 3300
= 3387 2825
refl 3386
law 3389
subst 3388 2 1 109 3390
addS 0 1
law 3392
subst 3385 3386 2825 3391 3393
intro 3394
gen 3395
mp 3377 3383 3396
mp 4 3373 3397"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, ((((n0 + n2) + (n5 + ((n1 * n6) + (n0 * n7)))) = ((n1 + n3) + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((n0 + n2) + (n5 + ((n1 * n6) + (n0 * n7)))) = ((n1 + n3) + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (∃ n7 : Nat, (((n0 + n2) + (n5 + ((n1 * n6) + (n0 * n7)))) = ((n1 + n3) + (n4 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, (((n0 + n2) + (n5 + ((n1 * n6) + (n0 * n7)))) = ((n1 + n3) + (n4 + ((n0 * n6) + (n1 * n7))))))))))))))) :=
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
