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
v n2
v n6
v n1
* 2 3
v n7
v n0
* 5 6
+ 4 7
+ 1 8
+ 0 9
v n4
v n3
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
+ 12 8
+ 11 26
+ 1 15
+ 0 28
= 27 29
imp 30 19
all 31
imp 32 19
imp 33 19
all 34
imp 35 19
imp 25 36
all 37
all 38
all 39
all 40
all 41
all 42"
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
hyp
v n8
* 96 1
+ 83 97
+ 81 98
+ 73 99
* 96 5
+ 101 77
+ 82 102
+ 74 103
= 100 104
imp 105 89
all 106
imp 107 89
imp 108 89
all 109
imp 110 89
v n9
* 112 1
+ 101 113
+ 73 114
+ 74 115
* 112 5
+ 117 97
+ 81 118
+ 76 119
= 116 120
imp 121 89
all 122
imp 123 89
imp 124 89
all 125
imp 126 89
spec 125 1 95
+ 84 83
+ 82 129
+ 81 130
+ 77 75
+ 17 132
+ 73 133
= 131 134
spec 106 5 95
* 80 0
* 87 45
+ 137 138
* 87 0
* 80 45
+ 140 141
= 139 142
+ 131 142
+ 134 142
= 144 145
* 96 17
+ 83 147
+ 81 148
+ 73 149
+ 150 1
* 76 17
+ 101 152
+ 82 153
+ 74 154
+ 155 1
= 151 156
= 150 155
imp 157 158
* 112 82
+ 147 160
+ 73 161
+ 74 162
+ 163 1
= 164 8
= 163 5
imp 165 166
all 167
spec 40 131 95
spec 168 134 169
spec 159 142 170
mp 146 171 95
intro 172
+ 147 83
+ 81 174
+ 73 175
* 176 0
+ 152 101
+ 82 178
+ 74 179
* 180 45
+ 177 181
+ 150 182
= 183 1
+ 134 139
+ 155 182
= 156 186
* 180 0
* 176 45
+ 188 189
= 1 190
refl 139
law 192
subst 191 139 142 95 193
refl 145
law 195
subst 187 142 139 194 196
* 1 74
* 1 76
* 5 74
* 5 76
+ 81 73
+ 82 202
+ 17 203
+ 201 204
+ 200 205
+ 199 206
+ 198 207
+ 155 190
= 1 209
= 209 1
+ 17 73
+ 200 212
+ 199 213
+ 82 81
+ 201 215
+ 198 216
+ 214 217
* 5 96
* 17 76
+ 82 74
+ 220 221
+ 219 222
* 17 96
+ 224 202
+ 201 225
+ 223 226
= 227 1
+ 198 206
+ 199 229
+ 201 1
+ 219 231
+ 219 1
+ 201 233
= 232 234
* 17 112
+ 236 8
+ 236 1
+ 5 238
= 237 239
all 240
spec 34 199 95
spec 241 198 242
spec 235 206 243
+ 213 217
+ 199 245
+ 222 226
+ 219 247
= 248 233
= 247 1
+ 198 205
+ 200 251
+ 220 231
+ 220 1
+ 201 254
= 253 255
* 82 96
+ 257 8
+ 257 1
+ 5 259
= 258 260
all 261
spec 34 200 95
spec 262 198 263
spec 256 205 264
+ 212 217
+ 200 266
+ 221 226
+ 220 268
= 269 254
= 268 1
+ 201 203
+ 198 272
+ 17 273
+ 73 74
+ 81 275
+ 224 276
+ 201 277
+ 82 278
= 279 1
+ 17 272
+ 198 281
+ 82 277
+ 201 283
= 284 231
+ 224 1
+ 82 286
+ 82 1
+ 224 288
= 287 289
+ 81 8
+ 81 1
+ 5 292
= 291 293
all 294
spec 34 17 95
spec 295 201 296
spec 290 203 297
refl 282
law 299
subst 285 281 205 298 300
+ 82 231
+ 201 288
= 302 303
spec 295 198 296
spec 304 272 305
subst 280 282 251 301 306
+ 73 217
+ 17 308
+ 74 226
+ 82 310
= 311 288
= 310 1
+ 73 216
+ 198 314
+ 74 225
+ 201 316
= 317 231
= 316 1
+ 73 215
+ 201 320
+ 74 202
+ 224 322
= 323 286
= 322 1
+ 73 81
+ 82 326
+ 74 73
+ 81 328
= 329 292
+ 74 1
+ 1 74
= 331 332
spec 15 73 95
spec 333 81 334
refl 327
law 336
subst 330 326 202 335 337
+ 74 292
+ 81 331
= 339 340
+ 76 8
+ 76 1
+ 5 343
= 342 344
all 345
spec 34 73 95
spec 346 82 347
spec 341 81 348
subst 325 327 203 338 349
refl 321
law 351
subst 324 320 203 350 352
+ 74 286
+ 224 331
= 354 355
spec 346 201 347
spec 356 215 357
subst 319 321 272 353 358
refl 315
law 360
subst 318 314 272 359 361
+ 74 231
+ 201 331
= 363 364
spec 346 198 347
spec 365 216 366
subst 313 315 273 362 367
refl 309
law 369
subst 312 308 273 368 370
+ 221 1
+ 82 331
= 372 373
+ 81 5
+ 375 1
= 376 291
all 377
spec 23 17 95
spec 378 73 379
spec 374 217 380
subst 271 309 274 371 381
subst 271 274 251 307 382
refl 267
law 384
subst 270 266 251 383 385
+ 222 1
+ 220 372
= 387 388
+ 257 5
+ 390 1
= 391 258
all 392
spec 23 200 95
spec 393 212 394
spec 389 217 395
subst 250 267 252 386 396
subst 250 252 229 265 397
refl 246
law 399
subst 249 245 229 398 400
+ 223 1
+ 219 387
= 402 403
+ 236 5
+ 405 1
= 406 237
all 407
spec 23 199 95
spec 408 213 409
spec 404 217 410
subst 228 246 230 401 411
subst 228 230 208 244 412
+ 214 139
+ 223 190
= 415 402
= 190 1
+ 0 217
spec 3 217 95
+ 0 138
+ 0 189
= 421 2
= 189 1
* 217 45
* 226 45
= 425 1
* 198 45
* 216 45
+ 427 428
* 201 45
* 225 45
+ 430 431
= 432 1
+ 198 428
+ 201 431
= 435 231
= 431 1
* 215 45
+ 430 438
* 224 45
* 202 45
+ 440 441
= 442 1
+ 201 438
+ 224 441
= 445 286
= 441 1
* 82 45
* 81 45
+ 448 449
* 73 45
+ 449 451
= 452 1
+ 82 449
+ 81 451
= 455 292
spec 47 81 95
refl 454
law 458
subst 456 449 81 457 459
+ 1 451
= 452 461
spec 47 82 95
refl 450
law 464
subst 462 448 82 463 465
subst 453 454 215 460 466
* 202 1
* 81 1
* 73 1
+ 469 470
= 468 471
+ 73 5
* 473 1
+ 470 50
= 474 475
all 476
spec 71 82 95
spec 477 81 478
spec 472 45 479
subst 447 450 215 467 480
refl 444
law 482
subst 446 438 215 481 483
+ 1 441
= 442 485
spec 47 201 95
refl 439
law 488
subst 486 430 201 487 489
subst 443 444 216 484 490
* 225 1
* 224 1
+ 493 468
= 492 494
* 82 112
+ 496 5
* 497 1
* 496 1
+ 499 50
= 498 500
all 501
spec 71 201 95
spec 502 215 503
spec 495 45 504
subst 437 439 216 491 505
refl 434
law 507
subst 436 428 216 506 508
+ 1 431
= 432 510
spec 47 198 95
refl 429
law 513
subst 511 427 198 512 514
subst 433 434 217 509 515
* 226 1
* 201 1
+ 518 492
= 517 519
+ 224 5
* 521 1
+ 493 50
= 522 523
all 524
spec 71 198 95
spec 525 216 526
spec 520 45 527
subst 426 429 217 516 528
= 189 46
= 176 1
+ 201 82
+ 198 532
+ 81 533
+ 224 81
+ 201 535
+ 73 536
= 537 1
+ 81 532
+ 198 539
+ 73 535
+ 201 541
= 542 231
= 541 1
+ 81 82
+ 201 545
+ 224 326
= 547 286
+ 73 1
+ 1 73
= 549 550
spec 15 81 95
spec 551 82 552
refl 546
law 554
subst 548 545 215 553 555
+ 73 286
+ 224 549
= 557 558
+ 74 8
+ 5 331
= 560 561
all 562
spec 34 81 95
spec 563 201 564
spec 559 82 565
subst 544 546 216 556 566
refl 540
law 568
subst 543 539 216 567 569
+ 73 231
+ 201 549
= 571 572
spec 563 198 564
spec 573 532 574
subst 538 540 217 570 575
= 176 549
= 175 1
+ 198 201
+ 82 579
+ 201 224
+ 81 581
= 582 1
+ 82 201
+ 198 584
+ 81 224
+ 201 586
= 587 231
+ 1 81
= 292 589
spec 15 82 95
spec 590 201 591
refl 585
law 593
subst 588 584 532 592 594
+ 81 231
+ 201 292
= 596 597
+ 73 8
+ 5 549
= 599 600
all 601
spec 34 82 95
spec 602 198 603
spec 598 201 604
subst 583 585 533 595 605
= 175 292
= 174 1
+ 201 198
+ 1 224
= 286 610
spec 15 201 95
spec 611 198 612
+ 201 84
+ 224 83
= 615 286
= 77 199
spec 57 74 95
spec 617 1 618
refl 614
law 620
subst 616 84 198 619 621
+ 1 83
= 174 623
* 1 96
= 97 625
spec 57 76 95
spec 626 5 627
refl 85
law 629
subst 624 83 201 628 630
subst 608 614 609 622 631
subst 608 609 579 613 632
refl 86
law 634
subst 607 85 579 633 635
subst 578 580 533 606 636
refl 87
law 638
subst 577 86 533 637 639
subst 531 534 217 576 640
refl 138
law 642
subst 530 87 217 641 643
subst 423 424 217 529 644
refl 420
law 646
subst 422 138 217 645 647
+ 1 189
= 190 649
= 188 1
* 214 0
mul0 214
law 653
* 1 0
= 188 655
= 180 1
+ 200 17
+ 199 658
+ 73 659
+ 220 82
+ 219 661
+ 74 662
= 663 1
+ 73 658
+ 199 665
+ 74 661
+ 219 667
= 668 233
= 667 1
+ 73 17
+ 200 671
+ 74 82
+ 220 673
= 674 254
spec 333 17 334
refl 672
law 677
subst 675 671 212 676 678
+ 74 254
+ 220 331
= 680 681
spec 346 200 347
spec 682 17 683
subst 670 672 213 679 684
refl 666
law 686
subst 669 665 213 685 687
+ 74 233
+ 219 331
= 689 690
spec 346 199 347
spec 691 658 692
subst 664 666 214 688 693
= 180 331
= 179 1
+ 199 200
+ 17 697
+ 219 220
+ 82 699
= 700 1
+ 17 200
+ 199 702
+ 82 220
+ 219 704
= 705 233
+ 1 82
= 288 707
spec 15 17 95
spec 708 200 709
refl 703
law 711
subst 706 702 658 710 712
+ 82 233
+ 219 288
= 714 715
spec 295 199 296
spec 716 200 717
subst 701 703 659 713 718
= 179 288
= 178 1
+ 200 199
+ 1 220
= 254 723
spec 15 200 95
spec 724 199 725
+ 200 77
+ 220 101
= 728 254
spec 626 1 627
refl 727
law 731
subst 729 77 199 730 732
+ 1 101
= 178 734
spec 617 5 618
refl 78
law 737
subst 735 75 200 736 738
subst 721 727 722 733 739
subst 721 722 697 726 740
refl 79
law 742
subst 720 78 697 741 743
subst 696 698 659 719 744
refl 80
law 746
subst 695 79 659 745 747
subst 657 660 214 694 748
refl 137
law 750
subst 656 80 214 749 751
subst 651 652 0 654 752
subst 650 137 0 753 193
subst 417 420 418 648 754
subst 417 418 217 419 755
refl 414
law 757
subst 416 139 217 756 758
+ 1 190
= 209 760
= 155 1
= 155 331
= 154 1
= 154 288
= 153 1
+ 199 75
+ 219 152
= 768 233
refl 767
law 770
subst 769 75 200 736 771
+ 1 152
= 153 773
refl 132
law 775
subst 774 77 199 730 776
subst 766 767 697 772 777
refl 133
law 779
subst 765 132 697 778 780
subst 764 698 659 719 781
refl 134
law 783
subst 763 133 659 782 784
subst 762 660 214 694 785
refl 185
law 787
subst 761 134 214 786 788
subst 211 414 218 759 789
subst 211 218 208 413 790
subst 210 185 208 791 788
+ 217 214
+ 226 223
= 794 1
+ 216 214
+ 198 796
+ 225 223
+ 201 798
= 799 231
= 798 1
+ 200 204
+ 199 802
+ 201 803
+ 82 276
+ 220 805
+ 219 806
+ 224 807
= 808 1
+ 201 802
+ 199 810
+ 224 806
+ 219 812
= 813 233
+ 224 254
+ 220 286
= 815 816
+ 496 8
+ 496 1
+ 5 819
= 818 820
all 821
spec 34 201 95
spec 822 200 823
spec 817 204 824
refl 811
law 826
subst 814 810 206 825 827
+ 224 233
+ 219 286
= 829 830
spec 822 199 823
spec 831 802 832
subst 809 811 207 828 833
+ 215 214
+ 201 835
+ 202 223
+ 224 837
= 838 286
= 837 1
+ 17 202
+ 200 841
+ 199 842
+ 82 843
+ 82 275
+ 220 845
+ 219 846
+ 81 847
= 848 1
+ 82 842
+ 199 850
+ 81 846
+ 219 852
= 853 233
= 852 1
+ 82 841
+ 200 856
+ 81 845
+ 220 858
= 859 254
+ 81 288
+ 82 292
= 861 862
spec 602 17 603
spec 863 202 864
refl 857
law 866
subst 860 856 204 865 867
+ 81 254
+ 220 292
= 869 870
spec 602 200 603
spec 871 841 872
subst 855 857 802 868 873
refl 851
law 875
subst 854 850 802 874 876
+ 81 233
+ 219 292
= 878 879
spec 602 199 603
spec 880 842 881
subst 849 851 803 877 882
+ 81 214
+ 82 884
+ 73 223
+ 81 886
= 887 292
= 886 1
+ 81 213
+ 199 890
+ 73 222
+ 219 892
= 893 233
= 892 1
+ 81 212
+ 200 896
+ 73 221
+ 220 898
= 899 254
+ 73 288
+ 82 549
= 901 902
spec 563 17 564
spec 903 73 904
refl 897
law 906
subst 900 896 841 905 907
+ 73 254
+ 220 549
= 909 910
spec 563 200 564
spec 911 212 912
subst 895 897 842 908 913
refl 891
law 915
subst 894 890 842 914 916
+ 73 233
+ 219 549
= 918 919
spec 563 199 564
spec 920 213 921
subst 889 891 843 917 922
refl 885
law 924
subst 888 884 843 923 925
+ 202 1
+ 81 549
= 927 928
+ 473 1
= 930 599
all 931
spec 23 82 95
spec 932 81 933
spec 929 214 934
subst 840 885 844 926 935
subst 840 844 803 883 936
refl 836
law 938
subst 839 835 803 937 939
+ 225 1
+ 224 927
= 941 942
+ 497 1
= 944 818
all 945
spec 23 201 95
spec 946 215 947
spec 943 214 948
subst 801 836 804 940 949
subst 801 804 207 834 950
refl 797
law 952
subst 800 796 207 951 953
+ 226 1
+ 201 941
= 955 956
+ 521 1
+ 224 8
= 958 959
all 960
spec 23 198 95
spec 961 216 962
spec 957 214 963
subst 795 797 208 954 964
+ 217 142
+ 226 182
= 967 955
= 182 1
+ 0 214
spec 3 214 95
+ 0 141
+ 0 181
= 973 2
= 181 1
* 214 45
* 223 45
= 977 1
* 199 45
* 213 45
+ 979 980
* 219 45
* 222 45
+ 982 983
= 984 1
+ 199 980
+ 219 983
= 987 233
= 983 1
* 200 45
* 212 45
+ 990 991
* 220 45
* 221 45
+ 993 994
= 995 1
+ 200 991
+ 220 994
= 998 254
= 994 1
* 17 45
+ 1001 451
* 74 45
+ 448 1003
= 1004 1
+ 17 451
+ 82 1003
= 1007 288
spec 47 73 95
refl 1006
law 1010
subst 1008 451 73 1009 1011
+ 1 1003
= 1004 1013
spec 47 17 95
refl 1002
law 1016
subst 1014 1001 17 1015 1017
subst 1005 1006 212 1012 1018
* 221 1
* 82 1
+ 1021 84
= 1020 1022
* 375 1
+ 469 50
= 1024 1025
all 1026
spec 71 17 95
spec 1027 73 1028
spec 1023 45 1029
subst 1000 1002 212 1019 1030
refl 997
law 1032
subst 999 991 212 1031 1033
+ 1 994
= 995 1035
spec 47 200 95
refl 992
law 1038
subst 1036 990 200 1037 1039
subst 996 997 213 1034 1040
* 222 1
* 220 1
+ 1043 1020
= 1042 1044
* 390 1
* 257 1
+ 1047 50
= 1046 1048
all 1049
spec 71 200 95
spec 1050 212 1051
spec 1045 45 1052
subst 989 992 213 1041 1053
refl 986
law 1055
subst 988 980 213 1054 1056
+ 1 983
= 984 1058
spec 47 199 95
refl 981
law 1061
subst 1059 979 199 1060 1062
subst 985 986 214 1057 1063
* 223 1
* 219 1
+ 1066 1042
= 1065 1067
* 405 1
* 236 1
+ 1070 50
= 1069 1071
all 1072
spec 71 199 95
spec 1073 213 1074
spec 1068 45 1075
subst 978 981 214 1064 1076
= 181 46
refl 141
law 1079
subst 1078 80 214 749 1080
subst 975 976 214 1077 1081
refl 972
law 1083
subst 974 141 214 1082 1084
+ 1 181
= 182 1086
= 177 1
* 217 0
mul0 217
law 1090
= 177 655
refl 140
law 1093
subst 1092 87 217 641 1094
subst 1088 1089 0 1091 1095
refl 142
law 1097
subst 1087 140 0 1096 1098
subst 969 972 970 1085 1099
subst 969 970 214 971 1100
refl 966
law 1102
subst 968 142 214 1101 1103
+ 1 182
= 183 1105
= 150 1
= 150 549
= 149 1
= 149 292
= 148 1
+ 198 83
+ 201 147
= 1113 231
refl 1112
law 1115
subst 1114 83 201 628 1116
+ 1 147
= 148 1118
refl 129
law 1120
subst 1119 84 198 619 1121
subst 1111 1112 579 1117 1122
refl 130
law 1124
subst 1110 129 579 1123 1125
subst 1109 580 533 606 1126
refl 131
law 1128
subst 1108 130 533 1127 1129
subst 1107 534 217 576 1130
refl 144
law 1132
subst 1106 131 217 1131 1133
subst 184 966 793 1104 1134
subst 184 793 208 965 1135
subst 184 208 185 792 1136
subst 184 185 145 197 1137
mp 146 173 1138
intro 1139
+ 655 189
+ 177 46
= 1141 1142
= 1 180
subst 1144 80 87 95 747
+ 140 138
refl 1146
law 1147
subst 1143 87 80 1145 1148
mp 143 1140 1149
mp 135 136 1150
intro 1151
mp 108 128 1152
intro 1153
mp 127 95 1154
intro 1155
gen 1156
mp 91 95 1157
intro 1158
dne 1159
mp 111 95 1160
intro 1161
gen 1162
mp 94 95 1163
intro 1164
dne 1165
intro 1166
gen 1167
gen 1168
gen 1169
gen 1170
gen 1171
gen 1172
intro 1173
+ 82 17
* 1175 5
= 1176 1
* 1 18
* 5 1175
= 1179 1
* 1 17
+ 1181 55
* 5 82
* 5 17
+ 1183 1184
= 1185 1
+ 61 55
* 82 5
+ 1188 1184
+ 1188 1
= 1189 1190
spec 57 1 95
spec 56 5 1192
refl 1187
law 1194
subst 1191 55 50 1193 1195
+ 1 1184
= 1185 1197
spec 56 17 1192
refl 1182
law 1200
subst 1198 1181 61 1199 1201
subst 1186 1187 68 1196 1202
* 5 288
+ 1183 50
= 1204 1205
spec 65 1 95
spec 64 17 1207
spec 1206 5 1208
subst 1180 1182 68 1203 1209
* 1175 1
* 1 1175
= 1211 1212
spec 57 18 95
spec 1213 1 1214
subst 1177 1178 68 1210 1215
gen 1216
gen 1217
gen 1218
mp 72 1174 1219
intro 1220
s 1
+ 5 1222
* 17 1223
* 17 1222
+ 60 1225
= 1224 1226
imp 63 1227
all 1228
+ 1 0
* 5 1230
* 5 0
+ 50 1232
= 1231 1233
ind 63
+ 5 0
* 17 1236
= 1237 1
= 60 1
+ 50 0
+ 60 0
+ 60 1
= 1241 1242
* 17 0
= 1 1244
mul0 5
law 1246
refl 1232
law 1248
subst 1245 1232 0 1247 1249
refl 1240
law 1251
subst 1243 0 1232 1250 1252
= 1 1241
add0 50
law 1255
subst 1254 1240 50 1256 1252
subst 1239 1240 1233 1253 1257
= 1237 61
add0 1
law 1260
refl 1231
law 1262
subst 1259 1230 1 1261 1263
subst 1238 50 1233 1258 1264
mp 1234 1235 1265
+ 17 6
* 82 1267
= 1268 1
* 17 9
s 18
* 82 1271
= 1272 1
+ 59 17
* 82 18
+ 1275 82
= 1276 1
+ 62 17
* 82 17
+ 1279 1188
+ 1280 82
= 1281 1
+ 61 17
+ 60 1283
+ 1188 82
+ 1279 1285
+ 1279 1
= 1286 1287
* 82 6
= 1 1289
mulS 17 1
law 1291
refl 1225
law 1293
subst 1290 1225 1283 1292 1294
refl 1284
law 1296
subst 1288 1283 1225 1295 1297
+ 1280 1
+ 1279 1190
= 1299 1300
* 81 82
+ 1302 5
+ 1303 1
+ 1302 8
= 1304 1305
all 1306
spec 23 60 95
spec 1307 61 1308
spec 1301 17 1309
subst 1282 1284 1226 1298 1310
= 1276 707
refl 1274
law 1313
subst 1312 59 62 95 1314
subst 1277 1278 1226 1311 1315
mulS 17 8
law 1317
subst 1273 1274 1226 1316 1318
= 1268 1021
addS 5 1
law 1321
refl 1224
law 1323
subst 1320 1223 9 1322 1324
subst 1269 1270 1226 1319 1325
intro 1326
gen 1327
mp 1229 1266 1328
gen 1329
gen 1330
mp 66 1221 1331
intro 1332
* 5 1222
* 1222 5
= 1334 1335
imp 56 1336
all 1337
= 655 42
ind 56
= 1232 1
* 0 5
= 1 1342
spec 43 1 95
refl 42
law 1345
subst 1343 42 0 1344 1346
mul0 1
law 1348
subst 1341 0 42 1347 1349
mp 1339 1340 1350
* 17 6
= 1352 1
+ 50 5
+ 60 17
= 1355 1
+ 55 5
* 6 17
= 1 1358
spec 53 1 95
spec 52 5 1360
refl 1335
law 1362
subst 1359 1335 1357 1361 1363
+ 1 17
= 1355 1365
refl 1354
law 1367
subst 1366 50 55 95 1368
subst 1356 1357 1335 1364 1369
mulS 5 1
law 1371
subst 1353 1354 1335 1370 1372
intro 1373
gen 1374
mp 1338 1351 1375
gen 1376
mp 58 1333 1377
intro 1378
* 6 1222
+ 1334 1222
= 1380 1381
imp 52 1382
all 1383
* 1222 0
+ 655 0
= 1385 1386
ind 52
* 6 0
= 1389 1
= 0 1
+ 1232 0
= 1 1392
add0 655
law 1394
refl 1386
law 1396
subst 1393 1386 655 1395 1397
= 1 1232
refl 655
law 1400
subst 1399 655 0 1349 1401
subst 1391 655 1386 1398 1402
mul0 1222
law 1404
subst 1390 0 1386 1403 1405
mp 1387 1388 1406
s 17
* 1408 6
= 1409 1
+ 49 6
* 1408 5
+ 1412 1408
= 1413 1
+ 51 6
+ 60 5
+ 1416 1408
= 1417 1
+ 51 5
s 1419
+ 1416 17
s 1421
= 1422 1
+ 1354 1
s 1424
+ 1355 5
s 1426
= 1427 1
+ 1354 1222
+ 1355 6
+ 1 6
= 1430 1431
= 1 1352
refl 1334
law 1434
subst 1433 1334 1354 1372 1435
refl 1429
law 1437
subst 1432 1354 1334 1436 1438
= 1 1430
addS 1354 1
law 1441
subst 1440 1429 1425 1442 1438
subst 1428 1429 1381 1439 1443
= 1422 1222
+ 1416 1
+ 1242 5
= 1446 1447
+ 1279 5
+ 1449 1
+ 1287 5
= 1450 1451
all 1452
spec 29 50 95
spec 1453 1 1454
spec 1448 5 1455
refl 1420
law 1457
subst 1445 1419 1424 1456 1458
subst 1423 1425 1381 1444 1459
addS 51 5
law 1461
subst 1418 1420 1381 1460 1462
+ 1 1408
= 1413 1464
refl 1411
law 1466
subst 1465 49 51 95 1467
subst 1414 1415 1381 1463 1468
mulS 6 1
law 1470
subst 1410 1411 1381 1469 1471
intro 1472
gen 1473
mp 1384 1407 1474
gen 1475
mp 54 1379 1476
intro 1477
* 5 45
= 1479 1
+ 655 1
+ 1232 5
= 1482 1
spec 3 1 95
= 1482 13
refl 1481
law 1486
subst 1485 655 0 1349 1487
subst 1483 2 1 1484 1488
mulS 1 0
law 1490
subst 1480 1481 1 1489 1491
gen 1492
mp 48 1478 1493
intro 1494
* 0 1222
= 1496 0
imp 43 1497
all 1498
* 0 0
= 1500 0
ind 43
mul0 0
law 1503
mp 1501 1502 1504
* 0 6
= 1506 1
+ 42 0
+ 1342 0
= 1509 1
add0 42
law 1511
subst 1510 42 0 95 1512
mulS 0 1
law 1514
subst 1507 1508 0 1513 1515
intro 1516
gen 1517
mp 1499 1505 1518
mp 44 1495 1519
intro 1520
+ 17 1222
= 1522 1223
imp 1523 37
imp 38 1524
all 1525
= 1236 1230
= 5 1
imp 1527 1528
ind 38
= 17 1
+ 17 0
= 1532 1
subst 1533 1230 1 1261 95
= 1 1532
add0 5
law 1536
refl 1236
law 1538
subst 1535 1236 5 1537 1539
subst 1531 1236 1 1534 1540
intro 1541
mp 1529 1530 1542
s 25
= 1544 9
inj 25 8
law 1546
+ 82 5
s 1548
= 1549 1
+ 82 6
= 1551 1
subst 1552 1223 9 1322 95
= 1 1551
addS 17 1
law 1555
refl 1522
law 1557
subst 1554 1522 1544 1556 1558
subst 1550 1522 9 1553 1559
mp 1545 1547 1560
mp 36 95 1561
intro 1562
intro 1563
gen 1564
mp 1526 1543 1565
gen 1566
gen 1567
mp 41 1521 1568
intro 1569
+ 82 18
= 1571 1
+ 1175 5
= 1573 1
+ 5 17
+ 1575 1
+ 17 82
+ 1577 1
+ 17 288
= 1578 1579
+ 1548 1
+ 82 8
= 1581 1582
all 1583
spec 23 5 95
spec 1584 17 1585
spec 1580 1 1586
= 1573 13
spec 708 5 709
refl 19
law 1590
subst 1588 18 1575 1589 1591
subst 1574 1576 31 1587 1592
= 1 1573
+ 1175 1
+ 82 25
= 1595 1596
spec 378 5 379
spec 1597 1 1598
subst 1594 19 20 1599 1591
subst 1572 19 31 1593 1600
gen 1601
gen 1602
gen 1603
mp 35 1570 1604
intro 1605
+ 17 13
+ 1548 17
= 1 1608
spec 378 1 379
spec 1583 5 1610
refl 26
law 1612
subst 1609 26 1607 1611 1613
= 1571 288
= 25 1365
spec 15 5 95
spec 1616 1 1617
refl 20
law 1619
subst 1615 8 13 1618 1620
subst 1572 1607 26 1614 1621
subst 1574 20 26 1622 1599
gen 1623
gen 1624
gen 1625
mp 30 1606 1626
intro 1627
+ 18 1222
+ 17 1223
= 1629 1630
imp 21 1631
all 1632
+ 8 0
+ 5 1230
= 1634 1635
ind 21
+ 18 0
= 1638 1
= 18 25
= 1 1236
refl 1230
law 1642
subst 1641 1230 1 1261 1643
refl 8
law 1645
subst 1640 1 1230 1644 1646
add0 8
law 1648
subst 1639 8 1635 1647 1649
mp 1636 1637 1650
+ 1175 6
= 1652 1
s 19
s 1573
= 1655 1
s 20
s 1571
= 1658 1
+ 17 9
+ 82 1271
= 1661 288
= 1 1267
refl 1223
law 1664
subst 1663 1223 9 1322 1665
refl 1660
law 1667
subst 1662 9 1223 1666 1668
= 1 1661
addS 17 8
law 1671
subst 1670 1660 1657 1672 1668
subst 1659 1660 1630 1669 1673
= 1655 1222
refl 1654
law 1676
subst 1675 19 20 95 1677
subst 1656 1657 1630 1674 1678
addS 18 1
law 1680
subst 1653 1654 1630 1679 1681
intro 1682
gen 1683
mp 1633 1651 1684
gen 1685
gen 1686
mp 24 1628 1687
intro 1688
+ 1222 5
= 1223 1690
imp 14 1691
all 1692
= 1230 2
ind 14
= 1236 1
+ 0 5
= 1 1697
refl 2
law 1699
subst 1698 2 1 1484 1700
subst 1696 1 2 1701 1261
mp 1694 1695 1702
= 1267 1
= 1271 1
s 13
+ 6 17
= 1 1707
spec 11 1 95
spec 10 5 1709
refl 1690
law 1711
subst 1708 1690 1706 1710 1712
= 1271 1222
refl 9
law 1715
subst 1714 8 13 95 1716
subst 1705 1706 1690 1713 1717
subst 1704 9 1690 1718 1322
intro 1719
gen 1720
mp 1693 1703 1721
gen 1722
mp 16 1689 1723
intro 1724
+ 6 1222
s 1223
= 1726 1727
imp 10 1728
all 1729
+ 1222 0
s 1230
= 1731 1732
ind 10
+ 6 0
= 1735 1
= 6 1222
refl 1222
law 1738
subst 1737 1 1230 1644 1739
add0 1222
law 1741
subst 1736 1222 1732 1740 1742
mp 1733 1734 1743
+ 1408 6
= 1745 1
s 7
+ 1408 5
s 1748
= 1749 1
s 9
s 1271
= 1752 1222
refl 1751
law 1754
subst 1753 9 1223 1666 1755
= 1749 1222
refl 1747
law 1758
subst 1757 7 9 95 1759
subst 1750 1751 1727 1756 1760
addS 6 1
law 1762
subst 1746 1747 1727 1761 1763
intro 1764
gen 1765
mp 1730 1744 1766
gen 1767
mp 12 1725 1768
intro 1769
+ 0 1222
= 1771 1222
imp 3 1772
all 1773
+ 0 0
= 1775 0
ind 3
add0 0
law 1778
mp 1776 1777 1779
+ 0 6
= 1781 1
s 2
s 1697
= 1784 1222
refl 1783
law 1786
subst 1785 2 1 95 1787
addS 0 1
law 1789
subst 1782 1783 1222 1788 1790
intro 1791
gen 1792
mp 1774 1780 1793
mp 4 1770 1794"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n3 + (n4 + ((n1 * n6) + (n0 * n7)))) = (n2 + (n5 + ((n0 * n6) + (n1 * n7))))) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((n2 + (n5 + ((n1 * n6) + (n0 * n7)))) = (n3 + (n4 + ((n0 * n6) + (n1 * n7))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n3 + (n4 + ((n1 * n6) + (n0 * n7)))) = (n2 + (n5 + ((n0 * n6) + (n1 * n7)))))))))))))) :=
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
